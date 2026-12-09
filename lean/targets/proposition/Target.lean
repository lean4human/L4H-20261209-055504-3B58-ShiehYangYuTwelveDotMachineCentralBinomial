import Mathlib.Data.List.TakeWhile
import Mathlib.Data.Set.Card

/-- Each run begins at a left-to-right maximum of the permutation. -/
def twelveDotPeakRuns : List ℕ → List (List ℕ)
  | [] => []
  | peak :: tail =>
      (peak :: tail.takeWhile (fun entry => decide (entry ≤ peak))) ::
        twelveDotPeakRuns (tail.dropWhile (fun entry => decide (entry ≤ peak)))
termination_by word => word.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

/-- The dotted-pattern pass reverses each peak run in place (Proposition 3.1). -/
def twelveDotPass (word : List ℕ) : List ℕ :=
  (twelveDotPeakRuns word).map List.reverse |>.flatten

/-- The stack head is the top. Pop while the top is smaller than the next input.
When the input is exhausted, emit the stack from top to bottom. -/
def twelveDotWestRun (stack input : List ℕ) : List ℕ :=
  match input, stack with
  | [], stack => stack
  | entry :: tail, [] => twelveDotWestRun [entry] tail
  | entry :: tail, top :: rest =>
      if top < entry then top :: twelveDotWestRun rest (entry :: tail)
      else twelveDotWestRun (entry :: top :: rest) tail
termination_by (input.length, stack.length)
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- The machine applies the dotted-pattern pass and then West's pass. -/
def twelveDotSortable (n : ℕ) : Set (List ℕ) :=
  {word | word.Perm (List.range' 1 n) ∧
    twelveDotWestRun [] (twelveDotPass word) = List.range' 1 n}

/-- Yang, Shieh, and Yu, Conjecture 6.1. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n → (twelveDotSortable n).ncard = (2 * n - 2).choose (n - 1)
