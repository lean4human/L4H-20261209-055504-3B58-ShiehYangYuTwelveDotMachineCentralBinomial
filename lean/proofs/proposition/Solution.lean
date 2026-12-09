-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Combinatorics.DottedStack.ShiehYangYuTwelveDot

open D5.S1.Words.Patterns
open ShiehYangYuTwelveDotDefs
open private westRun from D5.S1.Words.Patterns.ShiehYangYuMachineConvergence

private theorem twelveDotPeakRuns_agrees (word : List ℕ) :
    twelveDotPeakRuns word = peakRuns word := by
  fun_induction twelveDotPeakRuns word with
  | case1 => simp only [peakRuns]
  | case2 peak tail ih => simp only [peakRuns, ih]

private theorem twelveDotWestRun_agrees (stack input : List ℕ) :
    twelveDotWestRun stack input = westRun stack input := by
  fun_induction twelveDotWestRun stack input with
  | case1 stack => simp only [westRun]
  | case2 entry tail ih => simpa only [twelveDotWestRun, westRun] using ih
  | case3 entry tail top rest h ih => simp [westRun, h, ih]
  | case4 entry tail top rest h ih => simp [westRun, h, ih]

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, claim, twelveDotSortable, sortable, twelveDotPass,
    s12, ShiehYangYuMachineConvergence.s, twelveDotWestRun_agrees, twelveDotPeakRuns_agrees]
    using D5.S3.Combinatorics.DottedStack.ShiehYangYuTwelveDot.result
