# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Yang, Shieh, and Yu’s Conjecture 6.1 on the count of 12̇-machine-sortable permutations

## Original statement

    Let $S_n$ be the set of permutations of $\{1,\ldots,n\}$. The $1\dot{2}$-machine applies $s_{1\dot{2}}$ followed by West’s stack-sorting map $s$. A peak is an entry larger than every earlier entry. A peak run starts at a peak and continues up to just before the next peak or to the end of the permutation. By Proposition 3.1, $s_{1\dot{2}}$ reverses the entries within each peak run and keeps the runs in their original order. Call $\pi\in S_n$ machine-sortable if $(s\circ s_{1\dot{2}})(\pi)=(1,2,\ldots,n)$. Prove that, for every integer $n\ge 1$, the number of machine-sortable permutations in $S_n$ is
    $$\binom{2n-2}{n-1}.$$

## Source or original work

    Michael Yang, Hansen Shieh, and Ashley Yu, Stack-Sorting with Dotted-Pattern-Avoiding Stacks, arXiv:2411.11914v2 (23 June 2025), Conjecture 6.1, p. 10.

## Definitions and assumptions

    West’s map starts with an empty stack and reads the entries from left to right. Before pushing the next entry, repeatedly pop the stack top to the output while the stack is nonempty and its top is smaller than that entry. After the input is exhausted, pop all remaining entries to the output.
