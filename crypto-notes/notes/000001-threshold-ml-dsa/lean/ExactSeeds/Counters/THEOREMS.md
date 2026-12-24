# Theorems of this folder

Design or topic: Yedoma.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`ExactSeeds.Counters.rounds_same`](Ideal.lean#L42) |  | Over the ideal engine, each count of rounds from 6k + 6 on gives the honest coordinator the same program for k attempts. | 403 |
| [`Shares.Counters.rounds_same`](Shares.lean#L150) |  | On shares, each count of rounds from 8 + k (levels + 7) on gives the honest coordinator the same program from a first view of k attempts. | 865 |
| [`Shares.Counters.steps_same`](Shares.lean#L162) |  | On shares, each count of rounds from 8 + k (levels + 7) on gives the same program for the run after a batch on the engine, from a first view of k attempts. | 1482 |
| [`Shares.Counters.stepsBeside_same`](Shares.lean#L174) |  | On shares, each count of rounds from 8 + k (levels + 7) on gives the same program for the run after a batch beside corrupt parties that follow the code, from a first view of k attempts. | 1754 |
| [`Shares.Counters.stepsTurn_same`](Shares.lean#L186) |  | On shares, each count of rounds from 8 + k (levels + 7) on gives the same program for each of the runs in turn, from a first view of k attempts. | 1754 |
| [`stepsAt_same`](Shares.lean#L198) |  | On shares, each count of rounds from 8 + k (levels + 7) on gives the same program for both runs of the coordinator that carries a part, from a first view of k attempts. | 1481 |
| [`SlotRuns.Counters.rounds_same`](Slots.lean#L149) |  | On slots, each count of rounds from 8 + k (levels + 7) on gives the honest coordinator the same program from a first view of k attempts. | 1003 |
| [`SlotRuns.Counters.steps_same`](Slots.lean#L161) |  | On slots, each count of rounds from 8 + k (levels + 7) on gives the same program for the run after a batch on the engine, from a first view of k attempts. | 1655 |
| [`SlotRuns.Counters.stepsBeside_same`](Slots.lean#L173) |  | On slots, each count of rounds from 8 + k (levels + 7) on gives the same program for the run after a batch beside corrupt parties that follow the code, from a first view of k attempts. | 1963 |
| [`SlotRuns.Counters.stepsTurn_same`](Slots.lean#L185) |  | On slots, each count of rounds from 8 + k (levels + 7) on gives the same program for each of the runs in turn, from a first view of k attempts. | 1963 |
| [`ideal_same`](Robust.lean#L51) |  | In the robust form over the ideal engine, each count of rounds from 9k + 6 on gives the honest coordinator the same program for k attempts. | 414 |
| [`Robust.Counters.rounds_same`](Robust.lean#L144) |  | In the robust form on shares, each count of rounds from levels + 18 on gives the same program for a run on one attempt, and each count from levels + 4 on for an audit. | 1350 |
| [`serve_same`](Robust.lean#L182) |  | In the robust form on shares, one attempt of the coordinator is the same program with any larger counts of rounds for its run and its audit. | 1421 |
