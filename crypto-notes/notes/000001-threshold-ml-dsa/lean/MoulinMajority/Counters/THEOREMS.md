# Theorems of this folder

Design or topic: Majority Moulin.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`blameByDecoding_enough`](Blame.lean#L53) |  | Blame by decoding gives the same verdict at each number of passes above the size of the set. | 59 |
| [`MoulinMajority.Plan.k1_best`](Fold.lean#L10) |  | For plans with at most 2^32 products, no power of 2 makes the two folds shorter than the width that is chosen among the powers up to 2^16. | 53 |
| [`products_le`](Fold.lean#L32) |  | The plans of a task that passes its tests have at most 2^32 products. | 320 |
| [`Adaptive.Plan.k1_best`](AdaptiveFold.lean#L10) |  | In the model for adaptive corruption, for plans with at most 2^32 products, no power of 2 makes the two folds shorter than the width that is chosen among the powers up to 2^16. | 53 |
| [`products_small`](AdaptiveFold.lean#L25) |  | In the model for adaptive corruption, the plans of a task that passes its tests have at most 2^32 products. | 318 |
| [`judgeC_enough`](Judge.lean#L34) |  | Under all flags, the copy of the decoder in the controls gives the same verdict at each number of passes above the size of the set. | 62 |
| [`MoulinMajority.Sealed.OnBytes.Setting.size_uncut`](Bodies.lean#L87) |  | For each task that passes its tests, from round 3 on, where bodies are sealed, the cap of 2^25 - 48 bytes does not cut the length of a body. | 776 |
| [`Adaptive.Sealed.OnBytes.Setting.size_uncut`](AdaptiveBodies.lean#L87) |  | In the model for adaptive corruption, for each task that passes its tests, from round 3 on, where bodies are sealed, the cap of 2^25 - 48 bytes does not cut the length of a body. | 794 |
| [`strings_least`](Strings.lean#L10) |  | The string that stands for the key of a corrupt machine holds the least counter, among all numbers, at which it is the key of no honest member. | 35 |
| [`MoulinMajority.mergeRounds_same`](Tree.lean#L48) |  | On at most 2^n segments, each number of rounds of a comparison tree from n on gives the same program. | 37 |
| [`MoulinMajority.mergeRounds_left`](Tree.lean#L44) | [`Gives`](Tree.lean#L11) | From at most 2^n m segments, n rounds of a comparison tree leave at most m, whatever values are opened. | 42 |
| [`MoulinMajority.narrowChain_same`](Narrow.lean#L61) |  | On both dithers of each parameter set and for each f, wider searches give the same sampler for one rounding party. | 33 |
| [`Adaptive.narrowChain_same`](Narrow.lean#L65) |  | In the model for adaptive corruption, on both dithers of each parameter set and for each f, wider searches give the same sampler for one rounding party. | 33 |
| [`Adaptive.mergeRounds_same`](AdaptiveTree.lean#L47) |  | In the model for adaptive corruption, on at most 2^n segments, each number of rounds of a comparison tree from n on gives the same program. | 37 |
| [`Adaptive.mergeRounds_left`](AdaptiveTree.lean#L43) | [`Gives`](AdaptiveTree.lean#L10) | In the model for adaptive corruption, from at most 2^n m segments, n rounds of a comparison tree leave at most m, whatever values are opened. | 42 |
| [`places_whole`](Places.lean#L8) |  | Under the sealed layer with adaptive corruption, on a task that passes its tests, a rounding party has one seed for each rounding candidate. | 62 |
