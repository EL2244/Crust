# Theorems of this folder

Design or topic: Whiteout.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`unforgeable`](Main.lean#L9) | [`Unforgeable`](Statement/Claim.lean#L64) | For Whiteout with a dealt Gaussian key, ideal hashes, exact Gaussians, state that is never set back or copied and static corruption below the threshold, at three parameter sets for N up to 157, 132 and 132 parties, a classical forgery in n queries on a digest for which no honest party opened a commitment breaks MLWE with a rounded secret at the widths that the set's full leakage budget leaves, or SelfTargetMSIS at ML-DSA-65's bound for the scheme's own map to challenges in 256 (n + 1) hash queries, at a factor 1 + 2^-29 plus 2^-198 + (n + 1)^2 (2N + 3)/2^384, by reductions that draw real numbers, with no count of steps or precision. | 1508 |
| [`unforgeable_stock`](Main.lean#L10) | [`UnforgeableStock`](Statement/Claim.lean#L72) | For Whiteout at its set with the small leakage budget (N up to 132), with a dealt Gaussian key, ideal hashes, exact Gaussians, state that is never set back or copied and static corruption below the threshold, a classical forgery in n queries on a digest for which no honest party opened a commitment breaks ML-DSA-65's own MLWE, by distinguishers that take 2,816 real numbers as advice, or SelfTargetMSIS at ML-DSA-65's bound for the scheme's own map to challenges, at a factor 1.6 (1 + 2^-29) on both terms plus 2^-198 + (n + 1)^2 (2N + 3)/2^384, by reductions that draw real numbers, with no count of steps or precision. | 1585 |
| [`steering`](Main.lean#L11) | [`Steering`](Statement/Steer.lean#L33) | A steering rule of the shape in Whiteout's specification, with any choice of shift, places and scores, meets the conditions of Whiteout's forgery bound if its map to challenges always gives exactly 49 coefficients of 1 or -1 and zeros elsewhere. | 75 |
| [`cosines`](Main.lean#L12) | [`Cosines`](Statement/Steer.lean#L49) | A table of 129 integers and its mirror images are the rounded cosines that the ledger uses. | 18 |
| [`recombines`](Main.lean#L13) | [`Recombines`](Statement/Steer.lean#L54) | If a session has at least T signers and all are honest, the masks cancel and the weighted shares times c add up to c s1. | 61 |
| [`from_one_copy`](Main.lean#L14) | [`FromOneCopy`](Statement/Hints.lean#L45) | Linear hints on a real secret with continuous Gaussian noise, chosen adaptively within a budget on precision, are simulated exactly from one noisy copy of the secret at any precision above the budget. | 35 |
| [`large_valid`](Witness/Settings.lean#L10) | [`Valid`](Statement/Game.lean#L71) | Witness: 67 of 100 parties with 66 corrupt, at the widest set and its full budget, meet the premises of Whiteout's bound. | 15 |
| [`small_valid`](Witness/Settings.lean#L13) | [`Valid`](Statement/Game.lean#L71) | Witness: 2 of 3 parties at the small budget meet them. | 15 |
| [`rule_valid`](Witness/Settings.lean#L33) | [`Valid`](Statement/Game.lean#L101) | Witness: a steering rule with one written challenge meets the conditions on rules. | 80 |
| [`room`](Witness/Settings.lean#L43) | [`Room`](Statement/Game.lean#L82) | Witness: at 67 of 100 a fresh ledger has room for a session of 67 signers. | 45 |
| [`no_room`](Witness/Settings.lean#L47) | [`Room`](Statement/Game.lean#L82) | Control: with no budget it has none. | 45 |
| [`forger_wins`](Witness/Settings.lean#L62) |  | Control: under the rule with one challenge a forger with one query always wins, so the bound has content only for a map to challenges with many values. | 276 |
| [`bound_small`](Witness/Settings.lean#L79) |  | The terms that rest on no assumption stay under 2^-119 for 157 parties and 2^128 queries. | 3 |
| [`runs`](Witness/Run.lean#L32) | [`Runs`](Witness/Run.lean#L24) | Witness and control: one party at the small budget commits, opens and responds on all tables and draws, and under the rule with one challenge a forgery after this run counts exactly if its digest is another one; no run ends in an honest signature. | 288 |
| [`fits`](Witness/Built.lean#L10) |  | Witness: on a secret of 2,816 real numbers, some call fits a fresh ledger, at a budget and a precision that meet the premises of Whiteout.Main.from_one_copy; in the proof it asks for all numbers with unit noise. | 12 |
| [`built`](Witness/Built.lean#L32) |  | Witness: among 100 parties the scheme of the simulator, the layout of its hints and both forms of the solver exist; in the proof the threshold is 67, the matrix is zero and the rule has one challenge. | 230 |
