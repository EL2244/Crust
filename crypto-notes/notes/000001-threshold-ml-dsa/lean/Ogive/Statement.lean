import Ogive.Statement.Three.Bound
import Ogive.Statement.Pairs.Bound
import Ogive.Statement.Lemmas
/-! # Ogive, a chain on pairs

Three or four parties beside one cheater sign for the stock verifier of ML-DSA-65. Two parties hold each piece of the nonce. Commitments open ahead of the
message, a late coin fixes the challenges of a list, places are tested in order, and all places behind the first pass are given back. The proof stands in
proofs/ogive.md, and the specification is specs/ogive.md.

The order of reading:
- Row: forms, places and groups, images, and the functions that call no hash.
- Oracles, Keeper: the typed oracles, and the steps that both forms share (blocks, marks and lists).
- Three/Game, Pairs/Game: the steps after the message and the two games.
- Exact: exact laws, the weight of an attempt, and the premise on samplers.
- Core: the hidden groups one attempt at a time, the simulator, and the reductions to MLWE and SelfTargetMSIS.
- Three/Model, Clerk, Books, Front: the core of three signers, and the reduction from their game to it.
- Front, Pairs/Front: the same for two pairs.
- Three/Bound, Pairs/Bound: Lemma 4, the steps, and Theorems 1 and 2. Lemmas: the parts that stand alone.
- Integers, Grid, Rows, Widths, Vectors: the samplers and the score as the specification gives them, the rows, and both theorems in numbers. This file does not import them.
- OneList: approvals on one list. Circuit, CircuitViews: the circuit of a kit, and what its layers show.
- Adaptive: both games with a corruption at any time, and the factor N. This file does not import it.
- Witness/Statement, Witness/Runs/Statement, Witness/Adaptive/Statement: honest runs, a win, and controls.
The words ec, vector, wide, Good, onCoset and PieceDist.exact come from Rime/Proof/Figures/Spec, Rime/Proof/Figures/Defs and Rime/Proof/EndProblems. A claim is proved only where Main.lean names it, or
TOPS.txt for the witnesses.

*What is ideal.* Key generation is ideal, so ε_run, the factor Q_g and the terms of Game 2 of proofs/rime.md do not appear. Pools with kits are ideal, and no claim leads to them from
the circuit. The keys of parties, pairs and sets
stand from the start, and each value under such a key is a random function of its own: the PRF, ML-KEM-1024, ML-DSA-87 and guesses of these keys of 32 bytes, which are as large
as the leading terms of the fronts, are outside. Each name of the hash is a random oracle of its own with classical calls. There is one key, so the test of gid in (L2) is not
exercised. Corruption is static, but in Statement/Adaptive, which leaves out a corruption inside key generation or the making of a pool. Fresh bytes are uniform and unseen, a party has one keeper, no state is copied, and each step runs whole. Encodings,
names of 16 bytes, caps on a keeper, time, erasure and the values that may show by time (the number of draws of a nonce, the row at which a draw ends, refused
bytes of a pad) are outside. The adversary may name any integer pieces and any masks and pieces of kits for its groups.

*What is not claimed.* Each List counts as approved, and a message is no longer new once its list opens, with or without a release. So no claim bounds the number of signatures for
one approval. The reductions draw from exact laws on real numbers, and neither their precision nor their work is counted, only their calls of the hash (up to 2^94 at 2^70 attempts, from loops of at most 2^20 trials). The front for two pairs
looks for a preimage among the entries of its table, and no claim counts them. On Gaussian pieces MLWE is not the instance of ML-DSA-65: the variance of the error is about 2.2
and not 6.7, and that of the secret is larger. No claim says how often an honest key passes its check or an honest
list signs.

*Beside proofs/ogive.md.* Lemmas 1 (a, b) and 3 stand inside the claims FrontStep. Masks become uniform in a step of their own, at the order 2^24, which adds the power
1 - 2^-24. Q_h also counts 2^13 calls for each move. The simulator keeps the shift of its first trial, which is exact. Ω is taken on exact scores, with the factor
1.01. For two pairs, image, tuple, flag and response are one step, so the power is 1 - 1/α with no further split, and the small terms differ from Rime's
(7 Q_h² for collisions, 2^-250 for the table, 2^12 trials). -/
