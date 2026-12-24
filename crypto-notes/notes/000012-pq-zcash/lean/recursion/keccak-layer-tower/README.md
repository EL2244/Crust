# Lean for the tower of hidden Keccak layers

These files check two parts of [the page on the tower](../../../notes/recursion/keccak-layer-tower.md): the layered circuit for Keccak calls (Section D), alone and inside the oracle proof of a last layer, and the core of the proof for the last layer's nonce chain (Section H). The algebraic rounds and the commitment are in [the folder for Ligero with polynomial challenges](../../short-proofs/ligero-polynomial-challenges), on which these files build.

## The Keccak circuit

`KeccakChi.lean` (namespace `LayeredSumcheck.KeccakChi`) handles chi on a single 5-bit row, as in Lemma 7. `chiInv_chi` and `chi_chiInv` establish that chi has an inverse of AND depth 2, and `chiInv_eq` identifies the intermediate value of that inverse as chi itself.

`VirtualKeccakTrace.lean` (namespace `VirtualKeccak`) builds the circuit of Lemma 8 for independent calls. It calls the committed states *checkpoints*.

- `chi_quad` writes chi at AND depth 1 with three left operands, and `split22` writes its inverse at depth 2 with 2 and 2.
- `jun_iff` shows that neighboring checkpoints meet exactly when they are the true intermediate states of one call.
- `layer_circuit` takes any set of calls of R rounds, with c + 1 checkpoints each, where j ≥ 1 and (c + 1)(j + ⌊j/2⌋) ≥ R. It gives a circuit of depth exactly j whose accepted witnesses are in bijection with the calls' inputs. The statement fixes the length of the witness, the depth, the number of left operands at each depth and the number of equations at the junctions. It does not count wires or gates.

`CallSystem.lean` chains the calls, as a sponge does.

- `call_system` formalizes Lemma 8 for `layer_circuit`'s schedules. A single circuit covers every system of N calls. For an arbitrary condition on blocks and outputs, the witnesses whose constant wire is 1 and that satisfy the junctions, the capacity equations and that condition correspond bijectively to the blocks satisfying it.
- `keccak24_system` specializes this to the last layer, with 24 rounds, depth 8, two checkpoints per call and 1,344-bit blocks. Its permutation `keccakF` is Keccak-f[1600] as [note 000014](../../../../000014-standards/) defines it, and `keccakF_eq_fast` shows that the circuit's 24 rounds compute it.

`LastLayer.lean` puts this circuit into the oracle proof of `StateRestoration.rot_gkr_sr`.

- `keccak24_equations` spells out Lemma 8's equations for a call system having affine equations. From each witness a solution can be read off, and each solution is obtained this way from some witness.
- `last_layer` uses 181 calls, 108-bit challenge fields and the commitment parameters from the Section C example. No grinding is required in the first round. The algebraic rounds require 24 or 25 bits of it, and the last round requires 29. Every solvable statement has a proof that is accepted. After t moves, the probability that the extracted blocks fail to solve an accepted statement is at most t·2^(−132). The theorem holds for any fields of these sizes, any suitable points ζ, any packing of the witness, and any descent for step 5 that is complete and sound round by round, with error at most 2^(−108) a round before grinding (`Desc`). `packing` proves that the witness fits, and `Desc.step` builds a descent with traces.

## The nonce chain

`NonceChain.lean` (namespace `Chain`) proves the size and luck steps of Theorem 7 for the chained rounds. Oracles are indexed by names that form a forest, and the adversary is a deterministic tree of classical queries, which forms each name that it touches together with the name's parent.

- `nonce_chain` bounds the probability that the adversary queries a valid state whose challenge is bad.
- `nonce_chain_bound` evaluates this as t·η·max(1, k) + t·2^(−141) for t queries in all, where η bounds every round's error after grinding. For R rounds and states of b bits, of which g are ground, k is at least 2^(2g−b−1)·X² in every round, with X = 64R². The proof bounds the number of valid states after i rounds by (4 + 8i)², using `population_gap`.
- `chain_sound` gives the same bound for the event that a valid chain, all of whose states were queried, turns a false claim into a true one. The verifier queries every state of the chain that it accepts, so t counts its queries too. The deterministic step from this event to the one above is `flip_of_live`.
- `chain_sound_short` is the case of at most 200 rounds and b ≥ 2g + 42, where k = 1.
- `forward` is the completeness of one round.
- `attempt_flips` shows that the term in η is needed: one honest attempt at a first round, with three queries (`attempt_ok`), succeeds with probability at least that round's error after grinding. `sees_answer` shows that the adversary's next query may depend on the whole of an answer.

`Instances.lean` shows that the hypotheses can be met at the page's sizes. `sys_sound` is the bound for 200 rounds, g = 24, b = 90 and bad sets of density 2^(−108), where a name is a list of messages. `sys_event` gives an adversary and an oracle for which the bounded event happens. `layout` shows that the witness can be arranged as `keccak24_system` asks, and `twoCalls_out` shows that two chained calls are a sponge on two blocks. In `TowerWitnesses.lean`, `sysAdv_flips` applies `nonce_chain` to one honest attempt, which succeeds with probability at least 2^(−132) against a bound of 2^(−131) + e^(−98), and `lastGeo_jun` applies `jun_iff` to the last layer's two checkpoints.

`FiniteOracleProbability.lean` (namespace `FiniteOracles`) has the probability tools for these bounds: `resample`, `touch`, `chernoff` and `DT.touch`.
