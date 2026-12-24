# The algebra of the wallet proofs and the batch proof

These files prove the algebraic and counting steps of [Batching hash-based proofs from many wallets in about a millisecond each](../../../notes/recursion/cross-prover-batching.md), in abstract models of its Sections C, D and E. Each error $d/q$ appears as a count of at most $d$ bad challenges. Hashing, rewinding and the end-to-end bounds are outside these models.

The namespaces `StateLeaf`, `RowLeaf` and `SealLayers` stand for the state proof, the row proof and the Keccak layers of the batch proof. In the sources a *coin* is a challenge.

## The state proof

`ResidueStepSoundness.lean` has three steps of Theorem C1. `StateLeaf.sound_tau_z` bounds the errors of the second and third challenges, and `StateLeaf.complete_tau_z` shows that an honest prover has a $Q$ that passes the same check. `StateLeaf.flip_bij` shows that transposing the bits is a bijection, and `StateLeaf.flip_fold` that the words $y_c$ are the true plain sums exactly when the values $b$ are true. `StateLeaf.last_coin` shows that a false word fits at fewer than $D$ points. Lemma 3 is `column_test_count` in [the folder for light wallet proofs](../light-wallet-batch-absorber/).

## The row proof

| Result | Theorems | File |
|-|-|-|
| Lemma 2, on strata | `RowLeaf.eps4` | `PackedCoinSoundness.lean` |
| Lemma 4, on binary multipliers | `RowLeaf.comp_eval_form`, `RowLeaf.comp_eval_dual` | `BinaryMultipliers.lean` |
| Theorem D1, challenges 2 to 4 | `RowLeaf.IOP.sound24` | `PackedCoinSoundness.lean` |
| Theorem D1, with the first challenge | `RowLeaf.IOP.unique_decoding_full` | `PackedCoinSoundness.lean` |
| Honest provers meet (V0) and the checks on $z_1,z_2,z_3$ | `RowLeaf.IOP.complete`, `RowLeaf.IOP.complete_columns` | `PackedCoinSoundness.lean` |
| Theorem D2, the uniform view | `RowLeafHiding.Conc.uniform_view_concrete` | `SpecialHonestVerifierZk.lean` |

**Soundness.** `sound24` takes the conclusion of Fact 1 as a hypothesis: the rows agree with fractions that share a denominator of low degree. `unique_decoding_full` supplies it from [the seeded polynomial pin](../../short-proofs/seeded-polynomial-pin/). Both are about valid challenges, since the verifier rejects the others: they assume $\tau\ne 0$, and that every element of $F$ is a binary polynomial of degree below $f$ in $\theta_1$ and in $\theta_2$. By `RowLeaf.invalid_count`, this leaves out at most $2^{65}+1$ of the $2^{128}$ values of $\xi$.

`unique_decoding_full` concludes that, outside the bad first challenges, either the decoder finds a witness or the transcript is doomed after all but the bad second challenges. Two theorems show what these mean on the columns of true rows. On at least $k+2r$ columns at distinct points, the decoder succeeds exactly when the committed bits are a witness (`RowLeaf.IOP.extracts_iff`). An honest prover is not doomed if no column is erased, more than $q\varepsilon_3$ values of $\xi$ are valid, and $`\varepsilon_4<1`$ (`RowLeaf.IOP.not_doomed4`).

**Zero knowledge.** `uniform_view_concrete` is a count, for fixed valid challenges and the bounds of Theorem D2 on the number $t$ of opened points, $16t\le k$ and $t\le m-f$. Besides the conditions above, it needs $Z(\zeta)\ne 0$ and opened points of full degree with no two conjugate. Each view that passes the verifier's checks comes from the same positive number of choices of the prover's randomness, whatever the witness is, and no other view occurs. Its one hypothesis on the witness is that the constant term of $P$ equals the public constant $\mathrm{pub}$ of step 3, as it does for a true witness. The file has its own model of the protocol, and the sampler is on paper.

**Instances.** The relation is a parameter of these theorems. `RowLeaf.instance_at_parameters` has the fields and sizes of Section G, with gates $w\cdot w+1=0$, zero quotients, zero pad weights, no glue equation and an honest prover whose masks are zero. `RowLeaf.instance_with_glue` is a toy with one glue equation. `RowLeafHiding.instance_at_parameters` has the fields $B$ and $F$, $m$, $r$ and 16 opened points of Section G, with $B$ in place of $K_{64}$, one lane, the gate $w\cdot w+w=0$ and stored quotients for all masks. `RowLeaf.cert` evaluates the round errors at the parameters of Section G.

## The batch proof

`CantorBasisProver.lean` has the five error counts of Lemma 6: 7 and 381 in `SealLayers.layer_sum_coins`, 3 for a round of the sumcheck in `SealLayers.fold_round`, and 24 and 254 in `SealLayers.layer_mask_coins`. They hold for any linear map $L$ and any quadratic map in place of $\chi$, and the first takes the conclusion of Fact 2 as a hypothesis. Joining the three into one layer, and the layers into a chain, is on paper. `SealLayers.layer_instance` shows that $\mathrm{GF}(2^{128})$ has the basis that the first assumes, and that its domain is the set of 128 bytes of trace zero.

`SwitchAndPacking.lean` shows that the row proof's four errors at a point pack into one field element (`RowLeaf.pack4`), and proves an identity that [the short batch proof](../../../notes/short-proofs/short-batch-proof.md) uses, with its false case (`RowLeaf.switch_id`, `RowLeaf.sq_chain_false`).
