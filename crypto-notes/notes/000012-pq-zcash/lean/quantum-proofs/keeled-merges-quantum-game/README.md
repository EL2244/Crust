# Keeled merges: the classical steps

These files prove deterministic and combinatorial steps of [the page on keeled merges](../../../notes/quantum-proofs/keeled-merges-quantum-game.md). The compressed oracle and the rewinding are treated only on paper. Hashes are arbitrary functions here, and a collision is always an explicit event between two inputs that the extractor or the verifier hashes.

## KeelCollisions.lean

The names in this file are in the namespace `KeeledCovers`. A "node" of the evidence is a proof, either a cover or a base proof. Section B of the page defines the other terms: a *handle* is the hash that names a child in its parent's statement, *agg* is the public data that an edge adds to the ledger's log, and *Link* is the predicate that ties it to a body. `Pi` is the classical form of the projector in the proof of Theorem 1.

**Reading a tree.** `rd` reads an addressed tree from a database, from the top down. `tgt_local` shows that the target at an address depends only on the cells at its proper ancestors, which is the first step of Lemma 1. `rd_stable` shows that new cells leave the read unchanged unless one of them hits the target at its address. `path_read` shows that the read follows a public path whose entries are recorded, and are unique at their addresses.

**The descent in Theorem 1.** `Sys` is an evidence graph of any depth and fan-in, in which a proof may have many parents. The extractor reads one body for each cover, so the view has at most one body for each slot. The hypothesis `Uses` says that if the view holds a body that passes Check for the cover's true record, then the body read passes it too. `Sys.descent` shows that if the verifier accepts and `Uses` holds, one of three things holds: two handles collide, the body of a live cover meets the failure predicate `Pi`, or every live edge has a valid body in the view. `chain_descends` gives a chain of covers of any depth, under any hash, on which the verifier accepts and neither exception holds. In `forged_collides` the hash is constant, and only the collision stands between acceptance and an edge with no valid body.

`log_live_edges` concludes, under the same hypotheses and with the same two exceptions, that the log consists of the items of those bodies. It asks that Link compare multisets on the live edges, where both are empty on an edge to a cover. `paid_logs` meets its hypotheses with a cover, at which Link is true, over a base proof with one token.

**The spot check.** `pos_strata` counts the bad positions of Lemma 3 when one position is taken from each of t strata.

**Why the bindings are needed.** Two small counterexamples concern weakened forms of our construction. `cex_single_agg` shows that with one agg per cover, a dropped child can put a false item in the log, even if the hash is injective. `cexSetLink` has two facts on multisets: comparing sets can miss a repeated token, and the sum over all slots repeats a token if one slot is a copy of another that is not empty.

## CorrelatedAgreement.lean

These names are in the namespace `FoldDecoding`. For any linear code of distance d, `count` is the claim that opens the proof of Lemma 4: at most t challenges are bad if a pair of codewords differs from the two words in t columns, with t + e < d. For such a code, `bad_folds_le` is the first case of that lemma: at most max(1, 2e) folding challenges are bad when 3e < d. `rs_dist` gives the distance n − k + 1 of m interleaved Reed–Solomon codes. `bad_folds_unique` is the second case, 2e ≤ n − k, with the count 3n in place of n, for 2 ≤ k < n over a finite field. It uses the unique-decoding count in [the folder on folded tower openings](../../short-proofs/folded-tower-openings/). The seal of Section E has rate 1/4 and radius 3/8, and `seal_folds` shows that such codes lie outside the first case and gives the count 3n for them. `seal_witness` has a bad challenge at the seal's first level, with 2^18 points in the field of 2^192 elements.

`unfold` and `erase` are steps of Lemma 5. The first, for e < d, goes backward through a fold at a challenge that is not bad, and keeps an agreement set that misses at most e columns. The second recovers one row from its erasures.
