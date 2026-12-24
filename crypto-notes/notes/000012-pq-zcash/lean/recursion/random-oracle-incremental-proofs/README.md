# What a random oracle alone gives for incremental proofs

This folder proves the completeness and classical security of the construction in [the page of the same name](../../../notes/recursion/random-oracle-incremental-proofs.md), and the probability bounds behind its two barriers. Running time, space, circuit sizes and the bounds for quantum queries are argued on paper.

## The construction

The model has public-coin protocols, their Fiat–Shamir transform under a uniform random oracle, and the updater and verifier built from them with the page's parameters. The field is any large enough field of characteristic 2. `par_exists` and `encAll_exists` supply such fields and the encodings of oracle inputs, for every $k\ge 6$ and $\lambda\ge 1$. Attackers are deterministic, make $q$ queries, and output a time $`t<L^l`$ for a fixed $l$. We write $\varepsilon=2^{-k}$.

| Theorem | On the page | What it says |
|-|-|-|
| `Par.step_prot_tight`, `Par.step_prot_size` | Theorem S | The protocol is tight with error $\varepsilon$. It has at most $R+1$ messages, each of at most $w$ field elements, and at most $2R$ challenges. |
| `Frag.tight_interactive`, `Par.step_prot_error` | Theorem S | A tight protocol with $\kappa$ challenges accepts a false statement or a message that is not prescribed with probability at most $\kappa\varepsilon$. For this protocol that is $2R\varepsilon$. |
| `Par.ivc_complete` | Theorem B, item 1 | The empty proof is accepted at step zero, and updating any accepted proof gives an accepted proof for the next step, which may be a waiver. |
| `Par.honest` | Theorem B | The honest proof is accepted and is never a waiver. |
| `Par.ivc_unique` | Theorem B, item 2 | An accepted value and proof other than the honest ones are found with probability at most $(q+v_0)\varepsilon$, where $`v_0=2lR\,(2L+1+l(2(R+1)L+1))`$. |
| `Par.ivc_unique_all` | Theorem B, item 2 | The same holds with one oracle on bit strings for circuits of every size, where the attacker also picks $n$ and $s$. |
| `Par.ivc_any_generator` | Theorem B | Extension and uniqueness hold for every generator whose stream queries are well formed and have the protocol's messages as answers, and every injective encoding whose decoding gives uniform challenges. |
| `Par.v_count` | Theorem B, item 3 | For $l>0$ and $`t<L^l`$, the verdict can be computed with $2v_0+4lR$ queries. |
| `Stk.records_le`, `Par.rec_size`, `Par.mid_le` | Theorem B, item 3 | A proof of the right shape has at most $2Ll+l^2L(R+1)$ records. An accepted record has exactly the prescribed number of messages, each of its level's format and of bounded size. An update makes at most $2\omega$ micro-steps in the jobs. |
| `Stk.tiled_complete`, `Par.tiled_native` | Theorem A | Honest proofs are accepted, whether they are read off Theorem B's proof or made by an updater that runs the passes directly. |
| `Par.tiled_sound_par` | Theorem A | A wrong value is accepted with probability at most $(q+4lLR)\varepsilon$. |
| `FS.fsBound`, `FS.fiat_shamir_sound` | Lemma 1 | A break is found with probability at most $(q+v)\varepsilon$, where $v$ bounds the challenges in a transcript. The first takes a finite domain, and the second any domain. A true statement has an accepted, prescribed proof (`FS.honest_exists`). |
| `syn_dist`, `line_lemma`, `fold_lemma` | (Dist), Lemma 2 | The distance of the syndrome, and its survival along a line and through a fold. |
| `lin_tight`, `mix_lin_tight`, `sc_tight` | Section 3 | LIN, Mix followed by LIN, and SC are tight. |
| `first_shear_inst`, `second_shear_inst` | Lemma 3 | The two bounds, for the page's polynomial hashes. |
| `Sys.batch_tight`, `sysI_hyp` | Lemma 4 | The batch protocol is tight under hypotheses on its parameters, and the page's parameters meet them. |
| `Qr.body_ok`, `Qr.answer_split`, `sysI_famX` | Lemma 5 | One loop over the run computes an answer, answers combine from the children's, and the root's messages are sums over the run, the same for every start, with the stated depth and number of products. |
| `Qr.pf_tight`, `Qr.pf_fam`, `Qr.pf_cnt` | Lemma 6 | The protocol for an answer is tight, each message is, under an injective linear map, the answer to a query of the same form, and their number is at most the bound for the root plus $\delta^*(m+1)$. With the bound of `Sys.root_cnt`, this is $R_j$. |
| `SPF.family_complete`, `SPF.family_sound` | Lemma 7 | Items 1 and 2 hold for every self-proving family. |
| `self_proving_family` | Lemma 8 | Tight protocols for runs, given at every level, whose messages are read off runs of other steps, form a self-proving family. The file has an instance (`exAddStep`). |

The updater and verifier are Lean functions with no notion of cost, and the stream queries of Lemmas 5(iii) and 6 are shown to exist and then chosen, rather than computed. So these theorems say nothing about efficiency: a verifier that reran the whole computation would also be complete and unique, with short proofs and few queries. Circuits are charged for products only. The message spaces carry their own vector operations (`MsgSpace`), so that the linear maps above cannot hide a computation.

`ConstructionWitnesses.lean` shows that these statements are not empty.

- *Instances.* `ivc_unique_512` takes $k=512$, $L=2^{91}$, runs below $2^{1092}$ steps and $2^{256}$ queries, and bounds the error by $2^{-255}$. `general_reached` records that the batch protocol reaches its General case in this instance. `hyp_512` and `pf_512` meet the hypotheses of Lemmas 4 and 6 at these sizes, and `sqFamily_sound` is Lemma 7, item 2, for a toy family whose verifier reruns the steps and draws one challenge of 128 bits. `v0_values` evaluates $v_0$ at five sizes. At $k=128$ and $L=2^{15}$, $v_0$ lies between $2^{118}$ and $2^{119}$ when the cap on a run is $2^{225}$ steps, and exceeds $2^{128}$ when the cap is $2^{300}$.
- *What the verifier reads.* The batch protocol reads the step only through its gate equations $\eta$ (`Sys.batch_free`), and the protocol for an answer only through the root (`Qr.pf_free`).
- *Broken schemes lose.* A verifier that rejects every record accepts every value by a waiver (`Sch.reject_all`), and so does a waiver rule that does not ask for a rejection (`Sch.waiver_without_rejection`). Item 1 holds for any check on records, so it has content only with item 2. A hash that omits the statement is broken by one query (`weak_fiat_shamir`).

## The barriers

| Theorem | On the page | What it says |
|-|-|-|
| `Rev.Phi_indep`, `Rev.Phi_proof`, `Rev.Phi_run` | Lemma 9 | The three rules of the budget. |
| `Frm.cut_cheat_bound`, `Frm.cut_soundness_bound` | Theorem C(a), (b) | The value of the best certificate is at least $1-\gamma-b-5\delta$ on average over true statements, and at most the soundness error plus $2\delta$ on false ones. As on the page, $`\delta<1/5`$, $t\ge 3$, $S\ge M\ge(p+1)/\delta^2$, a proof takes at most $2^{p+1}$ values, the index has the stated length, and a string with more than $3S$ rows has value 0. The search is exact, $t$ counts points, and the soundness error is taken at $4Sm+St+5SMt$ queries. |
| `search_loss` | Theorem C | For scores in $[0,1]$, the best choice from a set $U$ on $N$ sampled strings loses at most $\delta$ in the mean, if $4\ln\vert U\vert\le N\delta^2$. |
| `cut_constants` | Theorem C(c) | At the stated errors, the value is at least $3/4$ on half of the distribution and below $1/8$ on false statements. |
| `Mrg.value_gap`, `Mrg.design_frame_bound` | Lemma 10, Theorem D | The same two bounds hold for the frames made from lists, with $b=v/K$, and from designs, with $b=v/K+\delta$ and $K\ge 2$. The step from these bounds to circuits is on paper. |
| `design`, `line_step` | Theorem D | Graphs of two different polynomials of degree at most $d$ share at most $d$ points. If half of all points are accepted, some line through any point that is not accepted has at least $(\vert\mathbb F\vert-1)/2$ of them. |
| `Sums.complete`, `Sums.base_sound` | Proposition 1 | Honest proofs pass. For functions of degree $D$ and at least $2D$ possible challenges, an accepted value or proof other than the honest one is found with probability at most $(q+v)2^{-\lambda}$. The prover chooses the function, node, value and proof. The merge is on paper. |
| `Script.replay_indep` | Lemma 11(a) | The oracle-free verifier rejects with probability at most $\gamma+v/K+m/(eN)$, where $e=2.718\ldots$ |
| `Script.replay_equal`, `Script.adv_card` | Lemma 11(b) | The string, the output and the verdict have the same distribution with the real oracle as with a fresh one outside the table, even if the prover also picks $Z$ and the inputs of the continuations. The attacker `Script.adv` asks at most $(KN+1)t$ points. |
| `guess_bound` | Theorem E(i) | An output that depends on a uniform $n$-bit string only through one of $2^{p+1}$ messages equals that string with probability at most $2^{p+1-n}$. |

Both barriers assume a finite oracle domain, answers of a fixed but arbitrary length (for Lemma 11, answers may lie in any finite set) and finite randomness. Every decision tree is a computation in these models (`Alg.toLoc_spec`). The models measure queries but not time or length, and therefore the two bounds on the value exclude nothing until the circuit is built. For Lemma 11, the inputs are independent and the prover is deterministic.

`BarrierWitnesses.lean` meets the hypotheses with toy schemes that use the oracle. At $K=2^{18}$, $p=2^{20}$, $t=Kp$, $\delta=1/72$ and answers of 256 bits, the value is at least $7/8$ on true statements (for designs, on average over them) and below $1/8$ on false ones, for lists (`value_gap_at_size`) and for designs with $d=2$ (`design_gap_at_size`). `value_gap_closed` supplies the field and the costs for lists. `dsg_poly` builds the design from polynomials, and `replay_at_choice` is Lemma 11(a) with $K=2v$ and $N=m$, at $v=m=1$.

## Names

The code says *coin* for a challenge, *shear* for one Feistel round of a shuffle, *tile* for a record in part (a) of the proof, and *cut* for the step at which the process of Theorem C stops. `Ok` and `Dm` are the page's ok and doomed, `Phi` is the budget $\Phi$, and `Frm`, `Mrg` and `Script` are a frame, the model of Section 8 and the chain of Section 10.
