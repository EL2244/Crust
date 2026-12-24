# Two mask layouts that hide a multilinear proof: code

These programs accompany [the page on the two layouts](../../../notes/zero-knowledge/multilinear-mask-layouts.md). A prover and verifier for layout W are in [the companion page's folder](../circuit-masks-hiding/prototype/).

## `pass_rates.py`

Run it as `python3 pass_rates.py`; its output is in `pass_rates.out`.

Lemma 4(b) is proved on paper for $D=5$. For $D=4$ and $D=8$ its proof needs one set of challenges that passes. The script draws one for each, with $K=7$ and $p=2^{31}-2^{24}+1$, and computes the exact ranks in tests (1) to (4) of Test W. Full rank at one draw shows that some minor is a nonzero polynomial. As a control, it repeats test (2) with only the odd positions free, where the rank falls short.

It also adds up the bounds in the proofs of Lemmas 2(d) and 5(b).

## `binary-model/`

A model of what the binary layout B shows, at $h=13$ with 256 slots. Run `bash run.sh`, which needs Rust and an x86-64 processor with carry-less multiplication, and takes about three minutes. The output is in `run.out`.

- `model.rs` computes, for a change to the cells, every message of the linear part: the tensors of all slots, the column values, the rounds of ring switching and of WHIR, the sample, the queries and the folded word. It also computes the masks' share of the zerocheck.
- `main.rs` runs Test B and then the steps of the proof of Lemma 5(a). For (R1) it changes all witness cells at random and cancels the change with free and mask cells. For (R2) it draws a random element of $\mathcal{S}$ and reaches it with mask cells. "Holds" means that no message of the linear part moved and, for (R2), that the target was met and the masks kept their zeros. The controls misplace tags, leave out a step, or make one query too many.

Slots 128 to 175 are gate columns, slots 176 to 191 are their tags, and each tag follows two payload columns.
