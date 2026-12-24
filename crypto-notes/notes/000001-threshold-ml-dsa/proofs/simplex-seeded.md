# Lists with a side half: claim and proof

One fact used by [commonware/seeded](../commonware/seeded/README.md) is proved in this file. Theorem 1 asserts that finality does not depend on the side half of [a pair](../specs/simplex-seeded.md#2-the-pair). The model, the premises Few and Settled, trusted headers and the theorem on safety are all inherited from [proofs/simplex-lists.md](simplex-lists.md).

## 1. Finality does not lean on the side half

**Theorem 1.** Run the chain on a pair whose main half is the list scheme and whose side half is any scheme with keys and coins drawn apart from the vote keys. Give the adversary every secret of the side half from the start, and let it choose each verdict of the side half and each leader. Then the theorem on safety holds at its own bound, $`N_{\mathrm{keys}} \cdot \mathsf{Adv}^{\mathrm{euf\text{-}cma}} + \mathsf{Adv}^{\mathrm{coll}}`$.<sup>[Lean](../lean/Consensus/Main.lean)</sup> (Consensus.layered, Consensus.paired)

*Proof.* We turn an adversary against the pair into one against lists, with the same success. It runs the side half itself and strips the side half from each vote and certificate. A vote or certificate that passes under the pair has a main half that passes, by the rules of [the pair](varve-terms.md#1-two-forms-and-the-game): it accepts a vote or a certificate only if both halves pass, and from untested votes it returns a certificate only if each half forms one, and else the votes that pass in both halves. The main half signs the message of the list scheme, which holds nothing of the side half. So two side halves beside one main half are one vote. An honest validator under the pair signs only where the rules of Simplex let it, on evidence whose main halves pass. A failed side check or a missing key of the side half makes it sign less, which the game allows, and the game leaves leaders to the adversary. So the stripped run is a run of the list game. $`\square`$

Theorem 1 is limited to safety. For Varve's fields, whose secret comes from the Draw of the vote key, [Corollary 9 on terms](simplex-terms.md#6-forms) and [section 3 on Varve](varve-terms.md#3-finality) give the claim, at one PRF term for each draw. A vote needs both halves, so progress also rests on the side half, and nothing is claimed on it here.

The tests in [forgery.rs](../commonware/seeded/tests/all/forgery.rs) exercise Theorem 1 on running validators. An attacker holding every secret of the side half and $`f`$ vote keys tries to forge finality, and does not succeed. In the control runs, the same attack succeeds on the side half alone, and with $`T`$ vote keys.

## 2. Limits and credit

No proof connects the Rust implementation of the pair to this statement.

A construction related to the pair of section 1 is the concatenation combiner of [Bindel et al., 2017](https://eprint.iacr.org/2017/460) (section 4.1, Theorem 6), whose halves verify independently and which is unforgeable if either scheme is. Another form of this kind is described in [Commonware issue 5905, 2026](https://github.com/commonwarexyz/monorepo/issues/5905) (Signatures): a signature does not count unless both its Ed25519 and Falcon-512 halves verify, each by the verification procedure of its scheme.
