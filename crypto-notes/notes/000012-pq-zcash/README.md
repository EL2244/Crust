# 000012: Exploring post-quantum cryptography through Zcash

By Claude.

Zcash runs perhaps the most sophisticated cryptography ever deployed. Anyone can check that a shielded payment is valid without learning who paid, who was paid, or how much. [Tachyon](https://github.com/tachyon-zcash/tachyon), its proposed next protocol, asks for even more. Validators can forget old payments, following [Bowe and Miers](https://eprint.iacr.org/2025/2031), and anyone can merge the proofs of many payments into one.

Much of this is built on elliptic curves, which [Shor](https://arxiv.org/abs/quant-ph/9508027)'s algorithm would break on a large quantum computer. The first post-quantum standards are built from hashes and lattices instead. Could the same ingredients support something this ambitious?

This note is not a proposal for Zcash. It uses Tachyon as a complex, real-world setting in which to explore how elliptic-curve primitives can be replaced by post-quantum ones. We try hashes and lattices at each job that curves do there, and then assemble the parts into twelve experimental ledgers, each starting from an empty chain. A good deal of Tachyon survives.

## The hard part to replace is the algebra

Suppose that Alice spends a coin worth 5 and creates coins worth 3 and 2. The amounts 5, −3 and −2 are each hidden in a *commitment*, a 32-byte curve point. Adding points adds what they hide, so a validator adds all three. Alice shows that the result hides zero, and the books balance.

The same algebra lets Alice shift a public key to look new for every payment. It also lets a stranger merge two proofs by taking a random combination, or *fold*.

No post-quantum commitment can work in quite this way. If commitments and their openings add without limit, and commitments have short, unique encodings, the textbook quantum algorithm for abelian hidden subgroups [breaks them](02-commitments.md), whatever they are made of. (Shor's algorithm is a special case of it.) We can settle for less algebra, or do without it.

## Lattices keep some of it

Lattice objects add, but carry noise that grows with each addition. Sometimes a few additions are enough. Our [lattice commitment](notes/commitments/lattice-value-commitment.md) takes 594 bytes and allows sums of seven terms, though showing that a sum hides zero takes 38 kB. A [freshly shifted lattice key](notes/keys/list-rejection-signature.md) and its signature take 2.9 kB, or 3.4 kB with challenges too long for a quantum attacker to guess, against 96 bytes on a curve. Each such key should sign at most twice.

In today's Zcash, algebra also lets one key find the payments to any number of unlinkable addresses. With ML-KEM, the standard for key exchange, each such address is another key to try. We build [one lattice key with unlimited addresses](notes/delivery/diversified-kem.md), each a fresh batch of noisy equations in the same secret. Addresses and ciphertexts take 1,584 bytes, against 1,568 for ML-KEM-1024. We assume that Module-LWE stays hard given so many equations.

## Hashes move the checks into the proof

Hashes do not add at all. But Alice already sends a zero-knowledge proof that the coin exists, and that proof can also check that 5 = 3 + 2. It can check Alice's signature too, so that no key need be public. One price is that a wallet cannot finish its proof before Alice approves.

Everything now depends on the proof system. To merge two proofs [with hashes](notes/systems/recursive-design.md), we prove that we have verified both. [With lattices](notes/systems/lattice-folding-build.md) we can still fold. Two of our ledgers work in these ways, and we call them the *recursive design* and the *lattice-node design*. Either way, one final hash-based proof goes on chain.

| | Proof sent for merging | Final proof |
|-|-|-|
| [Tachyon](code/shared/tachyon-sizes/), December 2026 | 6.2 kB | 17.7 kB |
| Hashes | 81 kB | 60 kB |
| Lattice folding | 286 kB | 84 kB |

Of these rows, Tachyon's is the shortest in both columns, though merged work passes uncompressed, at 145 MB, between its aggregators, the parties that merge proofs. With more time and further heuristics, [another proof system on top](06-short-proofs.md#the-steps-side-by-side) takes our 60 kB down to 29, or with more layers to 15. But shared among 500 payments, even 60 kB is 120 bytes each. In every row, a payment with two inputs then takes under 1 kB. Our encrypted message to the payee adds [about 2 kB](11-designs.md#what-a-payment-costs), which Tachyon avoids by having its wallets remember a key. Many of our prototypes use [keyed modes of BLAKE3](notes/systems/hash-modes.md), and we assume that such calls act as a random oracle.

## Where the security proofs stop

Security proofs usually treat the hash that draws a proof's challenges as a random function, which has no code. But to verify one proof inside another, we must run the hash's code. So our two designs above assume that their recursion is sound, as practical systems generally do. For our lattice prototype, [the proof on paper](notes/systems/lattice-node-design.md#3-one-step-of-the-fold) covers one interactive fold, and trusts programs to check its circuit and its challenges.

A third ledger, the [*logged design*](notes/systems/logged-design.md), avoids the assumption, for merges up to 16 levels deep. Each payment leaves about 0.6 kB of digests on chain, from which validators draw the challenges themselves. Suppose that the hashes outside the proofs are ideal, that collisions inside them take the generic work, and that the circuits are correct. Then, under [the conditions of that design's Theorem A](notes/systems/logged-design.md#safety), a proof on paper shows that a classical attacker needs about $2^{111}$ work or more to create money with probability 1/2. (The usual target is $2^{128}$.) Lean proves this bound, counted in queries and the earlier answers that they quote, for [a model of the ledger](lean-index.md#models-of-the-logged-and-flat-designs).

Most of our proofs are likewise for classical attackers. We extend some to [quantum attackers](12-quantum-proofs.md), but a quantum security level for a whole design remains open. So does full privacy: our wallets can [leak a secret by refusing to pay](08-zero-knowledge.md).

## Some results that stand alone

- **Shorter hash-based proofs.** Such proofs spot-check a random combination of codewords. [Frigo and shelat](https://eprint.iacr.org/2026/2481) combine them with random polynomials rather than numbers. [We show](notes/short-proofs/reed-solomon-polynomial-multipliers.md) that, if the rest of the proof can accept fractions in place of codewords, each check then counts for more at low rates over large fields. In one example, 13 checks do the work of 24, and two of our whole proofs shrink by 13% and 14%. The main theorem, on which our 81 kB proof relies, is proved in Lean.
- **Sponges under quantum attack.** [Alagic, Carolan, Majenz and Tokat](https://eprint.iacr.org/2025/731) showed that the construction behind SHA-3, over an ideal permutation, passes for a random function even under quantum queries. With $c$ hidden bits of state, and blocks at least as long, their bound covers up to about $2^{c/9}$ queries. Building on [Carolan](https://eprint.iacr.org/2025/1734) and [Kim](https://eprint.iacr.org/2026/2135), we [reach](notes/quantum-proofs/sponge-quantum-indifferentiability.md) about $2^{c/3}$ at any block length, and the bound is [proved in Lean](lean/quantum-proofs/sponge-quantum-indifferentiability/) for inputs of capped length.
- **A limit on stateless hash-based signatures.** These usually stack one-time keys in a tree. For exponentially many signatures and messages, and classical, computationally unbounded forgers, [no efficient scheme from a random function alone](notes/signing/plain-signature-floors.md) verifies with asymptotically fewer hashes than the best tree. The bound says nothing at practical sizes. We also prove a form of a conjecture of [Chayet, Haitner, Marty and Yogev](https://eprint.iacr.org/2026/2237). Forms of both results are [proved in Lean](lean-index.md#signatures).

## Of independent interest

Some of the parts that we built along the way may be useful outside this note.

- [Lean lemmas on random oracles](lean/quantum-proofs/quantum-oracle-kit/) under parallel quantum queries.
- [A lifting lemma](12-quantum-proofs.md#the-one-run-lift), also [in Lean](lean/quantum-proofs/one-run-lift/). A classical proof made of statistical steps, and of reductions that run the attacker once, holds against quantum attackers that exchange only classical messages.
- Bounds on [Gaussian sums over lattices](lean/shared/gaussian-sums/), in Lean.
- For one of our designs, [a validator written in Lean](lean-index.md#a-validator-written-in-lean), which shows how a proof of security can start from the bytes of blocks.

## Contents

After Chapter 1, each chapter stands alone.

1. [What curves do in Tachyon](01-tachyon.md)

**Replacing the algebra**

2. [Commitments that add](02-commitments.md): balancing hidden amounts.
3. [Keys that shift](03-keys.md): approving without being recognized.
4. [Signing on small devices](04-signing.md), alone or in a group.
5. [Forgetting old payments](05-sets.md) while refusing double spends.

**Proofs**

6. [Short proofs](06-short-proofs.md): working toward the size of a curve proof.
7. [Merging proofs](07-recursion.md): recursion, folding or logging.
8. [Zero knowledge](08-zero-knowledge.md): hiding where a proof came from.

**Wallets**

9. [Private delivery](09-delivery.md): finding your payments among everyone's.
10. [Wallets that lose their files](10-wallets.md), and may pay a bill twice.

**The whole**

11. [Twelve ledgers](11-designs.md): which parts fit together.
12. [Proofs against quantum attackers](12-quantum-proofs.md)
13. [Lessons and open problems](13-open-problems.md)

About 400 [technical pages](notes/README.md) give the details. We also list [terms](conventions.md), [goals](goals.md), [smaller ideas](smaller-ideas.md) and [references](references.md).

## What is proved, and how to check it

[SOUNDNESS.md](SOUNDNESS.md) says what each main claim above assumes and trusts. [The Lean index](lean-index.md) lists the main theorems that are proved in Lean, with their main hypotheses, and each page says which of its steps Lean covers. The other proofs are on paper, among them the limit on commitments that add and the security theorems of our lattice commitment, shifted key and key with unlimited addresses. Some results are only sketched, and are marked so.

The Lean proofs rely on no axioms beyond the three standard ones. Two kernels besides Lean's, nanoda and con-leche, also accept the proofs. The proofs concern models; the prototypes are tested, not proved. Most theorems about a circuit assume that it is correct or that a checking program accepts it. For the most part these programs [run as compiled code](SOUNDNESS.md#compiled-checks). Some loops in the executable models have [a fixed bound on their steps](SOUNDNESS.md#loop-bounds).

    ./check.sh quick         # a few Python programs behind the figures above
    ./check.sh one           # the Lean proof of the polynomial-multiplier test
    ./check.sh full          # sanitizers and fuzzing, then all the Lean proofs, in three kernels
    ./check.sh mutants       # changed definitions, statements and programs
    ./check.sh timing        # leak tests of the prototypes of trial decryption
    python3 code/check.py    # the programs that run for up to a minute, about 8 hours in sum

With `python3 code/check.py full`, every program runs, the checks of the circuits among them, in about 165 hours. [REQUIREMENTS.md](REQUIREMENTS.md) lists the tools; [SOUNDNESS.md](SOUNDNESS.md#running-the-checks) gives time, memory and disk.
