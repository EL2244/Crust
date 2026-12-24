# 8. Zero knowledge

Zcash calls a hidden coin a *note*. Before Alice can spend an old note, someone has to prove that it has not been spent already. In [Tachyon](01-tachyon.md), Alice can ask a *sync service* to do that, and then build the service's proof into the proof of a payment. If the service could spot its own work there, it would know which payment was Alice's.

So a proof has to hide more than its *witness*, the secret that makes its statement true. It must also be [unlinkable to the proofs that it came from](goals.md#r18), even by their makers. Making it so is called *rerandomizing*, and anyone who holds a proof should be able to do it.

With curves, this is one more use of addition. Tachyon's recursion merges proofs by *folding*, which takes a random linear combination of them. Fold in a uniformly random mask, and it hides the rest like a one-time pad.

With hashes or lattices we make a whole new proof instead, and it can hide the old one even from an attacker with unlimited computation. The stubborn leaks turn out to lie outside the proofs, in what a wallet refuses to do.

## Prove it again

A hash-based prover puts a long encoding of its witness in a Merkle tree. It hashes the root to get the verifier's random challenges, answers them, and opens a few leaves. Nobody can add a mask afterward, since changing one leaf changes the root, and with it every challenge.

But anyone can make a new proof, which says "I hold a valid proof of this payment". [Chase, Kohlweiss, Lysyanskaya and Meiklejohn](https://eprint.iacr.org/2012/506) get unlinkability from such a *re-proof*. The old proof is now the witness. So it is enough for the new one to be *witness indistinguishable*: it looks the same whichever valid witness was used.

The usual argument that a hash-based proof hides its witness builds a *simulator*, which makes convincing proofs with no witness at all. It treats the hash as a random oracle, and *programs* it by choosing some of its answers. A re-proof spoils this. Its circuit verifies the old proof, so it runs the hash's real code, and nobody gets to choose what that code returns.

Could we keep the hash out of the circuit, and rerandomize in some other way? Suppose that the old proof contains a random salt $s$ and its digest $H(s)$. The new proof's verifier must never hash $s$, or the old proof's maker could run that verifier and recognize the salt. But then the true value of $H(s)$ no longer matters. A cheater can choose such values as a simulator would, make an old proof with no witness, and rerandomize it into one that really verifies. [This barrier](notes/zero-knowledge/rerandomising-proof-barriers.md) applies to non-interactive proofs, when the hash is only a random oracle, the simulator is of the usual kind, and even a malicious maker must be unable to link them.

Two of our experimental ledgers try the two sides of it. [The logged design](notes/systems/logged-design.md) leaves the digests behind each proof's challenges on chain, for validators to derive the challenges themselves. It keeps its oracle out of circuits, and gives up rerandomizing. [The recursive design](notes/systems/recursive-design.md) checks sums and signatures inside hash-based proofs that any party can merge at any depth. It makes re-proofs, and so needs another argument that they hide.

## Hiding with any hash

We can prove hiding while assuming nothing at all about the hash. The opened leaves are the easy part. Encode the secrets $w_1,w_2$ as the values of the polynomial $r+w_1Z+w_2Z^2$, with $r$ uniform. Any one value is then uniform, and more random coefficients cover more openings. Similar masks cover the prover's answers. They fail at a few challenges, the same ones for every witness, and there the prover starts again. So it makes no difference how the hash picks the challenges.

The trouble is in the leaves that stay closed, because the proof shows digests of them. The usual defense is to hash each leaf $u$ with a salt $s$. But take a hash whose digest begins with the first bit of its input. It may well be collision resistant, and yet $H(u,s)$ shows a bit of $u$, however long the salt is.

So we [mix the salt into the leaf](notes/zero-knowledge/unlinkable-reproofs.md). The prover draws a public random matrix $T$, and computes

```math
H(u+Ts,\ s).
```

The same hash now shows a bit of $u+Ts$, which the salt masks. When a leaf is opened, the verifier subtracts $Ts$ and recovers $u$. The hash cannot do that, because it was fixed before $T$ was drawn, and is not given $T$.

This works for every hash. Think of a 256-bit hash as sorting its inputs into $2^{256}$ bins. With a 576-bit salt, the inputs that could stand for $u$ are a random sample of $2^{576}$ points. A sample so much larger than the number of bins fills them in almost the same proportions as the whole space does. So nearly every $u$ gives nearly the same distribution of digests. Such a leaf is a [Halevi–Micali](https://doi.org/10.1007/3-540-68697-5_16) commitment, here with one matrix for the whole tree.

Now let an attacker hand us two valid proofs of one statement, made however it likes, and get back a re-proof of one of them. For our prototype on a toy statement, its advantage in telling which is at most $2^{-148.5}$, or $\sqrt{Q}$ times that over $Q$ rounds of this game, [as Lean checks](lean/zero-knowledge/unlinkable-reproofs/). It may have unlimited computation, so a quantum computer built decades later will not help. The theorem takes the circuit to be wired as we describe, which [we test](code/zero-knowledge/unlinkable-reproofs/structure-check/) but do not prove. That nobody can forge a re-proof is a separate matter, and [still an assumption](07-recursion.md).

## The price is randomness

That bound needs *true* randomness: uniform bits, used once. With an independent salt for every leaf, a proof would draw 17 MB of them. But most leaves reach the proof only through the short digest of some ancestor, so their salts can be far from independent. A generator shaped like the Merkle tree, after [Nisan](https://doi.org/10.1007/bf01305237)'s, cuts the total to 0.7 MB, which a hardware source supplies in [about 0.1 s](code/zero-knowledge/unlinkable-reproofs/prototype/bench.out).

The cheaper choice, which the recursive design's prototypes make, is *seeded* randomness, expanded from a short secret. The proof then hides only from attackers who cannot tell the expansion from random.

Neither kind may repeat. A wallet restored from a backup might use one mask $r$ under two challenges, and reveal both $r+cw$ and $r+c'w$. Anyone can then solve for the secret $w$, just as with a reused signature nonce. So we mix the random bits with the prover's input under a secret key, as in the hedged extractors of [Bellare and Tackmann](https://eprint.iacr.org/2016/290). Fresh bits stay exactly uniform. With repeated bits, an attacker with bounded computation learns only whether the input repeated too.

## With lattices

Lattice commitments add, so we might hope to fold in a mask, as with curves. But they bind only short vectors, and a uniform mask is not short. So [our lattice construction](notes/zero-knowledge/hiding-lattice-release.md) also proves again: it keeps the folded vector secret, and gives a second proof that the fold was valid. That proof stores its secrets as digits, which leaves room for short masks. The number 35 is 3 tens and 5 ones, but also 2 tens and 15 ones, and the prover picks among such spellings at random.

A fold can come out too long, and the natural response is to try another challenge. But take two vectors of length 1, add them with random signs, and require a sum of length at most 1.5. If the vectors are orthogonal, any signs pass. If they are equal, only opposite signs pass. So the surviving challenge, which is public, says something about the secret.

Our prover instead tests its input once, before any challenge, and refuses vectors that are too long or too closely aligned. A refusal can leak one bit, but for an input that passes, the first challenge almost surely works. Two such inputs with the same public data give proofs within statistical distance $2^{-120.9}$, again for any hash. This takes true randomness, exact samplers, and a circuit and prover that work as we describe.

The public data need care of their own. To show that the recursion ends, each proof can carry a counter that grows at every step. If any larger value is accepted, a sync service can start it at 700,000,000 and look for a payment with a slightly higher counter. A rule that dictates the counter [prevents this](code/systems/lattice-node-design/tests/rank_tag.out). We [work one out](notes/recursion/lattice-node-stamp-rule.md) as an option for [the lattice-node design](notes/systems/lattice-node-design.md), our ledger built on lattice folding, though it limits when a proof can be rerandomized.

Lattices spend bytes to save time. The table gives the cost of checking and rerandomizing a proof on seeded randomness, with circuits that can also merge two proofs. The comparison is only rough, as the two prototypes prove different statements.

| | Proof | Time |
|-|-|-|
| [Hashes](code/zero-knowledge/statistical-unlinkability/prototype/bench.out) | 109 kB | about 0.4 s |
| [Lattices](code/systems/lattice-node-design/times/tables.out) | 497 kB | about 0.14 s |

The hash row is our prototype of re-proofs in a toy application, not the recursive design's prover. The lattice row is the lattice-node design's prover, whose proof shrinks to the 286 kB of [Chapter 7](07-recursion.md) after a further public step of 46 ms. With true randomness this prover would lose its lead. Drawing the 10 MB or so that it needs raises its time to 1.3 s, [by our computation](code/systems/lattice-node-design/randomness.out).

## The simulation trapdoor

Witness indistinguishability hides which proof Alice started from, but it does not yet hide which note Alice spent. A payment shows the note's *nullifier*, or serial number, and nobody knows a second note with the same one. There is no other witness to hide among. For this we do need a simulator, and with no oracle to program it needs some other power.

The technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010) gives every statement a second witness. The circuit checks that "this payment is valid, *or* I know a hash preimage of this public constant". We call such a preimage the *simulation trapdoor*. In the security proof, the simulator swaps in a constant for which it knows a preimage, or in another version is simply handed one. It can then prove anything, and by witness indistinguishability its proofs look like Alice's.

Nobody generates this secret, so there is no trusted setup. But whoever found a preimage could forge proofs, and so create money unnoticed. The recursive design makes its constant twice as long as a preimage, so that for a random constant there is almost surely none to find. The theorems ask for such a random constant, and the design's prototypes heuristically use a hash of public data.

For a variant of another of our ledgers, [the prime design](notes/systems/prime-design.md), and against classical attackers, we can [leave the trapdoor out](notes/zero-knowledge/ideal-real-privacy-lifting.md). The simulator, which nobody has to run, forges by finding a hash collision. Nullifiers and similar values must then appear random against the hash calls of that search. These number $2^{151}$ or more for $2^{30}$ *uploads*, the proofs that wallets send for single payments before they are merged, while finding the key behind those values requires $2^{256}$.

## What still leaks

Suppose now that the proofs hide perfectly. Is the ledger private? To find out, we wrote [a privacy game](notes/zero-knowledge/privacy-game.md), after the one that [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) gave for Zerocash. The attacker is miner, sync service, payer and payee at once. It gives honest wallets instructions in pairs, such as "Alice pays Bob 5" on one side and "Carol pays Dave 3" on the other. The sides must agree in whatever the ledger is meant to show, such as the fee. The same side of every pair is run, and the attacker must guess which.

Neither the recursive design nor the logged design passes. In the logged design, for example, a wallet can raise a payment's fee later, out of the change. It refuses a payment whose fee and change together fall short of the minimum fee. So the attacker asks for a low fee, with no change on one side and plenty on the other. The wallet refuses on one side alone, and the attacker wins without looking at a hash.

Most of the leaks that we found have this shape: **a wallet refuses to pay, for a reason that depends on a secret.** The test on fees could simply be dropped, but other refusals are harder to remove. In the recursive design, a proof can run out of room if the notes are decades old. Both designs refuse to combine two owners' notes in one payment, and for that we know no cheap fix.

For wallets and signing devices that we simplified to put privacy first, the list is short. Forbid four kinds of play like these against the recursive design, or seven against the logged one, and we can [prove](notes/zero-knowledge/privacy-game-proofs.md) the sides indistinguishable, even to an attacker who records everything and turns quantum afterward. The proof takes hashes, proofs and encryption to be ideal, and shifts the game's clock by the 511 blocks that an *epoch*, a fixed run of blocks, takes to settle. The other conditions are those of Theorems W and R3 on that page.

A wallet that people would want to use leaks more, often for good reasons. It may refuse to spend a note that a pending payment has locked, and the refusal shows. Yet without such safeguards, a retry can [settle one debt with two payments](10-wallets.md). We have no theorem for these wallets, and the game does not see timing, network addresses or restored backups at all.

A wallet that refused everything would be perfectly private, so the game also demands that well-formed requests be served. Can any ledger that stops theft and the creation of value serve those requests and still pass, with no further play forbidden? We do not know.

---

[Contents](README.md#contents) · Next: [Private delivery](09-delivery.md)
