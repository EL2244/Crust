# 2. Commitments that add

A shielded payment hides its amounts, yet every validator must be sure that it creates no money. Curves make this easy. Anyone can add hidden amounts exactly, and however many go in, the sum is one 32-byte point. That kind of addition has no post-quantum version. We can keep a little of it with lattices, or use hashes and check the sum inside zero-knowledge proofs. The second way turns out to be nearly free, unless people who pay together want to make their proofs before they meet.

## Balancing on a curve

Take two curve points $G$ and $H$, chosen so that nobody knows which multiple of one gives the other. A *Pedersen commitment* to a value $v$ is the 32-byte point $[v]G+[r]H$, where $r$ is random and $[v]G$ means $v$ times $G$. The pair $(v,r)$ is its *opening*. The commitment *hides* the value perfectly, since $[r]H$ makes every point equally likely. It also *binds* its maker, who cannot find an opening with another value.

In [Tachyon](01-tachyon.md), Zcash's proposed next protocol, each *action* (one spend or one output) carries such a commitment, and a proof shows that it holds the right value. Count outputs as negative. If Alice spends a *note* (a hidden coin) worth 5 and creates notes worth 3 and 2, a validator adds three commitments:

```math
([5]G+[r_1]H)+([-3]G+[r_2]H)+([-2]G+[r_3]H)=[r_1+r_2+r_3]H.
```

The values cancel, and what remains is a public key whose secret Alice knows. Alice signs the transaction under it. Had the outputs been 3 and 3, a stray $-G$ would remain, and Alice could not sign. We say that this 64-byte *binding signature* *closes* the sum. If some value leaves in the open, as a fee does, the validator first subtracts this *public balance*, times $G$.

No proof had to see more than one action. So different people can prove their actions separately, and only then come together to close the sum.

## Why exact addition is lost

Suppose for a moment that $H=[7]G$. Then the openings $(5,20)$, $(12,19)$ and $(19,18)$ all give the same point, $[145]G$. Committing is a periodic function, with period $(7,-1)$, and whoever knows the period can turn 5 into 12. A real Pedersen commitment has such a period too, and it binds only because nobody can find it. But finding periods is just what [Shor](https://arxiv.org/abs/quant-ph/9508027)'s algorithm does.

We might hope for a better group, but the argument hardly uses the curve. Take any commitment that anyone can compute, whose openings are vectors of integers of any size. Suppose that adding openings adds commitments, and that each commitment has a unique encoding of fixed length. There are more openings than encodings, so two openings give the same commitment, and their difference is a period. The quantum algorithm for abelian hidden subgroups, which generalizes Shor's, finds all the periods. Now take any two amounts. If some period changes the value by their difference, the commitment does not bind: one commitment opens to both. If none does, it does not hide: no commitment to one amount is also a commitment to the other, and the same algorithm finds an opening that tells which it is, much as Shor's finds a discrete logarithm.

[Armknecht, Gagliardoni, Katzenbeisser and Peter](https://eprint.iacr.org/2014/029) prove a result of this kind for encryption, and [Alamati, Montgomery and Patranabis](https://eprint.iacr.org/2019/608) for one-way functions. We write out [the proof for commitments](notes/recursion/release-then-absorb.md) (Theorem K5 on that page).

## Lattices: a few additions

Lattices escape by refusing large openings. [Our lattice commitment](notes/commitments/lattice-value-commitment.md), a close relative of that of [Baum et al.](https://eprint.iacr.org/2016/997), is the vector

```math
Kr+(0,x)\bmod q.
```

Here $K$ is a wide public matrix, $r$ is a long vector of random bits, and $x$ holds the digits of the value, which touch only the last few coordinates. This function has plenty of periods, and linear algebra finds some. But those have large entries, so adding one to $r$ gives an opening that nobody will accept. Periods with small entries exist too, but finding one is the Module-SIS problem.

These commitments add, but their openings grow as they do. The sum of seven bit vectors has entries up to 7, so a validator must accept those, and the larger the entries that it accepts, the easier Module-SIS becomes. We therefore fix the number of terms in advance. A commitment takes 594 bytes for sums of seven, or 882 for sums of fifteen, against Pedersen's 32 for any number. A larger transaction adds in batches, commits afresh to each batch's total, with a proof, and adds up the totals.

The real expense is the close. In place of the 64-byte signature, we use a zero-knowledge proof that the sum has a small opening to the public balance. In [our prototype](code/commitments/lattice-value-commitment/), a lattice proof of this takes 38 kB for a sum of seven, or 42 kB if it also commits afresh to the total. Extraction from quantum provers would need extra rows on top of that. We size the proof's blinding by an estimate and assume its zero knowledge, which is at best computational.

Whoever makes that proof needs the opening. If Alice and Bob pay together and Bob closes, Alice privately sends him the sum of her openings. He learns her *net value*, her spends less her outputs. We put enough spare randomness in each opening that he cannot tell whether a net value of 3 is $10-7$ or $1000-997$.

But if the close is a zero-knowledge proof anyway, it could open the commitments one by one and add the values itself. Then the commitments need not add at all.

## Hashes: the sum inside the proofs

A payer who knows every amount can simply prove that $5=3+2$, as in the original [Zerocash](https://eprint.iacr.org/2014/349) of Ben-Sasson et al. A payment too large for one proof can pass a hidden running total from each proof to the next. In [one of our hash-based ledgers](notes/systems/recursive-design.md) the total rides inside a hash that already describes the payment's notes, so balance adds no bytes at all.

### Several payers

Now let several people pay together, each proving their own part. Say that Alice's net value is 7, Bob's is $-6$, and the fee is 1. Working modulo 101, they agree in secret on a random *pad*, 40. Alice adds it and publishes 47. Bob subtracts it and publishes 55. Either number alone is uniformly random, and together they add up to 1.

Each proves that their number came from their notes and a pad. But was it the same pad? Bob could pay himself one more, subtract 39, and still publish 55. So the transaction also carries a salted hash of the pad, and both proofs open it. To cheat, Bob must now find a collision.

These [committed pads](notes/commitments/masked-sum-balance.md) are tiny. A real pad has 8 bytes, and Bob's number follows from Alice's, so two parties publish one number and one hash, 40 bytes in all. With more parties, every pair shares a pad, and one digest covers the list of hashes. Sixteen parties need 152 bytes. The circuits grow with the number of parties, though, to 43 hash calls at sixteen.

### Pads that nobody checks

In fact nobody has to check that the pads cancel. Let each party hash its notes together with its *mask* $w_i$, the signed total of its pads. A hash of the whole transaction then gives a challenge $\gamma$. Only now does each party publish and prove

```math
z_i=w_i+\gamma v_i,
```

where $v_i$ is its net value. Validators check that the $z_i$ add up to $\gamma$ times the public balance. With masks $40$ and $-40$ and $\gamma=12$, Alice publishes 23 and Bob 90, which add up to 12 modulo 101.

Suppose that the parties cheat, so that their masks add up to some $w$ and their values are off by $\Delta\ne 0$. Range checks in the proofs keep $\Delta$ from being a multiple of the modulus. The check passes only if $w+\gamma\Delta=0$. They fixed both $w$ and $\Delta$ before seeing $\gamma$, so just one challenge in 101 works, or one in about $2^{128}$ at full size. [Atapoor, Baghery, Cozzo and Pedersen](https://eprint.iacr.org/2023/992) use the same pattern for verifiable secret sharing.

This [masked sum](notes/commitments/masked-sum-balance.md) has one circuit for any number of parties, and it extends to payments that hide which assets they move. Privacy takes one more step, because a party could show two partners different drafts of the transaction, and solve for their values from answers to different challenges. And our proof of balance runs the attacker twice, which loosens the bound. With the challenge hash as a random oracle, and extraction aside, the bound on a false balance reaches 1 at roughly $2^{85}$ classical queries, versus $2^{128}$ for committed pads.

## What it costs to pay with strangers

The pads needed a shared secret, and the lattice close needed a private channel. Something of the kind is forced. Let two strangers each commit to a random bit, and try to close with a public balance of 1. If they succeed, each knows the other's bit, while an eavesdropper cannot tell $0+1$ from $1+0$. They have agreed on a secret. So over a public channel with known senders, [balancing hidden values is a form of key agreement](notes/commitments/value-commitment-barriers.md). This holds on curves too, where the protocol of [Ruffing and Moreno-Sanchez](https://eprint.iacr.org/2017/238) has strangers exchange keys. We can use a KEM.

What we really miss is the freedom to prove first. A pad depends on the partner, so a proof about pads must wait until the partners are known. To get that freedom back, a party can commit to its net value and prove its notes early, and later attach the pads with a second, special-purpose proof. We build such a proof [from lattices](notes/commitments/field-challenge-stateless-balance.md), and another [from hashes and a KEM](notes/commitments/stateless-sums-balance.md). Either way, bytes become kilobytes.

| Scheme | Can prove before meeting | What a validator reads, beyond the proofs about notes |
|-|-|-|
| Pedersen commitments | Yes | 32 bytes per action, and 64 to close |
| Committed pads | No | 40–152 bytes in all, for 2 to 16 parties |
| Masked sum | No | At most 88–872 bytes in all, for 2 to 16 parties |
| Pads with a second, lattice proof | Yes | 6.4–7.7 kB per party, for 2 to 5 parties |
| Lattice commitments | Yes | 594 bytes each, and 38 kB to close, for up to 7 commitments |

## Where this stops

Our theorems assume that whoever makes an accepted proof really knows the values and openings that it speaks of. Most of them are for classical attackers. For committed pads and the lattice commitment, balance also holds against quantum attackers if that assumption does. So does hiding, if the attackers query honest parties classically and cannot break the primitives that [the pads](notes/commitments/masked-sum-balance.md#the-listed-form) and [the lattice scheme](notes/commitments/lattice-value-commitment.md#what-we-prove) rely on.

A Pedersen commitment hides its value forever, even from a quantum computer. Pads hide it only while the keys behind them stay secret. The lattice commitment comes closest: given true randomness, statistically zero-knowledge proofs and a private channel, it hides values from an observer with unlimited computation.

With committed pads or masked sums, a wallet must remember its sessions, because a mask used twice can reveal a value. And in any scheme, partners who pool what they know learn the total of everyone else, so someone who pays with strangers needs at least one of them to be honest.

Could a commitment that adds only a few times be as small as Pedersen's? A validator that reads only the sum cannot tell apart two sets of commitments with the same sum. If the close can sign any transaction, as a binding signature can, a cheat who finds two such sets closes with the one that balances and submits the other. [Wagner](https://doi.org/10.1007/3-540-45708-9_19)'s generalized birthday algorithm finds such sets when commitments are short and add coordinate by coordinate, as lattice vectors do and curve points do not.

We turn this into [a lower bound](notes/commitments/value-commitment-barriers.md) on such schemes. At 128-bit security, a sum of four terms already needs more than 44 bytes, against Pedersen's 32. For two terms the bound falls to just over 30, and we do not know whether a post-quantum commitment that adds just once can fit in 32 bytes.

---

[Contents](README.md#contents) · Next: [Keys that shift](03-keys.md)
