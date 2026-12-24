# Honest-majority MPC from Shamir sharing (`tf-shamir`)

The backend `tf-shamir` realises the arithmetic black box (ABB, the trait `Abb`) with abort for 3 ≤ n ≤ 63 parties, against static corruption of no more than d = ⌊(n − 1)/2⌋ malicious parties. `tf-threshold` permits no more than 32 parties. In this document n is the committee size, and d, called `t` in the crate, is the number of corruptions tolerated. The signing threshold is a separate parameter whose largest possible value is d + 1, as in a 3-of-5 or an 11-of-21 key.

What follows is a specification of the code. The proof is in the section "Larger committees" of the paper's appendix on the MPC, and [three-party.md](three-party.md) defines the terms gate, layer, lane, chi and reshare.

## Overview

Many maps in AES and Keccak are linear over F2 but over no larger field. Each secret bit is Shamir-shared on its own, and all of these maps can then be evaluated locally.

To multiply shared bits x and y, each party multiplies its two shares. The n products are values of a polynomial of degree at most 2d < n, and x·y is then a weighted sum of them. The product x·y is itself a bit. Each party can thus turn its term into a single bit by multiplying it by a fixed element of trace 1 and taking the trace, and the n resulting bits add up to x·y. The parties hold a random bit r in two forms, additively shared and Shamir-shared, and each party adds its additive share of r to its bit. Nothing is revealed by the sum x·y + r. Adding it to the Shamir sharing of r produces a Shamir sharing of x·y.

Verification is deferred. Before verification takes place, the honest parties' messages in products look uniform to the adversary, including when corrupt parties have dealt shares that are not the values of any polynomial of degree at most d. Prior to an opening, the parties *certify* in one pass that all new sharings are consistent, in the sense that the honest shares lie on such a polynomial with a bit at 0, and then they test the products.

Damgård and Nielsen (CRYPTO 2007) supply three of the techniques: multiplication through a *king* (the party that collects the masked terms and announces their sum), the extraction of random sharings, and opening in parts. Small committees derive random sharings from seeds, a method of Cramer, Damgård and Ishai (TCC 2005). Products are verified with the [check of the three-party backend](three-party.md#the-check), itself based on Goyal and Song (ePrint 2020/134). The compression of shares by the trace is very similar to that of Abspoel et al. (ePrint 2021/253). The [departures](#departures-from-the-published-protocols) from these protocols are listed at the end.

## Sharings

Let k = ⌈log₂(n + 1)⌉, F = GF(2^k) and K = GF(2^128). A *valid sharing* of a bit x is a polynomial X over F of degree at most d with X(0) = x. Party i holds X(aᵢ), where aᵢ is the element numbered i + 1. Let wᵢ be the Lagrange weights of all n points for the value at 0, and b₀, …, b_(k−1) a self-dual basis of F, so that Tr(b₀) = 1. Party i's bit in a product is Tr(b₀ wᵢ X(aᵢ) Y(aᵢ)). To make it an inner product over F2, party i scales its share and stores the coordinates, its k *planes*

    x[i,p] = Tr(b_p · √(b₀ wᵢ) · X(aᵢ)).       Then  x·y = Σ_i Σ_p x[i,p]·y[i,p],  and so  x = Σ_i Σ_p x[i,p].

When an element of GF(4), GF(16) or K is shared bit by bit, each plane is an element of that field. Both identities still hold, and linear maps over that field act plane by plane. F need not be related to the field.

For a set Q of n − d parties, f_Q is the sharing of 1 that is zero outside Q. The *court* of party j is the set j, j + 1, …, j + n − d − 1 modulo n. Adding m·f_Q to a sharing adds the bit m to its secret, and only the parties in Q need to know m.

## Protocol steps

**Setup.** Each party has a *share stream* and a *pad stream* for each peer. The holders of a stream send each other contributions in one round, and the seed of the stream is the sum of these. A contribution is 32 random bytes, drawn afresh for every session. Party i reads its two halves as elements of K and multiplies them by the i-th power of the field's generator, so that equal draws do not cancel. No output of a stream is used twice. The random bits that a party deals come from a private seed plus one more such seed per peer. A corrupt party can choose the seeds that it holds, and can make the other holders end up with different values of them.

**Deal** x. The d parties outside the dealer's court take their shares from its share streams. These shares and x fix the polynomial, and the dealer sends the other members of its court their shares. An **input** is dealt.

**Mask.** A mask is a random bit r with a sharing [r] and additive shares rᵢ (a double sharing, in the paper). **Random** returns [r]. Each mask is used once, for one random bit or for one reshared bit. Masks come from one of two sources.

- *Seeded*, the default for n ≤ 9 and allowed for n ≤ 15. There is also a stream for every set Q of n − d parties. A party holds C(n − 1, d) of them and reads a bit from each for every mask: 6 for n = 5, 70 for n = 9 and 3432 for n = 15. For these streams it sends 9 kB in the setup for n = 9 and 769 kB for n = 15. [r] = Σ r_Q·f_Q, with r_Q from Q's stream, and rᵢ = Σ_p r[i,p] + oᵢ. The *zero share* oᵢ is the sum, over the peers, of a bit from the lower-numbered party's pad stream.
- *Dealt*. Every party deals k random bits and shares the same bits additively, each peer's share being a bit of its pad stream. The parties read each dealer's k bits as an element of F and apply a (d + 1) × n Reed–Solomon generator matrix to obtain k(d + 1) masks. The map is F2-linear, so they apply it to each plane and to the additive shares. A batch repeats this 8704 times.

**Reshare** additive shares zᵢ, which for a product are Σ_p x[i,p]·y[i,p]. Party i sends zᵢ + rᵢ, a court Q learns the sum m, and [z] = [r] + m·f_Q. Courts rotate. When masks have to be dealt, they are dealt in that same round, since rᵢ needs no message. The gates and their relations are as in three-party.md, except that an inversion reshares `AB` and `CD` themselves and that inversion and chi pad to 512 lanes. In other layers the padding is sent as zeros and ignored, so its masks stay unused. By default a layer is *narrow* if d times the length of its results is at most 48 KiB.

| Bits sent per party and product bit, n = 2d + 1 | Rounds | | n = 5 | n = 21 |
| --- | --- | --- | --- | --- |
| Narrow layers: every party sends to the whole court | 1 | 2d(d + 1)/n | 2.4 | 10.5 |
| Wide layers: a king adds up a slice and announces the sum to its court | 2 | 3d/n | 1.2 | 1.43 |
| Extra, for a dealt mask | 0 | kd/(d + 1) | 2 | 4.55 |

The test `traffic_follows_the_formulas` in `tf-shamir/tests/backend.rs` measures these figures.

**Publish** additive shares. Every party sends its share to all the others and adds the sum, with its padding cleared and filled up to 16 bytes, to a running hash (SHAKE128, 32 bytes of output). No lengths are hashed, since the calls fix the length of every sum. A **masked product** publishes zᵢ + Σ_p s[i,p] + oᵢ, where s is the caller's mask, and keeps the gate for the check with [z] = [s] + sum.

**Compare.** The parties exchange the hash, and a party aborts if any two of the n hashes differ.

**Reveal.** The parties combine k shared bits linearly into one shared element of F. For elements of K, these are the bits at one position of k consecutive elements. Each sends its share to the receivers, who check that all n shares have degree at most d and abort otherwise. To reveal a long value *in parts*, the parties take d + 1 shared elements as the first values of a polynomial of degree at most d. Its j-th value is revealed to party j, who sends it to every party, and every party checks the degree of these n values.

**Open.** Verify, then reveal.

## Verification

The gates and sharings that have not been verified yet form the *backlog*. Verification runs before an opening, and whenever the backlog occupies more than 112 MiB. `SemiHonest` skips it, is not secure against malicious parties and [must never be given a real key](threshold.md#sessions). A sharing is *fresh* if Input, Random or Reshare has made it since the last certification. If gates are pending, the parties refuse when their check would repeat its step 4 more than five times, and otherwise first top up a stock of masks over K, which are also fresh. Then, if gates are pending or anything is fresh, they **certify**:

1. Read the fresh sharings 128 at a time as shared elements e₁, e₂, … of K, in zero-padded blocks of 256. Let m = 8 + ⌈log₂(blocks + 1)⌉, and refuse if m > 32. Draw random shared elements e₀ and c₁, …, c_m. If masks have to be dealt for these or for the stock, this takes one round.
2. Compare. The comparison is also a barrier. It takes place even if nothing has been published, and a party sends its hash only once it has received all earlier messages, the dealings of step 1 included.
3. Reveal the coins c in one round, never in parts.
4. Weight e₀ by 1 and every other e_j by its own non-constant multilinear monomial in c. Each party sends its k planes of the weighted sum to all parties. Abort unless all 128 sharings are valid, that is, have degree at most d and a bit at 0.

Then, if gates are pending, they run steps 1 to 5 of the check in three-party.md on each plane, where:

- random elements and masks come from the stock; if it runs out, it is topped up and certified again;
- a toss reveals random elements;
- a reshare publishes the additive share, summed over the planes, plus rᵢ, and sets [z] = [r] + sum;
- step 5 compares and then reveals.

## Security argument

Let H be a set of n − d honest parties, and replace the streams that no corrupt party holds by uniform bits. There may be further honest parties outside H.

### Structure of fresh sharings

An honest dealing of x is x·f_H plus a sharing of zero that is determined by the d shares outside H. A corrupt party outside the dealer's court gets its share from a seed that it may have chosen; the others are uniform. The simulator picks those, and everything else about masks except the random bits dealt by H (or r_H) and the pads inside H. It sees what corrupt parties send to honest ones, and it picks the messages of H as described next. It follows that, in every fresh sharing, honest party i holds h·f_H(aᵢ) + gᵢ, where h is one hidden bit and the simulator knows gᵢ. In particular it can simulate the honest parties outside H without their inputs.

### Privacy before verification

Nothing leaks before verification, for any messages that the adversary sends. For each dealer in H, the additive shares of H are jointly uniform: n − d − 1 hidden pads and the hidden bit. Any d + 1 columns of the extraction matrix are independent, so joint uniformity also holds across all masks of a batch. For seeded masks and masked products, the zero shares supply n − d − 1 dimensions, and the hidden bit of the mask supplies the last. Hence the messages of H in every reshare and publication are uniform. The double-dipping attack (Goyal, Liu and Song, ePrint 2019/646) needs redundancy among these messages, and there is none.

### Certification

Certification is sound and reveals nothing. If two honest parties hold different published values, all abort in step 2. An honest party sends a share of a coin only after every honest party has reached step 2, so by that point all their shares of e₀, the e_j and the coins are fixed. The parties that accept the coins get the same ones, which are hidden uniform bits plus fixed offsets. The honest shares extend to a valid sharing (they are *consistent*) exactly when the gᵢ satisfy a set of F2-linear conditions. If some e_j violates a condition, the weighted sum violates it by a non-zero polynomial of degree at most m in the coins, and then an honest party accepts with probability at most m/2^128. The honest messages of step 4 are h·f_H + g, where e₀, which is used nowhere else, makes h uniform. The simulator can therefore produce these messages, and whether parties abort does not depend on secrets. This argument covers unequal seeds, inconsistent dealings and a king who sends different sums to the members of its court.

### Errors in products

After certification, errors are additive bits, and each is fixed before the coins that test it. Once all sharings are consistent, the gᵢ determine the shares that the corrupt parties should hold, and their inputs. The additive shares of H in a mask sum to its hidden bit plus a known one. Each reshare and masked product is therefore off by an error that the simulator knows, as the product check requires. The first coins of the check follow a certification. An honest party sends its share of a later coin only after it has received that step's publication, and the comparison in step 5 shows that all honest parties received the same.

### Reveals

A reveal gives the right value or an abort. At least d + 1 honest shares fix a polynomial, so a receiver either gets the right value or notices a wrong share, and the same holds for the second round of revealing in parts. Because a polynomial is determined by its value and the d shares outside H, it carries no information beyond that value.

## Error bound and assumptions

Certification accepts an inconsistent sharing with probability at most m/2^128, where m is about 20. A wrong product passes its check with probability at most (158 + 2s)/2^128, where s is the number of repetitions of step 4 of that check and is usually 3. A session verifies many times, but only its first verification with a fault counts, since each fault is fixed before the coins that test it, and the session ends if all honest parties reject it. Topping up the stock can give the adversary both chances, so the error of a session is at most (158 + 2s + m)/2^128. The code enforces m ≤ 32 and s ≤ 5. It refuses a larger certification or check before the first message of that step. The session then ends with nothing more opened. Because both sizes are public, the honest parties refuse alike. A refusal takes 2^24 blocks of fresh sharings, or more than 20 GB of wires in each plane. For any committee, [round price](fewer-rounds.md) or batch size the error is therefore at most 200/2^128, the paper's value, which is below 2^-120. The errors of all sessions add up, whether or not a session aborts. When all parties are honest, a check still fails with probability about 2^-64.

The computational assumptions are private authenticated channels, AES-128 in counter mode as a pseudorandom generator in the multi-user setting, and collision resistance of SHAKE with 256 bits of output. No primitive is idealised, and no Fiat–Shamir step is used. All honest parties must make the same calls, with the same public values and the same `Tuning`. After the setup and before its first call, the caller must compare with every peer the [session's name](channels.md#session-names), which covers `Tuning`, as well as the circuit and the software version. It must meet the [conditions on masked products](fewer-rounds.md#the-masked-product), make all inputs first, use a new instance for each run, and decide to open only on values that were opened earlier to all parties. After any error, a party refuses every later call.

The totals above are statistical and do not account for these assumptions. In particular, the q blocks of a stream are all distinct, and this distinguishes them from uniform blocks with advantage up to q²/2^129. When masks come from the default source, a stream outputs fewer than 2^20 blocks per EM-128f presignature at a round price of 0 or `low`, so in a session of B presignatures the term is B²·2^-89 for each stream (2^21 and B²·2^-87 at the round price `high`). `cargo run --release -p tf-cli --example counts -- 3-of-5 11-of-21 EM-128f` prints q, m and s. A simulation bound must add that term for every stream that no corrupt party holds. There are at most 16 such streams for n = 5 and 231 for n = 21 when d parties are corrupt, and 55 and 861 when none is. With 231 streams, a batch of 1024 at the round price `low` adds at most 2^-61. A forgery bound need not add the term, since each stream makes the probability of any event grow only by a factor of about 1 + q²/2^129. These factors multiply over all streams of all sessions, to less than 1 + 2^-6 for n = 5 and 1 + 2^-2 for n = 21 after 2^64 EM-128f presignatures in batches of up to 1024 at these round prices. A reduction to AES under a single key loses the total number of these streams, and against quantum attackers the paper has only that reduction.

## Departures from the published protocols

The protocol departs in four ways from those cited in the overview. To begin with, each secret is one bit and is shared on its own. A dealt share is therefore k times as long as its secret, and at n = 21 dealt masks form three quarters of the traffic of a wide layer of products (4.55 of 5.98 bits per product bit) and 57% of the traffic of an 11-of-21 presignature at the round price `low` (`tools/tables.py --breakdown`). Next, the other sharing of a mask is additive over F2 instead of having degree 2d as in the published protocols. A party thus sends one bit to its king, and extraction mixes different sharings of bits but again outputs sharings of bits. A third change concerns narrow layers. As in the protocol Opt-Mult of Goyal and Song, the masked sum m of a reshare goes to a court and to nobody else. Narrow layers apply this to the one-round variant without a king, which Abspoel et al. describe with every party sending to all others. Lastly, one certification covers the dealings and the kings together. Goyal and Song also use dealings without testing them, since the shares of d + 1 honest parties always define a value. Here that value also has to be a bit.

## Limitations

Fairness and guaranteed output are not provided, and aborts are not unanimous. A single party among the n can halt presigning and remain unidentified. When an opening comes directly after another opening or an early verification, there is nothing left for it to verify. The adversary can then learn the value once one honest party has asked for it.

With private channels, the backend tolerates the d corrupt parties plus one honest party whose random generator is faulty. Two such parties are too many. The protection also covers none of the randomness a party draws for other purposes, including its channel keys and its inputs. For a party whose draws repeat, the example [channels](channels.md#assumptions) are not private.
