# A secret filter for the low-bits test on three helpers

We describe how three helpers, at most one of them corrupt, can identify the few coefficients that could fail ML-DSA's test on the low bits without any helper learning which coefficients those are. The method combines [the stored value on helpers](stored-value.md) with the filter of [the dealt wrap](dealt-wrap.md) while removing the honest dealer that the filter requires in that design.

## Setting

In the base design, [the stored value on helpers](stored-value.md), three outside servers, the *helpers*, hold the key in pieces. They prepare signing attempts in a batch before any message arrives, and never see the message. Afterwards the signers run ML-DSA's tests in public.

The test on the low bits of $`\mathbf{w} - c\mathbf{s}_2`$ rejects a coefficient that lies too close to the edge of its cell. If this test runs in public, a signer opens some bits of these low bits in every attempt.

[The dealt wrap](dealt-wrap.md#reducing-traffic) avoids this with a filter. An honest dealer sees which few coefficients lie close to an edge and places only those in secret *slots*. Two short rounds decide whether those slots pass; nothing else about the low bits is opened.

Without an honest dealer, no single helper may learn where the coefficients close to an edge are, because their positions, combined with the opened low bits, reveal the sign of $`c\mathbf{s}_2`$ at those coefficients. For this reason the helpers apply a secret permutation. The helpers are named $`D`$, $`E_1`$ and $`E_2`$. The pair $`D, E_1`$ shares one permutation and the pair $`D, E_2`$ another, and the permuted result is opened only to the pair $`E_1, E_2`$. Neither $`E_1`$ nor $`E_2`$ knows both permutations. $`D`$ knows both but never sees the result.

## Protocol

$`D`$ plays the role of dealer, as in Nunatak, our three-party design, while $`E_1`$ and $`E_2`$ evaluate. The filter extends the helpers' batch by three steps.

### Flagging

In the base design the helpers already evaluate an adder, a shared circuit that rounds $`\mathbf{w}`$, whose bits are held in shares. A coefficient close to the edge of its cell has the top bits of its position in the cell all 0 or all 1. Eight AND gates flag each coefficient whose top bits agree in this way. This happens to one coefficient out of every 512, roughly three per attempt.

The number of flags must also stay hidden. A *pool* consists of four attempts. Dummy entries pad the pool's flags to a fixed 55, comfortably above the dozen or so that a pool holds on average.

### Permuting

$`E_1`$ permutes all coefficients and dummies by the permutation it shares with $`D`$, and $`E_2`$ does the same using the permutation it shares with $`D`$. $`E_2`$ ends the batch unless each pool shows exactly 55 flags, and only then sends $`E_1`$ the positions, for all pools together. As a result each evaluator sees 55 positions that tell it nothing, while $`D`$ sees none. These positions make up the slots.

### Fetching the shift

Whether a slot passes depends on its distance to the edge, which a small circuit computes, and on the entry of $`c\mathbf{s}_2`$ at the hidden coefficient, termed its shift. The three helpers obtain the shift by passing a chain of three masked messages. The chain selects the right polynomial of the key and rotates it so that the shift becomes an inner product with $`c`$. Because the distance is folded into the slot's mask, the lookup tables that map a slot to a verdict depend only on random masks.

### Evaluating the test

After the challenge, a slot stores the sum of the signed shift, the distance and a constant. A distance of 432 or more, a dummy, or a coefficient from another attempt in the pool enters as the distance 424. A slot passes when shift and distance add up to 228 or more, and a shift has size at most $`\beta = 196`$, so no shift fails at 424. Treating them as 424 keeps the value smaller than $`841 = 29^2`$, and the constant puts the pass threshold on a multiple of 29. A slot fails exactly if the upper digit of its value in base 29 is under 15, and each table needs only 29 entries.

The three short messages that each signer sends are its masked shifts modulo $`29^2`$, the masked carries between the two digits, and one sum. The sum includes a MAC on the opened shifts and one on the opened carries. On true values it equals 29 times the number of rejected coefficients, and if the signers are told a false shift or carry it is noise. Without the MACs, false values would read out other entries of the tables. If the sum comes out zero, the signers spend the nonce, open the response along with the value that the base design stores for the attempt, and, following the base design, run the rest of the tests publicly and release the signature under its locks, which open the masks only on true values.

## Security

We sketch the argument. The opened values are uniform except for a count. The low bits determine the number of rejected coefficients, and the base design tests those bits in public, so the count reveals nothing that the base design hides.

Two events have not yet been accounted for. One is a cheating party changing the flags before the check has finished. The other is overflow: about one pool in $`2^{65}`$ ends up with more than 55 flags (the binomial tail for 6,144 independent coefficients, each flagged with chance 1/512). The batch is abandoned in either case, and by that stage each attempt has already leaked one MLWE sample. Such a sample must be indistinguishable from uniform. That requirement adds one MLWE term for every attempt to the terms the base design already has, and the term is on the lattice problem underlying ML-DSA-65 itself. Kept pools are conditioned on not overflowing, and that conditioning also costs each of them a factor marginally greater than 1.

Cheaters are detected by Nunatak's method. Each message of the batch is a product of values held by the two other helpers, and [Nunatak's check](../../proofs/nunatak.md#26-the-check) verifies products of that form, over three rings. The check does not prove two parts. One of them is the hand-off to the signers. Most of its rows, including the shares of tables and of MAC tags, are without proof, and a false row can do no more than add a known value to a sum. The other part is the base design's rows, which the check does not cover either. Some values also move between the evaluators through the coordinator in the clear, with no one-time pad, and each of these needs a MAC, tested before the value is used. An evaluator tests the range of each bit and residue that it receives, and the key pieces modulo 841 are made anew whenever the helpers' pieces change, never taken from a message. The check and the batch are given here in outline only, and the argument treats the batch and the helpers' key pieces modulo 841 as ideal.

The argument does not program the hash $`H`$, and the key it works with follows the standard distribution. Its ingredients are ML-KEM, a PRF and some oracles besides $`H`$. One of these oracles is programmed, and queries to them are classical.

## Comparison with other designs

It is the signers who gain. When the filter rejects an attempt, a signer sends three short messages instead of bits of the low part. In exchange, the helpers also flag, permute and build tables, and signing runs over more rounds. The more signers there are, the larger the saving. In small groups, signers and helpers together send more than with public tests.

On other measures, two main designs outperform it. With [Frazil for outside signers](../test-hidden/outside-tables.md#costs), signers and helpers both send less, and in many fewer rounds, but Frazil's proof programs $`H`$. Three servers that hold the key outright, as in Nunatak, and sign after $`T`$ signers approve, tolerate the same corruptions with fewer bytes. The filter's niche, then, is a deployment that wants a proof in which $`H`$ is not programmed and a key with the standard distribution.

## Limitations

- Any pair of helpers can jointly recover the key. The helpers improve on three key-holding servers in two respects only: they never see the message, and they sit idle during signing. The signers, any $`T`$ of $`N`$, are named before the batch. The design withstands $`T - 1`$ corrupt signers, one corrupt helper and a corrupt coordinator in the static-corruption model. A deviation triggers an abort without identifying the party at fault, and one signer or helper can spoil attempts and escape detection. [The rules](stored-value.md#rules-for-protecting-the-key) and [the limits](stored-value.md#costs-and-limitations) of the base design stand: a cloned signer gives the key away, $`T`$ corrupt signers can read it, and a theft at two helpers at any later time recovers it.
- The design is secure only if a handful of small rules hold: the key fixes the size of a pool and its number of slots; a signer marks the nonce spent before any bit of the response or seed of the stored value leaves; a signer performs each step of an attempt only once (not counting the opening of the response and the stored value, for which a repeat gives the very same bits); after an attempt is closed it answers nothing more; the label that each masking stream is drawn from includes the identity of its sender; and no evaluator sees the random weights of its check until after the batch's last message. If the masked shifts of one attempt are opened twice, under two challenges, the masks cancel and entries of $`(c - c')\mathbf{s}_2`$ are left in the clear. A party that learns where the slots sit learns signs of $`c\mathbf{s}_2`$. These signs are linear inequalities on the key, and they [accumulate](wrapped-response.md#leakage-from-rejected-attempts).
- The batch is long, its protocol is only sketched, and the helpers have to hold the key for as long as it runs.
- None of the steps counts the prepared attempts. Each pool costs a factor of about $`1/(1 - 2^{-65})`$. Up to $`2^{67}`$ prepared attempts, which make $`2^{65}`$ pools, no matter who requests them, these factors multiply to about $`e \lt 3`$. The argument is for one run of key generation.

The dealt wrap is the source of the filter, and Nunatak that of the dealer's role and the check.
