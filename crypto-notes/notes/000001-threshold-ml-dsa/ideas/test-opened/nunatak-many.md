# Nunatak for many signers

This page generalises [Nunatak for two](nunatak-two.md) to $`T`$-of-<i>N</i> signing with 5, 9 or 17 signers, without a helper and without FHE. Corruption is static, and the adversary may corrupt the coordinator and at most $`T - 1`$ signers. The construction and notation of Nunatak for two are taken as known.

Nunatak outputs one standard ML-DSA-65 signature, and the unmodified FIPS 204 verifier accepts it as is. The security argument, which we sketch, never programs the hash and takes any hash function. The step that handles secrets is a binary addition. The signers each hold a private number, their *index*, and the group sums the indices without revealing them. The meaning of the indices is given in Nunatak for two. Here all that matters is that they are added in secret.

Between two signers the addition is built from random oblivious transfers and checks no product. Three mechanisms limit what a false bit can do:

- an *audit*: at the end of each batch a random coin marks some *items* (fresh nonces and fresh attempts, where an attempt is one nonce paired with one challenge), which are opened, checked and thrown away;
- a test at the *release*, the point where an attempt that has passed the public test opens what the signature needs;
- a persistent *record*, which remains on a signer's local disk after any failed check. The signer writes it before sending anything that might reveal the coin or a verdict, and nothing but a pass of this same check clears it. Otherwise, cheaters could learn the outcome first, abort leaving no record, and repeat tests that together expose the key. When $`\varphi`$ records have accumulated, the signer will no longer sign under the key; with $`\varphi = 1`$, the first record suffices to halt it.

Going to $`T`$ signers makes three things harder. A carry becomes the product of two bits shared among many signers, all signers must check all the others, and a failed check does not point to the cheater. Five changes address them:

1. A signer reuses one choice bit across all its partners.
2. Instead of every share, the audit checks a few sums.
3. At the release, the two-signer test gives way to a joint equality test, kept cheap by a binary linear code.
4. Nonces are audited at one rate and attempts at another, and each record then costs almost half as much in the security bound.
5. The high bits of the masks come from groups of signers acting together, so that the masks stay wide as the group grows.

With the first three changes, a signer's traffic stays around $`2T`$ bits for each binary place of the sum.

## Shared choice bits in the adder

The indices are added along a binary tree, as [on transfers](nunatak-ot.md#nonce-shares-and-the-adder-tree). Four signers form two pairs, each pair adds its two indices, and the root adds the two pair sums. More generally, a node of the tree adds the sum of its left half to that of its right half. The *members* of a node are the signers in its subtree, and every bit inside the node is XOR-shared among those $`n`$ members.

The adder works through the binary places one by one. At a given place the two input bits are $`s_L`$ and $`s_R`$, and the carry coming in is $`\mathsf{c}`$. The outgoing carry is the majority of these three:

$`s_R \oplus (s_L \oplus s_R)(s_R \oplus \mathsf{c})`$

Apart from XORs this is one product $`xy`$, which we call a *gate*, with first factor $`x = s_L \oplus s_R`$ and second factor $`y = s_R \oplus \mathsf{c}`$. A member's share of a sum bit is its share of the input bit XOR its share of the carry. Working up from the leaves, a member's share of $`x`$ therefore contains a bit of its own index. The audit relies on this.

The gate multiplies two values that are each a sum of shares, so $`xy`$ has a cross term $`x_jy_k`$ for each ordered pair of members, and each cross term takes one oblivious transfer. In that transfer the receiver $`j`$, the *owner*, holds the choice bit, and the sender $`k`$, the *holder*, holds both outputs.

Random transfers need corrections: the owner sends one to adjust its random choice to its share, and the holder sends one to adjust the transfer's random bit to its input. If every pair uses fresh transfers, a signer sends a choice correction and an input correction to each partner, $`2n - 2`$ bits in total. We conjecture that no protocol that generates triples from such correlations sends much less.

A *silent extension* generates the transfers differently. The owner draws a sparse noise vector, and a public code compresses it into the owner's random choice bits. Hiding rests on LPN (learning parity with noise). We let the owner run the extension on a single noise vector toward all its partners in the same node of the tree. It then has one choice bit $`\alpha_j`$ for all of them, and its choice corrections cost one bit instead of $`n - 1`$.

The holders' corrections remain. Three steps make them cheap and allow them to be sent before the addition starts.

- Each holder $`k`$ enters a random mask $`b_k`$ in place of its input. The members then hold shares of a random $`\alpha`$, a random $`b`$ and their product, which is a multiplication triple.
- The two outputs of a transfer XOR to a random bit. A holder takes this bit, from its transfer with one partner, as its mask. That transfer needs no correction, so the holder owes corrections to only $`n - 2`$ partners.
- Owner $`j`$ needs only the sum of the corrections addressed to it. The coordinator adds them and returns one bit.

The gate is evaluated by [Beaver's multiplication](../../references.md#beaver). Each member sends its shares of $`x`$ and $`y`$, XORed with $`\alpha_j`$ and $`b_j`$, and all members learn $`x \oplus \alpha`$ and $`y \oplus b`$. At each binary place a member therefore sends $`n`$ bits, namely $`n - 2`$ corrections and two masked shares, and receives three: the summed correction and the two opened values.

In a tree of 17 signers, a signer is a member of four or five nodes, one on each level. It has 16 partners at the root, about half as many one level down, and on average 28 in all, summed over its levels.

The nodes with the most partners process the fewest places. Each node drops the low bits of both its inputs, so levels nearer the root add fewer binary places. This moves the ends of the arcs of Nunatak for two by a bounded amount. Each arc is still a window of exactly $`q`$ points, and the public test leaves room for the shift.

## Auditing the gates through sums

Auditing a nonce opens each signer's part of it, so a signer marks this nonce spent before the part leaves. Auditing an attempt opens the *point* of each signer, which is the signer's input to the rounding of $`\mathbf{w}`$. The point holds the signer's short masks together with its *dither*, a random value as defined in Nunatak for two. The short masks are erased unopened, but the dither becomes visible through the point. The item's correct carries can then be computed publicly from the opened parts or points of all signers.

The last thing to check is how the signers behaved in the gates. Two tests on sums achieve this with no need to open each share of the carries. The first is built on tags of the TinyOT kind, a tag being a MAC on a bit under a key that the checking partner holds.

- For the first factor: each gate has opened $`x \oplus \alpha`$ and $`x`$ is now known, which tells each signer the value its partners' choice bits should sum to. The signer uses one key for the tags on all these bits, and from each partner it receives one weighted sum of that partner's tags over all the gates of the item. Any wrong first factor is caught with certainty.
- For the carries: before the coin, each signer commits to a short linear hash of its shares of the carries, and the test requires these hashes to sum to the hash of the correct carries. A wrong second factor is multiplied by a bit of an honest signer's index, which the cheaters do not know, and that is what gives a detection probability of 1/2.

The weights of both tests, and those of the bound value below, come from an earlier joint coin, which opens only once all parts and points are committed and all sums of the adder are in. Cheaters who know the weights sooner fit their false bits to them and pass the audit.

The nonce of an audited attempt can be left unspent. The point, whose masks are never opened, hides the nonce under MLWE, as the low part of a failed attempt does. The coin of the audit is tossed once for a batch, also across a restart, since a second toss could open the point of an attempt that has already shown its low part, and the two give $`c\mathbf{s}_2`$.

Nothing described so far stops a cheater from presenting one point to the audit and a different one to the release. Against this, each signer binds a tagged value before the coin, formed as a random linear combination of its dither and the value it stores for the attempt. The audit compares this value with the opened point, and the release compares it with the values opened at the release. A signer who presents two different values cannot match the bound value in both steps, and that value was fixed before the coin decided which of the two steps takes place.

## Equality test at the release

At the release, the correctness of the arcs hinges on two equations on the dithers. In a group of three or more signers, the equations give each signer only the sum of its partners' dithers, from which the dithers of no individual partner can be picked out. The signers fall back on a joint test.

The input to the test is a 512-bit string $`g`$:

- each signer applies a random linear map, drawn jointly only after all dithers are committed, to hash its dithers to 128 digits modulo 16, or 512 bits;
- the adder computes the sum of these hashes in secret;
- $`g`$ is that sum XORed with the value the equations require.

Whether $`g`$ is zero is all the test may reveal. A costly option is to multiply each bit of $`g`$ by a secret random 128-bit string and open the sum of the products. Random single bits would make cheap multipliers, but a $`g`$ with one nonzero position would then come out as zero with probability 1/2.

To avoid this, the signers start by encoding their shares of $`g`$ with a binary linear code of length 3,180 and distance 768: a Reed–Solomon code of length 159, dimension 64 and distance 96 over $`\mathrm{GF}(256)`$, with each symbol encoded in the shortened Golay code $`[20, 8, 8]`$. The encoding is local, and afterwards any nonzero $`g`$ has weight at least 768. On the encoded shares:

1. Each of the 3,180 bits is multiplied by a random shared bit, at one more triple for each bit.
2. A linear hash reduces the products to a 128-bit sum.
3. The signers commit to their shares of this sum before opening them. A zero sum passes the test.

The cheaters are free to add an arbitrary word to the encoded string. If the resulting weight reaches 384 (half the distance), hundreds of honest random bits go into the sum and it comes out uniform. Below that weight, the distance of the code lets only one value of the honest signers' share pass, and it is the cheaters who set that value, through their word. In both cases the test reveals one bit: whether the honest share equals the value named by the cheaters.

A passing test is followed by opening the hashed dithers, to which each signer committed before the test, and every signer tests that they add up, modulo 16, to the value the equations require. Each signer proves to each of the others, on tagged values, that its masks fall within their ranges and match the hashed dithers. The same tagged value works for all verifiers, but each verifier's proof is hidden by randomness drawn fresh for that verifier.

The release closes with an echo round, in which each signer tells all the others, through a digest of the public messages up to that point and of the message that it approved, that its checks have passed. When the echoes all agree, the private masks are all opened at the same time.

## Cost of a record in the bound

An item that carries a false bit and escapes the audit grants the adversary one test on the key. The reduction must guess how that test turns out. A record's cost in the bound arises from this guess.

An attempt that fails the public test involves no test on the key. A corrupted nonce can hold out for an attempt that passes, but a corrupted attempt gets through the public test only about one time in seven, near [Nunatak's rate](../../proofs/nunatak-rate.md#2-the-figures) of one signature in 6.6 attempts. This justifies auditing attempts less often than nonces. Our audit rates are one nonce in four and one attempt in sixteen. The coin decides each item on bits of its own, since a group of items that escapes the audit together would grant one test for each of them.

Since a false second factor is detected with probability 1/2, in the worst case the audit catches a corrupted nonce with probability 1/2, which puts the detection probability for cheating in a nonce at 1/8. For an arbitrary audit rate $`f`$, a corrupted item escapes the audit with probability $`1 - f`$ and is caught with probability $`f/2`$. Roughly $`2(1 - f)/f`$ items escape per item caught, and every answered failure multiplies the bound by roughly $`1 + 2(1 - f)/f`$. With $`f = 1/4`$ the factor equals 7, i.e. 2.8 bits; with two signers and $`f = 1/16`$ it equals 31. Cheating within an attempt is detected with probability 1/32. However, just one of every seven such attempts leads to a test on the key, which gives a factor of roughly $`1 + 30/7`$, less than 7.

We say that a failed audit or joint test is *answered* if the cheaters see its verdict. A signer clears its record only when every partner has echoed a pass of the check. A failure therefore leaves a record with all honest signers of the set, and the honest parties each count the records they hold. We use $`\Phi`$ for the number of failures that can be answered.

Set $`\varphi = 1`$. At 17 of 25, sixteen cheaters can form a signing set with each of the nine honest parties in succession. This makes $`\Phi = 9`$ and costs about $`9 \times 2.8`$, or 25 bits. If all $`N`$ parties take part in signing, only one failure can be answered.

*Witnesses* make $`\Phi`$ smaller. A witness is a party from outside the signer set that joins in writing the record before the verdict may be revealed. Its role is to make each failure reach more honest parties, so it clears its record only on a word from every signer of the set. One witness brings the number of parties that write the record to 18, at most 16 of them corrupt: each failure reaches at least two of the nine honest parties, and four failures can be answered. Four witnesses raise that to at least five, and only one failure can be answered. Witnesses lengthen each audit of a batch, and each joint test, by two rounds. They must be online, but need no ordered log.

## Jointly generated mask bits

The ranges of the signers' masks combine additively, and the sum may not exceed a fixed bound. This forces a mask that each signer draws independently, a *private mask*, to narrow as the group grows, and narrower masks make for easier MLWE instances. Private masks oblige each party to keep a persistent count of the attempts it joins, audited ones included, and to stop signing under the key on reaching its share, one part in $`N - T + 1`$, of a total that declines steeply as $`T`$ grows. That count leans on MLWE at the masks' narrower widths, not on the instance of ML-DSA-65 proper.

Instead, we have the nodes of the tree, each a group of signers, generate the high bits of a mask. A bit that a node's members generate jointly adds its range to the total only once, for the node, but a private bit adds its range as many times as there are members. The joint bit is an XOR of private bits, one from each member, and one honest member among them keeps it hidden.

In the mask this bit must appear as shares modulo $`q`$. Encoding bits as signs $`\pm 1`$ makes XOR a product, and the members take turns multiplying in their private signs, via oblivious transfers whose messages are residues modulo $`q`$.

A highest bit comes from each half of the tree, and the lower bits come from smaller nodes. At 17 signers, we let a private coefficient of the mask on the nonce range over 54 values. When group bits are used, it has 27 private values beneath three bits from the nodes the signer belongs to, $`8 \cdot 27 = 216`$ values altogether. [A script](../../code/calc/margins/masks.py) gives the margin of each width over the key's own MLWE instance.

The audit treats group bits as items in their own right and checks one in 16. They are opened between the range proofs and the private masks. Starting at nine signers, they keep the masks wide enough that the key need not be retired and no signatures are counted, except for a small remainder discussed under the limitations. This reads the masks at their own widths, and it is a premise that the number of MLWE terms over all attempts stays within the margin of these widths; each doubling past it costs one bit, and on the instance of ML-DSA-65 itself both kinds of mask lose that number. It is the audit of group bits that keeps the masks this wide. This adds three rounds. At five signers the design keeps its masks private.

## Security

The argument below is a sketch. It treats key generation, transfers, VOLE and channels as ideal, allows an arbitrary function for the signature's hash, models the other hashes as random oracles, assumes that ExpandA gives a typical matrix, and caps the number $`\Phi`$ of answered failures. Its goal is to bound the forgery probability by roughly $`7^\Phi`$ times the probability of forging against the standard signer, plus MLWE terms per attempt, one MSIS term and statistical terms. The sketch draws on three facts:

- pads mask each honest bit in an adder, no matter which sums the coordinator returns;
- MLWE hides an attempt that never opens its masks, and an attempt that opens them is built around a standard signature;
- only the verdict on a corrupted item depends on the key.

## Limitations

Records must be stored durably. Without the stopping rule, the tests eventually amount to the key, and each record lost in a disk restore costs about 2.8 bits more.

It takes just one cheater to block its partners. Staying silent, or sending a false share of the sum in the joint test, leaves a record at every honest signer in the set without singling anyone out. Acting alone, a cheater can fill the records of all parties that witness its set.

We claim no security level for the LPN instances of the silent extension. If a partner later solves an instance, it learns past nonces and the key. A variant on plain oblivious-transfer extension avoids LPN and, with [base transfers from MLWE](nunatak-ot.md#base-ots), stays within ML-DSA's assumptions, but then every transfer costs traffic.

Group bits contribute a leftover term. An attempt whose group bits are false nonetheless enters the argument at the narrower widths of private masks. At those widths the margin is slim, and the count of such attempts rises with $`\Phi`$, so their terms may add a loss to the bound. Witnesses and a small $`\varphi`$ hold that loss down.

A session is tied to one signer set and lives in memory. A cloned process answers two challenges on one nonce, and the two answers disclose its share, so a stored share may be worked on by only one process at a time.

The protocol runs over many rounds. Signatures can be distinguished from those of an individual signer, and $`\mathbf{t}_0`$ becomes public. The argument treats static corruption and classical adversaries, and says nothing about strong unforgeability.

## Comparison

The natural baseline is [unaided Moulin](../test-hidden/moulin-unaided.md), whose proof programs the hash; the argument for Nunatak for many does not. Because Nunatak for many incurs a setup of silent transfers in every session, its bytes per signature are low only when many signatures share one setup. Similarly, [Moulin in blocks](../test-hidden/block-sessions.md) amortizes its setup across long sessions. The trade-off is computation, as every signer expands silent transfers toward all of its partners, and persistent state. As a result, Nunatak for many addresses only the byte side of [the open question](../across/open.md#proofs-closer-to-ml-dsa) of matching Moulin's bytes and computation without programming the hash, and does so only in long sessions and only against Moulin's short batches.

Records are of most use in the setting without LPN, on ML-DSA's assumptions. In that setting the variant on plain extension spends one transfer on each cross term of a gate, where the record-free [Nunatak on oblivious transfer](nunatak-ot.md) pays for long codewords that hide the tested bits. [Silent norms](silent-norms.md) have no use for records: they share both sides of each product through seeds and check them all.

## Related work

The triples for many parties, in which each party holds one choice bit and one key, come from [TinyOT for many parties](../../references.md#hss17). The use of one noise vector toward all partners is the programmability of [Boyle et al., 2019](../../references.md#boyle19) (section 8), which [Le Mans](../../references.md#le-mans) develops for vector OLE. The gate is [Beaver's multiplication](../../references.md#beaver).
