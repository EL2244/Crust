# Pingo: specification

Pingo is [Glaze](glaze.md) extended with a check on shares. Any $`T`$ of the $`N`$ parties can sign, at most $`f \lt T/2`$ of all $`N`$ are corrupt, and an unmodified ML-DSA-65 verifier accepts the signature. What follows pins down, for ramp keys, the exact form the code runs, and is meant for implementers and for those who check it. For Pingo, [its page](../ideas/test-hidden/pingo.md) holds the idea, [its proof](../proofs/pingo.md) the theorem, and [code/glaze/shared](../code/glaze/shared/README.md) the code. Parts reused as is from [Glaze](glaze.md) or from [Rime on a ramp](rime-wider.md) are referred to by section.

Sections 4 to 12 spell out the plain form. Section 13 turns to the [bound form](../terms.md#bound-sessions), which tolerates cloned processes and repeated bytes as long as one party is good. It then turns to form 3, which is built on the bound form and is what a new key uses by default. Form 3 also withstands adaptive corruption with no guess of the corrupt set needed, if no process is copied and the fresh bytes of the parties are uniform and unseen. The model and the bound in Lean are for the plain form only.

*Words.* A party *falls* when it is corrupted adaptively or its secrets are read (limit 5 of section 13); a party is *good* for a pool or a key generation if it is honest and not hit (section 13), and the bound form needs a good party in the key generation and in each pool; a *copy* is a cloned or reset party; the *host* is the machine or program, with its store and all processes on that store, that runs a party.

## 1. Overview

Before any message exists, a signer set $`S`$ of $`T`$ parties builds a *pool*. A pool is divided into blocks of $`K`$ attempts. In each block, $`T'`$ signers are *active* and draw nonces, [scores](../terms.md#single-scalar-test) and responses. A score is one signer's local part of the rejection test. The *keepers* are the first $`f + 1`$ active signers, and a signer outside the active set is *idle*. Each of the $`T`$ signers approves the message and checks the scores. Every message travels through an untrusted coordinator, unsigned.

| Phase | Rounds | Who replies | What happens |
|-|-|-|-|
| Name | 1 | all | a hash of fresh bytes, and the list of these hashes names the pool |
| Coins | 27 and one for each level of the check: 33 or 34 at 1,000 attempts | all | the engine makes one masked coin for each attempt |
| Roots, Toss | 2, then a delivery | all | masked $`\kappa`$ and one root for each block; a value from the seeds fixes rotations and shifts |
| Commit, for each block | 1 | active | padded cells of the images of the nonces |
| Reveal | 1 | all | the block is bound to the message; pads open under the gates of idle signers |
| Score | 1 | active | masked scores; the coordinator calls an attempt whose sum lies in the window |
| Prove | 1 | active | the leaf opens, with the later entries and the folding |
| Answer | 1 | all | parts of the keepers' keys, and the masked responses |

If no attempt passes, nothing in the block follows Score. The request of Roots is the last reply of the engine.

## 2. Conventions

Integers are exact, `>>` and `//` round down, `mod` gives a value that is not negative, and isqrt is the integer root. Products and quotients bind before sums, and sums before shifts; round goes to the nearest integer. A value *at $`F`$ bits* stands for itself over $`2^F`$. Ring products in $`\mathbb{Z}[X]/(X^{256} + 1)`$ are exact. The numbers $`q`$, $`\mathbf{A}`$, $`\mathbf{t}`$, $`\mu`$, $`c`$ and $`\tilde{c}`$ and the named functions are those of FIPS 204 for ML-DSA-65. Its digest of the public key is written $`\mathsf{tr}_{\rm pk}`$, since tr names the toss of a pool here. ExpandA reads at most 336 candidates for an entry and leaves missing values zero, with no abort. Going on is safe, since each seed $`\rho`$ that anyone tries reaches this cut with chance under $`2^{-542}`$.<sup>[computed](../code/calc/all-live/constants.py)</sup> SampleInBall reads at most 256 bytes. If they run out, $`c`$ has fewer than 49 terms, Steer does not admit it, and a step that takes $`\tilde{c}`$ from its request goes on with it, with no abort. Going on is safe, since each $`\tilde{c}`$ that anyone tries reaches this cut with chance under $`2^{-425}`$.<sup>[computed](../code/calc/all-live/constants.py)</sup> Each bound on forgery pays for both cuts with one small term.<sup>[proof](../proofs/pingo-code-forms.md#1-layouts)</sup> Sections 4 and 6 keep the letters of their proofs, which are local to those sections.

**Numbers.** Parties are numbered from 0 to $`N - 1`$ (party $`i`$ here is party $`i + 1`$ of Rime on a ramp). A signer set lists its parties in rising order, and the *place* of a signer is its index in this list, from 0. Place $`p`$ is the point $`p + 1`$ of each polynomial, and $`L_j`$, $`\phi_U(j)`$ and $`x(j)`$ read the point of signer $`j`$. A party, a place, a block, an attempt, a turn, a round and a score take 2 bytes each, and a group of parties takes 8 bytes, with bit $`i`$ set for party $`i`$. All integers are little-endian, and signed ones are in two's complement.

**Hashes.** H(label; $`x_1, \dots, x_n`$) is cSHAKE256 with an empty function name and the customization string "pingo/" followed by the label, on encode_string($`x_1`$) ‖ ... ‖ encode_string($`x_n`$) (NIST SP 800-185). A list that is named once as an input is one part, with its items joined as they travel. A *digest* is the first 64 bytes of the output. Stream(label; seed, $`G`$, $`x`$) is the same function on seed ‖ $`G`$ ‖ $`x`$ with no length encoding, for a seed of 32 bytes, a group $`G`$ and an input whose length the label fixes. A label serves one of the two forms only. In an input, ‖ joins parts of fixed lengths.

**The field.** $`P = 2^{255} - 19`$. An element travels as 32 bytes, and a value not below $`P`$ is malformed. fe($`s`$) reads 32 bytes of a stream, clears the top bit and reduces modulo $`P`$.

**Packing.** pack($`w`$) writes values of $`w`$ bits one after the other, low bit first, and fills the last byte with zeros. A *masked entry* $`v`$ of length $`b`$ travels in the same way, as $`v + 2^{b-1}`$ in $`b`$ bits. A decoder refuses another length, other fill bits, a score of $`2^{13}`$ or more and a response value of $`q`$ or more.

**Private draws.** Roots, Commit and Score each take 32 fresh bytes from their caller. Draw($`e`$, $`x`$) is the stream H(draw; own seed, pid, $`b`$, $`i`$, $`e`$, $`x`$), for block $`b`$, party $`i`$ with its own seed (section 4), a byte $`e`$ and 32 bytes $`x`$. Commit reads Draw(5, its bytes) and Score reads Draw(7, its bytes). Roots takes the first 32 bytes of Draw(3, its bytes) as the *seed of the block*, and the draws of Fix and the salts read Draw(4, this seed). bits($`n`$) reads $`\lceil n/8 \rceil`$ bytes and keeps the low $`n`$ bits. Each byte of these streams serves one call of bits or one string, so no two tries or attempts share a byte, and nothing else reads the bytes of a salt, of sd, of the seed of a block or of the 64 bytes for Sample or the rounding: no place in a stream follows from them ([rule (L2)](../proofs/pingo-code-forms.md#1-layouts), which the code keeps). A second read of Draw(4) gives the same values again and no others.

## 3. Parameters

The unit of scores is $`\delta = \ln 2/256`$ nat, and scores are integers modulo $`2^{13}`$. The scale of $`\kappa`$ is $`\varpi = 2^{14}/\delta`$.

**Table 1.** The rows, and numbers derived from them. The deviations are totals over the active signers, and the second includes the rounding of the cells. The columns up to $`n_E`$ are the ramp rows of [Table 5 of the proof](../proofs/pingo.md#7-rows-and-costs).<sup>[computed](../code/calc/variants/pingo_costs.py)</sup>

| $`T`$ of $`N`$ | $`f`$ | $`T'`$ | dev1 | dev2 | $`B`$ | $`\Lambda`$ | $`n_E`$ | $`\tilde{B}`$ (Bt) | $`v_0`$ | $`v_1`$ | far | extra |
|-|-|-|-|-|-|-|-|-|-|-|-|-|
| 5 of 5 | 2 | 3 | 115,000 | 20,250 | 0.0658 | 1.07 | 12 | 398,162 | 396 | 2,612 | 5,376 | 50 |
| 5 of 7 | 2 | 3 | 115,000 | 20,250 | 0.0696 | 1.14 | 12 | 421,156 | 422 | 2,638 | 5,376 | 50 |
| 5 of 7 | 2 | 5 | 115,000 | 20,250 | 0.0427 | 0.90 | 12 | 258,382 | 333 | 2,549 | 5,376 | 50 |
| 5 of 9 | 2 | 3 | 115,000 | 20,250 | 0.0716 | 1.17 | 12 | 433,258 | 433 | 2,649 | 5,632 | 50 |
| 7 of 10 | 3 | 4 | 117,500 | 20,750 | 0.0845 | 1.60 | 14 | 511,318 | 591 | 2,807 | 5,632 | 51 |
| 7 of 10 | 3 | 7 | 115,000 | 20,250 | 0.0460 | 1.15 | 12 | 278,350 | 425 | 2,641 | 5,376 | 51 |
| 9 of 13 | 4 | 7 | 117,500 | 20,750 | 0.0616 | 1.54 | 13 | 372,747 | 569 | 2,785 | 5,632 | 52 |
| 9 of 13 | 4 | 9 | 117,500 | 20,500 | 0.0475 | 1.35 | 13 | 287,427 | 499 | 2,715 | 5,632 | 52 |
| 13 of 19 | 6 | 13 | 117,500 | 21,250 | 0.0495 | 1.69 | 14 | 299,529 | 625 | 2,841 | 5,632 | 54 |
| 17 of 25 | 8 | 17 | 117,500 | 21,750 | 0.0516 | 2.02 | 15 | 312,236 | 747 | 2,963 | 5,888 | 56 |

The derived numbers are the exact values of these formulas, and any arithmetic that returns them serves:

```text
Bt    = floor(varpi B)                                  v0 = ceil(Lambda / delta);   v1 = ceil((Lambda + 6) / delta)
far   = 256 ((v0 + v1 + 8192) // 512)                   the multiple of 256 nearest to 2^12 - 128 + (v0 + v1) / 2
half  = round(2^26 Bt^2 ln 2)                           Theta = floor(2^63 (1 + 0.0226 Bt / 2^14 + 10^-5 / delta))
V1    = dev1^2 // T';   V2 = dev2^2 // T' - 5,592,406   extra = 44 + the least e with 10^4 4^e > 2574^2 C(T - 1, f)
```

$`V_1`$ and $`V_2`$ are the variances of the nonce's integer draw. Its rounding adds $`16^2`$, and $`5{,}592{,}406 = \lceil 2^{26}/12 \rceil`$ stands for the cell. The *window* is $`[v_0, v_1)`$. A signer set has exactly $`T`$ parties. A pool has 1 to $`2^{16}`$ attempts, and its count of blocks and its $`K`$, each below $`2^{16}`$, are chosen for each pool. There are $`T`$ *turns* if $`T' \lt T`$, and one turn otherwise. The active signers of turn $`j`$ are the places $`j, j + 1, \dots, j + T' - 1`$ modulo $`T`$, in this order, and the index of a signer in this list is its *slot*. Block $`b`$ takes turn $`b`$ modulo the number of turns. A pool uses the turns of its blocks only.

**Table 2.** The key of each row: the size $`s`$ of the groups with estimates, the variances of a piece and of a noise in their two parts (in squared steps of $`2^{-10}`$), and the weights $`\beta_a`$ (in units of $`2^{-20}`$). These are the keys of [Table 2 of the proof on keys](../proofs/pingo-keys.md#6-the-rows), with the variances as integers.<sup>[computed](../code/calc/variants/shared_keys_rows.py)</sup>

| $`N`$ | $`T'`$ | $`s`$ | piece | noise | $`\beta_0, \dots, \beta_{s-1}`$ |
|-|-|-|-|-|-|
| 5 | 3 | 2 | 198,298,641; 8,322,213 | 224,716,716; 9,430,928 | 356,553; 133,444 |
| 7 | 3 | 3 | 291,359,844; 12,227,812 | 668,605,613; 28,060,091 | 133,696; 37,547; 47,482 |
| 7 | 5 | 2 | 6,914,361; 290,183 | 228,847,938; 9,604,308 | 75,614; 47,349 |
| 9 | 3 | 4 | 331,530,539; 13,913,699 | 2,275,976,990; 95,518,373 | 41,236; 10,624; 12,182; 0 |
| 10 | 4 | 4 | 359,144,495; 15,072,604 | 2,242,274,919; 94,103,962 | 41,652; 10,773; 12,274; 9,964 |
| 10 | 7 | 3 | 9,143,046; 383,717 | 29,940,486; 1,256,545 | 231,703; 112,519; 77,815 |
| 13 | 7 | 3 | 9,110,431; 382,348 | 950,724,566; 39,900,080 | 36,569; 13,656; 9,643 |
| 13 | 9 | 3 | 3,477,837; 145,959 | 73,927,125; 3,102,580 | 102,366; 48,275; 33,213 |
| 19 | 13 | 3 | 376,105; 15,785 | 254,287,566; 10,671,960 | 33,002; 14,348; 9,865 |
| 25 | 17 | 3 | 31,224; 1,311 | 607,724,451; 25,505,026 | 14,840; 5,904; 4,183 |

**Table 3.** The shells of the radius, with $`M = 2^{32}`$. Shell $`l`$ begins at the tail chance $`p_l`$ of $`\chi_{257}`$ cut at its upper quantile $`2^{-86}`$, and ends at the radius $`q_l`$ of tail chance $`p_{l+1}`$, with $`p_{16} = 0`$. $`H_l = \lceil 2^{12}q_l \rceil`$.

| $`l`$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|-|-|-|-|-|-|-|-|-|
| $`Mp_l`$ | $`2^{32}`$ | $`3 \cdot 2^{30}`$ | $`2^{31}`$ | $`3 \cdot 2^{29}`$ | $`2^{30}`$ | $`5 \cdot 2^{27}`$ | $`3 \cdot 2^{27}`$ | $`3 \cdot 2^{26}`$ |
| $`H_l`$ | 63,636 | 65,579 | 66,504 | 67,542 | 68,525 | 69,432 | 70,491 | 71,416 |

| $`l`$ | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|-|-|-|-|-|-|-|-|-|
| $`Mp_l`$ | $`3 \cdot 2^{25}`$ | $`5 \cdot 2^{23}`$ | $`2^{24}`$ | $`2^{22}`$ | $`2^{19}`$ | $`2^{15}`$ | $`2^9`$ | 1 |
| $`H_l`$ | 72,454 | 73,427 | 74,743 | 76,474 | 78,477 | 81,068 | 84,377 | 98,377 |

**Table 4.** The 311 entries of a proof in their order, each with its size $`m`$ and centre. The size sets the step $`2^{m + 43}`$ of the entry's mask, and is no bound on the entry. An entry travels in $`m`$ + extra bits. The first 258 lie in the *leaf*, and the other 53 are the *later* entries. The 128 coefficients of $`\kappa`$ have size 14 and centre 0.

| Index | Entry | $`m`$ | Centre |
|-|-|-|-|
| 0 to 256; 257 | direction $`\mathbf{a}`$; $`u`$ | 9; 31 | 0; $`2^{31}`$ |
| 258; 259 to 273 | wrap $`w`$; shell bits $`e_1, \dots, e_{15}`$ | 0 | 0 |
| 274; 275; 276; 277 | radius $`\tilde\varrho`$; pad $`\tilde\varsigma`$; product $`\psi`$; gap $`\eta`$ | 15; 19; 57; 63 | $`2^{16}`$; $`2^{19}`$; 0; 0 |
| 278 to 290; 291 | halves $`t_0, \dots, t_{12}`$; carry $`w'`$ | 0 | 0; 1 |
| 292 to 294 | roots for (R1) | 9 | 0 |
| 295; 296 to 298 | roots for (R3) | 31; 16 | 0 |
| 299 to 301; 302 to 304; 305 to 307 | roots for (R4); (R5); (R6) | 15; 11; 11 | 0 |
| 308; 309; 310 | $`y'`$; $`y''`$; $`z`$ for (R9) | 63; 32; 33 | 0 |

## 4. The key

The key is that of [Rime on a ramp](rime-wider.md#5-shares-rests-and-the-key-check) for $`T'`$ of $`N`$, made by [the key generation of the proof](../proofs/pingo-keys.md#2-key-generation). Put $`g = N - T' + 1`$, $`L = \mathrm{lcm}(1, \dots, \min(g, T'))`$ and $`D = 2^{10}L`$. In this section Hk(label; parts; size) is cSHAKE256 with the customization string "pingo/key-" followed by the label, on the parts one after the other. It gives 64 bytes unless a size is named or its output is read as a stream. Sample is [Rime's sampler on a stream](rime-wider.md#2-conventions), which reads the first 320 blocks of 136 bytes, and a draw can fail.

**Seeds, pieces and shares.** List all sets of $`g`$ parties in the lexicographic order of their members. Each such *holder set* has a seed of 32 bytes. For the set at index $`m`$, the member of rank $`m \bmod g`$ *deals* the seed, with index and rank counted from 0. A run of key generation has a name sid and a salt.

```text
Root(G)     = Hk(root; sid, G, the seeds of all holder sets that contain G, in order)
Piece of G  = Sample(piece variances) on Hk(piece; salt, the parties outside G, Root(G)),   for each holder set G, in steps of 2^-10
Noise of G  = Sample(noise variances) on Hk(noise; salt, G, Root(G)),   for each group G of s parties
sigma_G     = Hk(sigma; kid, G, Root(G); 32)                          the seed of G for signing
```

In an active set $`A`$, ShareAndRest of Rime on a ramp, with $`A`$ for its signer set and the weights of Table 2, gives $`D`$ times the share and $`D`$ times the rest. The shares of $`A`$ sum to the key plus its *fraction* $`2^{-10}\mathsf{fr}`$, which the record makes public.

**Key generation.** A party draws its own lasting seed, 64 new uniform bytes that nobody else picks or sees. Its identity key is ML-DSA-87.KeyGen_internal on 32 bytes, and its encapsulation key ML-KEM-1024.KeyGen_internal on 64 bytes ($`d`$, then $`z`$), of cSHAKE256 on this seed under "pingo/enrol-identity" and "pingo/enrol-kem". The *description* is the version (one byte, 1); then the nine numbers $`T`$, $`N`$, $`f`$, $`T'`$, dev1, dev2, $`10^4B`$, $`100\Lambda`$, $`n_E`$ and the eleven numbers of the row of Table 2 (absent weights as 0), in 8 bytes each; and then, for each party, its identity key (2,592 bytes) and its encapsulation key (1,568). It reaches parties and verifiers over a channel that they trust, and did = Hk(description; description). The tests on [blank keys](definitions.md#blank-keys) catch slips only, so each key comes from its owner, and a party under whose keys anyone else can read or sign counts among the $`f`$. Lengths alone separate the keys, so whoever forms a description refuses a key of another length, and a party's number is the place of its keys in the description and in no other list. Otherwise sets would be approved under shifted numbers: at 5 of 7 a set that names party 1 of the description signs with no approval from that party.<sup>[measured](../code/experiments/attacks-pingo/variants/keys-lengths.toml)</sup>

A run of party $`i`$ takes 64 fresh bytes. Each value called fresh below is read from Hk(draw; run, a byte for its kind, an index in 4 bytes), for run = Hk(run; lasting seed, did, $`i`$, bytes). No two values share kind and index: the kinds are 0 for the coin, with index 0; 1 for a seed, with its index among the held seeds (up to 735,470); and 2 for Encaps, with the index $`j`$. The kinds 3 and 4 take a digest in place of the index. A message is the value for all, then one part for each other party in order. A reply is the list of the values for all, then the parts for this party in the order of their senders. Each length is exact, so a list has $`N`$ values. In the rounds below, $`j`$ runs over the parties other than $`i`$, and $`l`$ over all parties. A run lives in memory and takes each round once and in order. A failed test sends nothing and ends the run, and a run is never copied, resumed or revealed. A party may deal no seed, and an empty box still travels with its ciphertext and tag, since (G4) reads this key.

```text
Round 1   (G0) the description has this version, its twenty numbers are one row of Table 1 and the row of Table 2 for its N and T', and it has N distinct
               identity keys and N distinct encapsulation keys, and each of the latter passes FIPS 203, section 7.2, and is not blank;
               (G1) did is the one that the host
               keeps beside the lasting seed (section 10), and both own keys stand at index i
 1  coin = 64 fresh bytes;   cm_i = Hk(coin; did, i, coin);   32 fresh bytes for each seed that i deals
 2  for each j:  (ct_ij, ss_ij) = Encaps(ek_j) on 32 fresh bytes;   x = did, i, j, cm_i, ct_ij, ss_ij
        box_ij = (the seeds that i deals and j holds, in order) xor Hk(pad; x; that length);   tag_ij = Hk(tag; x, box_ij; 32)
 3  send cm_i, and ct_ij || box_ij || tag_ij to j
Round 2   (G2) the own cm stands at index i, and each tag_ji holds under ss_ji = Decaps(ct_ji)
 4  open the boxes;   sid = Hk(view; did, cm_0 .. cm_(N-1))
 5  send coin, and same_ij = Hk(same; sid, i, j, ct_ji, ss_ji, Root({i, j}); 32) to j
Round 3   (G3) for each l, the own place too, coin_l opens cm_l;   (G4) same_ji = Hk(same; sid, j, i, ct_ij, ss_ij, Root({i, j}); 32) for each j
 6  rho || salt = Hk(toss; sid, all coins; 32 + 64)
          (G5) no draw of a held piece or an own noise fails, and the key check passes in each set of T' parties that holds i
 7  p = the sum of the pieces of the seeds that i deals;   frac = p;   img = A p_1 + p_2 for p 2^-10 mod q
 8  for each j, with + if j > i and - otherwise:
        img = img +- 1,536 values below q from Hk(mask; salt, {i, j}, Root({i, j})), 3 bytes a try with the top bit cleared
        frac = frac +- 2,816 values of 2 bytes from Hk(fraction; salt, {i, j}, Root({i, j}))
 9  op_i = pack(10) of frac mod 2^10 || pack(23) of img;   sd_i = Hk(draw; run, 3, Root({i}))
    com_i || pad_i = Hk(commit; sid, i, sd_i; 64 + 7,936);   send com_i || cov_i, for cov_i = op_i xor pad_i
Round 4   (G6) the own com and the own cov stand at index i
10  send sd_i
Round 5   (G7) for each l, the own place too, Hk(commit; sid, l, sd_l; 64 + 7,936) begins with com_l, and for the rest pad_l
               the image in op_l = cov_l xor pad_l has values below q
11  fr = the sum over l of frac_l mod 2^10;   t = the sum over l of img_l, less the image of fr 2^-10;
    lst = Hk(list; sid, com_0 || cov_0, ..., com_(N-1) || cov_(N-1))
12  record = did || sid || lst || salt || rho || pack(10) of fr || pack(23) of t;   kid = Hk(id; record)
13  write i || record || seeds || Hk(store; kid, i, seeds; 32) to disk, for the held seeds in order;
    send the signature under the identity key on kid || i in the context "pingo/certify", hedged with Hk(draw; run, 4, kid; 32)
Load      on the kid and the number i under which the string is filed: the string begins with i, and its record hashes to kid
          (G8) for each l, signature l verifies on kid || l under the identity key of l, in the context "pingo/certify".
               These N signatures are the certificate.
          (G9) the string of step 13 has its length and ends in Hk(store; kid, i, seeds; 32).  A failure here changes nothing.
```

A contribution travels under a pad, so that the call that gives com also fixes what it opens to, which [the bound with no quantum database](../proofs/pingo-quantum-database.md#3-static-corruption) asks. A second sd for one com is a collision, which [the proofs](../proofs/pingo-keys.md#2-key-generation) bound. A padded value can be shifted by whoever carries it, so its owner tests it and lst names it. Without either, a spoiled key is certified and no set signs.<sup>measured: [without the test](../code/experiments/attacks-pingo/variants/keys-own-cov.toml), [without lst](../code/experiments/attacks-pingo/variants/keys-cov-in-list.toml)</sup> The record has 8,224 bytes. (G8) fails under a [blank](definitions.md#blank-keys) identity key, which (G0) does not test, so a run on such a description ends with no certificate, and whoever forms a description refuses such a key ([test](../code/glaze/shared/tests/blank.rs)). The public key is pkEncode($`\rho`$, $`\mathbf{t}_1`$), and all of $`\mathbf{t}`$ is public. A party stores the description, the certificate and the string of step 13, and a process runs Load at each start. Load cannot tell how a record was formed, so a key whose contributions were bound by [a bare digest](../proofs/pingo-keys.md#4-proof-views-seeds-and-order) loads too. The bound with no quantum database and the theorems of section 13 are for keys that the rounds above made. A party or a verifier reads a record only if the description passes (G0) and the record has its length, names did, has $`\mathbf{t}`$ below $`q`$, hashes to the kid that the caller gives, and has a certificate that passes (G8) on this kid. Section 10 says which kid a verifier takes.

**Shape.** A signer runs Shape on its scaled rest $`\hat{\mathbf{x}}`$ in an active set. It gives $`\kappa`$, and two elements inv and phi that shape the nonce. All three are self-adjoint: coefficient 128 is zero, and coefficient $`256 - t`$ is minus coefficient $`t`$. Put $`C_j = \lfloor 2^{120}\cos(\pi j/256) \rceil`$. For 128 values $`a`$, Eval($`a`$) lists $`2\sum_{t \lt 128}a_tC_{(2k+1)t} - 2^{120}a_0`$ for $`k \lt 128`$, and Back($`a`$) lists $`\sum_{k \lt 128}a_kC_{(2k+1)t}`$ for $`t \lt 128`$. Let $`\omega^2`$ be the larger of $`32 \cdot 1183^2/V_1`$ and $`1200^2/V_2`$.

```text
Shape(xhat):                                    S_p = coefficients 0 to 127 of the sum of xhat_j xhat_j* over part p
 1  (K1) each coefficient of xhat is at most 128 D in size in the first part and 32 D in the second
 2  G = Eval(sum over p of (S_p << 120) // (D^2 V_p)) >> 120
 3  goal_k = max(isqrt(max(G_k + 512, 0) ceil(varpi^2 / (1 - omega^2)) >> 56) + 1, ceil(2^22 varpi))
 4  kappa = (Back(goal) + 2^158) >> 159;   kappa_0 += (max over k of (goal_k - (Eval(kappa)_k >> 88)) + 2^32) >> 32
 5  (K2) each coefficient of kappa is at most 2^18 in size
 6  (K3) with s = kappa kappa on 256 coefficients and R = Bt^2 - 49 s_0:   R >= 0 and 4476^2 (s_1^2 + ... + s_255^2) <= (100 R)^2
 7  i_k = (round(2^96 varpi) << 96) // (Eval(kappa)_k >> 24);   j_k = i_k^2 >> 96;   r_k = isqrt((2^96 - (G_k j_k >> 120)) << 96)
 8  inv = Back(i) >> 127;   phi = Back((j << 96) // (2^96 + r)) >> 127
```

Lines 1 to 6 are the *key check*. Before the key is certified, it must pass for the rest of each party in each set of $`T'`$ parties that holds it. Any arithmetic serves that gives the integers of ShareAndRest. The code takes all rests at once, by [sums over subsets](../proofs/pingo-keys.md#6-the-rows) modulo $`2^{64}`$, in 6.64 GB of heap for one party at 17 of 25, in the plain form and under late binding.<sup>[measured](../code/glaze/shared/examples/keycheck.rs)</sup> A count from [the source](../code/glaze/shared/src/ramp/rests.rs) agrees with [the run](../code/glaze/shared/runs/keycheck-memory.txt): 8,712 bytes for each of 735,471 pieces, 128 bytes for each of 1,271,626 lines, and about 0.07 GB for the run. A run, a Load, the load of a signer set, a round of the coordinator or the forming of a description ends if the memory for a block over 110 kB is refused. A refusal of a smaller block, such as the work space of the sampler, can end the process unwiped, also under a limit on address space, and a coordinator can steer a shortfall there through the runs in flight, so memory must cover all of them. The host sets a limit on address space, since a container's limit kills the process unwiped, and keeps these values out of swap and core files.

**For a signer set,** which must list $`T`$ parties, each below $`N`$, in rising order, and hold the party, the party derives the values below, and it refuses the set if a draw or the key check fails. The *set seeds* are the seeds of the groups $`S \setminus U`$ that hold it, for the sets $`U`$ of $`f`$ places. The *pair key* $`k_{ij}`$ with another signer is the seed of the group $`\lbrace i, j\rbrace`$, and the *own seed* is that of $`\lbrace i\rbrace`$. For each turn in which it is active, it keeps the first part of its share modulo $`q`$, with $`D^{-1}`$ read modulo $`q`$, its scaled rest, and the Shape of this rest.

## 5. Values from seeds

Fix a signer set. For a set $`U`$ of $`f`$ places and a point $`j`$ outside it, put $`\phi_U(j) = \prod_{u \in U}(u - j)/u`$ modulo $`P`$, over the points $`u`$ of $`U`$. Let $`L_j = \prod_{l \ne j} l/(l - j)`$ over all $`T`$ points. Write St(label; $`x`$) for the stream of the set seed of $`U`$, Stream(label; $`\sigma_{S \setminus U}`$, $`S \setminus U`$, $`x`$). A *value* is a sum of one piece $`x_U`$ for each set of some list, and the *point* of a signer at $`j`$ is the sum of $`\phi_U(j)x_U`$ modulo $`P`$ over the sets of the list that lack $`j`$. A value is *known to* $`i`$ if its list holds the sets without $`i`$, and *common* if it holds all sets.

A stream is read as a string of bits, the low bit of each byte first. A stream for masks holds the pieces of its integer masks in turn, with no gap, and from the next multiple of 64 bits on, 256 bits for each field mask.

```text
Piece(m):    W = 2^(m + 43);   beta = the count of ones in the next 32 bits;   u1, u2 = the next m + 43 bits each
             return W (beta - 17) + u1 + u2 + 1
Field piece: the first 255 of its 256 bits, modulo P
```

An integer mask is the sum of its pieces over the integers. Its owner sends an entry $`x`$ with centre $`x_0`$ and mask $`r`$ as $`v = x - x_0 + r`$, and $`v`$ *fits* if it lies in $`[-2^{b-1}, 2^{b-1})`$ for $`b = m + \text{extra}`$. A signer's point of the entry is $`v + x_0 - r(j)`$ modulo $`P`$.

**Table 5.** Streams under seeds. Here $`i`$ and $`j`$ are parties, and a stream under a pair key is Stream(label; $`k_{ij}`$, $`\lbrace i, j\rbrace`$, input).

| Label | Seeds | Input | Content |
|-|-|-|-|
| bit | all sets | pid ‖ $`b`$ | 2 bytes for each attempt $`k`$ and slot $`a`$, at byte $`2(kT' + a)`$. Bit $`l \lt 13`$ is the piece $`b_U`$ of $`s_{i,l}`$ for the signer $`i`$ in slot $`a`$, and is not read if $`U`$ holds $`i`$ |
| kappa | sets without $`i`$ | pid ‖ turn ‖ $`i`$ | 128 integer masks of size 14 |
| early | sets without $`i`$ | pid ‖ $`b`$ ‖ $`i`$ | the 258 integer masks of a leaf, for all attempts of the block |
| late | sets without $`i`$ | ct ‖ $`k`$ ‖ $`i`$ | the 53 integer masks of the later entries, then 19 field masks $`\mu_0, \dots, \mu_{18}`$ |
| toss | all sets | lst | one field piece, of $`\tau`$ |
| key | all sets | vw | one field piece for each keeper in order, of its key $`\xi`$. It is not read if $`U`$ holds the keeper |
| blind | all sets | vw | one field piece for each keeper in order, of its blind $`\lambda`$ |
| gate | $`k_{ij}`$ | ct ‖ $`j`$ ‖ $`i`$ | 32 bytes, from the idle $`j`$ for the keeper $`i`$ |
| pad | $`k_{ij}`$ | vw | fe for each keeper in order |
| mask | $`k_{ij}`$ | vw | Vec |

The sum $`s_{i,l}`$ counts the bits $`b_U`$ over the sets without $`i`$, and the *mask of a score* is $`\rho_i = \sum_l 2^l(s_{i,l} \bmod 2)`$. Vec($`s`$) reads 1,280 values of 10 bytes each from a stream, modulo $`q`$, as five polynomials.

## 6. The coins

The coin of an attempt is $`E = 256J_2 + 16J_1 + J_0`$. Here $`J_2`$ counts the leading ones among $`n_E`$ fair bits, and far stands for $`256J_2`$ if all are ones. Each of the digits $`J_0`$ and $`J_1`$ reads a cell $`c`$ from four fair bits, lowest first, and then 43 more bits. The digit is $`c`$ if the threshold of $`c`$, read from its highest bit, has a one at the position of the first zero among the 43 bits. Otherwise, and also if there is no zero, it is the alias of $`c`$.

**Table 6.** Thresholds (43 bits, in hexadecimal) and aliases, for the cells 0 to 15.

```text
J0 thresholds   00000000000 7ef835ec3be 7f7bf2b9d30 7f79c9487a2 7deaacc23d5 7ef3680ed27 7e176aa4b86 7d949fd56ad
                7fd11ea9f76 7f78a4ca10b 7f206828a04 7ec8689b412 7e70a5f7abf 7e192013b69 7dc1d6c5540 7d6ac9e2946
J0 aliases      0 0 1 2 3 4 5 6 0 0 0 1 1 2 4 7
J1 thresholds   00000000000 715bc41bc49 77fa7278e57 75dad9c1b42 7eaccfea908 6ca5c48f1ef 60cfa452771 5ae73d32a76
                7acb449b73d 75968409150 709a4491fb0 6bd420f03e8 6741cdde2a7 62e118fc086 5eafe7c1e43 5aac367cc48
J1 aliases      0 0 1 2 3 4 5 6 0 0 0 1 1 2 3 7
```

The engine gives each signer the masked coins $`d = E + \sum_{i \in A_b}\rho_i \bmod 2^{13}`$ and a digest, or stops it. It runs [the circuit and the check of the proof](../proofs/pingo-coin.md#3-the-circuit) in the form given here. Attempt $`k`$ of block $`b`$ has the *number* $`k' = bK + k`$ among the $`n`$ attempts of the pool, and this section and tr order attempts by it. A form with blocks of unequal sizes takes $`K_0 + \dots + K_{b-1} + k`$ in its place, since two attempts under one number would share a coin: played on the engine, three attempts under one number show differences of honest totals.<sup>[measured](../code/calc/variants/pingo_forms_inputs.py)</sup>

**Fields.** $`\mathbb{K} = \mathrm{GF}(2)[z]/(z^8 + z^4 + z^3 + z + 1)`$, and a byte is the element with its bits. Place $`p`$ is the element $`p + 1`$, and $`\phi_U(j)`$ and $`L_j`$ are those of section 5, over $`\mathbb{K}`$. $`\mathbb{F} = \mathbb{K}[\Omega]/(\Omega^{32} + \Omega^3 + z\Omega + z^2)`$. An element of $`\mathbb{F}`$ has 32 bytes: bit $`a`$ of the 4-byte word $`c`$ is the coefficient of $`z^c\Omega^a`$. An element of $`\mathbb{K}`$ is its multiple of $`\Omega^0`$, so the node $`m \in \mathbb{K}`$ has bit $`c`$ of $`m`$ at bit 0 of word $`c`$. All sums are in characteristic 2. A *wire* holds, for each attempt, a signer's point in $`\mathbb{K}`$ of one shared bit. A public constant or reply is its own point at each signer.

**Streams.** St(coin-draw; pid) holds rows of $`\lceil n/64 \rceil`$ words of 8 bytes, with the piece for the number $`k'`$ at bit $`k' \bmod 64`$ of word $`k' // 64`$. The rows are the 47 fair bits of $`J_0`$, those of $`J_1`$, the $`n_E`$ bits of the chain, and one mask for each masked output in the order of sending. Then follow 32 bytes for each mask of a level, in order, and 32 for the last mask $`x_0`$. The wire $`\beta_{a,l}`$ reads the bits of the stream bit (Table 5). St(coin-blind; $`g`$) holds 32 bytes for each place $`v`$, the piece of the blind $`\lambda_v`$. All these values but $`\beta`$ are common.

**Rounds.** A round of the circuit has a list of *outputs*. An output has a form in wires, a sum of products $`x_ty_t`$ plus a linear part, with the factors in the order written, and a mask, which is zero at an open output. Put $`g_0 = \mathsf{pid}`$. Each reply is a step of the pool: it takes the state of its round at once, whatever the result, so a signer takes one reply for each round. A host that sends a message again repeats the bytes that it sent.

```text
Send(r, terms):   the terms, packed;  xor the first bytes of Stream(coin-pad; k_jl, {j, l}, r || g_(r-1)) for each other signer l;
                  clear the bits past the last
Reply e_r:        the xor of all T messages.   (N1) it has the length of a message, with zero fill bits
                  g_r = the first 64 bytes of H(coin-chain; r, g_(r-1), e_r), and the coins of round r follow, 32 bytes each
Rounds 1 to 25:   the term of an output and attempt is bit 0 of L_j (form + mask), output by output and then attempt by attempt;
                  a masked output gives the new wire e + mask, and an open one the public bit e
```

**Table 7.** The outputs of round $`r`$ in their order: the first six rows for $`J_0`$, the same for $`J_1`$, then the others. Within a row all indices rise, and products stand in the order written. $`m_x`$ is the product of the cell bits that $`x \lt 16`$ names, with $`m_0 = 1`$, and each bit of a threshold or alias is the sum of these products that gives it at all 16 cells. The 43 bits lie in blocks $`B = 1, \dots, 5`$ of $`n_B`$ = 8, 8, 9, 9, 9. Here $`r_{B,s}`$ and $`\vartheta_{B,s}`$ are the fair bit and the threshold's bit at position $`s`$ of block $`B`$, $`h_{B,0} = 1`$, $`h_{B,1} = r_{B,1}`$ and $`P_1 = h_{1,8}`$. The bits of cell and alias are $`c_e`$ and $`\mathsf{al}_e`$. For the chain $`r'`$ put $`q_0 = 1`$ and $`q_1 = r'_1`$.

| New wire | In round | Form |
|-|-|-|
| $`m_x`$, by rising $`x`$ | 1 for two bits, 2 for more | $`m_ym_{x - y}`$, for the lowest bit $`y`$ of $`x`$, and $`y = 3`$ at $`x = 15`$ |
| $`h_{B,r+1}`$, by rising $`B`$ | $`r \lt n_B`$ | $`h_{B,r}r_{B,r+1}`$ |
| $`V_B`$, $`B \ge 2`$ | $`n_B`$ | $`\sum_{s=1}^{n_B}(h_{B,s-1} + h_{B,s})\vartheta_{B,s}`$ |
| $`P_B`$, $`2 \le B \le 4`$ | $`B + 6`$ | $`P_{B-1}h_{B,n_B}`$ |
| kp | 11 | $`\sum_{s=1}^{8}(h_{1,s-1} + h_{1,s})\vartheta_{1,s} + \sum_{B=2}^{5}P_{B-1}V_B`$ |
| bit $`e = 0, \dots, 3`$ of $`J`$ | 12 | $`\mathsf{kp}(c_e + \mathsf{al}_e) + \mathsf{al}_e`$ |
| $`q_{r+1}`$ | $`r \lt n_E`$ | $`q_rr'_{r+1}`$ |
| carries out of column $`r - 1`$ | $`r \le 12`$ | $`(u + y)(x + y) + y`$ |
| $`d_l`$, open | $`13 + l`$ | $`w_{l-1}E_{l-1} + w_l + E_l + (1 + d_{l-1})(w_{l-1} + E_{l-1})`$, and $`w_0 + E_0`$ at $`l = 0`$ |

Bits 0 to 3 of $`E`$ are $`J_0`$ and bits 4 to 7 are $`J_1`$. Bit $`8 + e`$ is the sum of $`q_s + q_{s+1}`$ over the $`s \lt n_E`$ whose bit $`e`$ is set, plus $`q_{n_E}`$ if bit $`e`$ of far/256 is set.

Column $`l`$ lists $`\beta_{a,l}`$ by slots and then the carries out of column $`l - 1`$. Let $`u`$ be its first wire. Take the next two wires $`x, y`$, or the last one with $`y = 0`$, output their carry with $`u`$ (not in column 12), and replace $`u`$ by $`u + x + y`$. The last $`u`$ is $`w_l`$.

The output $`d_l`$ has one product, and none at $`l = 0`$, since its term with the public $`d_{l-1}`$ is linear. Products with a constant or zero term count in full, so an attempt has $`217 + n_E`$ products and one for each carry.

```text
Batch:    n' = 1 + the count of products of all outputs and attempts;   lv = the least number with 8^lv >= n';
          b_1 = ceil(n' / 8^(lv - 1)),  b_2 = ... = b_lv = 8
          the coins of round 25 give a weight w in F for each output in the order of sending, and within it each attempt
          X lists w x_t and Y lists y_t, output by output, then product by product, then attempt by attempt;  then x_0 and 0;  then zeros
          Z = the sum of w (linear part + mask + e)
Level i, round 25 + i:   cut X and Y into b = b_i blocks of 8^(lv - i) positions, block m at the node m of K;  G(s) = <X(s), Y(s)>
          the terms are L_j (G(m) + mask) for m = 1 .. 2b - 2, in F;   G'(m) = e + mask;   G'(0) = Z + G'(1) + ... + G'(b - 1)
          (N2) the coin s is none of the nodes 0 to 14;   X = X(s),  Y = Y(s),  Z = G'(s), on the nodes 0 .. 2b - 2
Open, round 26 + lv:     the term is L_j X, the reply is x, the coin is gamma and the digest is g;   Delta = gamma (X + x) + x Y + Z
Verdict:  m_v = L_j lambda_v Delta xor 32 bytes of Stream(coin-verdict; k_jl, {j, l}, g || v) for each other signer l,  for each place v
          send m_v for each v but the own place, in order;   the reply to v is the xor of all messages toward it
          (N1) the reply has 32 bytes;   (N3) it equals the own m_v.   The signer passes with the d and g, and erases all wires.
```

## 7. An attempt at one signer

Fix runs at Roots, Latent and Nonce at Commit, and Score at Score. All signers compute Twist and Matrix alike. The other programs are private: they are [those of the proof](../proofs/pingo-fixed.md#3-the-programs). Another program serves if it meets all premises of Lemma B there and of [Lemma F](../proofs/pingo-fixed.md#4-exact-draws). These premises are the precisions, the lines that these lemmas keep as printed, rates of tries that read no secret, and no use of $`\mathbf{a}`$, or of the coins that round it, of any attempt, in Latent, Nonce, Score and lines 1 to 3 of Fix. A program that can fail them with a small chance adds this chance to the bound for each direction. Horner($`c`$, $`x`$, $`F`$) starts from $`e = 0`$ and puts $`e = c_k + (ex \gg F)`$ for $`k`$ from the last index down to 0.

```text
Fix:
 1  s_1 <= ... <= s_128 = 128 values bits(192), sorted;   s_0 = 0;   s_129 = 2^192;   again while s_128 < 2^191
 2  for j = 1 .. 129:   repeat x = bits(105) - 2^104,  y = bits(105) - 2^104   until 2^204 + 2^106 <= x^2 + y^2 <= 2^208 - 2^106
        r = isqrt(s_j - s_(j-1));   n = isqrt(x^2 + y^2) << 16;   z_(2j-2) = x r // n;   z_(2j-1) = y r // n
 3  I = 2^192 // isqrt((z_0^2 + ... + z_256^2) << 32);   ah_t = z_t I >> 96 for t = 0 .. 256                    80 bits
 4  a_t = ((ah_t >> 35) + bits(32)) >> 32;   u = bits(32)

Twist(tr, b, k, i):
 1  four streams Stream(twist; the first 32 bytes of tr, c, the last 32 bytes of tr || b || k || i), with c = 0 .. 3 in 8 bytes
    for the group, give their words of 8 bytes in turn: word 0 of each, then word 1 of each, and so on
 2  sigma = the low 32 bits of the first word;   the second word is not read
 3  the vectors x_t, v_t and signs s_t of Glaze's Expand (section 4), with u64 the next word
 4  the rotation is void if the kept x_t have |x_0|^2 + ... + |x_256|^2 >= 37,600 2^56
Matrix:   steps 1 and 2 of Glaze's Rounded, then Ot[i][j] = (col_j[i] + 2^15) >> 16

Latent:
 1  l = the count of l' in 1 .. 15 with (u + sigma) mod M < M p_l'
 2  repeat   rad = LO_l + ((HI_l - LO_l) bits(128) >> 128)                                                    112 bits
             e = Horner(EXP, 5 2^117 - ceil(rad^2 / 2^114), 120);   h = (SC_l rad >> 116) (e^2 >> 120) >> 120
             8 times:  h = h^2 >> 120
    until bits(120) < h
 3  y_t = -s_t ah_t;   for t = 256 down to 0, on the entries t .. 256:
        c = 2^41 <v_t, y> / <v_t, v_t>, cut toward zero;   y = y - ((c v_t + 2^39) >> 40)
 4  g = rad y >> 112                                                                                          80 bits

Nonce:
 1  n0 = Sample(V1, V2), drawn again at a failure
 2  w = sum over p of ((sum over j in part p of xhat_j* n0_j) << 96) // (D V_p);   pull = ((inv g_0 << 16) - phi w) >> 112
 3  centre_j = (n0_j << 64) + xhat_j pull // (D << 16)                                                        64 bits
 4  for each coefficient c of the centre:   base = (c + 2^63) >> 64;   f = c - (base << 64)
        repeat v = Table(bits(128))   until bits(80) < Horner(KEEP, ((2 v f << 64) - f^2 + (897 << 126)) >> 57, 80);   y has base + v
 5  image = A y_1 + y_2 mod q;   back to 1 if a coefficient is q - 1;   cells = image // 8184

Score(c), with kc = kappa c;   it fails if |kc| > Bt, which the key check excludes:
 1  X = -(((<kc, g_0> << 64) + isqrt((Bt^2 - |kc|^2) << 128) g_256) >> 78) - round(2^51 Bt^2 delta)
 2  u1 = bits(70);  u2 = bits(70);  u3 = bits(80);   again if (u1 >> 44, u2 >> 44, u3 >> 44) is (2^26 - 1, 2^26 - 1, 0) or (0, 0, 2^36 - 1)
 3  Y = X + u1 + u2 - 2^70 - 260,138,115,340,208;   n = (Y >> 80) + (1 if u3 < Horner(UP, Y mod 2^80, 80), else 0)
```

Here $`\mathbf{g}_0`$ is the first 256 coordinates of $`\mathbf{g}`$, and $`\hat{\mathbf{x}}`$ is the scaled rest. Table takes $`v \in [-224, 224]`$ by the masses $`\lfloor 2^{128}D_{\mathbb{Z},16}(v) \rfloor`$, in rising order, and a word at or above their sum fails the try.

**Constants.** $`\mathrm{LO}_0 = 8 \cdot 2^{112}`$, $`\mathrm{LO}_l = \lceil 2^{112}q_{l-1} \rceil`$ for $`l \ge 1`$, and $`\mathrm{HI}_l = \lfloor 2^{112}q_l \rfloor`$. Let $`w_l = 2^{-112}(\mathrm{HI}_l - \mathrm{LO}_l)`$, $`m_l = (1 - 2^{-86})(p_l - p_{l+1})`$ and $`\mathsf{c} = 2^{127.5}\Gamma(128.5)`$. Then $`\mathrm{SC}_l = \lfloor 2^{124}e^{-5/4}(w_l/(32m_l\mathsf{c}))^{1/256} \rfloor`$, so that a try is kept with chance 1/32 in each shell. [latent.rs](../code/glaze/shared/src/latent.rs) lists these values. Further $`\mathrm{EXP}_k = \lfloor 2^{120}/k! \rfloor`$ for $`k \le 28`$, $`\mathrm{KEEP}_k = \lfloor 2^{80}e^{-7/8 - 1/2048}/k! \rfloor`$ for $`k \le 21`$, $`\mathrm{UP}_0 = 0`$ and $`\mathrm{UP}_k = \lfloor 2^{80}\delta^k/(k! \cdot (e^\delta - 1)) \rfloor`$ for $`1 \le k \le 8`$.

The code reads the bytes for Sample and for the rounding from four streams each, Stream(sample; seed, $`c`$, $`x`$) and Stream(round; seed, $`c`$, $`x`$) for $`c = 0, \dots, 3`$, where seed ‖ $`x`$ are 64 new bytes from the draws of the step at each call. Steer is [Glaze's](glaze.md#8-steering), with $`T'`$ for $`T`$. Its test admits $`c`$ if the squares of the coefficients 1 to 127 of $`cc^\ast`$ sum to at most 1,001.

## 8. The relation and its folding

A proof by $`i`$ on the attempt $`(b, k)`$ reads the $`\kappa`$ of the block's turn, the challenge $`c`$, the shift $`\sigma`$ and matrix $`\tilde{\mathbf{O}}`$ of Twist, and the sent score $`o`$. Put $`e_0 = 1 - \sum_{l \ge 1}e_l`$, $`r = u + \sigma - Mw`$, $`\mathbf{k} = (\kappa c, \tilde\varsigma)`$, $`\beta_l = s_{i,l} - 2t_l`$, $`n = o + \sum_l 2^l\beta_l - 2^{13}w'`$ and $`\mathbf{f} = c^\ast c\kappa`$. Write $`\mathrm{sq}_j`$ for the sum of the squares of the roots for (R<i>j</i>).

- (R1) $`4(8200^2 - \lVert\mathbf{a}\rVert^2) + 1 = \mathrm{sq}_1`$. (R3) $`4r(\sum_l e_l(Mp_l - 1) - r) + 1 = \mathrm{sq}_3`$. (R4) $`4\tilde\varrho(\sum_l e_lH_l - \tilde\varrho) + 1 = \mathrm{sq}_4`$.
- (R5) $`4(\tilde{B}^2 - \lVert\mathbf{k}\rVert^2) + 1 = \mathrm{sq}_5`$. (R6) $`4(2\tilde\varsigma - \tilde{B}^2 + \lVert\mathbf{k}\rVert^2) + 1 = \mathrm{sq}_6`$. (R7) $`\psi = \langle\mathbf{k}, \tilde{\mathbf{O}}\mathbf{a}\rangle`$.
- (R8) $`\eta = 2^{63}n + \mathrm{half} + \tilde\varrho\psi`$. (R9) $`\Theta^2 - \eta^2 = y'^2 + y''^2 + z`$. (R2) $`e_l^2 = e_l`$ for $`0 \le l \le 15`$, with the derived $`e_0`$; the wrap $`w`$ has no equation of its own. (R10) $`\beta_l^2 = \beta_l`$ for $`l \le 12`$.

```text
Scan(n, b, J):   s = isqrt(n);   for j = 0 .. J - 1:   y = max(s - j, 0);   m = n - y^2;   (u, v) = (0, isqrt(m))
                     at least isqrt(2 (j + 1) 2^(b / 2)) + 1 times:   with e = u^2 + v^2 - m,  u = u + 1 if e < 0,  v = v - 1 if e > 0
                 return (y, u, v) of the first j that ends with u^2 + v^2 = m
Four(n):   y = isqrt(n) with its low bit cleared;   return y and Scan(n - y^2, 34, 98)
Rest(x):   y' = isqrt(x);   y'' = isqrt(x - y'^2);   return y', y'' and x - y'^2 - y''^2

Entries:
 1  w = (u + sigma) >> 32;   e_l' = 1 at l' = l, else 0;   radius = (rad + 2^99) >> 100;   room = Bt^2 - |kc|^2;   pad = isqrt(room)
 2  psi by (R7);   eta by (R8);   t_l = s_(i,l) >> 1;   w' = (o + rho_i - n) >> 13;   x1 = 8200^2 - |a|^2
 3  (E) 0 <= x1 < 2^18 and |eta| <= Theta, and each other equation holds on the values below
 4  (R1) Scan(4 x1 + 1, 20, 32);   (R3) Four(4 r (M p_l - 1 - r) + 1);   (R4) Scan(4 radius (H_l - radius) + 1, 34, 34)
    (R5) Scan(4 (room - pad^2) + 1, 24, 43);   (R6) Scan(4 (2 pad - room + pad^2) + 1, 24, 43);   (R9) Rest(Theta^2 - eta^2)
```

**The claim.** Let name = pid ‖ $`b`$ ‖ $`i`$ ‖ ct ‖ $`k`$ ‖ $`\tilde{c}`$. The stream H(fold; the byte 0, name, $`o`$, the 311 masked entries as signed integers of 16 bytes each) gives the digest $`h_0`$ and then 37 weights by fe: $`\gamma_1, \gamma_3, \dots, \gamma_9`$ for (R1) and (R3) to (R9), $`\gamma'_0, \dots, \gamma'_{15}`$ and $`\gamma''_0, \dots, \gamma''_{12}`$. The vectors $`X`$ and $`Y`$ have the 437 positions of Table 8 and zeros up to 512, and

```math
\begin{aligned}
Z = {} & \gamma_1(4 \cdot 8200^2 + 1) - \gamma_3 - \gamma_4 + \gamma_5(4\tilde{B}^2 + 1) + \gamma_6(4\tilde{B}^2 - 8\tilde\varsigma - 1) + \gamma_7\psi \\
& + \gamma_8(\eta - 2^{63}n - \mathrm{half}) + \gamma_9(\Theta^2 - z) + \textstyle\sum_l\gamma'_le_l + \sum_l\gamma''_l\beta_l .
\end{aligned}
```

**Table 8.** The positions of $`X`$ and $`Y`$. Each is affine in shared values, so a prover reads values and a checker reads its points.

| Positions | $`X`$ | $`Y`$ |
|-|-|-|
| 257 | $`\mathbf{a}`$ | $`4\gamma_1\mathbf{a} + \gamma_7\tilde{\mathbf{O}}^\top\mathbf{k}`$ |
| 128; 1 | $`\kappa_0, \dots, \kappa_{127}`$; $`\tilde\varsigma`$ | $`4(\gamma_5 + \gamma_6)`$ times each of $`f_0, 2f_1, \dots, 2f_{127}, \tilde\varsigma`$ |
| 3; 4; 3; 3; 3 | the roots for (R1), (R3), (R4), (R5), (R6) | the same, times $`\gamma_1`$; $`-\gamma_3`$; $`-\gamma_4`$; $`\gamma_5`$; $`-\gamma_6`$ |
| 3 | $`\eta`$, $`y'`$, $`y''`$ | the same, times $`\gamma_9`$ |
| 16; 13 | $`e_l`$; $`\beta_l`$ | $`\gamma'_le_l`$; $`\gamma''_l\beta_l`$ |
| 1; 1; 1 | $`r`$; $`\tilde\varrho`$; $`\mu_{18}`$ | $`4\gamma_3(\sum_le_l(Mp_l - 1) - r)`$; $`4\gamma_4(\sum_le_lH_l - \tilde\varrho) + \gamma_8\psi`$; 0 |

```text
Fold (the prover):   for l = 0 .. 8, with X0, X1 and Y0, Y1 the lower and upper halves:
 1  F_2l = <X0, Y0> - mu_2l;   F_(2l+1) = <2 X1 - X0, 2 Y1 - Y0> - mu_(2l+1)
 2  h_(l+1), then s_l by fe, from H(fold; the byte l + 1, h_l, F_2l, F_(2l+1));   X = X0 + s_l (X1 - X0);   Y likewise
 3  at the end F_18 = X

Point (a checker, on its points of X, Y, Z and mu):   for l = 0 .. 8, with s = s_l as in Fold:
 1  G0 = F_2l + mu_2l;   G2 = F_(2l+1) + mu_(2l+1);   Z = (s - 1)(s - 2) G0 / 2 - s (s - 2)(Z - G0) + s (s - 1) G2 / 2
 2  X and Y fold as in Fold
 3  at the end gamma = fe of H(fold; the byte 10, h_9, F_18);   return gamma (X - F_18) + F_18 Y - Z
```

## 9. The session

A pool passes through its steps once and in order. A block passes through Rooted, Committed, Bound, Scored and Proved at an active signer, and through Idle and Approved at an idle one. A step of the pool that fails or comes out of turn ends the pool. A step of a block reads the number $`b`$ and refuses it unless the pool is ready and has this block; it then takes the block's state (Reveal first tests (C14), with no change of state). A refusal of the number or by (C14) changes nothing. If the step fails after that, or if the state is not the one that it needs, the block is used up. A step that fails sends nothing. Each length is exact.

**Table 9.** Messages, with lengths in bytes. $`\kappa`$ takes $`16(14 + \text{extra})`$, and a proof takes $`\pi = 32 + 64\lceil\log_2K\rceil + \lceil(2{,}843 + 311\,\text{extra})/8\rceil + 608`$. Lists follow places, or slots where they concern active signers.

| Step | Coordinator to signer | Signer to coordinator |
|-|-|-|
| Name | $`S`$, count of blocks, $`K`$ ($`2T + 4`$) | a hash of fresh bytes (32) |
| Coins | the list ($`32T`$), then the engine's replies | the engine's messages |
| Roots | the reply to Verdict (32) | masked $`\kappa`$ for each own turn, then a root for each own block (64 each) |
| Toss | the messages of Roots of the other signers | point of $`\tau`$ (32) |
| Ready | $`f + 1`$ coefficients, lowest first (32 each) | none |
| Commit | $`b`$ (2) | cm, padded cells ($`64 + 1{,}920K`$) |
| Reveal | $`b`$, all cm ($`2 + 64T'`$), then the padded sum ($`1{,}920K`$) or, to an idle signer, its digest (64) | sd (48), or a gate for each keeper ($`32(f + 1)`$) |
| Score | $`b`$, all sd ($`2 + 48T'`$) | scores ($`2K`$) |
| Prove | $`b`$, $`k`$, the scores of $`k`$ ($`4 + 2T'`$) | salt, path, masked entries, folding ($`\pi`$) |
| Answer | $`b`$, $`k`$, $`\tilde{c}`$, the scores ($`52 + 2T'`$), the proofs of all active signers but this one | a part for each keeper ($`32(f + 1)`$), and a response (3,680) if active |

```text
pid  = H(pool; kid, request of Name, list)          lst = H(list; pid, the message of Roots of place 0, ..., of place T - 1)
tr   = H(turn; lst, digest of the engine, all d in 2 bytes each, the coefficients)
leaf = H(leaf; pid || b || i, k, salt, the 258 masked entries as signed integers of 16 bytes each)
node = H(node; pid || b || i, its position in 4 bytes, left child, right child)
       The root has position 1, position p has the children 2p and 2p + 1, leaf k has position 2^depth + k for depth = ceil(log2 K),
       leaf positions from 2^depth + K on hold 64 zero bytes, and each inner position is a node.
       A path lists the siblings from the leaf up. At K = 1 the leaf is the root.
cm, pad = the first 64 bytes of H(commit; pid || b || i, sd), then 1,536 K values of 10 bits, read as pack(10) writes them
sum  = H(sum; pid, b, padded sum)                   ct  = H(content; tr, b, mu, all cm, sum)
cover = 48 bytes of H(cover; ct, j, i, gate)        lock = Vec(H(lock; vw, i, xi_i))
vw, then one weight for each slot by fe, from H(view; ct, k || ctilde || scores, the proof of slot 0, ..., of slot T' - 1)
In these names, in Twist and in the name of a proof, i and j are the numbers of parties, never places or slots.
```

```text
Name      (C1) S is the set for which the signer has loaded its key, the pool has 1 to 2^16 attempts,
               and the count of blocks and K lie within the caller's two bounds
 1  send the first 32 bytes of H(fresh; 64 fresh bytes)
Coins     (C2) the own 32 bytes stand at the own place
 2  form pid;   run the engine (section 6) until Verdict is sent
Roots     (N1) and (N3) of section 6 hold for the reply to Verdict
 3  for each own turn: mask kappa;   (C3) it fits
 4  for each own block, take its seed;   on Draw(4, seed), for each attempt run Fix, take a salt of 32 bytes,
    and hash the leaf, with no test of its fit;   build the tree
Toss      (C4) each message has its length and encoding
 5  put the own message at its place;   form lst;   take the points of each kappa;   send the point of tau
Ready     (C5) there are exactly f + 1 coefficients, each below P, and the polynomial passes through the own point
 6  form tr;   the pool is ready
Commit
 7  take the values of Fix and the salts as kept, or draw them again from the seed of the block;   sd = 48 bytes of the draws of Commit;
    for each attempt run Twist, Latent and Nonce
 8  send cm and pack(10) of (cells + pad) mod 1,024, by attempt, polynomial and coefficient
Reveal, on an approval: did, kid, signer set, party, context string and message
          (C14) the approval names the did at the head of the key's record, the kid, the set and the party of this pool.  A failure here changes nothing.
          (C6) the context string has at most 255 bytes, and at an active signer the own cm stands at the own slot
 9  mu = that of pure ML-DSA, from tr_pk, context string and message;   an active signer hashes the padded sum itself;   form ct
10  idle j: send the gate for each keeper.   Active i: send sd, and as a keeper xor the cover of each idle j
Score     (C7) each sd of the request, the own one too, opens its cm
11  x_k = (padded sum - all pads) mod 1,024;   pick_k = Steer(mu, x_k);   k is void if it has no pick or the own rotation is void
12  send o = (Score(c) - rho_i) mod 2^13 for each attempt, and 0 for a void one
Prove     (C8) k < K is not void, the own o stands at the own slot, and (d + the sum of the scores) mod 2^13 lies in the window
13  run Twist again, Matrix and Entries;   (C9) test (E) of Entries holds;   mask the later entries;   (C10) all 311 masked entries fit
14  send the salt, the path, the masked entries and Fold
Answer    an active signer first puts its own proof at its slot
          (C11) k < K, each proof has its length and encoding, and the sum lies in the window
          (C12) at an active signer k, ctilde and the own score are those of its proof
          (C13) for each slot the leaf and path give the root of Toss, and the rotation of Twist is not void
15  c = SampleInBall(ctilde);   form vw and the weights
16  Delta = the sum over the slots of weight times Point
17  for each keeper:  part = L_j (xi(j) + lambda(j) Delta) + the pad of each higher place - the pad of each lower place
18  active:  z = y_1 + c share + Vec of the mask with each active signer at a higher place - those at a lower place (+ lock, if a keeper);
    send the parts, then pack(23) of z mod q.   The block is used up.
```

**The coordinator** relays as Table 9 says. It adds the padded cells modulo 1,024, and takes the coefficients from the points of the first $`f + 1`$ places. It removes the covers, steers, and calls, by any rule, an attempt that has a pick and whose sum lies in the window. If none does, if a signer refuses, or if Combine gives nothing, it takes the next block. It takes one list of names for a pool, and forms no request on a block of another pool.

```text
Combine:   xi_i = the sum of the T parts for keeper i;   z = the offset of the pick + the sum of the responses - all locks - c fr_1 2^-10 mod q, centred
           then steps 1 (from r on) to 3 of Glaze's Combine
```

After a false score the sums are not the keys, so the locks stay on and Combine gives nothing.

## 10. What opens, and what the caller must ensure

The time and the memory addresses of a step read no secret, apart from these values, which open:
- each value that a party sends, from the step that sends it, the masked $`\kappa`$ of earlier turns if (C3) fails at a later one, and the digests of the leaves of a block;
- the verdicts (K1) to (K3), (G2) to (G5), (G9), (N3), (C3), (C9) and (C10), in (G5) also that of each draw and the first set and test that fail, in the code's rounding those of [lanes with no place](../proofs/pingo-code-forms.md#2-the-layouts-of-the-code), whether a sampler passes its bound when a long-term key is derived again, whether the signature of key generation ends at an overrun of SampleInBall or with no try accepted, and whether $`\lVert\kappa c\rVert \le \tilde{B}`$ in Score, which the key check ensures;
- in the signature of key generation, the commitment hash of a rejected try and the test that refused it, where hints are tested after the low bits ([the trace](../proofs/signer-tries.md#1-what-time-shows));
- the counts of tries of each loop that draws again, since the value kept does not depend on the count and the rate of a try reads no secret, or Lemma F prices it; with them the places of refused words in the masks of key generation, and of the half-bytes that ExpandS refuses at each derivation of the identity key. At a second draw in line 2 of Score it also opens which of the two triples was met, since these words are dropped and their law reads no secret.

So the sorting in Fix, the shell, each try of the radius, the squares, the bit sums and all products in $`\mathbb{K}`$, $`\mathbb{F}`$ and modulo $`P`$ take fixed steps and read whole tables. They rest on a processor that multiplies words of 64 bits in a time that reads no operand. Twist, Matrix, Steer and the weights $`\phi_U(j)`$ are public and may take any time, but they must agree bit for bit in all builds. A build that takes proposals from floats needs plain IEEE 754 doubles, with no wider registers.

The caller picks the key and the signer set, bounds the count of blocks and the size $`K`$ that it accepts, and gives fresh secret bytes to four calls: 64 to Name, and 32 to each of Roots, Commit and Score. At Reveal its application approves key, signer set, context string and message, and passes this approval with did, kid, set and party number, taken from its own record and never from the pool, the store, the link or a request; did is the digest of the trusted description for whose parties it approves, never a copy from the group. The call refuses an approval for another description, key, set or party. One that is spent on another key lets this key [sign with](../code/experiments/attacks-pingo/variants/keys-approval-kid.out) $`T - 1`$ approvals. The group of another list can name this kid, and approvals for that list then [sign under this key](../code/experiments/attacks-pingo/variants/keys-approval-did.out) with none for it (7 and 6 signatures at 5 of 5 in the plain form and form 3, with either test dropped). (C14) does not tell two groups on one description apart, so a party enters a description [for one group alone](definitions.md#reports-and-committees). The caller closes each block that does not reach the end of Answer, which wipes the block's secrets, and its own choice to close or to refuse reads no secret of a store or pool. Requests are unsigned, two of them start an engine and one out of turn ends a pool. So the caller also bounds the pools in flight, drops those that stall, and takes the messages of a pool from one coordinator that it has authenticated, on a transport that delivers each once. The own seed keeps the draws of Roots, Commit and Score hidden even if their bytes can be guessed; Name has no such guard. Its bytes are never kept, and a lost pool starts again on new ones. A signer may take its points of the leaf masks of a block before the message, and this changes no byte. A pool lives in memory, and it is never copied, stored or resumed.

A refusal of memory is no guard. Memory must cover, for each pool in flight, the larger of the engine's peak and all that the pool and its blocks can keep, and beside it what one call on a block needs while it runs. A bound on the blocks that are committed and not closed lowers only what these keep. In the code the engine peaks at most 27, 36 and 41 kB an attempt above 0.14, 0.21 and 0.34 MB at 5, 13 and 17 signers (measured 26.9, 35.8 and 40.1 kB above 0.135, 0.206 and 0.333 MB).<sup>[measured](../code/glaze/shared/examples/memory.rs)</sup> From Toss on, a pool keeps its points of $`\kappa`$, 4.1 to 4.2 kB for each active signer of each turn that it uses (0.26 MB at 9 of 13 with seven active), and this counts with what its blocks keep. A block keeps 13 to 14 kB (up to 14.5 kB in form 3), with the roots of all signers and its place in the pool, and, for its tree, 128 to 256 bytes an attempt from Roots on; 15.6 to 16.0 kB more for each committed attempt, which needs no approval, 17.5 to 19.2 kB in its place from Reveal on, and 23.9 to 24.5 kB once it is scored; 8.3 kB more (8.8 kB in form 3) for each other active signer if its points are taken ahead; and 0.297 to 0.304 MB for the state of its proof from Prove to Answer or close. While it runs, a call on a block needs up to 1.4 MB and 8.3 kB an attempt of this block, above the larger of what the block keeps before and after it.<sup>[measured](../code/glaze/shared/runs/memory.txt) on blocks of 1 to 513 attempts</sup> These figures are heap bytes: memory must also cover the allocator's overhead, the stack, the key and the requests. The host's rule on swap and core files holds for signing too.

The store stays secret and unchanged, and any number of processes may read it. Each of them, also under a new bd (section 13), runs a build that forms roots, pieces, noises, shares and rests from the seeds as the run did and makes no test in Shape that the run did not make: a refusal at a load would reveal a verdict under a live key, no test compares these values with those of the run, and a second noise on one group reveals more of the pieces.<sup>[measured](../code/experiments/attacks-pingo/tests/keys_stores.rs)</sup> The tag of (G9) has no key apart from the store, so anyone can write a store that loads under the true kid and certificate.<sup>[measured](../code/experiments/attacks-pingo/tests/keys_stores.rs)</sup> Such a store reveals nothing, and its pools end at Roots with no name at each honest signer on a true store. So a party takes a store only from its own run of key generation.

In key generation the caller gives the lasting seed and, for each run, 64 fresh secret bytes that never repeat under one lasting seed (a counter written over a fixed field of them guards this, if no two runs share a value of it over all processes and no restart or restore sets it back). It bounds the runs, writes the string of step 13 durably before it sends the signature, and keeps it. No string is dropped and no seed is erased on the coordinator's word. A party wipes its own strings of other runs on this description, and erases its lasting seed, only after its own Load of the kid that the group names has passed. This group is that of the did at the head of the record, the kid comes on the channel of this description, Load gets the trusted description of this did and never one found by kid, and wipe and erasure take strings and seed of this did alone. Otherwise the group of another list can name a second certified kid of this description, and a host on both lists then wipes the string of the key in use.<sup>[measured](../proofs/second-committees.md#13-what-dropped-rules-give-away) in a toy</sup> A party files the string under kid and its own number, which the head gives, so that a host of two parties keeps both, and a retry writes a new file, since a coordinator can hold a certificate back and a string that is written over loses this party's share of a certified key.<sup>[measured](../code/experiments/attacks-pingo/tests/keys_strings.rs)</sup> A run that fails or stalls can hold seeds of a certified key, so it is wiped and never logged or opened, and all runs in flight are wiped when the lasting seed is erased. The string of step 13 is no part of the run, and it stays while its certificate may still come. Several runs can certify several keys. So the caller gives Load the kid and the number under which it filed the string, never read again from the string, and Load refuses a string of another key or party. A Load counts as the party's own, for its word, its wipes and its erasure, only if this kid is the one that the group uses, or that the party's word will name, and this number is that of the party that loads. The group names one kid for a description and never a second, by a record that is never restored, since a late or repeated word on the first would wipe the strings of the second.<sup>[computed](../code/calc/variants/shared_keys_toy.py)</sup> A verifier takes the named kid from the group, on the channel of the description, and refuses a record that hashes to another, since another certified record on did can hold a planted key (limit 2).<sup>[measured](../code/experiments/attacks-pingo/tests/keys_repeats.rs)</sup> Record and certificate are public: a party hands them to anyone, a verifier takes both from anyone, and Load takes the certificate from anyone and the record from the party's own string. The group names a kid only once each party has said itself, under this kid, that it has loaded it. Strings of other runs stay as secret as the store until they are wiped.

A lasting seed serves one description and nothing else. The host gives its first run the did of the description that it trusts, and writes this did durably beside the seed once round 1 has passed its tests and before the run sends. It never writes another (a restore to a state before this write voids the test), sends nothing of a run on another did, and gives the written did to each later run, which refuses each other description in (G1). A seed that has served a run and has no did beside it serves no further run. Signing does not read the seed, yet the seed with a recording of round 1 gives the seeds dealt to its party.<sup>[measured](../code/experiments/attacks-pingo/tests/keys_strings.rs)</sup> So a party should erase it once its own Load of the named kid has passed, and a later run then needs new keys and a new description. Whoever can write to a store of secrets counts as corrupting its party, since a false store can load and blind writes with loads read it,<sup>[measured](../code/experiments/attacks-pingo/tests/keys_stores.rs)</sup> [also under a tag](definitions.md). So nobody else writes it.

**Limits,** beside those of [the proof](../proofs/pingo.md#8-rules-attacks-and-limits) and of [key generation](../proofs/pingo-keys.md#7-rules-and-limits).
1. The stores of any $`f + 1`$ signers of a recorded pool reveal its coins and masks at any later time, and with them its scores, each $`\kappa`$ and the entries of each proof.<sup>[measured](../code/experiments/attacks-pingo/tests/regress_stores.rs)</sup> The stores of $`T'`$ parties give the key, and a ramp gives way earlier: by linear algebra any 12 suffice at 13 of 19 and any 15 at 17 of 25, on all keys but a fraction $`2.3 \cdot 10^{-3}`$ and $`9.5 \cdot 10^{-5}`$.<sup>[proof](../proofs/rime-wider-stores.md#3-the-rows), [measured](../code/experiments/attacks-pingo/tests/keys_stores.rs)</sup> Nothing is claimed above $`f`$. One corrupt party can spoil a key unseen at its birth, or keep a veto that test signatures do not reveal.<sup>[measured](../code/experiments/attacks-pingo/tests/keys_limits.rs)</sup> Nothing here repairs or moves a store. Under adaptive corruption the plain form has only [the bound by a guess of the corrupt set](../proofs/pingo-adaptive.md#2-the-game), 20.8 bits at 17 of 25, which [form 3](#late-binding-form-3) removes.
2. Copies and repeated bytes lie outside the model of the plain form: bytes that repeat at Name or in key generation, a copied pool and a copied run. If all honest runs repeat their bytes or answer round 4 twice, one corrupt party plants a key of its own,<sup>[measured](../code/experiments/attacks-pingo/tests/keys_repeats.rs)</sup> and a repeat at one party can show verdicts of the key check under a certified key.<sup>[measured](../code/experiments/attacks-pingo/tests/keys_verdicts.rs)</sup> Any party can end a run after it sees the key, and nothing counts the runs.<sup>[measured](../code/experiments/attacks-pingo/tests/keys_repeats.rs)</sup> Two answers on one nonce give a share away. A copy made after Commit scores and proves again with no co-signer, and so gives each of its rests away over some thousands of signatures.<sup>[measured](../code/experiments/attacks-pingo/tests/plain_copies.rs)</sup> Beside $`f`$ cheaters this is [the key](../security/randomness-joint-test.md#pingo) after at most $`2^{18}`$ to $`2^{20}`$ signatures on rows with $`T' = f + 1`$, by least squares and rounding. At 5 of 5 on ramp keys, scores on other contents with a solve for the least certain coefficients gave a forgery after 98,000 releases ($`2^{16.6}`$) on 3 of 4 keys and after 195,000 on 4 of 4.<sup>[measured](../code/calc/security/randomness-pingo-copy.py)</sup> A repeat at Name alone does the same in blocks where no gate of an honest idle signer stops it, which on these rows takes about $`2^{28}`$ signatures.<sup>[measured](../code/experiments/attacks-pingo/tests/plain_copies.rs)</sup> The own seed does not guard Name, so a host whose source can repeat writes over a fixed field of 16 of the 64 bytes, once, a number that no two calls on one store share, over all processes, and that no restart or restore sets back. Where several stores read one source, the number also differs between them. Of a sound source 48 bytes stay, and a guess of them costs $`Q_h2^{-384}`$ for each store. A number that is added does not serve, since a chosen source cancels it, and neither does a bare clock, which repeats within a tick. This mends a source that repeats secret bytes. The proofs for this form let the bytes of Roots, Commit and Score be known or chosen ([classical](../proofs/pingo.md#games-1-to-3-one-key-ideal-streams-and-coins), [quantum](../proofs/pingo-counts.md#1-the-model-and-the-theorems)), and ask that those of Name and of key generation be uniform and unseen, apart from such a number. [The bound form](#13-the-bound-form) of section 13 tolerates copies and repeats beside one good party.
3. All $`T`$ signers must answer in each round of theirs, and a failed test names nobody.
4. The relation ends near 19 signers, where its terms come close to $`P`$, and the rows end at 17. No test shows an error in Shape or Nonce,<sup>[measured](../code/experiments/attacks-pingo/tests/regress_faults.rs) for the rest, inv and phi</sup> so a build that keeps derived values between starts (roots, pieces, noises, estimates, shares, rests, $`\kappa`$, inv and phi are nine kinds, and any other value takes a kind of its own) tests before each use the tag Hk(kept; kid, $`i`$, Root($`\lbrace i\rbrace`$), bd in the forms of section 13, a byte for their kind, their group or active set, the values; 32). The code keeps none. No test shows a fault in the seeds or in these values while a loaded key holds them in memory, and in the plain form too such a party counts as corrupt (limit 3 of section 13).
5. To load a new signer set a party expands all its pieces again, which took 0.04 s at 7 of 10, 3 s at 13 of 19 and about two minutes at 17 of 25 on one thread.<sup>[measured](../code/glaze/shared/examples/keys.rs)</sup>

## 11. Where this form departs from the proof

**Table 10.** Each departure, and what covers it.

| In the proof | Here | What covers it |
|-|-|-|
| four kinds of key | ramp keys only | the others are not built |
| a certified key, checked on all sets | most tests deal a key and check it on one signer set, and some tests deal the coins | no theorem covers such a key or such coins; the paper theorem has no dealer, and the bound in Lean takes a dealt key, drawn exactly and checked on all sets, beside ideal seeds and the engine for coins |
| lasting keys and fresh values of key generation are uniform and independent | they are hashed from a lasting seed of 64 bytes and from 64 fresh bytes, under the labels enrol-identity, enrol-kem, run and draw, where sd also reads Root($`\lbrace i\rbrace`$) and the hedge kid | [the paragraph on values from one seed](../proofs/pingo-keys.md#3-the-model-and-the-lemma), and [step 0](../proofs/pingo-quantum.md#paid-once-for-all-keys) for quantum queries |
| the rules of the bound form leave four choices | section 13 takes bd through the label build, sd through the label state, 32 bytes of the coordinator in the request of Name, and score and verdict in the seal; (G10) is rule 6 | [rules 1, 3, 5 and 6](../proofs/resets-glaze.md#11-seven-rules) and the sentence before rule 4 allow each, and [section 4](../proofs/glaze-bound-late.md#4-forms-in-bytes) of the proof for form 3 prices the label build |
| rule A4 tests the $`T - 1`$ tags one by one, and line 2 of Latent keeps a try with chance 1/32 | in form 3 Echo tests their exclusive or, and Radii drops the $`s_l`$ low bits of the coin | [section 1](../proofs/glaze-bound-late.md#1-three-forms) and [section 4](../proofs/glaze-bound-late.md#4-forms-in-bytes) of the proof for form 3 |
| Shape first tests $`2^{62}`$ and $`2^{110}`$ | (K1) and (K2), which are narrower | [the paragraph on narrower words](../proofs/pingo-fixed.md#3-the-programs) and [Lemma 4 (c)](../proofs/pingo-code-forms.md#3-the-same-integers) on the code's forms |
| up to $`2^{16}`$ attempts, in blocks of any sizes | one size $`K`$, each count below $`2^{16}`$, and the caller's bounds | fewer layouts |
| the lists of Toss and Answer hold the signer's own entries | its own $`\kappa`$, roots and proof are not sent back, and it puts its copies in | the rule on own copies in [section 3 of the proof](../proofs/pingo.md#3-the-protocol) |
| Reveal carries context string and message | the caller passes them | each signer forms $`\mu`$ itself |
| a party writes the first did that passes (V1) to its disk and refuses another | the host writes it and gives it to each run, and (G1) refuses another | the duty of section 10 on the lasting seed; where a restore voids it, [the proof for several descriptions](../proofs/second-committees.md#pingo) covers the plain form, if a party that loses a part of its store, or its caller's note on did, kid and number, counts as corrupt, and [a second proof](../proofs/second-committees-pingo-glaze.md#the-game-of-lists) covers all three forms, also on earlier disks and lost notes, if the seed serves these forms alone, a process loads whole strings, and the caller takes kid from a note on did and number that it wrote after its own Load of this kid under this did, or the approval names did and (C14) tests it |
| a keeper takes its own sd from the request | each active signer does | a further test |
| an approval is for one party, key and signer set | (C14) tests that it names the did, the kid, the set and the party of the pool | a further test, whose failure uses nothing up |
| Entries refuses on two tests | it also tests each other equation, and Score tests $`\lVert\kappa c\rVert`$ | [the paragraph on other forms](../proofs/pingo-fixed.md#3-the-programs) and [Lemma 4 (d)](../proofs/pingo-code-forms.md#3-the-same-integers) on the code's forms |
| Scan, Table and the order of tries | more steps for a try, half the table by symmetry, four tries side by side | [Lemmas 1, 3 and 4](../proofs/pingo-code-forms.md#1-layouts) on the code's forms |
| the integer programs of Twist and Matrix | floats, on public values alone, propose a value where their error cannot change it | [Theorem 5](../proofs/pingo-code-forms.md#5-twist-and-matrix-in-doubles) on the code's forms, a proof for IEEE 754 doubles with no wider registers, and tests of equal bits |
| a stream for each kind of value in the engine | coin-draw and coin-blind | [the paragraph under Table 1](../proofs/pingo-coin.md#2-bits-on-points) of the proof for the engine |
| a process that loads a key shows no test | it refuses a signer set if a draw or the key check fails | the test passes, since (G5) passed on the same seeds and salt (Game 2) |
| the adversary sees replies only | time may show the values that section 10 opens | [the paragraph on counts that show](../proofs/pingo-fixed.md#5-what-must-run-in-constant-time) with Table 5 there, and [all theorems hold with these values in view](../proofs/pingo-counts.md#1-the-model-and-the-theorems); in key generation limit 7 on keys, and [the theorem on rejected tries](../proofs/signer-tries.md#2-the-theorem) |
| cSHAKE256 and SHAKE256 | four streams at a time, by a second program for Keccak | a refinement proof ([Streams](../lean/ties/Refine/Pingo/Statement/Seeds.lean)) and tests of equal output |
| a pool keeps the masked $`\kappa`$ | it keeps their points, and may take points of leaf masks ahead | functions of values that the signer holds |
| SampleInBall and ExpandA read as far as it takes | they stop after 256 bytes and after 336 candidates for an entry, and the step goes on | [the paragraph on bounded samplers](../proofs/pingo-code-forms.md#1-layouts), at $`Q_h2^{-424}`$ for classical queries |

## 12. Test vectors

[runs.txt](../code/glaze/shared/vectors/runs.txt) pins four whole runs, which [tests/vectors.rs](../code/glaze/shared/tests/vectors.rs) replays. Each has a key, a pool on the engine and a signature, with kid, pid, lst, tr, ct, vw and the digests of all messages. The first key is generated, and the others are dealt. The pools of these runs, and of those in section 13, have six blocks of five attempts.

[engine.txt](../code/glaze/shared/vectors/engine.txt) pins two wider pools of the engine on listed seeds, with the masks of Score in their last attempts. These pools reach the second byte of a block's number and read 600 bytes of the stream bit. An engine that takes other masks there than Score does still passes and signs, with the window passing at random: 104 of 400 attempts pass, 64 of them with a true total outside the window, and 7 of 10 blocks sign such an attempt.<sup>[measured](../code/experiments/attacks-pingo/variants/other-masks.toml)</sup>

[far.txt](../code/glaze/shared/vectors/far.txt) pins whole runs in the three forms that sign on blocks past 255 and call an attempt past 255.

The whole runs also fix the order in which the code reads its private draws. This file leaves that order free, as long as each try and each value (salts, sd and seeds among them) reads bytes that no other reads, at a place that follows only from the inputs of its step and from its earlier reads, never from the bytes of a salt, sd, a seed or a string for Sample or the rounding, and in the streams of Roots from no input ([rule (L2)](../proofs/pingo-code-forms.md#1-layouts), which the code keeps). A draw of Sample counts as one value, and a second read of Draw(4) gives the same values again.

A second program, [runs.py](../code/glaze/shared/reference/runs.py), is written from sections 3, 4, 9 and 13. It takes sections 2 and 5 to 8, Shape, the key check, the toss and Combine from [the program for helpers](../code/glaze/helped/reference). It forms all 147 lines of runs.txt, far.txt and the three files of section 13. It plays honest runs only, generates or deals each key as the tests do, and reads its private draws in the order of the code. The program for helpers forms engine.txt.

[shape.txt](../code/glaze/shared/vectors/shape.txt) holds values of Shape and of the centres. [latent.txt](../code/glaze/shared/vectors/latent.txt) holds the constants of the shells and values of Fix, Latent, the rounding and Score. [bound-keys.txt](../code/glaze/shared/vectors/bound-keys.txt) pins key generation in the forms of section 13. Unit tests whose names begin with vector pin $`\tilde{B}`$, half, $`\Theta`$ and the factor in line 3 of Shape on each row, and also the squares, the claim and the matrix. A test of this name in tests/vectors.rs holds all numbers of Tables 1 and 2.

## 13. The bound form

The form of sections 4 to 9, the *plain form*, gives its key away to copied processes and repeated bytes (limit 2). The *bound form* tolerates them as long as one party is good.

The draws of Roots and Score follow from the own seed, the pool's name and the view, and cm binds those of Commit. So copies on one content send equal bytes. A nonce, a score, a proof or an opening is shown only after short values from all other parties have arrived, and so only on the view of a party that is never copied. The rules are the seven of [its proof](../proofs/resets-glaze.md#11-seven-rules), and they add no round. This section lists what changes; all else stands as printed.

The first byte of the description names the form, so a key serves one form. The byte 2 names the bound form, and the byte 3 the bound form with [late binding](#late-binding-form-3). This first byte is the field that section 4 calls the version. So [a change of a function](definitions.md#builds-and-counts) takes new keys. For each form that it reaches, it also takes a byte of its own that no form under the labels of this file has taken (the forms with helpers take 4 and 5, and proofs of further forms take 16, 32 to 35, 64 and 87). No step that computes the changed function runs on a description or a key under an old byte.

Form 3 is the default for a new key. The plain form remains, since it alone has a model and a bound in Lean.

Each party names its build and platform by a digest bd of 32 bytes, which its host gives to key generation and to Load. Two builds that can compute a step differently have two digests.

### Keys

The first byte of the description names the form, and all else in it is as in section 4. did hashes this byte, so a record and its seeds serve one form. A process takes no step of the plain form on a key of this one (the code's feature for other crates leaves this to its caller). Key generation runs the steps of section 4 with the changes below, where lists follow the parties $`j`$ other than $`i`$ in order.

```text
Round 1   (G0) as in section 4, but that the first byte is 2 or 3
          bytes = Hk(build; lasting seed, bd, the 64 fresh bytes) takes the place of the fresh bytes in run
 5  par_i = Hk(parcels; sid, i, the parts ct_ji || box_ji || tag_ji that i got)
    send coin xor Hk(veil; the byte 0, sid, i, par_i, the values same_ji that (G4) will expect), and same_ij to j
Round 3   (G5) does not run.  In step 7 a party draws the pieces that it deals and no other, and a failed draw counts as zero
 9  sd_i = Hk(draw; run, 3, Hk(state; Root({i}), op_i)), so that no fault in forming op_i puts two values under one pad
10  form lst as in step 11;   gate_ij = Hk(gate; lst, i, j, Root({i, j}); 32)
    send sd_i xor Hk(veil; the byte 1, lst, i, the values gate_ji that i computes for all j), and gate_ij for each j
Round 5   the reply holds all sd, then 32 bytes for i;   (G10) these are the xor of the values gate_ji of step 10
          then (G7), then (G5), then steps 11 to 13
Load      also takes bd, which Name reads
```

The coordinator computes sid, par and lst from what it relayed. It takes each veil off with the values that the others sent toward the veil's owner, so the replies to rounds 2 and 4 list coins and sd as in section 4. It passes each same on, and of the gates toward a party it passes on only their xor.

A party reads its own coin in (G3) and its own sd in (G7) from the reply, never from a copy that it kept. A false same or gate leaves the veil on, so all parties refuse and nobody is identified. The test (G10) has no early exit. By it, a party signs only on a list on which a process of each other honest party has sent round 4.

The message of round 4 grows by $`32(N - 1)`$ bytes and its reply by 32, and no other length changes. The time of round 3 shows no failed draw. No other piece, no noise and no rest is computed before (G7) has passed, so in this form the memory of the key check is needed in round 5.

The duties of section 10 on key generation stand, with three changes:
- Two builds or platforms of one party must have two values bd, even if they differ only in a compiler or its flags, since copies of a run are harmless only while they compute alike.
- The verdict (G10) opens, and the verdict (G5) opens in round 5 only.
- Coin and sd stay secret until their veils come off.

In the bound form, unlike the plain form, a run that is copied, resumed or started on old bytes does not break the key while one honest party is not hit: no second run, in the same process or another, ever holds its value cm, under any name.<sup>[proof](../proofs/resets-glaze.md#13-proof-key-generation)</sup> Such runs still raise the count $`R`$ of the bound. If all honest holders of a corrupt dealer's seed are hit, the dealer can pick that seed after the salt has shown,<sup>[measured](../code/experiments/attacks-pingo/tests/keys_repeats.rs)</sup> so the printed rates at which keys pass the check no longer hold. If all honest parties are hit, one corrupt party still plants a key of its own, and a dealer reads verdicts of the key check, also on a key in use.<sup>[measured](../code/experiments/attacks-pingo/tests/keys_verdicts.rs)</sup> Copies after round 1 suffice to show all coins on another name, and a cheater then picks matrix and salt among its hash calls.<sup>[measured](../code/experiments/attacks-pingo/tests/keys_repeats.rs)</sup>

Copies bring two more duties, and the theorem covers neither.

The first concerns old strings. A dealer that repeats its bytes deals the same seeds under another name sid. So each string of step 13 on a description must be kept as secret as the live store until it is wiped, including a string of a retired key or one with no certificate. Where $`T' = f + 1`$, one such string of an honest party can give $`f`$ cheaters the seed that they lack.<sup>[measured](../code/experiments/attacks-pingo/tests/keys_strings.rs)</sup>

The second concerns the word that a key is loaded. A copy can write the string and sign while its original holds nothing. So a certificate does not show that a share lies on its party's disk, and $`N - T + 1`$ such parties leave no signer set that loads.<sup>[measured](../code/experiments/attacks-pingo/tests/keys_strings.rs)</sup> The key then stays only in $`T'`$ strings that are pooled, or in lasting seeds with the recording of round 1. A group uses a key only once each party has loaded it on the machine that signs.

Each party says so itself, on the channel of the description, in a word that names kid and the party. No word of the coordinator serves, and the signature of step 13 is no such word. A copy can load its own string and speak with each key that it holds. So the word comes from the operator of the machine that signs, under a key that the set-up lists and that no snapshot holds. A later restore of this machine to a state before step 13 loses the string, and the word does not show it.

The group names a kid only once it has all $`N`$ words, so a party that holds its word back ends a run before any string or seed is erased.

A snapshot also keeps the lasting seed after its owner has erased it. It gives the whole store if the bytes of the run are known,<sup>[measured](../code/experiments/attacks-pingo/tests/keys_strings.rs)</sup> and its party is hit if those bytes are supplied again.

### Signing

At a signer only Name and Commit take fresh bytes. Draw($`e`$, $`x`$) takes any string $`x`$ as its last part. The draws of Fix and the salts read Draw(4, the empty string), Commit reads Draw(5, tr ‖ 32 fresh bytes), and Score reads Draw(7, ct). No block has a seed. A block passes through Rooted, Committed, Bound, Scored and Sealed at an active signer, and through Idle, Approved and Passed at an idle one.

**Table 11.** Messages that change, with lengths in bytes. A signer sends gates and passes to $`a`$ slots, those of all active signers but itself, in order: $`a = T' - 1`$ if it is active and $`T'`$ if it is idle.

| Step | Coordinator to signer | Signer to coordinator |
|-|-|-|
| Name | as in Table 9, then 32 fresh bytes, which pid reads with the request | as in Table 9 |
| Ready, in form 3 | as in Table 9 | tags ($`32(T - 1)`$) |
| Echo, in form 3 | the sum of the tags (32) | none |
| Reveal | as in Table 9 | gates ($`32a`$), then the covered sd (48) if active |
| Score | as in Table 9, then the sum of the gates (32) | as in Table 9 |
| Prove, to all $`T`$ | as in Table 9, or $`b`$ and $`k`$ (4) to an idle signer | passes ($`32a`$), then the sealed proof ($`\pi`$) if active |
| Answer | as in Table 9, then the own salt (32) to an active signer | as in Table 9 |

```text
cm, pad = as in section 9, from H(commit; pid || b || i || tr, sd)
gate(j, i) = 32 bytes of Stream(gate; k_ij, {i, j}, ct || j || i),   from any signer j for any active i
pass(j, i) = 32 bytes of Stream(pass; k_ij, {i, j}, ct || k || j || i)
seal(i, v) = pi bytes of H(seal; ct, k, i, o_i in 2 bytes, the byte v, pass(j, i) for the T - 1 other signers j, by places)

Name
 1' send the first 32 bytes of H(fresh; own seed, i, bd, 64 fresh bytes)
Reveal
10' signer j: send gate(j, i) for each active i other than j.   Active i: then send sd xor the covers of all T - 1 other signers
Score     (B1) the last 32 bytes are the xor of gate(j, i) over all other signers j, on the ct that i bound;   then (C7)
Prove     idle: (B2) the block is bound to ct, and k < K.   Active: (C8)
13' signer j: send pass(j, i) for each active i other than j.   An idle signer keeps ct and k
14' active: form the proof of lines 13 and 14 whatever (C9) and (C10) say.   If both hold,
    send the proof xor seal(i, 255), and else seal(i, 0), the seal on zeros.   Keep all but the salt.
Answer    idle: (B3) k is the attempt that it passed
          active: (B4) the leaf on the last 32 bytes as salt, the kept k and the kept masked entries is the leaf of Roots,
          and it sealed a proof.   Then these bytes and the rest of its proof stand at its slot.
          All go on as in section 9, on the request without these bytes.
```

The coordinator removes covers and seals, adds the gates toward each active signer, and passes on no single gate and no pass. If a reply ends in the seal on zeros, it takes the next block. A false gate or pass spoils the reply of another signer and names nobody.

### Late binding (form 3)

Form 3 adds [rules A1, A3 and A4](../proofs/pingo-adaptive.md#4-the-rules) to form 2, whose gates hold rule A2 and whose masked sums are rule A5. With a second honest active signer, the cells of one signer then show nothing of its nonce, and once the toss is open its score moves by three units at most. So the proof under adaptive corruption guesses no corrupt set.

Key generation is that of form 2. Two streams under pair keys are new:
- veil, on pid ‖ $`b`$ ‖ $`k`$;
- echo, on tr ‖ $`j`$ ‖ $`l`$, which gives a *tag* of 32 bytes from the party $`j`$ for the party $`l`$.

```text
Radii:   for l = 0 .. 15:   line 2 of Latent in shell l, until bits(120) >> s_l < h;   rt_l = (rad_l + 2^99) >> 100
         s_0 .. s_15 = 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 0
Veil(k): for each other active signer l, with + if its place is higher and - otherwise:
             +- 1,536 values below q from Stream(veil; k_il, {i, l}, pid || b || k), 3 bytes a try with the top bit cleared, mod q

Roots    4  on Draw(4, the empty string), for each attempt run Fix, then Radii, then take the salt;   the leaf holds the 274 masked entries a, u, rt_0 .. rt_15
Ready    6  form tr, and send the tag for each other signer, by place;   the pool waits
Echo        (E1) the pool waits, and the message has 32 bytes;   (E2) it is the xor of the T - 1 tags toward this signer on its tr
            the pool is ready
Commit   7  draw Fix and all of Radii again, or keep their values;   line 2 of Latent takes rad = rad_l for the shell l of line 1;
            line 5 of Nonce reads image + Veil(k) mod q in place of image, in the test for q - 1 and in the cells
```

Echo is a step of the pool. A pool that waits refuses all steps of a block and changes nothing, and any other step of the pool ends it. The coordinator sends each signer the exclusive or of the tags toward it. A false tag ends the whole pool of its target and identifies nobody, and the coordinator learns of it at the next step. The sum binds the views of the honest signers only, since corrupt ones know their own tags: a signer is ready only if each honest signer of $`S`$ has sent its tag on the same tr.

The radii are fixed before the toss, as direction and $`u`$ are. So all copies on one pid hold the same radii, and only the state on the one complete content opens. The shift $`s_l`$ leaves the distribution of a kept radius as it is and raises the rate of shell $`l`$ to $`2^{s_l}/32`$, with each chance under 0.9,<sup>[computed](../code/calc/variants/pingo_code_forms.py)</sup> so the sixteen radii take 92 tries on average.

A program other than those of section 7 serves in this form only if [Lemma F′](../proofs/pingo-adaptive.md#5-lemmas) also holds for it, since the proof must find coins that fit a result when a signer falls. Lemma F′ holds for the forms of Table 10 (Theorem 2).<sup>[proof](../proofs/pingo-code-forms.md#1-layouts)</sup>

Veils cancel in the sum over the active signers, so steering and Combine do not change. Each veil has a stream of its own, which serves all tries of its nonce.

**Entries and relation.** A proof has 327 entries: $`\mathbf{a}`$ and $`u`$, the radii $`\tilde\varrho_0, \dots, \tilde\varrho_{15}`$ at the indices 258 to 273, and then the 53 later entries of Table 4. The size $`m`$ of a radius is 14 in shell 0, 13 in shell 15 and 10 in the others. Its centre is $`(2^{15} + H_0) \mathbin{//} 2`$ in shell 0 and $`(H_{l-1} - 1 + H_l) \mathbin{//} 2`$ in the others. The stream early holds the 274 masks of a leaf. With $`p_{16} = 0`$, section 8 changes as follows.
- (R3) is $`4(r - \sum_le_lMp_{l+1})(\sum_le_l(Mp_l - 1) - r) + 1 = \mathrm{sq}_3`$, and Entries calls Four on this number. (R11) $`\tilde\varrho = \sum_le_l\tilde\varrho_l`$ is new, and test (E) covers it.
- The first call under fold reads the 327 masked entries, and gives a 38th weight $`\gamma_{11}`$ after the others.
- In Table 8 the place of $`r`$ in $`X`$ holds $`r - \sum_le_lMp_{l+1}`$, and $`Y`$ gains $`\gamma_{11}\tilde\varrho_l`$ at the place of $`e_l`$. $`Z`$ gains $`\gamma_{11}\tilde\varrho`$.
- (C10) tests all 327 masked entries, and a proof takes $`32 + 64\lceil\log_2K\rceil + \lceil(3{,}010 + 327\,\text{extra})/8\rceil + 608`$ bytes.

**Cost.** A proof grows by 120 to 133 bytes. A pool grows by one round, with $`32(T - 1)`$ bytes sent and 32 received. Take a mean of five rounds after the message, spare commitments ready and pools of 1,000 attempts. Then, per signature, a signer sends 0.4 to 0.9% more and receives 2.0 to 2.6% more than in form 2, and sends 2.0 to 4.2% more than in the plain form.<sup>[computed](../code/calc/variants/shared_late_costs.py)</sup>

At 5 of 7, run on dealt keys and coins, 2,004 blocks gave 1,353 signatures in form 3 and 1,344 in form 2. Both forms sent 9.8 kB; form 3 received 13.8 kB against 13.5 kB for form 2.<sup>[measured](../code/glaze/shared/benches/rows.rs)</sup>

A block keeps 768 bytes more from Roots on and 128 more for each committed attempt, and points taken ahead need 8.8 kB.<sup>[measured](../code/glaze/shared/runs/memory.txt)</sup>

**What opens.** The counts of tries of Radii, the places of rejected values of a veil and the verdict (E2) open. The values kept do not depend on these counts and places. Veils, radii and unsent tags stay secret. A step that draws radii runs all sixteen loops in their order, the radius of the shell is picked by masks over all sixteen, and (E2) has no early exit.

### What opens, and what the caller must ensure

Section 10 holds, with the changes below.

The verdicts (C9) and (C10) do not open. Neither do the masked entries, the folding and its coins until (B4) has passed. So Prove takes fixed steps from (C8) on, zeros take the time of a proof, and no other event seals them: a process that stops for another reason sends nothing. Where a range or a fit fails, Entries, Fold and the packing go on with any values, since zeros take their place.

Copies can repeat a test. So (N3), (G2), (G4), (G10), (B1) and (B4) compare with no early exit, and each opens one verdict for each value that it compares. (B4) opens one verdict for both of its parts. The test (C6) on the own cm keeps each state that Commit made on other bytes off the one complete content, and (B1) ends it on any other. A signer never takes its sd in (C7) or its salt in (B4) from its own copy.

The caller gives 64 fresh secret bytes to Name and to each run of key generation, 32 to Commit, and none to other calls. No peer picks or sees them. The theorem asks only that the bytes of Name and of a run do not repeat at one good party.

A host whose source can repeat writes a clock or a counter over a fixed field of 16 bytes of each call, once, in place of the number of section 10. No two calls on one store and no two runs under one lasting seed may share its value, over all processes, and no restore may set it back. The own seed and the lasting seed hide these draws. The coordinator takes 32 fresh bytes for each pool. One approval serves any number of blocks, as in the plain form, and a call to close a block acts only on a ready pool.

A party is *hit* for a pool if a second pool, in the same process or another, ever holds its string of Name. This can come about through a copy, a restored snapshot or a repeat of the bytes, and it counts even if it happens later or the copy is gone. A party is hit for a key generation if a second run holds its cm in the same way. [The theorem](../proofs/resets-glaze.md#12-the-game-and-the-theorem) covers a key while $`f + e \lt T`$ for each pool and $`f + e \lt N`$ for its key generation, where $`e`$ counts the hit parties. So $`f`$ hit signers are tolerated beside $`f`$ corrupt ones, and the caller still avoids copies and repeats as far as it can. A copy carries the approvals of its original.

For each run of key generation and each Load, a host forms bd from the build and platform that run, and it never reads bd from a store, a record or a message. A host that changes its build or platform changes bd. It then drops its pools, its runs and all that an earlier Load left in memory (which holds the old bd), and loads the key again. The strings of step 13 stay.

**Limits,** beside limits 1 and 3 to 5 of section 10.
1. One pool with no good signer reveals the key for good, and the coordinator picks the signer sets. If all honest signers are copied after Commit, or repeat the bytes of Name and of Commit under the old request and list, two signatures give $`\mathbf{s}_1`$ to anyone, and with it a forgery, in forms 2 and 3 alike, as they do in the plain form if the bytes of Roots repeat too.<sup>[measured](../code/experiments/attacks-pingo/tests/bound_pairs.rs)</sup> In forms 2 and 3 they give nothing while one signer of the pool is honest, is never copied and does not repeat its bytes. A snapshot that holds the source of bytes is such a repeat. If all honest signers repeat the bytes of Name alone, or are copied before Commit and then draw new bytes, the nonces are new: all messages of the pool up to Ready return, and with them coins, masks and directions, and in form 3 radii and veils, but cm does not, and no pair of signatures gives $`\mathbf{s}_1`$.<sup>[measured](../code/experiments/attacks-pingo/tests/bound_pairs.rs)</sup> A snapshot of a ready pool is such a copy. In that case, means of responses and scores gave the second part of a rest, of size 1.9, within 0.15 after $`2^{11}`$ releases and within 0.10 after $`2^{12}`$ at 5 of 7 beside two cheaters, and the plain form gives way at the same rate.<sup>measured: [form 3](../code/experiments/attacks-pingo/tests/regress_late.rs), [form 2](../code/experiments/attacks-pingo/tests/regress_bound.rs), [plain form](../code/experiments/attacks-pingo/tests/regress_plain.rs)</sup> New bytes in the request stop a repeat at Name under an honest coordinator: no pair of signatures then gives $`\mathbf{s}_1`$, as pairs do under the old bytes.<sup>measured: [pairs](../code/experiments/attacks-pingo/tests/bound_pairs.rs), [means](../code/experiments/attacks-pingo/tests/regress_late.rs)</sup> A corrupt one sends the old bytes again, and they do nothing for a site that is restored after Name. Whoever reads a store, or only the own seed, learns direction, $`u`$ and salt of each past and future attempt, and in form 3 all radii as well;<sup>[measured](../code/experiments/attacks-pingo/tests/bound_reads.rs)</sup> in the plain form the own seed alone gives none of them without the bytes of Roots. A later read of the last good signer opens the covers and seals that copies sent: the cover on a second commitment, and from a sealed proof the exact difference of two directions. Neither opens before the read.<sup>[measured](../code/experiments/attacks-pingo/tests/bound_reads.rs)</sup>
2. Copies raise the counts of the theorem with no approval: runs of key generation, tosses of a pool, and committed states, whose latents the theorem caps at $`2^{80}`$. Sixteen copies of one signer beside two cheaters opened 16 new true tosses and committed 16 states of one block.<sup>[measured](../code/experiments/attacks-pingo/tests/bound_reads.rs)</sup> Since counts of tries open here, the static figure of limit 5 holds [up to 2<sup>72</sup><i>T</i>′ latents](../proofs/resets-glaze.md#14-proof-signing), and it grows by under half a bit from there to the cap. Nothing here counts them, and any party can still end a run after it sees the key.
3. Reruns are free, so faults cost more. Two copies on one view have equal nonces, masks and locks, so a fault in Answer reveals values of the share. One flipped bit of $`c`$ reveals all 1,280 values of the share, once the place, bit and sign of the flip are found with the shares of the other active signers, as $`f + 1`$ active signers allow (otherwise the place must be known). Beside $`f`$ corrupt active signers it gives a forgery. One skipped product with the share reveals only one of its five polynomials (256 values), and five copies reveal all.<sup>measured: [test](../code/experiments/attacks-pingo/tests/bound_faults.rs), [variant](../code/experiments/attacks-pingo/variants/faults-at-a-copy.toml)</sup> On repeated bytes, one flipped high bit in the latent on its way into Nonce keeps cm and reveals the rest up to one real factor at each of the 128 roots (errors under 0.1% and 7% in its two parts). A further 197 aimed flips in the latent that Score reads give $`\kappa`$ within 0.1%, and so the rest within 0.01 and 0.06. If the kept latent holds this high flip too, the score moves, the copy seals zeros and no second response comes.<sup>measured: [test](../code/experiments/attacks-pingo/tests/bound_faults.rs), [variant](../code/experiments/attacks-pingo/variants/faults-at-a-copy.toml)</sup> One fault in a round of the engine, such as a skip of all its pads, reveals the bare terms of this round for all attempts, while the other copy lets the pool pass. With $`f`$ cheaters these terms reveal bits of coins and masks that are then used: one skip of the pads of round 1 left one or two cells of 16 for over 90% of the two low digits of the coins, gave the low byte of the coin in about a fifth of 256 attempts (none with pads), and fixed bit 0 of the honest mask in half of them.<sup>[measured](../code/experiments/attacks-pingo/tests/bound_faults.rs)</sup> One fault in Score gives a second score. A second proof follows only if the score stays within the tolerance of (R9): slips of one unit gave it, and with it the gap exactly, while slips of 2 and 64 sealed zeros.<sup>[measured](../code/experiments/attacks-pingo/tests/bound_faults.rs)</sup> A fault in a mask or in the folding leaves the seal as it is, so two replies reveal the exclusive or of two different proofs; on the called attempt a zeroed mask reveals the radius, or the first mask of the folding.<sup>measured: [test](../code/experiments/attacks-pingo/tests/bound_faults.rs), [variant](../code/experiments/attacks-pingo/variants/faults-at-a-copy.toml)</sup> Copies of a run sign and encapsulate on equal coins, so one fault in the signature can reveal the identity key, and one in Encaps the key of a box. No step verifies the signature before it leaves. A party counts as corrupt if one of its processes, in any step, computes otherwise than its build, and so does a party whose two builds or platforms share a digest.
4. Idle signers reply in one more round. At a mean of five rounds after the message, with spare commitments ready, a signer sends 1.3 to 3.7% more bytes per signature in form 2 than in the plain form.<sup>[computed](../code/calc/variants/shared_copies_costs.py)</sup> The figure for form 3 is under **Cost** above.
5. The theorem is for static corruption and classical queries, and [it holds for form 3](../proofs/glaze-bound-late.md#2-the-full-form-under-copies). Form 3 also has [a theorem with no guess of the corrupt set](../proofs/glaze-bound-late.md#3-the-full-form-under-falls), for classical queries. It asks that no party is hit, that all fresh bytes of the parties are uniform and unseen, but for the 16 bytes of such a number, and that at most $`f`$ parties in all are corrupt from the start or *fall* later (are corrupted, have their store read, or have any copy of their lasting seed or of a string not yet wiped read, backups and snapshots included), and at most $`2^{60}`$ attempts are unspent at one time, which nothing here counts. It prices the move of a fallen signer, keeps a factor for failed key checks ([at most 1.012](../proofs/pingo-check-factor.md#1-the-theorem) on the rows of Table 1) and loses up to 0.86 bit at the levels of Table 1, where the static one loses up to 0.56. (G0) refuses the raised levels, at which it loses up to 0.64. All three figures stand beside $`\log_2 R`$, where $`R`$ counts the key generations among which the adversary can choose. [The lifts](../proofs/resets-lift-glaze.md) treat both forms under quantum queries, and under later corruption by a guess, while the good party never falls. For form 3 under copies and falls together they put a factor for parties that are hit in key generation in place of the guess: at 17 of 25, [15.3 bits](../proofs/resets-lift-glaze.md#21-the-game-and-the-theorems) if 16 are hit and 20.3 if all but one are.<sup>[computed](../code/calc/security/resets-lift-glaze-pingo-falls.py)</sup> That theorem [covers the counts that open here](../proofs/pingo-counts.md#1-the-model-and-the-theorems), at up to 0.42 bit more for latents past the count of limit 2. Form 3 has [quantum bounds with no guess](../proofs/pingo-default-quantum.md) too, with a database in the solvers or with none. With no clone they also take known or chosen bytes, if no party repeats those of Name under one key or those of a run, at up to $`2^{104}`$ classical and honest calls.<sup>[proof](../proofs/pingo-default-quantum.md#1-games-and-theorems)</sup> Lean has a model and a bound for the plain form alone. [The translation](../code/glaze/shared/README.md) ties the steps of a party in this section to a text, under premises that it lists, with no theorem on copies and none on the steps that this section gives the coordinator.

[bound.txt](../code/glaze/shared/vectors/bound.txt) and [late.txt](../code/glaze/shared/vectors/late.txt) pin three whole runs each, and [bound-keys.txt](../code/glaze/shared/vectors/bound-keys.txt) pins two key generations. [tests/copies.rs](../code/glaze/shared/tests/copies.rs) plays the copies of [the analysis](../security/randomness-joint-test.md#pingo): for a second content, a second proof and a second rounding, and for a second commitment. It also plays a false toss and repeats at Name. [tests/late.rs](../code/glaze/shared/tests/late.rs) plays a false toss, a late radius and open cells.
