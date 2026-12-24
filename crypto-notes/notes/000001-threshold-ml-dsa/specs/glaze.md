# Glaze: specification

For Glaze's parties, its coordinator and its dealer, this file defines the parameters, the tables, the computations that every party must make identically, and the messages. Glaze is a T-of-N signer for the stock ML-DSA-65 verifier. Its nonces are local and are subject to one joint test. *Stock* means unmodified FIPS 204. A party's *host* is the machine that runs it, the machine with one store of [Table D of the proof](../proofs/glaze.md#the-deal-the-reservation-and-the-coordinator), with all parties and processes that use this store. When an attempt is released, each signer supplies an argument. Section 10 specifies it, with two parameter sets at 192 and 228 bits, and its code lives in [code/glaze/proof](../code/glaze/proof). Section 13 adds rows for the ML-DSA-87 verifier and for more signers than $`T`$. [The page](../ideas/test-hidden/glaze.md) explains the design, and [the proof](../proofs/glaze.md) gives its security. Section 11 lists what the caller must ensure, and the uses beyond the reach of the proof's model. The code sits in [code/glaze](../code/glaze).

## 1. Overview

A signer set $`S`$ of $`T`$ parties and an untrusted coordinator sign a message $`M`$. Each party keeps its nonce locally. In each attempt, a party computes a *score*, which is a padded log-ratio of Gaussian rejection for that party's response. The party sends the score plus its additive share of a secret exponential $`E`$ modulo a prime $`P`$. Once the coordinator has added the $`T`$ values, the attempt *passes* if the sum falls in a public window. Before any response goes out, each signer proves that its score is the inner product fixed in this file, and that the share of $`E`$ it added is the one it committed to. The other signers check these proofs. Via the pool's checked link (the value $`\ell_k = \mu_k + \lambda' E_k`$, which the pool opens and verifies with its MACs; see [section 7](#7-the-pool-and-the-toss)), they additionally confirm that the committed shares add up to $`E`$.

A *pool* groups work for one signer set and is made before there is any message. Inside a pool are many *blocks*, each of $`K_b`$ attempts. First the signers jointly run the engine of [code/glaze/engine](../code/glaze/engine) to produce the exponentials, the link masks $`\mu_k`$ (uniform values that enter each link) and their MACs; in tests they come from a trusted dealer. Next, each party commits to whichever values of each attempt must be fixed before a public coin toss. The parties toss the coin, open the links and check the links' MACs. Later a block is committed to nonces, and it is put to use after a message has been approved.

| Phase | Rounds | What happens |
|-|-|-|
| Pool | 6, then a delivery | roots and two toss commitments; toss secrets; shares of the links; the check's toss secrets; commitments to MAC check shares; their openings |
| Commit, for each block | 1 | padded cells of the images of the block's nonces |
| Reveal | 1 | the block is bound to the message; pad seeds open |
| Score | 1 | each attempt's challenge by public steering; the sent scores |
| Prove | 1 | the coordinator names a passing attempt; each signer opens its leaf and proves its score |
| Answer | 1 | each signer checks the others' proofs and sends its masked response; the coordinator combines |

## 2. Conventions

Integers are exact. `a // b` is floor division, `a >> n` is `a // 2^n` also for a negative `a`, and `x mod m` lies in $`[0, m)`$. A vector of $`R = \mathbb{Z}[X]/(X^{256}+1)`$ lists its polynomials, each by its 256 coefficients. FIPS 204's names hold for ML-DSA-65: $`q = 8380417`$, $`(k, \ell) = (6, 5)`$, $`\tau = 49`$, $`\gamma_1 = 2^{19}`$, $`\gamma_2 = (q-1)/32`$, $`\beta = 196`$, $`\omega = 55`$, $`d = 13`$.

**Hash.** $`\mathsf{H}_{\rm label}(x_1, \dots, x_n)`$ is cSHAKE256 (NIST SP 800-185), with an empty function name and the ASCII label as customization string, on $`\mathsf{encode\_string}(x_1) \Vert \dots \Vert \mathsf{encode\_string}(x_n)`$. Its output is read as a stream. A *digest* is its first 64 bytes. A hash from which nothing is drawn and that names no length, such as the toss seed, gives its digest. In the messages of Table 2, in the block context and in the inputs $`x_i`$ of this file's hashes, integers are little-endian, and a party or a block takes 2 bytes unless a width is named. $`T`$ and $`B`$, the pool's number of blocks, at Pool 1 take 2 bytes each, and a length in Table 2 takes 4. The argument's proof and hashes (the leaf digest among them) and the engine's task and messages keep their own formats. pack10 and pack23 write values of 10 and 23 bits one after the other, low bit first. Labels begin with `glaze/`. A *draw* reads the next bytes of such a stream: `u64` reads 8 bytes little-endian; `below(n)` repeats `u64` until the value is below $`2^{64} - (2^{64} \bmod n)`$ and returns it mod $`n`$; `key` reads 32 bytes; and [Rime](../ideas/test-split/rime.md)'s Sample, in the deal at $`N = T`$ and in section 6, reads 320 blocks of 136 bytes, block $`c`$ in place of its call of F at the counter $`c`$.

**The field.** $`P = 240 \cdot q \cdot 2^{13} + 1`$ is a prime of 44 bits, and $`2^{17}`$ divides $`P - 1`$. An element travels as 6 bytes little-endian. A value not below $`P`$ is malformed.

**Score units.** A score is an integer modulo $`P`$ in units of $`u_0 = \ln 2 / (3 \cdot 2^{37})`$ nat. $`P`$ units span 27.7 nats.

**Fixed point.** Every computation that all parties must repeat alike is an integer program, given below. A party's own sampling needs only the distribution that this file names, within the following precisions of a coupling with exact reals (the proof's Table 9):

- the score to within $`2^{-65}`$ nat and the 2,816 centres of a nonce to within $`2^{-44}`$ in Euclidean norm, both derived from the exact [latent](../ideas/test-hidden/glaze.md), the vector of standard normal values from which the score is computed ($`2^{-61}`$ and $`2^{-42}`$ when the cell of the radius's bits spans more than $`2^{-68}`$);
- the direction within $`2^{-75}`$, and $`\mathbf{n}_0`$ and the rounding as that table asks;
- each secret normal value within $`2^{-78}`$;
- the radius within $`2^{-64}`$ of its value at the drawn bits;
- the sum of score and dither within $`2^{-56}`$ unit before its last rounding.

Section 6 says how many bits each draw takes. The reference code keeps 80 bits after the point for the normal values, the direction, $`\mathbf{g}`$ and the score in nats; 96 for $`\kappa^{-1}`$, $`\varphi`$ and $`\mathbf{w}`$; and 64 for the radius and the centres, with 256-bit intermediates. Its roots and quotients take a fixed number of steps, with no branch.

The table gives, for each step, the bound that the reference must meet and the largest error that [tests/precision.py](../code/glaze/core/tests/precision.py) measured against mpmath. For the sum of score and dither the measurement covers 4,002 pairs. For the other steps it covers 24 latents and 8 nonces of three rows; three of these nonces have $`\kappa`$ at its floor, one of them chosen for its large error in $`\varphi`$. The normal values and the radius are read as drawn. Vectors are in Euclidean norm.

| Step | Bound | Measured |
|-|-|-|
| direction $`\hat{\mathbf{a}}`$ | $`2^{-75.8}`$ | $`2^{-77.7}`$ |
| $`O\hat{\mathbf{a}}`$, at the computed $`\hat{\mathbf{a}}`$ | $`2^{-69.5}`$ | $`2^{-74.1}`$ |
| $`\mathbf{g}`$ | $`2^{-64.9}`$ | $`2^{-70.0}`$ |
| score at the computed $`\mathbf{g}`$, nats | $`2^{-77.9}`$ | $`2^{-81.1}`$ |
| score, nats | $`2^{-65.6}`$ | $`2^{-76.8}`$ |
| score plus dither at the computed score, units | $`2^{-56}`$ | $`2^{-57.0}`$ |
| centres | $`2^{-44.1}`$ | $`2^{-53.4}`$ |

## 3. Parameters

**Table 1.** Rows (from [the proof](../proofs/glaze.md), Table 3). The deviations are totals over $`T`$ signers, and dev2 includes the rounding of the cells. $`K_b`$, the attempts in a block, lies within 3% of the model's mean count of attempts per signature, a count that includes the format pass. The cost model prices blocks of $`e^\Lambda/(1 - e^{-W})`$ attempts, with $`W = 3.5`$ nat the width of the window. The blocks of this table are larger, by 40% at 13 of 19 and 46% at 14 of 20, and take fewer rounds. At those two rows they prepare 17% and 20% more attempts per signature than the cost model prices at these levels. Where the format pass rate is above 0.9 they lie within 4% of its price.<sup>[computed](../code/calc/variants/glaze_costs.py)</sup>

| $`T`$ of $`N`$ | dev1 | dev2 | $`B`$ (thousandths) | $`\Lambda`$ (hundredths of a nat) | chain $`n`$ | $`K_b`$ |
|-|-|-|-|-|-|-|
| 5 of 7 | 115,000 | 20,250 | 91 | 200 | 12 | 8 |
| 6 of 9 | 117,500 | 20,750 | 103 | 244 | 13 | 12 |
| 7 of 10 | 120,000 | 21,250 | 110 | 279 | 14 | 18 |
| 8 of 12 | 122,500 | 22,000 | 119 | 321 | 15 | 28 |
| 9 of 13 | 125,000 | 22,500 | 125 | 356 | 16 | 41 |
| 11 of 15 | 127,500 | 23,500 | 136 | 426 | 18 | 90 |
| 13 of 19 | 132,500 | 24,250 | 152 | 515 | 21 | 249 |
| 14 of 20 | 132,500 | 24,750 | 157 | 552 | 22 | 375 |
| 8 of 8 | 115,000 | 20,500 | 89 | 241 | 13 | 12 |
| 12 of 12 | 122,500 | 22,000 | 104 | 342 | 16 | 35 |
| 16 of 16 | 127,500 | 23,250 | 116 | 439 | 19 | 100 |
| 20 of 20 | 130,000 | 24,500 | 126 | 531 | 21 | 296 |

**Derived numbers.** With $`b_t`$ the row's $`B`$ in thousandths, $`L_2 = \lfloor 2^{64} \ln 2 \rceil = 12786308645202655660`$, and `mul`, `div` and `mul_div` of fixed point as in section 4:

```text
m0        = ceil(702 b_t / 10000)                                    the multiplier of the argument's relation (section 10)
S         = div(9^6 * 6 * 2^64, m0 L2)                               the scale of kappa, varsigma and B, in fixed point
b         = mul(S, b_t 2^64 // 1000) >> 64                           B on that scale, below 2^16
Bq        = div(b 2^64, S);   half_B2 = mul(Bq, Bq) // 2             B^2 / 2 in nats, in fixed point
units(x)  = (y + sign(y)) quot 2 (the integer quotient, toward zero), y = mul_div(x, 2 * 3 * 2^37, L2)      nats in fixed point to score units
half_b2 = units(half_B2);   level = units(L_h 2^64 // 100);   window = units(350 * 2^64 // 100);   slack = 2,141,450,960 (ten balanced digits and one digit of weight 99,514,690; about 0.0036 nat)
var1 = (dev1^2, T);   var2 = (12 dev2^2 - T 8184^2, 12 T)        per-party variances of the nonce, as fractions
```

Here $`L_h`$ is $`\Lambda`$ in hundredths. The test vectors list m0, b, half_b2 and level for every row of Tables 1 and 3, and window and slack for the rows of Table 1.

## 4. Integer programs

**Fixed point.** A value $`x`$ stands for $`x / 2^{64}`$. For magnitudes $`|a|`$, $`|b|`$ and signs, `mul(a, b)` is the sign times $`\lfloor (|a||b| + 2^{63}) / 2^{64} \rfloor`$; `div(a, b)` is the sign times $`\lfloor |a| 2^{64} / |b| \rfloor`$; `mul_div(a, c, d)` is the sign times $`\lfloor |a||c| / |d| \rfloor`$.

**Normal values for the rotation.** With 48 bits after the point, $`L = 195103586505167`$ ($`\ln 2`$) and $`\Pi = 1768559438007110`$ ($`2\pi`$), and `m(a, b) = (a b + 2^47) >> 48`:

```text
lnf(x):   x in [1, 2^64];  e = (bit length of x) - 1;  w = (x << 48) >> e;  t = ((w - 2^48) << 48) // (w + 2^48)
          s = 0, u = t;  for i = 0..15:  s = s + u quot (2 i + 1);  u = m(u, m(t, t))
          return 2 s + (e - 64) L                                         (quot truncates toward zero)
cossin(v): v in [0, 2^48);  o = v // 2^45;  w = v - o 2^45;  if o is odd: w = 2^45 - w
          a = m(w, Pi);  c = 2^48, s = a, tc = 2^48, ts = a
          for j = 1..8:  tc = -m(tc, m(a, a)) quot ((2j-1)(2j));  ts = -m(ts, m(a, a)) quot ((2j)(2j+1));  c += tc;  s += ts
          if o is odd: swap c and s;   by o // 2 = 0, 1, 2, 3 return (c, s), (-s, c), (-c, -s), (s, -c)
pair(D):  repeat:  x = u64(D);  y = u64(D);  until x >= 2^28
          l = lnf(x + 1);  r = isqrt((-2 l) << 48);  (c, s) = cossin(y >> 16);  return (m(r, c), m(r, s))
```

**The rotation** of a party $`i`$ and an attempt $`k`$, by its number in the pool (section 7), is [Stewart's product of reflections](../references.md#stewart80), on normal values by the method of Box and Muller, and reads $`D = \mathsf{H}_{\rm glaze/rotation}(\text{toss seed}, i, k)`$, with $`i`$ and $`k`$ as 8 bytes little-endian.

```text
Expand:
 1  for t = 0..256, with m = 257 - t:
 2      repeat:  x = the first m values of pair(D), pair(D), ..., each rounded: x_j = (g + 2^19) >> 20     (28 bits after the point)
 3      until 4 |x|^2 >= m 2^56                                           (the norm is at least sqrt(m) / 2)
 4      s_t = 1 if x_0 >= 0, else -1;   r = ceil(isqrt(4 |x|^2) / 2);   v_t = x with v_t[0] = x_0 + s_t r
 5  O = H_0 H_1 ... H_256 diag(-s_0, ..., -s_256), where H_t is the reflection y -> y - 2 v_t <v_t, y> / <v_t, v_t> on coordinates t..256

Rounded:                                                                         the matrix of the relation, 257 x 257
 1  for t = 0..256:  w_t = (v_t + 2^2) >> 3, entrywise;   q_t = <w_t, w_t>
 2  column j starts as -s_j 2^40 e_j;   for t = 256 down to 0, and each column j >= t, on its entries t..256:
        a = ((2 <w_t, col>) << 20) quot q_t;   col = col - ((a w_t + 2^19) >> 20)                      (entrywise)
 3  O~[i][j] = (col_j[i] + u_ij) >> 26, with u_ij the next 4 bytes little-endian mod 2^26 of H_glaze/rotation-round(name), row by row,
    where name joins the toss seed, the party and the attempt (8 bytes each, as for D), each after its length in 8 bytes little-endian
```

A party applies $`O`$ itself to its direction, at any precision that meets section 2. The last rounding is dithered, so that its errors are independent with mean zero given $`O`$. Every entry of $`\tilde O`$ lies within 1.22 of $`2^{14} O`$ (on every stream, by the last steps in the proof of Lemma R, taken on one column at the largest radii; [a test](../code/glaze/core/src/rotation.rs) finds under 1.001 on two streams).

**Tables.** [glaze_tables.py](../code/calc/variants/glaze_tables.py) writes them:

- the 64 points $`E_0 \lt \dots \lt E_{63}`$, the quantiles of $`\chi_{257}`$ at $`2^{-78}`$, $`k/32`$ ($`k = 1..31`$), $`31/32 + k/1024`$ ($`k = 1..31`$) and $`1 - 2^{-78}`$;
- the *shells* $`s = 0..62`$, which are $`[E_s, E_{s+1})`$, with `LOW[s]` $`= \lfloor 2^{10}E_s \rfloor`$ and `HIGH[s]` $`= \lceil 2^{10}E_{s+1} \rceil`$;
- the 128 points of the comb `COMB` in score units, all below $`3 \cdot 2^{37}`$ ([comb-128.txt](../code/calc/variants/comb-128.txt)). They are integers found by lattice reduction, and the proof's Lemma 1 reads its ripple on them.

## 5. Keys and the key check

A party $`i`$ holds a share $`\mathbf{s}^{(i)}`$ for the signer set (11 polynomials, five of the first part and six of the second) and its *rest* $`\mathbf{x}^{(i)}`$, the part of its share that it tests. Both are integers on a scale $`D`$: the share is $`\hat{\mathbf{s}}^{(i)}/D`$ and the rest $`\hat{\mathbf{x}}^{(i)}/D`$, and $`D = 1`$ at $`N = T`$. The share, the rest and the element $`\kappa`$ below are secret. They travel from the dealer in secret and are kept secret for the life of the key.

**The deal at $`N = T`$.** Each party holds one piece, drawn by Rime's Sample, a discrete Gaussian of variances $`\rho^2`$ with $`\rho = (7.2, 1.475)`$ on the two parts. The pieces come from the dealer's seed of 32 bytes under `glaze/deal`. Its input also names the format (`ML-DSA-65`), $`T`$, $`N`$, the argument's hash width in bytes and these variances (one string after the seed: the name, then seven numbers of 8 bytes in this order, each variance as numerator and denominator, here 5184/100 and 2175625/1000000), so that one seed under two rows gives unrelated keys. A party's share and its rest are its piece, and the key is the sum of the pieces. The pieces are drawn one after the other, for the parties in rising order. A failed draw is opened and made again on the next blocks; this gives the pieces the distribution that they have when the dealer deals again, as in the proof. The same stream then gives the seed of $`\mathbf{A}`$ (32 bytes), then the pair keys, 32 bytes for each pair $`i \lt j`$ in that order, and last the own keys (section 7), 32 bytes for each party in rising order.

**The deal at $`N \gt T`$.** The key is that of [rime-wider's big deal](rime-wider.md#11-keys-with-every-group-of-each-size-for-a-test-of-the-callers-own). Both deals rest on a dealer that the parties trust. The streams of the big deal draw the pieces, the groups' noises and u_0 from a seed of 64 bytes, and they hash the whole Spec. The proof's theorem takes this key once all its rests are checked, and its Corollary 2 gives a key generation that this file does not specify. [Another one](glaze-keygen.md), for keys with a list of rows, is specified in its own file. The big deal gives no pair keys, so the dealer draws 32 fresh bytes for each pair and for each party's own key, which no stream of the deal reads.

In outline, the deal draws one piece s_U for each set U of T - 1 parties. This piece counts as held by the parties outside U, and it is drawn by Rime's Sample at variances $`\alpha\rho^2`$. The deal also draws one noise for every group G of 1 to m - 1 parties, with m = N - T + 1, at variances $`\alpha_{|G|}\rho^2`$ ($`\alpha`$ and $`\alpha_g`$ for each row are in the proof's Table 3a). The estimate of G is its noise plus the pieces that all its parties hold. The dealer hands out no piece, noise or estimate of a group. For a set S, the share of i is the sum of s_U / |S less U| over the sets U without i, on the scale D = lcm(1, ..., m). Its rest is the share less a public function, fixed before the deal, of its own estimates and, on a recentred row, of u_0 (in the reference: least-squares weights by |G| and |G meet S|, as integers in units of $`2^{-30}`$, with the weighted sum rounded to the scale). This crate runs the deal in its tests and benches only. [Table D of the proof](../proofs/glaze.md#the-deal-the-reservation-and-the-coordinator) gives the inputs of the dealer, and it binds.

**Listed sets.** The sets that may sign are listed before the deal, with one row for each size, and a key serves no other set. The key check covers every party of every listed set. The dealer runs it on each of these rests before it hands out anything, so that no party can veto a key after the deal. A key that fails is not used, and the dealer starts again from a fresh seed. This crate's deal does so at N = T, refusing the key. For N > T its test dealer takes each key from the big deal and checks the set that signs, while some tests check all sets up to 7 of 10, and the benches up to 11 of 15 and, on request, at 13 of 19 and 17 of 25 (the proof's Table 3d estimates how often a key passes on all sets).

**Budget and recentring.** The variances meet $`1/\alpha + \sum_g \binom{m}{g}/\alpha_g + 1/r_0 \le 1`$, with $`1/r_0 = 1/100`$ where the key is recentred and 0 otherwise. From T = 13 on, for N > T, the key is recentred; at N = T, $`\alpha = 1`$ fills the budget and no key is recentred. To recentre, the dealer draws one noise of variances $`100\rho^2`$, once, as [rime-wider's recentring](rime-wider.md#11-keys-with-every-group-of-each-size-for-a-test-of-the-callers-own) draws it (its stream `recentre` under the deal's key, which hashes the deal's whole Spec and fresh seed). It gives this noise to nobody, erases it, and publishes $`\mathbf{u}_0`$ = (the sum $`\mathbf{s}`$ of all pieces) + that noise. The key is $`\mathbf{s} - \mathbf{u}_0`$, and $`\mathbf{t} = \mathbf{A}(\mathbf{s}_1 - \mathbf{u}_{0,1}) + (\mathbf{s}_2 - \mathbf{u}_{0,2})`$. A party takes $`\mathbf{u}_0`$ from the dealer with its key, never from the coordinator, and each deal draws all its seeds afresh. A key of a recentred row is refused without its $`\mathbf{u}_0`$, and any other key is refused with one. The whole of $`\mathbf{t}`$ is public, as in Rime; the stock public key holds $`\mathbf{t}_1`$.

**The dealer's duties.** The dealer takes the format, $`\rho`$, $`\alpha`$, each $`\alpha_g`$ and $`r_0`$ from the row. It names one of the argument's two parameter sets, at 192 or 228 bits (section 10), for the whole group, and the deal refuses any other set. The deal also refuses a row that differs from the tables in any number. This matters because KeyCheck bounds a rest only from above and the budget counts in units of $`\rho^2`$, so a deal at narrower widths passes both checks and signs on a weaker key. With this refusal dropped, a key at widths (0.5, 0.5) signs at 8 of 8. No test sees the width of pieces that another program dealt. Such pieces at (0.5, 0.5) pass and sign at 5 of 7, and with second parts of width zero $`\mathbf{t}`$ alone gives a forgery at 8 of 8 ([measured](../code/experiments/attacks-glaze/variants/loads-widths.out)). The dealer refuses a deal in which any of the following holds (section 11, limit (4)):

- a pair key or an own key is zero;
- the two ends of a pair hold unlike keys;
- any other key occurs twice, since [keys that repeat across pairs](../code/experiments/attacks-glaze/variants/loads-paired.out) unmask honest responses;
- a rest is zero beside a share that is not, since [a zero rest](../code/experiments/attacks-glaze/variants/loads-bare.out) passes KeyCheck and signs.

It reserves the key at each holder's host, the machine with one store of Table D, before it hands out anything (section 11).

The dealer erases its seed, the keys derived from it, all pieces, noises and partial sums, and its copies of the pair keys, own keys, shares, rests and $`\kappa`$, with all values formed from them. It does so before the first entry or the public key leaves, or once the deal is dropped. The reason is that the seed gives the whole key again ([a forgery at 8 of 8 and 5 of 7](../code/experiments/attacks-glaze/tests/sources_dealer.rs)), and a set added later would take a late check (section 11). For the hand-out it keeps only the public values and the ciphertexts of section 11. Where there is no ciphertext, it keeps each entry with all that its holder takes beside it, until that entry's handing ends, as Table D says.

A deal names no holder and carries no signature. So an outsider takes the public key from the dealer in one authenticated string, together with the list of holders, $`T`$, $`N`$ and the listed sets and rows. A holder takes the same string, keeps it under the tag of section 11, and reads from it alone which holder a number names. It refuses a string that names another public key, $`T`$, $`N`$, set or row than its entries, or another holder at its own number. Such a string could come from an earlier deal, which also passes the dealer's authentication ([a signature on an approval for the earlier list, if the string comes from outside the seal](../code/calc/security/attacks-glaze-deal-words.py)). It also refuses a string that differs from that of an entry which its host holds under the name of this deal. Without this refusal a corrupted dealer could add a set to a live key ([a set was added, at 2 of 2](../code/calc/variants/glaze_deal_inputs.py)).

**The key check.** Let $`\sigma_{0,p}^2`$ be the per-party variance of part $`p`$ less $`16^2`$ (the draw's covariance $`\Sigma_0`$), $`\omega^2`$ the larger of $`1200^2/\sigma_{0,2}^2`$ and $`32 \cdot 1183^2/\sigma_{0,1}^2`$ (so that $`\omega^2\Sigma_0`$ lies above the smoothing bounds of both parts, as Rime's), and
$`\Gamma = \sum_j \mathbf{x}_j \mathbf{x}_j^\ast / \sigma_{0,p(j)}^2`$, a self-adjoint element whose values at the 256 roots $`\zeta`$ of $`X^{256}+1`$ are real.

```text
KeyCheck(x):
 1  target(zeta) = S max(sqrt(Gamma(zeta) / (1 - omega^2)), 2^-10) at each root;   kappa = the rounded coefficients of the element with these values,
    each kappa_t for t = 1..127 cut to [-364, 364], and made self-adjoint: kappa_(256 - t) = -kappa_t, kappa_128 = 0
 2  kappa_0 = kappa_0 + ceil(max over roots of (target(1 + 10^-9) - kappa(zeta))) + 1
 3  (K1) |kappa_0| <= 29524 and |kappa_t| <= 364 for t >= 1                       five and three balanced digits in base 9
 4  (K2) kappa(zeta) >= 2^-10 (1 + 10^-9) and kappa(zeta)^2 >= Gamma(zeta) / (1 - omega^2) (1 + 10^-9) at every root, with kappa read as kappa / S
 5  (K3) with M2 = sum kappa_t^2 and V = sum ((kappa kappa)_t)^2 - M2^2:   R = b^2 - 49 M2 >= 0 and 4476^2 V <= (100 R)^2
 6  (K4) 49 mean(Gamma) + 44.76 sd(Gamma) <= B^2 - 0.016^2, with B read as b / S, mean(Gamma) = Gamma_0 and sd^2 = sum Gamma_t^2 - Gamma_0^2
```

A failed check ends the key, and the dealer deals again. In place of these steps the reference code runs [one integer program](glaze-centred.md#3-the-list-the-key-check-and-the-nonce); a pass of that program gives (K1) to (K4) by [Lemma N6](../proofs/glaze-centred.md#2-lemmas). By the Cauchy-Schwarz inequality, (K3) gives $`\lVert\kappa c\rVert \le B`$, and (K4) gives $`\lVert c\mathbf{x}\rVert_\Sigma^2 \le B^2 - D_0^2 + 2^{-22}`$ for every admissible $`c`$ (section 8), which the proof allows. $`D_0`$ is the 0.016 of (K4). The floor $`2^{-10}`$ bounds the growth of errors through $`\kappa^{-1}`$ and $`\varphi`$. On the rows of Table 1 the least value of $`\kappa`$ on a dealt rest has a median of $`2^{-7.2}`$ to $`2^{-6.4}`$.<sup>[computed](../code/calc/variants/glaze_constants.py)</sup>

**One check.** The dealer alone forms the variances of its draws and the weights of the rests, and it runs KeyCheck once for a key. For each listed set that holds it, a party takes from the dealer, with its key, its share, its rest, the $`\kappa`$ that passed and the numbers of the row that tested it (both variances of $`\Sigma_0`$, $`m_0`$ and $`b`$). It signs with these values under that row alone. It does not form the weights or the rest again, since the reference takes them in floating point. It takes the version of the dealer's check with these values. It refuses another version, the numbers of another row, and a zero rest, which KeyCheck passes and an honest dealer draws with negligible chance. It then runs KeyCheck again and refuses unless this gives the dealer's $`\kappa`$, because a key [signs under a false one](../code/experiments/attacks-glaze/variants/loads-kappa.out) and its releases then show the line of the rest (section 11, limit (4)). A version names one program in integers, so a dealt rest always passes. This step is `key::from_dealer`, which also refuses a $`\kappa`$ that fails K1 or has $`\kappa_0 \le 0`$.

From rest and $`\kappa`$ the party forms $`\kappa^{-1}`$ and $`\varphi`$ in integers alone. The reference's Newton steps start within a relative $`2^{-21}`$, from values at the roots in fixed point, where these lie in $`[2^{-11}, 2.5]`$, or in $`[2^{-19}, 2.5]`$ for the inverse root.<sup>[Lean](../lean/ties/Refine/Glaze/Statement/Parts/Start.lean)</sup> They then give $`\kappa^{-1}`$ within a relative $`2^{-77}`$ and $`\varphi`$ within a relative $`2^{-65}`$ at each root.<sup>[computed](../code/calc/variants/glaze_samplers.py)</sup>

The crate's `assemble` checks one set in a call, so its caller holds all keys back until each listed set has passed. It also refuses members that are not in rising order below $`N`$, a scaled share with an entry of $`2^{40}`$ or more, shares whose sum less $`D\mathbf{u}_0`$ does not have the image $`D\mathbf{t}`$ modulo $`q`$, a rest other than the share where $`N = T`$, and the faults of keys and rests that the dealer's duties name. Each call that builds a group refuses a $`\mathbf{t}_0`$ beyond $`2^{12}`$ and a $`\mathbf{u}_0`$ of $`2^{36}`$ or more.

The party also keeps $`\kappa^{-1}`$ and $`\varphi = \kappa^{-2}/(1 + \sqrt{1 - \Gamma\kappa^{-2}})`$ as real elements ($`\kappa`$ read as $`\kappa/S`$), with 96 bits after the point, so that its nonce centres (section 6) meet section 2. On a scale $`D`$ it keeps $`\kappa^{-1}/D`$ and $`\varphi/D`$. Nonce and score read $`S`$ as the real $`9^6 \cdot 6/(m_0\ln 2)`$ to at least 100 bits; the reference keeps $`1/S`$ with 126 bits after the point, from $`\lfloor 2^{126}\ln 2 \rceil`$.

## 6. An attempt at one party

**Before the toss** (at the pool). A uniform direction $`\hat{\mathbf{a}} \in \mathbb{R}^{257}`$ (a normalized standard normal vector), its rounding $`\mathbf{a} = \lfloor 2^{12}\hat{\mathbf{a}} \rceil`$, and two indices $`j, j'`$ uniform in $`[0, 32)`$.

**After the toss** (at Commit), with the toss's rotation $`O`$ and shifts $`(\delta, \delta')`$ for this party and attempt:

```text
 1  shell = (j + delta) mod 32 if that is below 31, else 31 + (j' + delta') mod 32
 2  rho = F^-1(p_shell + u (p_(shell+1) - p_shell)) for u uniform in [0, 1), of 128 bits      (a chi_257 value conditioned on [E_shell, E_(shell+1)))
 3  g = rho O a^;   g_0 = its first 256 coordinates, as an element of R
 4  n_0 = an integer draw of covariance Sigma_0 (Rime's sampler; a failed draw is opened and made again);   w = sum_j x_j* n_0j / sigma_0j^2
 5  centre_j = n_0j + x_j (kappa^-1 g_0 - phi w);   y_j = a discrete Gaussian of deviation 16 around centre_j, coefficient by coefficient
 6  image = A y_1 + y_2 mod q;   if a coefficient is q - 1: go back to step 4 (this event is opened: its count may show)
 7  cells = image // 8184, in [0, 1024)
```

In step 2, $`F`$ is the distribution function of $`\chi_{257}`$, and $`p_s = F(E_s)`$ is the level of an end (section 4). The shell and the radius are secret, so steps 1 and 2 take the same steps whatever the shell and $`u`$. A radius drawn by rejection would show a top shell by its time. Nonces known to lie there give the line of the rest at each root from 31,000 releases, and a forgery from $`2^{24}`$ releases among $`2^{33}`$ attempts (none from $`2^{23}`$; [measured on a model](../code/calc/security/attacks-glaze-top-shell.py)).

The reference forms the lesser tail $`q = \min(p, 1 - p)`$ of the level $`p`$ in 192 bits, and $`\ell = -\log_2 q \in [1, 78]`$. It evaluates the Chebyshev series of $`\rho`$ in $`\ell`$ on all 14 pieces ($`[2^i, 2^{i+1}]`$ for $`i = 0..6`$, in each tail; 32 terms with 112 bits after the point) and keeps one by masks. Its value lies within $`2^{-64}`$ of the exact inverse at $`u`$ ([computed](../code/calc/variants/glaze_tables.py) from the terms that the series drop, and [tested](../code/glaze/core/tests/vectors.rs) against mpmath), and within $`2^{-59}`$ of the inverse at any real whose first 128 bits are $`u`$.

A secret normal value (an entry behind the direction, or the score's dither) is drawn in the same way. Take a sign bit and 191 bits $`x`$, drawn again while $`x \lt 2^{96}`$; then $`|z| = \Phi^{-1}(1 - (x + 1)/2^{192})`$, which the reference gives within $`2^{-80}`$. The number of draws is opened.

The reference forms the direction from 257 such values $`\mathbf{z}`$. It takes $`\lVert\mathbf{z}\rVert`$ with 112 bits after the point from the exact sum of squares and its inverse with 120 bits, and rounds each product once at 80 bits. In step 3, each reflection takes its coefficient to 120 bits and rounds each entry once at 80 bits, and so does the product with $`\rho`$. In step 5, $`\kappa^{-1}\mathbf{g}_0 - \varphi\mathbf{w}`$ is formed at 96 bits and kept at 80, and each centre is rounded once at 64.

In step 5 the reference takes an offset $`v`$ from 128 uniform bits by the masses $`\lfloor 2^{128}D_{\mathbb{Z},16}(v) \rfloor`$ for $`|v| \le 224`$, a table that it reads whole. It draws again at or above their sum, so no offset is likelier than under $`D_{\mathbb{Z},16}`$ by more than a factor $`1 + 2^{-119}`$. For a centre $`c`$ and $`f = c - \lfloor c \rceil`$ it keeps $`\lfloor c \rceil + v`$ with chance $`\exp((2vf - f^2 - 224)/512)`$, to a relative $`2^{-62.7}`$, and draws again otherwise. A try is kept with chance $`e^{-7/16}`$ at every centre, up to these roundings and a smoothing factor, so the number of tries is opened.

The centre has covariance $`\Sigma_0`$ and the rounding adds $`16^2`$, so $`\mathbf{y}`$ has covariance $`\Sigma`$ (the rows' variances). No other party repeats these draws, so their byte order and the rounding of each term of a sum in fixed point are the implementation's, within the bounds of section 2. The vectors pin the reference's.

**The score**, for an admissible challenge $`c`$: with $`\mathbf{k}\mathbf{c} = \kappa c`$ on the scale (an integer product), $`\varsigma = \lfloor\sqrt{b^2 - \lVert\kappa c\rVert^2}\rfloor`$, and $`\mathbf{k} = (\kappa c, \sqrt{b^2 - \lVert\kappa c\rVert^2})/S`$,

```math
\hat\theta = -\langle \mathbf{k}, \mathbf{g}\rangle - B^2/2 \text{ (nats)}, \qquad o = E^{(i)} + \lfloor (\hat\theta + \delta_1)/u_0 \rceil \bmod P,
```

Here $`B = b/S`$, and $`\delta_1 = 2^{-14}z - 2^{-29}`$ nat for a fresh normal value $`z`$. The reference forms $`\hat\theta = -(\langle\kappa c, \mathbf{g}_0\rangle + \sqrt{b^2 - \lVert\kappa c\rVert^2}\,g' + b^2/2S)/S`$ at 80 bits, with $`g'`$ the last coordinate of $`\mathbf{g}`$. It adds $`\delta_1`$ exactly, at 94 bits, multiplies the sum by $`\lfloor 2^{80}/u_0 \rceil`$ (120 bits), keeps 56 bits after the point, and rounds to a unit.

The relation proves the same score in integers. With $`\mathbf{f} = \tilde O\mathbf{a}`$, $`\langle(\kappa c, \varsigma), \mathbf{f}\rangle = 9^6 n_1 + n_0`$ with $`n_1`$ the nearest integer, and the radius $`r = \lfloor 2^{10}\rho \rceil`$, the proved score is $`-\mathrm{half\_b2} - m_0 r n_1`$ units. $`|o - E^{(i)} - (\text{proved score})|`$ must stay within the argument's slack. For an honest party the gap has [four parts](../proofs/glaze.md#fixed-point). Three are uncorrelated and carry nearly all of it: the rounding of $`\mathbf{a}`$, of deviation $`\rho B2^{-12}/\sqrt{12}`$, the dithered rounding of $`\tilde O`$, $`\rho B2^{-14}/\sqrt{6}`$, and $`\delta_1`$, $`2^{-14}`$. At $`\rho \approx 16`$ and $`B`$ from 0.089 to 0.157 (the rows of Table 1) they give a deviation of about $`1.2`$ to $`2.0 \cdot 10^{-4}`$ nat, far inside the slack of $`0.0036`$ nat. A further error, from the roundings of $`\rho`$ and $`\varsigma`$ and the means of $`\tilde O`$, has a deviation under $`10^{-5}`$ nat there; [glaze_argument.py](../code/calc/variants/glaze_argument.py) bounds the tail.

## 7. The pool and the toss

A pool has a fresh identifier of 32 bytes, a signer set listed in increasing order, and $`B`$ blocks of $`K_b`$ attempts. Attempt $`k`$ of block $`b`$ has number $`bK_b + k`$. Every hash and value of this section that names an attempt names it by that number; the leaf digest and the cell pads of section 9 name the block and the place $`k`$ in it.

**The hedge.** Each party holds an *own key* of 32 secret bytes for the life of the key. It stands at the party's own place among its pair keys, and no other party holds it. Only the hedge below, its test and the tag or digest of a stored key read it. Pool1 (V1), the start of the engine and the dealer's calls refuse an own key that is zero or equals one of the party's pair keys, including those with parties outside the set.

Five calls take bytes from the caller: the start of the engine (step 0, 64 bytes), and Pool1 (1), Pool5 (2), Commit (3) and Score (4), with 32 bytes each. Prove (5) takes none, and 32 zero bytes stand in their place. Each of the six calls first replaces these bytes by as many bytes of H_glaze/hedge(own key, g, party as 2 bytes, step as 1 byte, the request, the caller's bytes). The engine's request is its task. Prove gives the first 36 bytes of its own request (pool id, block, attempt), so that other listed scores move no byte of a proof. Because Prove takes no bytes, a copy of a party that proves one attempt again, on the same content and score, opens the same places ([the same 27 places](../code/experiments/attacks-glaze/tests/copies_proofs.rs); [new ones once Prove takes bytes](../code/experiments/attacks-glaze/variants/prove-takes-bytes.toml)). For this the argument's proof of work takes the first solution from its start. (A form with no own key, or whose Prove draws a secret, takes 32 bytes from the caller at Prove too.)

The dealer draws the own key, or [key generation](glaze-keygen.md) hashes it from all pair keys of the party. That recipe needs $`N \gt T`$, since at $`N = T`$ the other parties hold all these keys ([12 releases beside a known source gave share and forgery at 8 of 8](../code/experiments/attacks-glaze/tests/sources_known.rs)). Elsewhere the own key comes from a secret of the party alone: there [key generation](../proofs/glaze-keygen-all.md#1-the-steps) hashes it from the root of the party's run. From here on, the *fresh bytes* of a call are this value.

```text
block context  = pool id || party (2 bytes) || block (2 bytes)
Pre_k          = (a, j, j', E_k, mu_k), with kappa_0..kappa_127 in the block commit      the values fixed before the toss
block commit   = the argument's commitment to the block's rows, from a secret 32-byte seed, the block context and kappa (section 10)
leaf_k         = the argument's leaf digest of (block context, k's place in its block, the digits of a, j, j', E_k and mu_k less their masks, salt_k)    salt_k: 24 bytes, or 32 at 228 bits
root           = Merkle root over [block commits of blocks 0..B-1, then leaf_k for k = 0..BK_b-1], padded with zero digests
                 to a power of two; node(l, r) = H_glaze/tree on l || r, with no length encoding
toss commit    = H_glaze/toss-commit(pool id, party, secret)                  secret: 32 bytes of Pool1's stream
check commit   = H_glaze/check-toss-commit(pool id, party, check secret)      check secret: the next 32 bytes of that stream
toss seed      = H_glaze/toss(tr, pool id, then for each member in order: party, root, toss commit, secret)
lambda'        = four draws below(P) from H_glaze/link(toss seed)
party i, attempt k:  D = H_glaze/toss-out(toss seed, i as 8 bytes, k as 8 bytes);  delta = below(32);  delta' = below(32);  its rotation, section 4
```

The exponential $`E_k = K\ln 2 + \mathrm{COMB}[J]`$ in units, with $`K`$ the number of leading ones of $`n`$ fair bits and $`J`$ uniform in $`[0, 128)`$; if all $`n`$ bits are one, the dealer gives $`\mathrm{far} = (\mathrm{level} + \lfloor \mathrm{window}/2\rfloor + \lfloor P/2\rfloor) \bmod P`$ (`comb::far`) and the engine $`\mathrm{far} + \mathrm{COMB}[J]`$, so $`E_k`$ lies at least $`P/2 - \ln 2`$ from the middle of the window. $`\mu_k`$ is uniform in $`\mathbb{F}_P^4`$, and $`\Delta_k`$, the attempt's MAC key, is uniform in $`\mathbb{F}_{P^3} = \mathbb{F}_P[Y]/(Y^3 - 7)`$. Each member holds additive shares of $`E_k`$, $`\mu_k`$, $`\Delta_k`$ and of the MACs $`M(x) = \Delta_k x`$ of $`E_k`$ and of each $`\mu_{k,j}`$. After the toss the members open the *links* $`\ell_k = \mu_k + \lambda' E_k`$ and check their MACs, as in [the second SPDZ paper](../references.md#spdz) (section 5.1, Figure 10):

```text
link share_k   = mu_k + lambda' E_k on the member's own shares: four values
l_k            = the sum of every member's link shares, which the coordinator sends
check seed     = H_glaze/check(pool id, toss seed, then for each member in order: party, check commit, check secret)
rho_(k,j)      = three draws below(P) from H_glaze/check-coefficients(check seed), for each attempt k and then j = 0..3: an element of F_(P^3)
check share    = sum over k, j of rho_(k,j) (M(mu_(k,j)) + lambda'_j M(E_k) - l_(k,j) Delta_k)  on the member's shares,
                 plus for each other member m three draws below(P) of H_glaze/check-pad(pair key, pool id, view, lower party, higher party),
                 added if the own number is the lower, else taken away
view           = H_glaze/check-view(toss seed, check seed, the opened links as 6 bytes each), so members with two views get pads that do not cancel
share commit   = H_glaze/check-commit(pool id, party, check share as 18 bytes, salt)    salt: key(H_glaze/check-salt(fresh bytes, pool id, party))
```

The shares of all members sum to zero if every opened link is true; a false or uneven link passes with chance at most $`(h + 1)P^{-3}`$ in a pool, for $`h`$ honest members and up to the engine's terms, and otherwise ends the pool.

**The coins on the engine.** The caller approves a *request*: the set, the count $`BK_b`$ of attempts, the chain's length $`n`$, far, and $`g`$ = H_glaze/pool-group(the public key). The group fixes all of it but the set and the count $`B`$ of blocks. The members and the coordinator then run one session of unaided Moulin's engine ([code/moulin/mpc](../code/moulin/mpc)) as follows ([code/glaze/engine](../code/glaze/engine)).

```text
task          = design "glaze/pl", kind batch, attempts 0, committee g, signers (each party + 1, rising),
                name H_glaze/pool-task(BK_b as 4 bytes, n as 2 bytes, far as 8 bytes), no resharing
channel keys  = for each other member, by place: key(H_glaze/engine-pair(pair key))
session coins = from H_glaze/engine-coins(64 fresh bytes after the hedge, the task's bytes, party as 2 bytes): 64 bytes of long-term secret,
                then 64 fresh bytes
reference     = the engine's reference string under the seed H_glaze/engine-crs(g)
pool id       = 32 bytes of H_glaze/pool-id(the engine's digest after the final check), which every member's nonce makes new
rounds        = the nonces; upload with the commitments to tosses 1 to 3, joint key with toss 1, and products; the program's openings; the final check, with tosses 2 and 3
```

*Layout.* Ciphertexts are numbered from 0: first $`\lceil 2BK_b/16384\rceil`$ MAC stacks of three key and three mask ciphertexts (with the products of each key ciphertext and each mask ciphertext), then the groups of the kinds one, pair, base and five, each kind with $`\lceil u\,BK_b/16384\rceil`$ groups for its $`u`$ units an attempt. Unit $`r`$ of attempt $`k`$ of a kind is unit $`ku + r`$, in group $`\lfloor(ku + r)/16384\rfloor`$ at slot $`(ku + r) \bmod 16384`$. The engine opens the square of each source at the used slots, and no other slot of a pair. The layout keeps each row of $`B^2`$ at 19 or less, under the engine's cap of 24. A request whose layout would pass 176 ciphertexts or 192 pairs is refused; two full layouts (32,768 attempts) fit at every chain of Table 1. A request is also refused if its chain is longer than 22, or if its set does not rise, has another size than the row's count of signers or names a party outside the row, and a member refuses a request for another public key or set than those of its own key.

| Kind | ciphertexts | pairs | units of attempt $`k`$ |
|-|-|-|-|
| one | sign, twin | (sign, sign), (sign, twin) | $`n - 1`$: chain bits $`0, \dots, n - 3`$ as units $`0, \dots, n - 3`$; sign 3 of $`J`$ as unit $`n - 2`$ |
| pair | sign, sign | both squares, (sign, sign) | 1: chain bits $`n - 2`$ and $`n - 1`$ |
| base | three signs, twin | three squares, the three products, (third sign, twin) | 1: signs 0, 1, 2 of $`J`$ |
| five | sign, five twins | the square, (sign, twin $`j`$) for $`j \lt 5`$ | 3: signs 4, 5, 6 of $`J`$ |

*Program.* A sign is $`a/\sqrt{a^2}`$ for a slot $`a`$ whose square the engine opens, with the root below $`P/2`$, and a bit is $`(1 + \text{sign})/2`$; a square that is 0 or no square ends the session. Each product of a sign $`s`$ with a shared value $`y`$ opens $`y - b`$ for a twin $`b`$ of $`s`$ and gives $`((y - b)a + ab)/\sqrt{a^2}`$. In round 0 the keys of each MAC row open their difference (first less second), the chain starts at $`v = b_{n-2}(1 + b_{n-1}(1 + \mathrm{top}))`$ with $`\mathrm{top} = \mathrm{far}\cdot\mathrm{unit}^{-1} - n`$ modulo $`P`$ and $`\mathrm{unit} = 3 \cdot 2^{37}`$ ($`\ln 2`$ in score units), and the table forms the product of its signs 0 to 2 by sign 2 (twin 0). In each round from 0 the chain takes its next bit $`i = n - 3, \dots, 0`$: $`v \leftarrow (y + s_iy)/2`$ with $`y = 1 + v`$, under the twin of bit $`i`$. The table is $`\mathrm{COMB}[J] = \sum_S c_S\prod_{i \in S}s_i`$ with $`c_S = 2^{-7}\sum_J \mathrm{COMB}[J]\prod_{i \in S}(2J_i - 1)`$. In round 1 each leaf $`(x, z)`$ merges the forms of the first three signs by sign 5 (where sign 3 is out, twin $`2x + z`$, with sign 4 given by $`x`$ and sign 6 by $`z`$) or by sign 4 (where sign 3 is in, twin $`2x + z`$, with sign 5 given by $`x`$); in round 2 leaves merge by sign 6 (twin $`2b + x`$ for the side $`b`$ of sign 3); in round 3 by sign 4 (twin 4) where sign 3 is out and by sign 5 (twin 4) where it is in; in round 4 by sign 3. In round $`\max(n - 2, 5)`$, $`E = K\cdot\mathrm{unit} + \text{table}`$ opens less mask 0 of its row.

*Outputs and pads.* Row $`k`$ lies at places $`2k`$ and $`2k + 1`$ of the stacks, with masks 0 to 2 at the first place and 3, 4 at the second; mask 0 carries $`E_k`$, and masks 1 to 4 are $`\mu_k`$. After the final check each member holds its shares of $`E_k`$, $`\mu_k`$, the key $`\Delta_k`$ at the first place and the MACs $`\Delta_kE_k`$, $`\Delta_k\mu_{k,j}`$, with the link of the keys and the tie of $`E_k`$ folded in. For each other member it then draws 23 values below(P) for each attempt from H_glaze/pads(pair key, pool id, the session's sid, lower party, higher party), and adds them toward a higher number and takes them away toward a lower one, on $`E_k`$, the four $`\mu_{k,j}`$, the three parts of $`\Delta_k`$ and the fifteen of the MACs, in that order. Its coins are these shares, attempt by attempt, in one value that names the pool id, the set, the member, $`g`$, $`n`$ and far and cannot be copied (`take_coins` consumes it). Pool1 uses the coins up and refuses coins that name another id, set, member, key, chain or far.

## 8. Steering

Every party and the coordinator compute the pick of an attempt from public values: $`\mu`$, the opened sum of cells $`x`$ (6 polynomials of values in $`[0, 1024)`$), $`T`$, $`\mathbf{A}`$, $`\mathbf{t}_0`$ and dev2.

```text
Steer(mu, x):
 1  W = (8184 x + 4092 T) mod q;   phase(v) = ((v << 16) + q // 2) // q mod 2^16
 2  r_0 = (((isqrt(dev2^2 + 49 * 2^26 // 12) * 24 // 10) << 16) // q) >> 4;   r_1 = dev2 * 24 // 10;   coarse(v) = ((v + 8) >> 4) mod 256
 3  for b = 0..7:  c1 = coarse(phase(W) + phase(X^b A_1) + 2048), coefficient by coefficient, with A_0 and A_1 the first two columns of A
        for e = 0..511:  c0 = coarse(s_e phase(X^(e mod 256) A_0)), with s_e = 1 for e < 256 and -1 otherwise, and phase(-y) read as -phase(y) mod 2^16
            u = c1 + c0 mod 256;   score = sum over all coefficients of max(r_0 - min(u, 256 - u), 0)^2
    keep the first (b, e) in this order with the least score
 4  U = (s_e X^(e mod 256), X^b, 0, 0, 0);   (hi, lo) = Decompose(W + A U mod q)
 5  near[0..5] = the six places (row, coefficient) of largest |lo|, by falling |lo|, the first in order at a tie
 6  for choice = 0..63:
        w1 = hi, moved at near[n] for each set bit n of choice: +1 mod 16 (m = 1) if lo >= 0 there, else -1 mod 16 (m = -1)
        ctilde = H(mu || w1Encode(w1)), 48 bytes, as FIPS 204;   c = SampleInBall(ctilde)
        skip c unless admissible: with u = c c*, 10^4 (sum u_t^2 - 49^2) <= 4476^2
        if x[0][0] mod 16 = 0: return (U, w1, ctilde, c)
        score = sum over coefficients of cost, where y = lo - 2 gamma2 m + (c t0), g = gamma2 - |y|, cost = max(r_1 - |g|, 0)^2,
                taken as is where g >= 0 and as 2 r_1^2 - cost where g < 0
 7  return the admissible choice of least score, the first at a tie; if none is admissible the attempt is void
```

The reference's SampleInBall reads 256 bytes of its stream, above the least limit that FIPS 204 allows (221 bytes, Appendix C). These fall short with chance under $`2^{-425}`$ on ML-DSA-65 and $`2^{-331}`$ on ML-DSA-87, and the reference then goes on with the entries placed so far and does not abort. [Lemma 3 on calls](../proofs/glaze-calls.md#2-public-streams-of-fixed-length) prices this inside the slack of the term $`\varepsilon_{\rm run}`$ of the proof, for each limit that Appendix C allows.<sup>proof</sup>

## 9. The session

A party keeps its pool in memory only. The crate's signer holds one pool: Pool2 to Pool7 name none and act on it, and a Pool1 that passes drops the pool before it with all its blocks. Each block passes through the states Fresh, Committed, Bound, Proved and Used, never back. From Commit on, $`k`$ is the place in block $`b`$, and $`E_k`$, $`\mu_k`$, $`\ell_k`$, the shifts and the rotation of this attempt are those of number $`bK_b + k`$.

The pool's own steps Pool1 to Pool7 run once each and in that order: a step before its turn or a second time is refused. Pool1 takes the coins out, so a second Pool1 under one pool id finds none. A step takes its state in one atomic act. It first checks the state, the lengths and, from Commit on, that the pool id of the request is that of the pool on which the step acts. A refused step changes nothing unless it says so.

Messages are unsigned. A failed test names a party only as far as the channel authenticates it. A reply whose view differs from the party's own names nobody, since the coordinator can show members different views. A value at the party's own place that misses its commitment in (V3), (V3a), (V3c) or (V9) names nobody either, since only the coordinator can have changed it.

Once Prove has taken a block, it wipes the block's directions, indices, coins, salts and mask seed, whatever its outcome, and the leaf if its proof fails. Of its secrets it keeps only the named attempt's nonce. Beside it, it keeps the content, $`k`$, the pick, the scores of the request and the share of the link that it sent, which (V16) reads as its own. The caller may retire any block of a ready pool, which is then Used and wiped; its choice reads public values only.

**Table 2.** Messages, with lengths in bytes ($`K_b`$ attempts in a block, $`d`$ the depth of the pool's tree, $`\pi`$ the argument's length).

| Step | Coordinator to party | Party to coordinator |
|-|-|-|
| Pool 1 | pool id, $`T`$, the set, $`B`$ (36 + 2T) | root, toss commit, check commit (192) |
| Pool 2 | every root, toss commit and check commit (192 T) | secret (32) |
| Pool 3 | every secret (32 T) | link shares of every attempt (24 B K_b) |
| Pool 4 | the opened links $`\ell_k`$ of every attempt (24 B K_b) | check secret (32) |
| Pool 5 | every check secret (32 T) | share commit (64) |
| Pool 6 | every share commit (64 T) | check share, salt (50) |
| Pool 7 (delivery) | every check share and salt (50 T) | none |
| Commit | pool id, block (34) | pad commit, padded cells (64 + 1,920 K_b) |
| Reveal | pool id, block, len, M, every pad commit, padded sums (38 + len + 64 T + 1,920 K_b) | pad seed (32) |
| Score | pool id, block, every pad seed (34 + 32 T) | sent score of each attempt (6 K_b) |
| Prove | pool id, block, attempt, every sent score of it (36 + 6 T) | the prover's view (content, attempt, sent score), link share, opened leaf, salt, path, block commit, path, proof (72 + 24 + 6 * 1,035 + 24 + 128 d + 64 + 4 + π) |
| Answer | pool id, block, the others' replies to Prove, each after its length | masked response (3,680) |

```text
Pool1(pool id, T, set, B):     (V1) the share lies below 2^40, is the rest at N = T, and is zero if the rest is; T is the row's, the set is increasing, below N, holds the party and is the set of the party's key; B > 0, the pool id is not the party's last, and the coins it holds are for this pool id and this set, number B K_b, and are used up;
                               the party's key was dealt under the group's public key and tested under its row (draw variances, m0 and b), share and rest have the scale D of the row's T and N,
                               its pair keys with the other members of the set are not zero and all differ, its own key is not zero and differs from each pair key,
                               and its coins name this party, this key, the row's chain and far;
                               the pool is refused if an entry of some a needs a fifth digit in base 9 (beyond 3,280), which the argument cannot hold, and the coins stay used up
 1  the call's stream is H_glaze/pool(fresh bytes, pool id, party);  draw from it each attempt's values (section 6), then each block's mask seed, then each leaf's salt;
    compute the block commits, the leaves and the root
 2  secret, check secret = the next 32 bytes of the stream each;  send root, toss commit, check commit
Pool2(roots, commits, checks): (V2) the party's own root, toss commit and check commit stand at its place
 3  keep them;  send secret
Pool3(secrets):                (V3) each secret opens its toss commit, else name its party;  compute the toss seed and lambda';  send the link shares
Pool4(links):                  keep the links;  send check secret
Pool5(check secrets):          (V3a) each opens its check commit, else name its party;  rho, the check share and its commit;  send the share commit
Pool6(share commits):          (V3b) the own share commit stands at its place;  send the check share and salt
Pool7(openings):               (V3c) each opening meets its share commit, else name its party;  (V3d) the check shares sum to zero, else the pool ends;  the pool is ready
Commit(pool id, b):            (V4) the pool is ready (Pool7 passed) and b is a Fresh block of it
 4  the call's stream is H_glaze/commit(fresh bytes, pool id, party, b);  pad seed = 32 bytes of it;  cm = H_glaze/pad-commit(pool id, party, b, pad seed)
 5  for each attempt k of b: the nonce and its cells (section 6); pad = 1,536 values: 2 bytes little-endian each, mod 1,024, of H_glaze/cell-pad(pool id, party, b, pad seed, k as 8 bytes)
 6  send cm, then pack10((cells + pad) mod 1024) for each attempt
Reveal(pool id, b, M, cms, sums):   (V5) M is the message the application approved for this pool's key and set;  (V6) b is Committed;  (V7) cms holds the own cm at its place
 7  mu = H(tr || 0 || 0 || M), as FIPS 204 with an empty context;   content = H_glaze/content(pool id, toss seed, b, each member, mu, each cm, sums);   b is Bound
 8  send pad seed
Score(pool id, b, seeds):      (V8) b is Bound and not scored;  (V9) each seed opens its member's cm, else name the member
 9  x_k = (sums_k - sum of every member's pad_k) mod 1024 for each attempt;   pick_k = Steer(mu, x_k)
10  o_k = (E_k + the dithered score in units, section 6) mod P where pick_k exists, else 0, with dithers from H_glaze/score(fresh bytes, pool id, party, b);  send each o_k
    (if some |kappa c| passes b, which (K3) excludes, the step names nobody, sends nothing and stores nothing)
Prove(pool id, b, k, o_1..o_T):    (V10) k < K_b, and b is Bound and scored; from here it is never Bound again, and it is Used unless step 11 makes it Proved;  (V11) pick_k exists and the own o_k stands at its place
                               (V12) sum of the o is in [level, level + window) as an integer in [0, P)
11  link = mu_k + lambda' E_k;  send the view (content, k, own o_k), then the link, the opened leaf, its salt and path, the block commit and its path,
    and the proof of section 10;  b is Proved
Answer(pool id, b, replies):   (V13) b is Proved; from here it is Used whatever follows;  the request holds exactly one reply for each other member, in the order of the set, and nothing after them;  for each other member l:  (V13') its view is the party's own (the content and k of this party's Bound block, and as score the o_l of this party's Prove request), else name nobody;  (V14) its leaf opens to its root at place B + bK_b + k and its block commit at place b;
                               (V15) its proof verifies on the statement of section 10 with that o_l and its link;  else name l
                               (V16) the links of all members sum to the opened l_k of Pool4
12  z = y_1 + c shat_1 D^-1 + sum over other members l of (r_il if l > i, else -r_li) mod q, where r_il = 1,280 values: 10 bytes little-endian each,
    mod q, of H_glaze/mask(pair key il, content, bK_b + k as 8 bytes);   b is Used;   send pack23(z)
```

**The coordinator** makes a pool and forwards each pool round's replies to all members, summing the link shares of Pool3 into the opened links. It commits blocks one at a time before the message. Then, for each block in turn, it sends Reveal with the sums of the padded cells, and then Score. It opens the sums as in step 9, steers each attempt, and names the first attempt whose pick exists and whose sent scores sum into the window; if there is none, it takes the next block. After Prove it sends each member the others' replies, and after Answer it combines. The sums, steering, the test of the window and Combine are calls of the crate, and the requests of this section and the choice of the attempt run in its tests only. [Table D of the proof](../proofs/glaze.md#the-deal-the-reservation-and-the-coordinator) gives the inputs of the coordinator, and it binds.

```text
Combine(pick, z_1..z_T):
 1  z = U + sum of the z_i - c u_01 mod q, centred, with u_0 the vector of section 5 (bold there), 0 if the key's T is below 13 or equals N;   r = A z - 2^13 c t1 mod q;   h = 1 where HighBits(r) differs from w1
 2  if max |z| < gamma1 - beta, UseHint(h, r) = w1 everywhere and h has at most 55 ones: return sigEncode(ctilde, z, h)
 3  else return nothing, and take the next block
```

## 10. The argument

The argument is SmallWood [[Feneuil, Rivain 2025](https://eprint.iacr.org/2025/1085)] in its first version, over $`\mathbb{F}_P`$: section 3 of [ePrint 2025/061](https://eprint.iacr.org/2025/061) as posted in January 2025, with one polynomial for each kind of constraint, where the standalone paper batches both kinds. The block's mask is committed before the toss together with its degree test, so that the mask is bound to one vector. Each coefficient of the combinations in the degree test and in the batching of constraints is drawn on its own and uniformly, never as a power of one value. Its parameters, its relation (the ranges in balanced base-9 digits, the bound $`\lVert\mathbf{a}\rVert \le 2^{12} + 5`$ on the direction, the one-hot indices, the shells, $`\varsigma`$, $`\mathbf{f} = \tilde O\mathbf{a}`$, the cut of the inner product, the score with its slack, and the link) and its byte formats are those of [code/glaze/proof](../code/glaze/proof) (`relation.rs`, `params.rs`, `proof.rs`).

It has two sets of parameters, `level192` and `level228`. Table 2 prints the first. In the second a leaf's salt takes 32 bytes in place of 24, and a digest of the argument 64 in place of 48. In the first set a block commit and a leaf digest hold 48 bytes of hash, filled with 16 zero bytes to 64 in the pool's tree and in Table 2. No step tests that these bytes are zero in another member's block commit: (V14) reads all 64 as sent, and (V15) the first 48.

A quantum search halves these levels, to about 96 and 114 bits of calls in sequence. [A proof on paper](../proofs/glaze-quantum.md#2-the-theorem) covers calls in superposition at both sets, for a dealt key and static corruption, with KMAC and the hashes as oracles. Its terms in these calls are $`2^{-29.6}`$ at $`2^{96}`$ calls in $`2^{64}`$ layers for the first set, and $`2^{-35.2}`$ at $`2^{128}`$ calls in $`2^{64}`$ layers for the second.<sup>[computed](../code/calc/variants/glaze_quantum_terms.py)</sup> [A bound in Lean](../proofs/pingo-quantum.md#8-robust-pingo-and-glaze) covers calls in superposition at both sets, for exact draws of the salts and of the values that a block's mask seed gives, with no term for this seed. At the first set the bound is trivial once the number of calls times their depth reaches $`2^{190}`$, or from $`2^{125}`$ calls at any depth; at the second set, from $`2^{225}`$ and from about $`2^{168}`$ calls. These points hold at the latest: where the terms match in size, their sum makes the bound trivial sooner.

The statement of a member's proof holds its name (2 bytes), the content, the attempt's number, $`c`$, $`\tilde O`$ of its rotation seed, its shifts, `LOW` and `HIGH`, $`\lambda'`$, its $`o`$ and link, $`b`$, half_b2, $`m_0`$, its block context and block commit, and its opened leaf.

## 11. What the caller must ensure

### Approvals and names

Before Reveal, the application approves each message for one key and one signer set, $`(g, S, M)`$, and passes the approval only to a call on a pool of that key and set. An approval serves no other key ([the same approved bytes sign under two keys](../code/experiments/attacks-glaze/tests/copies_names.rs)). It is for one party and serves no other party of its host. Empty bytes approve the empty message ([3 signatures on it](../code/experiments/attacks-glaze/tests/copies_names.rs)), so they never stand for a missing approval. No step spends an approval: it serves each block on which the caller passes it, so one pool can give up to $`B`$ signatures on $`M`$ ([3 signatures from 3 blocks](../code/experiments/attacks-glaze/tests/copies_names.rs)).

In this section the calling program of a party stands for its whole host, the machine with one store of [Table D](../proofs/glaze.md#the-deal-the-reservation-and-the-coordinator), with all parties and processes that use this store. The name $`g`$ hashes the public key alone. The calling program therefore refuses a dealt key whose $`g`$ it already holds, for any of its parties, from another deal, a key generation or a recovery ([forgery once Reveal does not compare names either](../code/calc/security/attacks-glaze-host-races.py)). It ends a key generation that gives a $`g`$ which it holds from a deal or under another identifier (a Load or a recovery that passes drops the other key, as [key generation](glaze-keygen.md#5-what-the-caller-must-ensure) says). A calling program that drops a key drops with it, in each of its processes, the key's pools, coins, approvals and [installed tables](glaze-centred.md#8-what-the-caller-must-ensure), and all that was loaded or formed from the key, and it ends each session of the engine under the key.

An approval comes to the calling program with the dealer and list of its deal ([with no dealer and list a late approval forges under the next key](../code/calc/security/attacks-glaze-host-races.py)), and the calling program takes it only while it holds this deal under $`g`$. It files the approval under this name and, at each Reveal, compares it with the name under which the pool's key was loaded. This comparison is a second guard: with it alone dropped, no order of steps forges. A crash inside a drop leaves the approval for the next key under $`g`$ only once the mark on disk and the ending of what is left are dropped too, and an approval filed just after a drop does so only once the lock is dropped as well ([a bounded search on a model of the calling program](../code/calc/security/attacks-glaze-host-races.py)). For a generated key the name is kid or gid. A drop names its deal and acts on no other ([a late word for another deal erases the live key](../code/calc/security/attacks-glaze-host-races.py)). It does not bar this deal, so a repeated message of step 3 of the reservation can bring the key back while its digest is stored, or under a listed key after the dealer is corrupted, with its count and its stop ([under listed keys, or while a signed key is still kept](../code/calc/security/attacks-glaze-deal-words.py); [not after the second time, or once the signed key is erased](../code/calc/variants/glaze_deal_inputs.py)).

### Locks and drops

The taking of a key or of an approval, a load and the start of a key's drop each run under one lock over all processes of the host, with the test on $`g`$ and the write as one act ([a taking with test and write apart loses the true key](../code/calc/security/attacks-glaze-host-races.py)). A load tests that the host holds $`g`$ under the name stored with the entry under its tag, and a drop also ends each load that has begun. From the start of a drop until all that it covers is gone, in each process and on disk, no load and no taking under $`g`$ passes, also after a restart.

To this end the start of a drop writes a mark under $`g`$ that holds the name being dropped and 32 fresh bytes from a sound source, which distinguish it from the mark of an earlier drop of this name. A process that finds this mark, at its start or at a load, continues the drop of this name alone. A mark that cannot be read refuses each load and each taking under $`g`$, and is never read as absent. Each erasure on disk, and the clearing of this mark and no other, runs under the lock with its test of the name (for the clearing, also of the bytes), and only while the mark stands; otherwise a late process would erase what a later taking wrote ([the entry of a later taking is lost](../code/calc/security/attacks-glaze-host-races.py)). A test that a part is gone counts only for the bytes that were read before it began ([a late process clears the later mark; the forgery needs the comparison and one more rule dropped](../code/calc/security/attacks-glaze-host-races.py)), and a report of it from another process names those bytes. Each taking, and each other write of a name under $`g`$, ends in each process every approval, pool, coin, session and loaded key that a lost name or entry has left under $`g`$ ([after a lost name a pool or an approval is left, and forges without the comparison](../code/calc/security/attacks-glaze-host-races.py)). No byte names a deal, so the calling program keeps that name itself ($`g`$ with the dealer and the list of holders), and the dealer reserves its key as described under the reservation below.

### Pools, fresh bytes and the count

A party's pool, its coins and its session of the engine live in memory, serve one signer set, and are never copied, stored or resumed, since a copy that answers one attempt under two challenges gives its share away ([share and forgery at 8 of 8 and 5 of 7, beside <i>T</i> − 1 cheaters](../code/experiments/attacks-glaze/tests/copies_uses.rs)). Each call that takes bytes gets fresh secret ones: 32 at a step of a party, and 64 at the start of the engine. By the hedge, bytes that others know or choose do no harm while the own key stays secret and no party takes one value twice at the start of the engine ([Corollary 4](../proofs/glaze.md#theorem)). After a refusal the calling program does not pass the same request with the same bytes to that step again; no call tests this. [The bound on paper](../proofs/glaze-calls.md#1-refused-calls) reads this duty only after a refusal that spends. A Prove that was refused may come again. Each act of a calling program (a start of the engine with its request, the reference string of each call of the engine, a taking, load, Keys, Recover or Install, a new signer, the handing of coins, a retirement, a drop, a restart, the approval passed at Reveal) is chosen on public values only, as that file defines them.

The dealer's own draws take no hedge, so its seed, its keys and the coins of its ciphertexts come from a sound source. So do the calling program's draws of a listed, signed or signing key, of a key of a link, tag or handing, and of the coins of a signature.

A caller that doubts its source writes a count over a fixed field of 8 of the 64 bytes at the start of the engine, so that no value repeats. It keeps one count for all processes of the party under the key, raised on disk in one atomic act before each start, which no restart or restore sets back and which a drop of the key keeps. [Theorem 4.1 on deals](../proofs/second-committees-pingo-glaze.md#the-theorem-on-deals) takes it that no count is lost, so a count that cannot be read refuses the start and is never read as zero. A new disk holds neither this count nor a stop, so a key that comes there by a copy or a recovery takes both from a place that outlasts the disk, or it has neither guard ([each of six events repeats the nonce once its rule on the count is dropped](../code/experiments/attacks-glaze/tests/sources_repeat.rs)). No source can then repeat the value, and 56 bytes of a sound source remain. A count that is added or joined by exclusive or does not serve, since a chosen source cancels it, and a clock repeats within a tick; both can give the share away ([an added count, one joined by exclusive or and a clock each gave share and forgery at 8 of 8, from two pools and 3 or 4 releases](../code/experiments/attacks-glaze/tests/sources_repeat.rs)), where a written count gave nothing in four pools. Bytes repeated at the start of the engine repeat its values ([id and coins return on the lattice engine](../code/experiments/attacks-glaze/tests/sources_engine.rs); with all bytes repeated, [3 releases gave share and forgery](../code/experiments/attacks-glaze/tests/sources_repeat.rs)), a copy can answer each step twice, and two releases on one nonce give the share away, as in unaided Moulin.

Beside a known source, whoever reads the own key, at the dealer before its erasure or in the store at any later time, learns all draws of the party: [one proof shows κ, latent and share of <i>E</i>, and the engine runs again to each <i>E</i>, 36 of 36](../code/experiments/attacks-glaze/tests/sources_known.rs). A generated own key also follows from the stores of all other parties, from the runs of any $`T`$, or, where all sets serve, from the stores of any $`T`$ ([all three cases at 5 of 7; one store or run fewer gives 4 or 5 of 6 pair keys](../code/experiments/attacks-glaze/tests/sources_own_key.rs)). A key that comes with no own key is not read but dealt again, and each entry of a dealt key, with a list or with none, names [its version](glaze-centred.md#3-the-list-the-key-check-and-the-nonce).

### Binding

A party refuses a pool id equal to its last. A pool is bound to one key (the toss reads tr), and its coins and MAC keys serve that pool, that key and that row alone: coins made for another row, such as 8-of-8 coins in an 8-of-12 signer, raise the lack of an attempt to about $`2^{-52.4}`$.<sup>[computed](../code/calc/security/attacks-glaze-other-coins.py)</sup> The calling program starts a session of the engine only on a request built from the row of the party's own entry, as [Lemma 5.5 on deals](../proofs/second-committees-pingo-glaze.md#one-entry-for-a-session-and-its-pool) needs. For a key with no list no call tests this. A test at the taking that the row has the size of the set stops the false entry that this rule guards against. One approval of a message serves every block that its session uses. Pair keys are 32 secret bytes that the key's generation gives each pair of members for the life of the key, and it gives each member its own key.

Commit needs no approval, so a coordinator can make a party commit its whole pool ([16 of 16 blocks](../code/experiments/attacks-glaze/tests/copies_names.rs)), at about 30 kB of memory (39 kB at ML-DSA-87) per attempt. The caller bounds the pool and retires blocks with no pass. A retirement names a block by number and acts on the pool that the party holds at the call. A host that keeps a spare pool for a set holds it in a second signer on the same key, since the proof covers concurrent pools. A signer of the crate knows only its own last pool id, so the host gives neither signer coins under the id of the other's last pool or of coins that the other holds, with this test and the handing as one act. It ends a key at both signers, and an approval by retiring in each signer the blocks that are bound under it there. The proof's cap of $`2^{72}`$ attempts counts all attempts of pools whose toss has begun, dropped pools included.

### Timing

The time and the memory access of a party's steps depend on no secret beyond what this file opens:

- the seed of $`\mathbf{A}`$ and $`\mathbf{t}`$, for a dealt key from the step in which the deal goes on (before it, time and memory access of the dealer show of them only the places of refused words in ExpandA; the crate marks both as open at the draw, so no test covers this rule, as [the proof's limits](../proofs/second-committees-pingo-glaze.md#limits-for-glaze) say);
- each value that a party sends, from the step that sends it;
- the verdicts that end a step: K1 to K4; the dealer's tests of the size and of the sum of shares and, at $`N = T`$, of rest against share, which an honest deal always passes; its test of a zero rest; the test of the share in (V1); the tests of a load with a list (digest, size, at $`N = T`$ share against rest, and the comparison of $`\kappa`$); the tests of `key::from_dealer` (the version, the row's numbers, a zero rest, the repeated KeyCheck against the dealer's $`\kappa`$, K1 and the sign of $`\kappa_0`$); the tests of pair keys and of the own key in (V1), at the dealer and at the start of the engine; the fit of $`\kappa c`$ under $`b`$; and the argument's tests of ranges and of the party's own leaf, block commit and link;
- the counts of tries of section 6, of the pieces of the deal at $`N = T`$, of `below`, of the argument's field elements and of the engine's draws by rejection, where the value kept does not depend on the count;
- the verdicts of [the engine's checks](moulin-unaided-engine.md#7-checks-and-rules);
- and the start of the argument's proof of work, a hash of the hedge at Prove.

### Keys and tags

The key comes from a dealer that the parties trust, with $`\mathbf{t}_0`$ and, in secret and unchanged, with the share, rest and $`\kappa`$ of each set, under the duties of section 5. No hash covers $`\mathbf{t}_0`$, so a party takes it from the dealer with its key, and no step of a party tests a share against the public key. A channel or a store that carries a key therefore also carries a tag over the group's $`g`$, the row, the set, the party's number, the version, the share, the rest, $`D`$, $`\kappa`$, the pair keys, the own key, the dealer's string of section 5 and the description ($`\mathbf{t}_0`$, $`\mathbf{u}_0`$ and the argument's set). The party tests this tag at each load and forms $`\kappa^{-1}`$ and $`\varphi`$ again from the tagged values. In a store the tag also covers the name of the deal, and in a handing the digest of the reservation. The tag takes a key that the adversary lacks; a bare digest finds faults only, and stays as secret as the share. A writer who sees whether a load passes reads the store byte by byte, under a tag too ([15,570 loads give <b>s</b><sub>1</sub> of an entry at 8 of 8, and 93,111 all secrets of a string at 5 of 7](../code/experiments/attacks-glaze/tests/loads_store.rs)), so nobody else writes it.

No step compares $`\mathbf{t}_0`$ or the argument's parameters between parties, so all take them from the dealer's one description of the group, and $`K_b`$ from the row's table. A party builds the group from the row's table and the dealer's description and changes none of its numbers, since (V1) compares the variances, $`m_0`$ and $`b`$ alone. A group with a lower level or a shorter chain still signs ([on the crate, with the group changed by hand](../code/experiments/attacks-glaze/tests/loads_groups.rs)), and at 8 of 8 seven cheaters get the key from 144,000 chosen releases at level 0 and from 150,000 at a chain of 4 ([counts on a model of one signer](../code/calc/security/attacks-glaze-bent-tests.py)). An argument with no repetition of the combination [lets a false score leave](../code/experiments/attacks-glaze/variants/loads-argument.out). For these reasons [the crate's group](../code/glaze/core/src/session.rs) cannot be changed, and the calls of the argument take its two sets of parameters alone. A real key generation takes the dealer's place in other forms. For N > T the one procedure that this file and its code give is [rime-wider's deal of big keys](rime-wider.md#11-keys-with-every-group-of-each-size-for-a-test-of-the-callers-own). The coins come from the engine of [code/glaze/engine](../code/glaze/engine), which the caller runs and whose outputs it passes to each member, or from a dealer in tests.

### The reservation

A false deal under a copied public key would bar the true one at each host that it reaches first ([an honest holder was lost, played with the other rules of the reservation beside Table D of the proof](../code/calc/variants/glaze_deal_inputs.py)). The dealer therefore reserves its key before anyone sees it; no call of the code does this. [Table D of the proof](../proofs/glaze.md#the-deal-the-reservation-and-the-coordinator) gives the inputs of its steps, and it binds. Two times are set before the deal, and the clock of a host never goes back, as [Proposition 6.1 on deals](../proofs/second-committees-pingo-glaze.md#no-other-dealer-bars-a-ready-holder) needs. A deal lives in one process, and it is never stored or resumed. Only the ciphertexts of step 3 with holder, set and row, the second time, the digests, the description and the public strings may go to disk, and only after step 2. A dealer that keeps them writes them all in one atomic act before the first entry leaves, since a crash inside step 3 would otherwise leave a public key with too few holders ([an honest holder was lost](../code/calc/variants/glaze_deal_inputs.py)); a dealer that keeps none bears this risk. The dealer's string does not show that any holder holds an entry.

1. Once the key check has passed, the dealer sends each host, on its own link, the second time and the digest H_glaze/reserve(the dealer's name, the public key), where the name is the public key that authenticates this link. The host takes digests only from dealers that its application lists, and bounds them, with the bytes of the entries under them, for each dealer apart. It stores name, digest and second time durably, once for each pair of name and digest and in the order of arrival, and confirms, by a tag or signature on this name and digest under a key that the adversary lacks, which the dealer tests. It refuses a new digest whose second time has come, and it drops no digest before its second time or while it holds the key. A confirmation also names the host and the step, and the dealer counts only one on its own digest, from this host and for this step, since a late one of a dropped deal would else count for the next ([an honest holder was lost, under listed keys](../code/calc/variants/glaze_deal_inputs.py)). The host takes a key only from the dealer of the oldest stored digest that this key fits, and refuses a key that fits none. A key fits a digest that is the hash of this key and the name stored with the digest, since a corrupt host can pass the true digest to a false dealer ([an honest holder was lost](../code/calc/variants/glaze_deal_inputs.py)).
2. The dealer hands out nothing, the public key included, until all hosts have confirmed and it holds a key of step 3 for each holder that signs one. At the first time it stops waiting. It erases and drops the deal, or, if the holders whose host confirmed and, where entries go in ciphertexts, whose key it holds still hold a listed set after the further losses that the application must bear, it goes on and counts the others as lost. It does not go on once the second time is near, as Table D says. At the second time it sends no entry more, and it erases all secrets of the deal that it still holds. A cheater confirms too, so a single set would give it a veto for the life of the key ([one cheater kept a veto at 3 of 4](../code/calc/variants/glaze_deal_inputs.py)).
3. It hands out the keys, which tells the hosts that the key serves, and before the first entry or the public key leaves it erases all that section 5 lists and the coins of each ciphertext, which are fresh for each one, with the secrets formed from them, whatever holders say. With no ciphertext an entry, with all that its holder takes beside it, lives until its handing ends, at the latest up to the second time. To send an entry again it keeps only a ciphertext of the entry with all that the holder takes beside it (pair keys, own key, description, the string of section 5, the digest of step 1 and their tag), which the holder alone can open, and which nobody can change into a ciphertext of related values (security against chosen ciphertexts), under a key that the set-up lists for this holder or that the holder has signed with the name and the digest, until the holder confirms this entry in the same way or the second time comes. This confirmation also names the holder, the set and the row, it counts for this entry alone, and it leaves only once the entry is stored durably. A holder reads string, row, set and number from inside the ciphertext, since a corrupted dealer can send it again beside another string ([a signature on an approval for another deal](../code/calc/variants/glaze_deal_inputs.py)). It refuses an entry with another number than its own, since a cheater can sign this holder's key as its own ([the holder is lost if the word that carries a seal names no receiver](../code/calc/security/attacks-glaze-deal-words.py)). It also refuses an entry whose tag covers another digest than the one under which the host takes the key. Else a second dealer sends a recorded ciphertext on its own link, and the true share signs on the approvals of that deal ([a signature on an approval for another deal, under listed keys](../code/calc/variants/glaze_deal_inputs.py)). A holder signs one key for a name and digest, which opens entries of this pair only, stores its secret part before it confirms in step 1, and answers a repeated message with the same key, since a second key in place of the first would open no entry ([an honest holder was lost](../code/calc/variants/glaze_deal_inputs.py)). A holder with no entry is a lost party. One seal under another holder's key can put $`T`$ shares of a set beside the cheaters with no retry, and so can one handing that carries an honest party's entry where a holder gets several entries ([five shares at 5 of 7 and a forgery, in both cases, on a model of the hand-out with true shares and ML-KEM](../code/experiments/attacks-glaze/tests/sources_dealer.rs)). A handing that runs under a cheater's keys gives it a second entry too: [five shares and a forgery at 5 of 7, with one entry for each holder](../code/experiments/attacks-glaze/tests/sources_dealer.rs). So entries go with no seal only if each holder gets one, and if before each send the dealer marks the holder for whom the keys of this handing were drawn, whatever number the entry holds, and drops the send if this holder was marked already ([four shares and no forgery](../code/experiments/attacks-glaze/tests/sources_dealer.rs)). The dealer also forms each seal a second time, from its caller's record of number and key, before it erases the coins ([the second forming drops the deal](../code/experiments/attacks-glaze/tests/sources_dealer.rs)). The holder's key opens a recorded ciphertext at any later time, also after a drop ([the key from a read after a drop](../code/calc/variants/glaze_deal_inputs.py)), so it is as secret as the store, and a signed key is erased once its entries are stored or the second time has come.

Nobody else can form a digest that fits before the public key shows, and a host that stays silent in step 2 has seen a hash only, so it can delay a deal and picks no key, under the rule on time of this section for the seed of $`\mathbf{A}`$ and $`\mathbf{t}`$.<sup>[proof](../proofs/second-committees-pingo-glaze.md#independence-of-a-deal-from-silent-hosts)</sup> (Corollary 5.2, and the proof of Proposition 6.1 for the digest that fits.) After step 2 no word of a holder stops the key. If an application gives a key up for want of holders and deals again, corrupt holders choose among keys, and so does a network that holds entries back until the second time ([three chosen bits in 40 of 40 runs, for holders and for the network; 7 and 3 of 40 if the first key stays](../code/calc/security/attacks-glaze-deal-words.py)). [The bounds of all deals that go on add up](../proofs/second-committees-pingo-glaze.md#the-theorem-on-deals), beside terms for links and ciphertexts, also if their parameter sets, signer sets and hosts are named during the run, each at the worst parameter set of its [class](../proofs/second-committees-pingo-glaze.md#the-game-of-deals). This holds for classical queries, under the rule on time above and caps on deals and ciphertexts that no step keeps. A deal dropped in step 2 then costs $`R Q_h 2^{-256}`$, for $`Q_h`$ hash queries, where one draw of the dealer passes its tests with chance $`1/R`$ or more, and no factor on the bound for a key. With signed keys, the caps of the keys that hosts drew for it also count among the ciphertexts.<sup>[proof](../proofs/second-committees-pingo-glaze.md#the-theorem-on-deals)</sup>

### Limits

Five uses lie outside the model and are not refused.

1. *Repeated source bytes.* Refusing the last pool id is no guard against a coalition. If one pool, or a signer made anew, comes between two with the same bytes, two releases reveal $`\mathbf{s}_1`$ ([share and forgery with one pool](../code/experiments/attacks-glaze/tests/sources_repeat.rs) or [a new signer](../code/experiments/attacks-glaze/tests/sources_engine.rs) in between; with nothing in between, the repeat is refused). An own key that others know, as when it is formed from public bytes, passes every test and leaves a known source unhedged. On the crate at 8 of 8 this let seven cheaters obtain the share and [a forgery](../code/experiments/attacks-glaze/tests/sources_known.rs) in 12 releases. A party resumed after Score proves one attempt again in the same bytes. A different content, score or attempt, however, opens new places. From two proofs of one block, lattice reduction exposes $`\kappa`$, the direction, the radius and the share of $`E`$. From four, interpolation does ([two proofs](../code/experiments/attacks-glaze/tests/copies_proofs.rs); [bad randomness](../security/randomness-joint-test.md#glaze)).
2. *Wrong names.* As only Prove's reply carries a view, the coordinator can take an honest party's reply from another block or pool and replay it unaltered in steps (V3), (V3a), (V3c) or (V9). The replay names that party ([named at all four steps](../code/experiments/attacks-glaze/tests/copies_names.rs)). The party's reply of the same step has the same effect if the coordinator has changed the commitment at its place ([named at all four steps](../code/experiments/attacks-glaze/tests/copies_names.rs)). For a name to count, the channel must bind the sender, its place, the pool id, the block and the step, and must bind each commitment in the same way, separately from the reply that opens it. An honest coordinator tests each reply's length before joining the replies, since a double value alongside an empty one shifts the others' places and makes honest signers name an honest party ([an honest party is named at the four lists of openings; at the three lists of commitments the moved parties refuse with no name](../code/experiments/attacks-glaze/tests/copies_names.rs); [with the test of lengths the sender is named](../code/glaze/core/tests/refusals.rs)). If members hold differing $`\mathbf{t}_0`$ or differing parameter sets for the argument, the run ends with honest parties naming each other ([tests](../code/experiments/attacks-glaze/tests/copies_names.rs)). Differing values of $`K_b`$ end the run at Pool1, or at (V13') with no name, as the padded sums in the content differ in length. That is why the caller gives all members one row and one description from the dealer.
3. *A key check on a key in use.* The check then reveals its verdict on a rest, and [the proof](../proofs/glaze.md#the-key-check-over-all-sets) leaves it out. Repeated under the dealer's version, the check reproduces the first verdict, and a different version is refused on a public field ([tests](../code/glaze/core/tests/keys.rs)). A different program for KeyCheck, run on the same weights and rests, could fail a key that had passed. The chance is as high as $`2^{-34.6}`$ (the worst of four other programs in double precision, which the linked script runs against the first), and as high as $`2^{-11.4}`$ if the program raised $`\kappa_0`$ by one unit more.<sup>[estimated](../code/calc/variants/glaze_two_builds.py)</sup> If the first check waits until a set asks for a pool, it refuses at the rate at which keys fail, $`10^{-4}`$ to $`10^{-2}`$ per key. The check of a dealer that keeps its seed and adds a set later does the same. A key kept minus the sets that failed reveals the same verdicts. These variants are tempting when there are too many sets to hand out, as with all sets of 17 among 25 (735,471 rests for each party). A key whose list has few sets tolerates few lost parties. Among 25 with sets of 17, a key needs at least 4, 11, 42, 181 and 949 sets to tolerate any $`f`$ losses, for $`f = 1`$ to 5, since a set leaves out 8 parties and so survives only $`\binom{8}{f}`$ of the $`\binom{25}{f}`$ choices of lost parties.
4. *A share altered on arrival or on loading.* For N > T, the sum of the honest responses then carries a fraction of the hidden piece. On the crate at 8 of 12, three releases disclose the key if a share loads as zero, with flipped bits or from another set ([seven cheaters, up to a forgery](../code/experiments/attacks-glaze/tests/loads_shares.rs)). Where there is no list, `key::from_dealer` refuses a zero rest, reruns the key check and accepts no other $`\kappa`$. (V1) also tests that the share is below $`2^{40}`$, is equal to the rest at $`N = T`$, and is zero if the rest is ([tests](../code/glaze/core/tests/keys.rs)). [Without the check](../code/experiments/attacks-glaze/variants/loads-kappa.toml), a key at 8 of 8 signs under another party's $`\kappa`$, and 2,000 releases show the line of the rest at 39 of 128 roots (one release at none). The key also signs under $`\kappa = 3{,}000`$. There, 64 releases show the line at all roots, and 66,341 reveal the key [on a model](../code/calc/security/attacks-glaze-bent-nonces.py). [Without the test of the share](../code/experiments/attacks-glaze/variants/loads-share.out), a small false rest signs under the $`\kappa`$ of its check with no rejection reading the share. [Without all three](../code/experiments/attacks-glaze/variants/loads-blank.toml), a zero $`\kappa`$ or rest does the same. A small rest reveals the key after about $`2^{24.8}`$ releases ([scaled](../code/calc/security/attacks-glaze-bent-tests.py)). For $`N \gt T`$, a short false rest that comes with the $`\kappa`$ of its check still passes. Loading a share under a different scale $`D`$ discloses the key as well. At 8 of 8 with $`D = 60`$, seven corrupt parties read all of $`\mathbf{s}_1`$ of the honest piece from [one release](../code/experiments/attacks-glaze/variants/loads-scale.toml). This works if (V1) lacks its test of $`D`$ and `key::from_dealer` lacks its repeated key check. For this reason $`D`$ comes from the key's tag, and it is never looked up by $`T`$ or kept apart. Some pair keys leave responses unmasked while every other step passes: keys that are zero, keys that are equal for all pairs, and keys formed from public bytes (the crate's tests use keys like these). At 5 of 7, one release discloses $`c`$ times each honest share modulo $`D`$ (zero and equal keys on [a variant in which (V1) does not test them](../code/experiments/attacks-glaze/variants/loads-pairs.toml), keys from public bytes on [the crate](../code/experiments/attacks-glaze/tests/loads_keys.rs)). At 8 of 12, three releases then [give the key](../code/experiments/attacks-glaze/tests/loads_shares.rs). (V1) refuses a different $`D`$. Like the engine, it refuses zero keys and keys that repeat at one party inside the signer set. The dealer's calls refuse zero and repeated keys among all $`N`$ keys of each member of the set. A party's steps never compare a pair key inside the set with one toward a party outside it. They never see pair keys that repeat across other pairs, or an own key that another party holds. At 5 of 7, two corrupt parties whose keys repeat those of honest pairs read $`c`$ times three honest shares modulo $`D`$ from one release (3,840 of 3,840 values). The dealer's calls therefore also refuse keys that two members of one set hold outside the pair the two of them form ([measured](../code/experiments/attacks-glaze/variants/loads-paired.out) with this test dropped). [A repeat at parties with no common set passes](../code/experiments/attacks-glaze/tests/loads_keys.rs), as does one that arises in a store, and keys formed from public bytes escape every test ([tests](../code/glaze/core/tests/keys.rs)).
5. *A fault in signing.* No step tests the nonce, $`c`$, the share, the scale, the pair keys or the masks between (V16) and the response, and after Pool1 no step reads the share or the scale again before step 12. Beside $`T - 1`$ cheaters, one release gave share and forgery at 8 of 8 under a wiped or skipped nonce, a flip of bit 16 of a word of the kept $`c`$ or a flip of bit 6 of $`D`$, and at 5 of 7 under a wiped nonce. A chosen $`c`$ gave a signature on another message. At 5 of 7, with no party corrupt, skipped masks show $`c`$ times the share modulo 6 ([measured](../code/experiments/attacks-glaze/variants/answer-faults.out)). A party with such a fault counts as corrupt for the life of the key. [A further file](../proofs/glaze-faults.md) proves a local test against one fault, which this file does not specify.

## 12. Test vectors

[vectors/glaze.txt](../code/glaze/core/vectors/glaze.txt) pins the tables, the derived numbers of every row of Tables 1 and 3, the samplers on a fixed stream, the rounded rotation of one seed, a latent with its direction, indices and score, $`\kappa`$, $`\mathbf{w}`$ and the centres (to $`2^{-32}`$) on a rest in the clear in each format, and four whole runs (public key, signature and the digest of every message): 8 of 8 on ML-DSA-65, five of five on ML-DSA-65 with the numbers of Table 3's row for 5 of 7, 5 of 5 on ML-DSA-87, and seven signers at 5 of 7 on ML-DSA-87 on the big deal ($`D = 6`$), which [tests/vectors.rs](../code/glaze/core/tests/vectors.rs) replays. On the big deal the crate's tests take the pair keys and own keys from a stream that names the seed and the pair alone.

## 13. ML-DSA-87, cells of 11 bits and more signers than T

The proof covers all rows of this section: the ten at 13 of 19 and 17 of 25 in [its Table 3b](../proofs/glaze.md#larger-rows), and the nine at $`N = T`$ and at 5 of 7 in [its Table 3e](../proofs/glaze.md#smaller-rows). The code follows it in `params` (`Format`, `ROWS_87`, `ROWS_65_GROUPS`). Where this section gives a number, it replaces the one that sections 2 to 9 print for ML-DSA-65 with cells of 10 bits and exactly $`T`$ signers.

**Table 3.** The rows beyond Table 1, all with cells of 11 bits. None steers by [a centred row](glaze-centred.md), which is another thing than the recentred key of section 5. $`T'`$ is the number of signers. $`K_b`$ lies within 3% or one attempt of the model's mean count of attempts for a signature, and a block prepares more attempts than the cost model's $`e^\Lambda/(1 - e^{-W})`$.

| Format, key | $`T`$ of $`N`$ | $`T'`$ | dev1 | dev2 | $`B`$ (ten-thousandths) | $`\Lambda`$ (thousandths of a nat) | chain $`n`$ | $`K_b`$ |
|-|-|-|-|-|-|-|-|-|
| 87, Rime-87's key | 5 of 5 | 5 | 105,000 | 18,500 | 388 | 856 | 9 | 3 |
| 87, Rime-87's key | 8 of 8 | 8 | 105,000 | 19,000 | 468 | 1,280 | 10 | 4 |
| 87, Rime-87's key | 17 of 17 | 17 | 110,000 | 20,750 | 619 | 2,456 | 13 | 13 |
| 87, Rime-87's key | 5 of 7 | 5 | 105,000 | 19,250 | 473 | 1,041 | 9 | 3 |
| 87, Rime-87's key | 5 of 7 | 6 | 105,000 | 18,500 | 393 | 941 | 9 | 3 |
| 87, Rime-87's key | 5 of 7 | 7 | 105,000 | 18,250 | 354 | 913 | 9 | 3 |
| 87, Rime-87's key | 13 of 19 | 13 | 112,500 | 21,250 | 808 | 2,781 | 14 | 18 |
| 87, Rime-87's key | 13 of 19 | 19 | 105,000 | 19,500 | 466 | 1,975 | 12 | 8 |
| 87, Rime-87's key | 17 of 25 | 17 | 120,000 | 22,750 | 908 | 3,565 | 16 | 47 |
| 87, Rime-87's key | 17 of 25 | 25 | 107,500 | 20,250 | 496 | 2,418 | 13 | 12 |
| 87, widths (1.0, 1.0) | 13 of 19 | 13 | 115,000 | 22,750 | 1115 | 3,812 | 17 | 59 |
| 87, widths (1.0, 1.0) | 17 of 25 | 17 | 120,000 | 23,750 | 1287 | 5,006 | 20 | 228 |
| 65, Glaze's key, 11-bit cells | 5 of 7 | 5 | 120,000 | 21,000 | 862 | 1,890 | 12 | 7 |
| 65, Glaze's key, 11-bit cells | 5 of 7 | 6 | 117,500 | 20,500 | 690 | 1,642 | 11 | 6 |
| 65, Glaze's key, 11-bit cells | 5 of 7 | 7 | 115,000 | 20,250 | 613 | 1,567 | 11 | 5 |
| 65, Glaze's key, 11-bit cells | 13 of 19 | 13 | 130,000 | 23,500 | 1515 | 5,141 | 21 | 222 |
| 65, Glaze's key, 11-bit cells | 13 of 19 | 19 | 120,000 | 21,250 | 858 | 3,569 | 16 | 39 |
| 65, Glaze's key, 11-bit cells | 17 of 25 | 18 | 132,500 | 24,000 | 1399 | 5,583 | 22 | 372 |
| 65, Glaze's key, 11-bit cells | 17 of 25 | 25 | 122,500 | 22,000 | 931 | 4,435 | 19 | 95 |

**Derived numbers.** A row's $`B`$ is given in ten-thousandths ($`b_{tt}`$) and $`\Lambda`$ in thousandths of a nat ($`L_t`$); Table 1's rows read $`b_{tt} = 10 b_t`$ and $`L_t = 10 L_h`$, which gives the same numbers. With the cell width $`c = (q - 1)/2^{\rm bits}`$ (8184 for 10 bits, 4092 for 11):

```text
m0     = ceil(702 b_tt / 100000)
b      = mul(S, b_tt 2^64 // 10000) >> 64
level  = units(L_t 2^64 // 1000)
var1   = (dev1^2, T');   var2 = (12 dev2^2 - T' c^2, 12 T')
```

**ML-DSA-87.** FIPS 204's names become $`(k, \ell) = (8, 7)`$, $`\tau = 60`$, $`\beta = 120`$, $`\omega = 75`$ and $`\lambda/4 = 64`$ bytes of $`\tilde c`$. A share, a rest and a nonce have $`\ell + k = 15`$ polynomials, so section 2's bound on the centres covers 3,840 of them, and the offset $`U`$ of steering has $`\ell`$ polynomials. The stream `glaze/deal` names the format `ML-DSA-87`, and $`\rho`$ is the row's pair of widths, with each variance written as the square of the width in thousandths over 1000000. Its string carries the squares of these widths as numerator and denominator, in the order of section 5, with the fractions that `dealer::piece_variances` forms from the widths in `params` (`ROWS_87`). A challenge is admissible when $`10^4(\sum_t u_t^2 - 60^2) \le 5490^2`$. In the key check (K3) reads 60 and 5490 in place of 49 and 4476, (K4) reads 60 and 54.9 in place of 49 and 44.76, and the least $`\kappa`$ on a dealt rest lies near $`2^{-8.9}`$ to $`2^{-7.0}`$, by the row (medians), and under $`2^{-9.35}`$ for one rest in a hundred on the lowest row.<sup>[computed](../code/calc/variants/glaze_constants.py)</sup> Rime's Sample draws 3,840 values on 60 lanes, 28 of them for the first part, from 448 blocks in place of 320 ([its Table 2 for this set](rime-variants.md)). Steering's reach reads $`\sqrt{\mathrm{dev2}^2 + 60 \cdot 2^{26}/12}`$. The first part's smoothing bound is $`32 \cdot 941^2`$ in place of $`32 \cdot 1183^2`$. The keys of these rows, of widths $`(1.0, 0.663)`$ or $`(1.0, 1.0)`$, lie under ML-DSA-87's own width and are not category 5 keys.

**Lengths.** A response holds $`256\ell`$ values of 23 bits (3,680 bytes at ML-DSA-65, 5,152 at ML-DSA-87), and step 12's mask of a pair holds $`256\ell`$ values. The cells of an attempt are image // $`c`$, in $`[0, 2^{\rm bits})`$. Step 5's pad of an attempt holds $`256k`$ values, each 2 bytes little-endian mod $`2^{\rm bits}`$; pads and sums are taken mod $`2^{\rm bits}`$ and packed at that many bits, and an attempt's padded cells take $`256k \cdot {\rm bits}/8`$ bytes (1,920 at ML-DSA-65 with 10 bits, 2,112 with 11 bits, 2,816 at ML-DSA-87 with 11 bits). In Table 2, read $`T'`$ for $`T`$ and these lengths for 1,920 and 3,680. Steering opens $`k`$ rows of cells, with $`W = (c\,x + T' c/2) \bmod q`$; $`\tilde c`$ is the commitment hash of $`\mu`$ and the encoding of the $`k`$ polynomials of $`\mathbf{w}_1`$, and Combine refuses a hint with more than $`\omega`$ ones.

**More signers than T.** Pool1's size field is $`T'`$, and (V1) reads $`T'`$ for $`T`$. The scale $`D`$ in (V1) and the rules on recentring, in section 5 and in Combine, keep the key's $`T`$. $`\Lambda`$ and the window are the row's for $`T'`$ scores, each party checks $`T' - 1`$ proofs, and each rest is that of the set of size $`T'`$, with weights fixed before the deal; the key check covers every party of every listed set, each at the row of its size.

**Guards.** A party's key is an entry for one set, and it carries both variances of $`\Sigma_0`$, $`m_0`$ and $`b`$ at the row under which it passed. Pool1 refuses an entry whose numbers are not its group's, so an entry tested under one row signs under no other. The list of sets must name one row for each size, since ML-DSA-65 has two rows for 5 signers at 5 of 7 and two for 13 signers at 13 of 19 (Tables 1 and 3). Entries and coins name the public key by $`\mathsf{H}_{\rm glaze/pool\text{-}group}(pk)`$, and coins made for one row serve no other, since they name its chain and far.
