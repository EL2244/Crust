# Glaze on committees: protocol and proof

Here we specify Glaze on committees and bound the probability of a forgery against it. Signing is done by any three of the $`N`$ parties, and at most one party among all $`N`$ is corrupt. The three signers apply a single test to the sum of their three scores and give no proof of any score. Theorem 1 gives the following bound on forgery in this setting:

- one party is corrupted statically;
- the parties make their key from seeds, with no dealer;
- SHAKE, and cSHAKE256 where the check takes its weights from it, are random oracles with classical queries.

The bound reduces to the two problems underlying Rime's proof, MLWE and ST, and the kind of pieces determines which instances of them appear. With stock pieces, sampled as in unmodified FIPS 204, these are the lattice problems of ML-DSA-65 itself (rung 2). With Gaussian pieces, the bound reduces instead to MLWE at the widths of a piece (rung 3). Corollary 1 extends the bound to adaptive corruption, losing a factor of $`N + 1`$; Corollary 2 sketches an argument that the bound holds when kept pools and states are cloned after Keep, as long as each pool has one honest signer that is never cloned.

Prerequisites are [the page](../ideas/test-hidden/glaze-committees.md) and [Rime's proof](rime.md). Italicised names, among them Sample, Cell, Steer and Combine, as well as the functions H and F, are taken from [Rime's specification](../specs/rime.md). Section 1 describes the setting, the key, its shares with their key check, and the coded halves; section 2 defines the test on a grid; section 3 specifies the protocol, namely the pool that prepares each attempt's secret number and the session running from Commit and Reveal to Respond. Sections 4 and 5 contain the model, Theorem 1, and the games and lemmas proving it; section 6 lists the rows whose orders the proof reads; section 7 shows what each rule of section 3 prevents; section 8 lists the limits of the theorem. [Ogive's proof](ogive.md) and [its integer program](ogive-integers.md) draw on sections 1 through 6, the row orders included.

## 1. Setting and key

There are $`N \ge 3`$ parties, any three sign, and at most one party is corrupt. All messages pass through an untrusted coordinator. In a signer set $`S`$ the parties have *places* 1, 2, 3 in increasing order, and the three pairs of places are the *groups* 12, 23 and 31. Place 1 *leads* group 12, place 2 leads 23, and place 3 leads 31.

**Key generation** is Rime's for 2 of $`N`$ with [keys from seeds](../specs/rime-variants.md#4-keys-from-seeds-and-repair), under one suite byte of its own for each kind of pieces, with no option and no repair. A set of parties takes 8 bytes. Party $`u`$ lacks the piece $`\mathbf{s}_u`$ and holds the seeds of all others. Pieces are stock (rung 2) or Gaussian, at the variances of suite 5 at 2 of 5 (rung 3). The keys $`\kappa_i`$ and $`\kappa_{il}`$ are hashes of common seeds. A party stores its seed, and all else lies in public recovery data.

**Shares.** The group $`G`$ of $`S`$ that lacks the signer $`m`$ carries the whole piece of $`m`$ and a third of each piece of a party outside $`S`$:

```math
\mathbf{x}_G = \mathbf{s}_m + \tfrac{1}{3} \sum_{u \notin S} \mathbf{s}_u .
```

Both parties of $`G`$ can compute it, and the three shares sum to the key. The key check (V9) becomes the [test of a piece of the all-live signer](../specs/all-live.md#4-the-key), on the integer vector $`3\mathbf{x}_G`$, with $`9 \cdot 32`$ for 32 in its line 2, with $`V_0 = 1183^2`$ and with no range. Steer uses that signer's filter, with the bound 1,250. By its [Lemma 1](all-live.md#4-five-lemmas-on-the-new-parts) each admitted challenge has $`\nu^2 = \lVert c\,\mathbf{x}_G \rVert_\Sigma^2 \le (1 - \zeta) B^2`$, for Rime's $`\zeta = 1183^2/V`$ and the row's bound $`B`$. A group's nonce has the covariance $`\Sigma`$ of Rime's proof, with $`32V`$ and $`V`$ on the diagonal.

**Coded halves.** Write $`\mathbf{x}^{\rm I}, \mathbf{x}^{\rm II}`$ for the two halves of a vector. Let each group hold a vector $`\mathbf{a}_G`$. The places send

```math
\mathbf{m}_1 = [\mathbf{a}_{12}^{\rm I} + \mathbf{a}_{31}^{\rm I}] - [\mathbf{a}_{31}^{\rm II}], \qquad \mathbf{m}_2 = [\mathbf{a}_{12}^{\rm II} + \mathbf{a}_{23}^{\rm II}] - [\mathbf{a}_{23}^{\rm I}], \qquad \mathbf{m}_3 = [\mathbf{a}_{23}^{\rm I}] + [\mathbf{a}_{31}^{\rm II}],
```

and the *decoded* vector is $`(\mathbf{m}_1 + \mathbf{m}_3, \mathbf{m}_2 + \mathbf{m}_3)`$. If the brackets do nothing, this is the sum of the three vectors, over any ring. For images the brackets apply Cell to a value modulo $`q`$, and each decoded coefficient is a sum of two cells. So Open takes Rime's formula at $`T = 2`$.

## 2. A test on a grid

Put $`u_1 = \ln 2/32`$ and $`\varrho = e^{-u_1}`$. A row fixes $`V`$, hid, $`B`$, a *level* $`\Lambda`$, a *chain* $`n_c`$ and a *window* $`W`$. For a nonce $`\bar{\mathbf{y}}`$ of group $`G`$, a standard normal $`\xi`$ and a *dither* $`\tau'`$ with density proportional to $`\varrho^{-x}`$ on $`[0, 1)`$, the score, the padded score and the *count* are

```math
\theta = -\langle \bar{\mathbf{y}}, c\,\mathbf{x}_G \rangle_\Sigma - \nu^2/2, \qquad \hat\theta = \theta + D\xi - D^2/2, \quad D^2 = B^2 - \nu^2, \qquad \mathsf{n}_G = \big\lfloor (\Lambda/3 - \hat\theta)/u_1 + \tau' \big\rfloor .
```

The dither is $`32 \log_2(1 + U(2^{1/32} - 1))`$ for a uniform $`U`$. The secret number $`E`$ is an integer, $`32 E_{\rm hi} + E_{\rm lo}`$. Ideally $`E_{\rm lo} \in [0, 32)`$ has masses proportional to $`\varrho^i`$, and $`E_{\rm hi}`$ counts the leading ones among $`n_c`$ fair bits. Call this distribution $`E^\circ`$. It has $`\Pr[E^\circ = k] = (1 - \varrho)\varrho^k`$ for $`0 \le k \lt 32 n_c`$. An attempt *passes* if $`v = E - \mathsf{n}`$ modulo 512 lies in $`[0, W)`$, for $`\mathsf{n} = \sum_G \mathsf{n}_G`$. (The largest rows take 1,024 for 512 and ten bits for nine.)

**Lemma 1 (dither).** For each real $`t`$, $`\mathbb{E}\,\varrho^{\lfloor t + \tau' \rfloor} = \varrho^t`$. So $`\mathbb{E}[\varrho^{\mathsf{n}_G} \mid \bar{\mathbf{y}}] = e^{\theta - \Lambda/3}`$.<sup>proof</sup>

*Proof.* Let $`x`$ be the fraction of $`t`$. The rounded value stays at $`\lfloor t \rfloor`$ if $`\tau' \lt 1 - x`$, which has chance $`p = (\varrho^x - \varrho)/(1 - \varrho)`$, and $`p + (1 - p)\varrho = \varrho^x`$. The pad has $`\mathbb{E}\,e^{D\xi - D^2/2} = 1`$. ∎

Each row has a *range* $`[\mathsf{n}_{\min}, \mathsf{n}_{\max}]`$ with $`\mathsf{n}_{\min} \le 0`$, $`\mathsf{n}_{\max} + W \le 32 n_c`$ and $`32 n_c + 31 - \mathsf{n}_{\min} \le 511`$ (1,023 with ten bits). For $`\mathsf{n}`$ in the range, the residue lies in $`[0, W)`$ exactly when the integer $`E - \mathsf{n}`$ does, and then $`E \lt 32 n_c`$.

**Fixed point.** Scores are integers in the unit $`u_1/2^{60}`$. A *pad value* is $`g_0 + 2^{14} g_1 + 2^{28} g_2 + 2^{42} g_3`$, for first-part outputs of Sample at the variances $`2^{31}`$ and 1, and $`\varsigma^2 = 2^{31} + 2^{59} + 2^{87} + 2^{115}`$ is its nominal variance. The pad is split in two. One pad value $`g'`$ enters as it is, with the deviation $`D_2 = \varsigma u_1/2^{60}`$, and $`D_2^2 \lt \zeta B^2`$ on each row. Another one, divided by $`\varsigma`$, stands for $`\xi`$ at the weight $`(D^2 - D_2^2)^{1/2}`$. [A fixed integer program](glaze-committees-integers.md#1-the-program) computes all terms but $`g'`$, with a dither from 64 uniform bits, to one integer $`x'`$ within $`2^7`$ units of its exact value, and $`\mathsf{n}_G = (x' - g') \gg 60`$. All of this runs in constant time.

## 3. The protocol

A *pool* serves one signer set. It fixes the coins of all groups and makes one number $`E`$ for each of its $`J`$ attempts, before any message. Sessions then take its attempts in order. The prefix of H names this form. F gains the purposes POOL, GATE and SEAL.

**Inputs.** Tables A to C list what each step takes and hold all tests, which the steps cite by number. They are read by [the rule for tables of inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets), and the base is Rime's specification unless a row names another file. Here pid names a pool, and the description keeps its own hash. A party aborts at its first failed check. A refusal at (P1), at (S1) or at the lookup of a state reads no secret and changes nothing. Each other abort closes its run. While a pool is made it ends the pool, and later it ends its state only, apart from a failed draw. Toss starts a run, so the refusal of a message that comes twice does not reach it. A MAC, tag, gate or seal names its receiver by its pair key, and ct and cm serve all receivers. No step of a pool or session names a cheater, so the form has no judge.

**Table A.** The key, restarts and outsiders.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| start a run, Recover, acknowledge | seed, description, own number, fresh bytes, and the gid in use once the group has published it | trusted | the operator, under the duties of sections 5, 6 and 10 of the base |
| (V1), Check | suite, $`T`$, $`N`$ | tested | a suite byte of this form, with no option bit; $`T = 2`$; Table 2 has a row for this $`N`$ and kind of pieces |
| | version, name, identity keys | as the base | (V1), (V10) |
| | variances, $`V`$, hid, $`B`$, $`\Lambda`$, $`n_c`$, $`W`$, nine or ten bits | formed | the row, which no request names |
| rounds 1 to 4, certification | entries, private messages | as the base | (V2) to (V9), with keys from seeds and Load as below |
| Recover, at first and after a restart | recovery data, box | as the base | (V10), the mac of the box, (V8); the description and the place of the own key equal the trusted ones |
| Load | pair keys, shares | formed | for the parties 1 to $`N`$; (V9) on both own groups in each $`S`$ that holds $`i`$ |
| restart | pools, states, next | formed | all are gone, and no step reads them from a store |
| acknowledge, rely on a key | data, gid, a signature | as the base | section 6 there, and Verify |

### 3.1. The pool

```text
Toss(gid, S, J):   (P1);   draw r_i and r'_i, 48 fresh bytes each
         send ct_i = H("toss", [gid, S, J, i, 0, r_i]) and ct'_i = H("toss", [gid, S, J, i, 1, r'_i])
Open(the ct, the ct'):   (P2);   keep the lists;   send r_i
Derive(the r):   (P3);   pid = H("pool", [gid, S, J, the ct, the ct', the r]);   k_G = F(kappa_G, POOL, 0, pid)[0..32] for both own groups
         k_S = H("common", [pid, the seed of s_u for each u outside S], 32);   send the first layer
         Stream(G, name, x) = H(name, [k_G, pid, G, x]),   one name for each purpose:
         bit, blind, pad, mac, salt, first, second, nonce, noise, dither
```

**Bits.** A shared bit is the sum modulo 2 of three pieces, one for each group, and a random bit takes them from the streams. For a sum of products $`\sum_t x_t y_t`$, the leader of a group $`G`$, whose other group is $`G'`$, computes $`z_G = \eta_G + \eta_{G'} + \sum_t (x_{t,G} y_{t,G} + x_{t,G} y_{t,G'} + x_{t,G'} y_{t,G})`$ with fresh stream bits $`\eta`$. It sends $`z_G`$ to the other party of $`G`$, and both keep it as their piece. So each party sends one bit. Every message between two parties travels under a pad from their stream, on the round and the sender.

**The circuit,** for each attempt $`j`$:

1. *Index.* Five random bits give an index $`i`$, and 26 products give all their monomials. An alias table lists for each $`i`$ a threshold of 80 bits $`a_1, \dots, a_{80}`$ and an alias. Their bits are sums of monomials. The table starts from the ideal masses times $`2^{85}`$, rounded down, with the remainder added at $`i = 0`$. While a cell under $`2^{80}`$ is left, the last such cell takes the last cell of $`2^{80}`$ or more as its alias, which gives up the difference and is listed again at the end of its kind. A cell that is left over is its own alias.
2. *Coin.* Among 80 random bits let $`l`$ be the place of the first one. Then $`\beta' = a_l`$ is 1 with chance $`\sum_l 2^{-l} a_l`$. Ten blocks of eight take 70 prefix products, ten sums of products, eight prefix products over blocks and one last sum.
3. *Low part.* $`E_{\rm lo}`$ is $`i`$ if $`\beta' = 1`$, and else the alias (5 products).
4. *Chain.* Prefix products of $`n_c`$ random bits give $`E_{\rm hi}`$, whose bits are sums of them.
5. *Masks.* Each group reads nine bits $`r_G`$ from its stream. One carry-save layer and two adders give the bits of $`e_j = E + \sum_G r_G \bmod 512`$ (23 products).

This is 155 bits from each party at $`n_c = 13`$, in 25 layers. The masses of $`E`$ are at most $`1 + \varepsilon_E`$ times those of $`E^\circ`$, with $`\varepsilon_E = 2^{-76.3}`$.<sup>[computed](../code/calc/variants/committees_pool.py)</sup>

**The check.** Each sent bit is a relation of degree two between the other two parties. The receiver $`V_2`$ holds the pieces of $`G`$ and $`z_G`$, and the third party $`V_1`$ holds those of $`G'`$. Each party proves all its bits by [Nunatak's check](../specs/nunatak.md#5-the-check) over $`\mathrm{GF}(2^{256})`$, with coins by Fiat–Shamir. For the prover $`P`$, ST1 is Stream($`G'`$, first, $`P`$) and ST2 is Stream($`G`$, second, $`P`$). The weights are Draws from the stream of coin 0, or from cSHAKE256 on its 64 bytes and dg_0. Its digests are dg_n = H("proof", [pid, prover, n, salt, bytes]), with a salt from the stream that it shares with $`V_2`$, and coin $`n`$ reads H("coin", [pid, prover, dg_0 .. dg_n]). Here dg_0 reads all bits that the prover sent to $`V_2`$, dg_n reads level $`n`$, and a salt has 32 bytes. A *MAC* is 32 bytes of the pair's stream, on the round, the sender, all bytes of earlier rounds between the two, in both directions and ordered by round and then by the sender's place, and the message that it rides with. A MAC in Swap also reads the six digests of the third party's proof, as its sender holds them, so the two verifiers compare their whole chains of coins.

```text
Prove:   send the five levels to V2, and the six digests to V1, each with a MAC
Swap:    (P4);   send the final pair and the last point of each of the two other proofs to its other verifier, each with a MAC
Show:    (P5);   send the bits of e for the group that i leads, in the clear, with a MAC to the party that lacks them,
         and H("shown", [pid, G, bits]) for the other group G, with a MAC to the party that lacks those;   send r'_i
Keep:    (P6);   toss = H("coins", [pid, the r']);   keep gid, S, J, pid, toss, k_G, k_S, all e_j, and next = 0
```

**Table B.** The pool. Prove follows the last layer.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| Toss | gid | picked | (P1) a key of this form that this process has recovered, and the one in use |
| | $`S`$ | picked | (P1) three distinct parties among 1 to $`N`$, and $`i`$ is one of them |
| | $`J`$ | tested | (P1) a multiple of 16, from 16 to 4,096 |
| | $`r_i`$, $`r'_i`$ | trusted | fresh bytes, as in section 4; a reply to Toss is never stored, and each Toss starts a new run, also on the bytes of an earlier request |
| each later step | the run | picked | the host names it by the own ct; the step takes the state that the step before left, and uses it up in this act (Rime's V11), at each layer and at Keep too |
| | gid, $`S`$, $`J`$, places, roles, streams, round, lengths | formed | the state, each stream under the name of its purpose; attempt $`j`$ lies in lane $`j \bmod 16`$, and a proof holds all bits that its prover sent |
| Open | lists of ct and ct' | free | (P2) three in each, and both own values stand at the own place |
| Derive | list of $`r`$ | tested | (P3) three, and each $`r_l`$, the own one too, opens the kept ct of $`l`$ |
| a layer | its number | formed | the transport names it, it must equal that of the state, and the host files replies by it |
| | bits from the leader of the other own group | free | the length of this layer; (P4) and (P5) follow |
| Swap | five levels, from the prover for which $`i`$ is $`V_2`$ | tested | (P4) its MAC; the counts of Table C4 in Nunatak's check; digests and coins are formed from the bits and levels that came |
| | six digests, from the prover for which $`i`$ is $`V_1`$ | tested | (P4) its MAC; coins are formed from them |
| Show | a final pair and a last point, from the other verifier of each proof | tested | (P5) its MAC, on the own six digests of this proof; the last points agree; the final test passes |
| Keep | bits of $`e`$ for the group that $`i`$ lacks, from its leader | tested | (P6) its MAC; they hash to the digest |
| | their digest, from the other holder | tested | (P6) its MAC |
| | list of $`r'`$ | tested | (P6) three, and each $`r'_l`$, the own one too, opens the kept ct' of $`l`$ |

A pool takes 30 rounds, or 31 on the rows with ten bits, and lives in memory. Its first toss names the pool, and its second, which opens last, fixes the coins of the attempts.

### 3.2. A session

Attempt $`j`$ of group $`G`$ has its mask $`r_{G,j}`$ from the pool. It reads its nonce $`\bar{\mathbf{y}}_{G,j}`$, two pad values and its dither from the streams on (toss, $`j`$). One call of Sample gives the nonce and one gives the eight terms of both pad values, and each takes its 320 blocks from a stream of its own name. Commit makes these draws.

```text
Commit(pid, a, K):   (S1);   next = a + K
     sd = F(kappa_i, TAG, 0, H("token", [gid, pid, a, K, i]))[0..48];   cm || pad = H("commit", [gid, pid, a, K, i, sd], 64 + 960 K)
     hi_j = the coded half of the two images of attempt j, with Cell, mod 1024;   send cm and pack(hi + pad, 10)

Reveal(pid, a, K, three cm, sum, ctx, msg):   (S2), (S3);   mu as in FIPS 204
     ssid = H("session", [gid, pid, S, a, K, mu, the cm, sum])
     tag(l, m) || gate(l, m) = F(kappa_lm, GATE, l, ssid)[0..80], 32 and 48 bytes
     send sd xor gate(l, i) xor gate(m, i), then tag and gate of (i, l) and of (i, m), for the two other signers l and m

Score(three sd, tag(l, i), tag(m, i)):   (S4), (S5);   the pad of l is the rest of H("commit", [gid, pid, a, K, l, sd_l])
     pick_j = Steer(mu, Open(sum_j, the decoded pads));   o_(G,j) = (- r_(G,j) - n_(G,j)) mod 512 for both groups, if there is a pick
     send o_(G,j) for the group that i leads, nine bits for each j (zero with no pick)

Respond(tuples j, o_12, o_23, o_31):   (S6), (S7), (S8) on all tuples before anything is sent;   then for each tuple
     lb = H("call", [ssid, j, ctilde_j, the three o]);   key(l, m) = F(kappa_lm, SEAL, l, lb)[0..32]
     R(x) = 640 values mod q, of ten bytes each, from H("mask", [lb, x]);   z_G = y_(G,j) + c (3 x_G)_1 3^(-1) mod q
     m_i = the coded half of the z_G, + R(k_S) (- R(k_S) at place 3), + R(i, l, key(i, l)) + R(i, m, key(i, m))
     send pack_q(m_i), key(l, i) and key(m, i)
```

**Table C.** A session.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| Commit | pid | picked | (S1) a pool that this process keeps |
| | $`a`$, $`K`$ | tested | (S1) $`a \ge`$ next, $`1 \le K \le 64`$ and $`a + K \le J`$; next moves in this act |
| | gid, place, toss, keys; all draws, sd, cm | formed | the pool and its key; a failed draw ends the pool with all states on it |
| each later step | pid, $`a`$, $`K`$ | picked | the state that the step before left under this name, used up in this act (V11); at Score and Respond the transport names it |
| | gid, pk, $`S`$, places, toss, keys, masks, $`e_j`$ | formed | the pool and its key |
| Reveal | three cm | free | (S2) the own one stands at its place |
| | sum | free | (S2) $`1536K`$ values of ten bits |
| | ctx, msg | tested | (S2) ctx has at most 255 bytes; (S3) the application approves (gid, $`S`$, ctx, msg) for this request |
| | $`\mu`$, ssid | formed | as above |
| Score | three sd | tested | (S4) for each $`l`$, the own one too, the hash above begins with the kept cm of $`l`$ |
| | two tags | tested | (S5) one from each other signer, the value of F on the kept ssid, compared in constant time |
| | picks, counts | formed | the kept $`\mu`$ and sum, after (S4) and (S5) |
| Respond | $`j`$ of each tuple | picked | (S6) at most four tuples, each with three values $`o`$; the $`j`$ rise, and each has a pick in this state |
| | the values $`o`$ of both own groups | formed | (S7) kept at Score; the listed ones must be equal |
| | the value $`o`$ of the third group | free | nine bits; lb reads it, and its holders test it |
| | $`\tilde{c}_j`$, the verdict | formed | (S8) $`(e_j + o_{12} + o_{23} + o_{31}) \bmod 512 \lt W`$ |
| the coordinator | gid, pk, $`\mathbf{t}_0`$, the row | as the base | Check, with the gid in use |
| | $`S`$, $`J`$, ctx, msg | trusted | its caller |
| | pid, $`e_j`$, $`a`$, $`K`$, ssid, picks, calls, lb | formed | its own count and the replies |
| | all replies | free | lengths and ranges; it outputs a signature only after Verify |
| the host | a request that comes again, other than Toss | as the base | stored bytes only (section 10 there), filed with the name of the run or state |

The coordinator decodes the padded cells to sum, removes gates and seals, calls attempts that pass, decodes the three halves, adds the offset and runs Combine. So $`\mathbf{w}`$ opens first and for all at once, then the number, then $`\mathbf{z}`$. The common mask lies in the kernel of the decoding. At $`N = 3`$ its key is public and shares are whole.

## 4. The model and the theorem

**The game** is Rime's [Definition 1](rime.md#3-the-model) at $`T = 2`$, with a set $`C`$ of at most one corrupt party, and with the steps of section 3 in place of Rime's sessions. The adversary acts as $`C`$, the network and every coordinator, and runs any number of pools and sessions at once. Its Reveal request counts as the approval. A party *binds* ssid when it replies to Reveal, and a session is *complete* once all honest parties of its $`S`$ have bound it. The adversary wins with a signature on a message that no complete session holds. So a message counts as signed only after three approvals, where a corrupt signer counts as one that approves. As in Rime, fresh bytes are uniform and unseen, no state is copied or resumed, and each step runs whole. SHAKE is a random oracle with classical queries, and so is cSHAKE256 where the weights come from it on all 64 bytes of coin 0 and dg_0, as in [Ogive](../specs/ogive.md). $`Q_h`$ counts the calls of both.

**Counts.** $`Q_h`$, $`Q_g`$ and $`Q_{\rm run}`$ are Rime's. Honest parties start $`Q_p`$ pools and bind $`Q_s \le 2^{64}`$ sessions under a key. A pool is *tossed* once all honest parties of its $`S`$ have sent Show on one pid, and $`Q_a \le 2^{70}`$ counts all attempts of tossed pools, used or not. A pool needs no approval, and no code counts it. An attempt counts only after each honest signer has sent 20 bytes or more for it, so the cap stands for $`2^{74}`$ bytes.

**The weight.** Let $`\mathsf{n}^\circ`$ be the count of a padded score that is exactly normal, with mean $`-B^2/2`$ and deviation $`B`$. For an integer $`\mathsf{n}'`$ put $`\mathsf{wt}(\mathsf{n}') = 1 + \mathbb{E}(\varrho^{\mathsf{n}' + \mathsf{n}^\circ} - 1)^+`$. Let $`\mathsf{n}'`$ be the sum of the counts of two groups, as the protocol computes them from uniform streams, for a fixed admitted $`c`$ and shares that pass the key check. Let $`\mathsf{n}'_{\min}`$ be the *cut*, under which the sum of two copies of $`\mathsf{n}^\circ`$ falls with chance $`2^{-200}`$. Let $`\Omega_\alpha`$ be the largest mean of $`(\mathsf{wt}(\mathsf{n}')^\alpha - 1) 1[\mathsf{n}' \ge \mathsf{n}'_{\min}]`$ over such $`c`$ and shares, or of $`\mathsf{wt}^\alpha - 1`$ at the constant $`\mathsf{wt} = 1 + \mathbb{E}(\varrho^{\mathsf{n}} - 1)^+`$ for a sum of three copies, if that is larger.

**Theorem 1.** For each order $`\alpha \ge 2`$,

```math
\Pr[\text{win}] \le \varepsilon_{\rm once} + Q_g \Big( \varepsilon_{\rm run} + \varepsilon_{\rm pool} + \varepsilon_A + \varepsilon_1 + e^{\Lambda_{\rm s}} \varepsilon_{\rm core}^{1 - 2^{-14}} \Big),
```

```math
\varepsilon_{\rm core} = \varepsilon_2 + \varepsilon_{\rm cut} + \big( (1 + \varepsilon_E) e_{\rm s}^6 \big)^{Q_a} (1 + 1.21\, \Omega_\alpha)^{Q_a/\alpha} \Big( e_{\rm s}^{2Q_a} \big( \mathsf{Adv}_{\rm MLWE} + \mathsf{Adv}_{\rm ST} + \varepsilon_3 \big) \Big)^{1 - 1/\alpha},
```

with the terms of Table 1. MLWE and ST are those of Rime's Table 2, so ML-DSA-65's own instances on stock pieces (core on rung 2), and MLWE at the widths of a piece on Gaussian ones (rung 3). The machinery is Rime's, with the oracle (rung 1). Each reduction runs the adversary once, does the honest parties' work, and adds at most $`2^{20}`$ trials for an attempt, about nine in the mean.<sup>proof; rows [computed](../code/calc/variants/committees_costs.py)</sup>

The proof obtains the count from [the score in integers](glaze-committees-integers.md#3-what-it-serves). For each row of Table 2, that program combines every term of a count except $`g'`$ into one integer $`x'`$ that is at most $`2^7`$ units from its exact value. Both holders of a group compute identical bits for $`x'`$.

The rows of Table 2 keep $`1.21\, Q_a \Omega_\alpha/\alpha`$ near 0.4 at their orders, which lie between 88 and 208. At $`2^{-204}`$, the level of a stock key in gates, the reduction loses 2.1 bits at 3 of 5 on stock pieces, and 1.6 to 3.0 on all rows, beside $`\log_2 Q_g`$. [The margins](../security/margins.md#variants) rate [Ogive's three signers](ogive.md#2-three-signers-under-one-test), whose theorem keeps this bound with terms of its own. They count the requests for the pools as work, and put that form at 3 of 5 at 1.5 bits under a stock key on stock pieces and 0.1 bit above it on Gaussian ones.<sup>estimated</sup> The largest terms that no hash count drives are $`\varepsilon_{\rm cut} = 2^{-128}`$ and $`\varepsilon_3 = 2^{-127}`$. After the power they sum to $`2^{-125.2}`$ for each key generation at 3 of 5 on stock pieces, and to at most $`2^{-124.7}`$ on all rows. A level that costs 7% more attempts brings the loss at 3 of 5 to 1.4 bits. Rime's Corollary 1, which ends at a stock forgery, carries over as written.

**Table 1.** The games.

| Game | Change | Cost | Lemma |
|-|-|-|-|
| 1 | Rime's Game 1, with ct, pid, toss, lb and the digests of the pool among the collisions, and late preimages of ct, ct', cm, dg and coin 0 | once: $`7 Q_h^2 2^{-513}`$ | 2, 3 |
| 2, 3 | Rime's, by [Lemma S1](rime-variants.md#4-keys-from-seeds-and-repair), with the new key check in the win | the rest of $`\varepsilon_{\rm once}`$; $`Q_g`$; $`\varepsilon_{\rm run}`$ | Rime 1 |
| 4 | Fresh tosses, hidden pool keys, ideal pools | $`\varepsilon_{\rm pool} = 2 Q_p Q_h 2^{-384} + (3Q_h + 8Q_p) 2^{-256} + (Q_h + 18 Q_p) 2^{-250}`$ | 2 |
| 5 | Abort unless $`\mathbf{A}`$ is good and the table balanced | $`\varepsilon_A = 2^{-219} + 2^{-540}`$ | Rime 3 |
| 6 | Hidden draws wait for completion; abort at a query on an unseen sd or seal key, and at a guessed tag | $`\varepsilon_1 = (Q_h + 2Q_s) 2^{-256} + Q_h 2^{-384}`$ | 3 |
| 7 | Exact Gaussians, pads, dithers and masks for hidden values | $`e^{\Lambda_{\rm s}}`$, $`\Lambda_{\rm s} \lt 0.002`$, and the power $`1 - 2^{-14}`$ | 4 |
| 8 | Fresh challenge inputs | $`\varepsilon_2 = Q_a e_{\rm s}(Q_h + 8Q_a) 2^{-6000}`$ | Rime 6 |
| 9 | Abort outside the range and under the cut | $`\varepsilon_{\rm cut} = 4 Q_a 2^{-200}`$ | 6 |
| 10 | The ideal test | the two factors and the power $`1 - 1/\alpha`$ | 5, 6 |
| 11 | The challenge comes first | $`e_{\rm s}^{2Q_a}`$; $`\varepsilon_3 = Q_a 2^{-197}`$ | 7 |
| 12, end | $`\mathbf{t}_\ast`$ is uniform; solve ST | $`\mathsf{Adv}_{\rm MLWE}`$; $`\mathsf{Adv}_{\rm ST}`$ | Rime 11, 12(a) |

**Corollary 1 (adaptive corruption, no erasure).** Let the adversary corrupt one party at any time, learn its seed and all bytes that it drew, and let *honest* be read with the final $`C`$. Let at most $`N - 2`$ parties make more than $`Q_g`$ runs. A win has at most $`N + 1`$ times the static bound.<sup>proof</sup> The proof is that of Rime's Theorem 3(b): guess $`C`$ among the $`N + 1`$ sets of at most one party, and run that party on real secrets.

**Corollary 2 (copies after Keep).** Let the adversary also run kept pools and states of sessions more than once. The static bound stands, with $`2Q_h`$ for $`Q_h + 2Q_s`$ in $`\varepsilon_1`$ and $`3 Q_s Q_h 2^{-512}`$ more for late preimages, as long as each pool has one honest signer that runs it once, so that neither its kept pool, with next, nor a state on it is ever copied, and no state is copied while a pool is made.<sup>sketch</sup> All values of a state follow from pid, $`a`$, $`K`$ and the requests, so copies send equal bytes on equal requests. A Score needs the tag of the sound signer, which binds one session for an index. So an index still has one complete session and one challenge, as in Rime's Theorem 4. Copies of a signer answer at most $`KW \le 2^{14}`$ tuples of a session, since two of the three values are their own. The masks of these tuples add under $`10^{-4}`$ to $`\Lambda_{\rm s}`$.

## 5. The proof

Fix a party $`u^\ast`$ with $`C \subseteq \lbrace u^\ast \rbrace`$, and let $`\mathbf{s}_\ast`$ be its missing piece, with image $`\mathbf{t}_\ast`$. A group of $`S`$ is *hidden* if it does not hold $`u^\ast`$, and *known* if it does. *Case I:* $`u^\ast \in S`$. One group is hidden, and its share is $`\mathbf{s}_\ast`$ plus known pieces. *Case II:* $`u^\ast \notin S`$. All three groups are hidden, and each share holds a third of $`\mathbf{s}_\ast`$. Known groups always run on their real streams, and their shares do not read $`\mathbf{s}_\ast`$.

**Games 1 to 3** are Rime's. Lemma S1 gains the prefix common among its hashes of seeds. A query there names pid, which fixes gid, so the count of bad queries stands. In case II the input of $`k_S`$ holds the seed of $`\mathbf{s}_\ast`$, so $`k_S`$ is uniform and unseen. All honest holders of a piece hold one seed, by its identifier, so both parties of a hidden group hold one share. The proof of Rime's Lemma 1 reads the key check only through its verdict.

**Lemma 2 (the pool; Game 4).** Outside events of chance $`\varepsilon_{\rm pool}`$: (a) no query holds pid before the last honest Open on its lists, or toss before the pool is tossed, and the adversary then has no further choice of either. So the streams on toss are new at that moment. (b) The streams of a group with two honest parties are unseen. (c) If an honest party keeps a pool, the pool is tossed, all honest parties that keep it hold the same $`e_j`$, and $`e_j = E_j + \sum_G r_{G,j}`$, where the $`E_j`$ have the distribution of the circuit. (d) The adversary's view of the pool, with all aborts, can be drawn from uniform values $`e_j`$, and in case I the two streams of $`P = u^\ast`$. Given the view, the $`E_j`$ are independent and have that distribution, and the masks of hidden groups are uniform subject to $`e_j`$.<sup>proof, on Nunatak's Lemmas 6 and 7</sup>

*Proof.* (a) The lists that a party keeps at Open hold its own digests. Until a value $`r`$ or $`r'`$ is sent, a query on it has chance $`Q_h 2^{-384}`$ for a state. pid hashes all $`r`$ and fixes the lists, and toss hashes all $`r'`$. By Game 1 a corrupt digest on a list has one opening that was found before, or none that passes. A copied digest names another party or toss. (b) $`k_G`$ is a value of a random function at a new input, and a query names pid and $`G`$. A salt is a value of such a stream, and a query on it names pid and the prover.

(c) A MAC between honest parties passes only under one $`k_G`$, hence one pid, and on equal bytes of its own message and of all earlier rounds. A party that keeps the pool has tested a MAC of the Show of each other honest party. If a party of $`S`$ is corrupt, both verifiers of its proof are honest. By (P4) and (P5) they hold one view of their link and one list of six digests, so one chain of coins. Their tables are functions of the streams and of the bits that the cheater sent, all to $`V_2`$, so by Game 1 they are fixed at each call of the coin's hash. A coin does not read the coins before it, and need not. At its first call its value is independent of the view and of the values on the shorter lists, and these fix the polynomial whose roots it must miss. So by [Lemma 6](nunatak.md#26-the-check) under Fiat–Shamir, a false bit passes with chance $`2^{-250}`$ for a call. An honest party shows its pieces only after (P5), and by (P6) the piece that it lacks agrees with an honest holder. Each random bit has a piece from an unseen stream, so it is fair whatever the other two are.

(d) Links between honest parties are padded, and a changed byte fails a MAC. In case II this leaves only Show. In case I each bit that $`P`$ receives holds its own $`\eta`$ of the stream that $`P`$ lacks, so it is uniform under any lie. An honest verifier sends its pair only after (P4). The MAC of an honest prover then shows that both hold the same pieces and digests, so the statement is true on the prover's values and [Lemma 7](nunatak.md#26-the-check) simulates the pair. An honest test of an honest proof reads the pair from $`P`$ and the pair that went to $`P`$, so its verdict follows from the view. The verdict on the proof of $`P`$ follows from the view too, since $`P`$ holds the tables, draws and digests of both verifiers. After a false bit, an honest Show needs (P5). Each output bit holds the last product of its place, so the three pieces are uniform given their sum, and $`e_j`$ is uniform by the mask of a hidden group, which no message reads but under a fresh $`\eta`$. ∎

Call a complete session *extractable* if each corrupt cm has a preimage at completion, and call a tuple $`(j, o_{12}, o_{23}, o_{31})`$ *released* once all honest signers have answered Respond with it.

**Lemma 3 (single use; Game 6).** (a) An index $`j`$ of a pool lies in at most one state of each honest party and in at most one complete session. (b) An honest sd is uniform and unseen until its session is complete. (c) An honest Score passes only on a complete and extractable session, and all honest signers then hold the same picks. So the coins of an attempt meet one challenge. (d) An honest half is uniform unless its tuple is released. A released tuple has true values $`o`$ and passes. (e) What a release shows follows from known values and the sum of $`\mathbf{z}_G`$ over the hidden groups. (f) Aborts follow from sent bytes, failed draws and the true values $`o`$.<sup>proof</sup>

*Proof.* (a) pid holds the party's fresh $`r_i`$, so one process keeps the pool, once and in memory, and by (S1) next only grows. ssid names pid, $`a`$ and $`K`$, by (S2) it names the own cm, and by (V11) a state binds once. (b) $`S`$ has two honest parties or more. The reply hides sd under the gate of each honest co-signer on ssid, a value of a random function that only its giver sends, when it binds ssid. So Commit sends uniform strings, and the game draws the coins of hidden groups at completion and programs all honest inputs of cm there, as in Rime's Game 5. The streams of $`j`$ first decide, on fresh strings, whether a draw fails. (c) By (S5) each honest co-signer has bound ssid, but for a guessed tag. (S4) and Game 1 give the rest, as in Rime's Lemma 2(b). (d) The half of $`i`$ carries R under key(<i>i</i>, <i>l</i>) for each honest $`l`$. Only $`l`$ sends that key, after (S6) to (S8) on a tuple with the same lb. Each group has an honest party, which tests its $`o`$. (e) In case I the two halves, less known terms, are $`\mathbf{z}^{\rm II} - \mathbf{z}^{\rm I}`$ and $`\mathbf{z}^{\rm I}`$ of the hidden group, or the like at other places. If $`u^\ast`$ is honest, its half is known. In case II the common mask is uniform, serves one lb and spans the kernel, so the halves are uniform given their decoding. An index has one true tuple, so it is released at most once. (f) Each test of Table C reads sent bytes, values of F on them that a guess misses, $`e_j`$, own values $`o`$, or the bit that a draw failed. ∎

*Free fields.* The ct and ct' of others are kept before $`r_i`$ is sent and then enter pid, and cm and sum enter ssid before an honest sd opens. Each list has three entries, so no string comes later, and Game 1 gives each entry one opening. The bits of a layer are those that Lemma 2 checks in (c) and bears in (d), and by (P1) the lanes hold all attempts. By (P1) again the places hold three parties with pair keys, so each group has an honest party. The third value $`o`$ of a tuple enters lb, on which an honest holder sends its keys only if the value is true. The coordinator holds no secret, and its tests bear on progress only.

**Lemma 4 (exact draws; Game 7).** $`\mathrm{Pr}_6 \le e^{\Lambda_{\rm s}} \mathrm{Pr}_7^{1 - 2^{-14}}`$, where Game 7 draws the nonces, pads and dithers of hidden groups, $`\mathbf{s}_\ast`$ and the unseen masks exactly, with scores in real numbers, and

```math
\Lambda_{\rm s} = (3Q_a + 1)\big( 2824 \cdot 2^{-92.43} + 2 \cdot 2^{-118.1} + 2^{-86} + 2^{-90} \big) + 36\, Q_s \cdot 640 \cdot 2^{-105.1} .
```

*Proof.* From here on the games abort unless all key checks hold, which is free, as a win needs them. So $`D^2 \gt D_2^2`$ on each admitted challenge. Put $`a' = 2^{14}`$, and write $`\mathsf{div}_{a'}`$ for the logarithm of the Rényi divergence of order $`a'`$. The condition that a call of Sample did not fail costs $`2^{-118.1}`$, as in [Rime's Appendix C](rime.md#appendix-c-tests-samplers-and-tables). We pay it first, for both calls of a group, so that all values are independent. Nonces, $`\mathbf{s}_\ast`$ and masks then cost as in Rime's Lemma 4, since all variances in use lie in the range of that appendix and the fair bits of each call fit in its strings. At the variance $`2^{31}`$ a value costs at most $`2^{-93.4}`$ at the order $`a'`$, and $`2^{-92.4}`$ at $`2a'`$.<sup>fit and both figures [computed](../code/calc/variants/committees_samplers.py)</sup> Three honest signers answer at most four tuples each, with three masks for a tuple. If the key of an exact mask shows later, the game programs its stream, with uniform bytes given the values. With exact terms, each mass of a pad value is at most $`1 + 2^{-91}`$ times that of $`\varsigma\xi`$ rounded to an integer, by the proof of [the all-live signer's Lemma 2(b)](all-live.md#4-five-lemmas-on-the-new-parts) with its Poisson step taken three times, to add $`g_2`$, $`g_1`$ and $`g_0`$. Each inner sum runs over a normal density of variance at least $`2^{31}/(2^{28} + 1) \gt 7.99`$. So a pad value is within $`1 + 2^{-223}`$ of the discrete Gaussian of variance $`\varsigma^2`$, and the rounding costs $`1/24\varsigma^2 \lt 2^{-119}`$.

Only the count of its group reads $`g'`$, on one challenge (Lemma 3(c)). So draw $`g'`$ at the first honest Score of its attempt, when the past fixes $`c`$ and all other coins of the group. Extend the second pad value by the normal that it rounds, and the 64 bits of the dither by the uniform real that they cut, each from its ideal distribution given the integer. This adds no divergence. By the chain rule, in the order of the draws, it remains to bound the divergence of a count given the past, on the support of the real draws. Let $`x`$ be the ideal value of all terms but $`g'`$. The second pad value has a weight under $`B/D_2 \lt 37`$, so its rounding moves $`x`$ by under 19 units, and the cut of the dither moves it by under one. Hence $`x' + 1/2`$ lies within 150 units of $`x`$. If $`g'`$ is $`\varsigma\xi'`$ rounded, for a standard normal $`\xi'`$, the count is $`\lfloor (x' + 1/2 - \varsigma\xi')/2^{60} \rfloor`$, since $`x'`$ is an integer. Game 7 has $`x`$ in place of $`x' + 1/2`$.

So two steps of finite order act on $`g'`$: from Sample to the rounded normal, and from one centre to the other. On one variable such steps do not add at one order. They join by $`\mathsf{div}_{a'}(\mathcal{A} \Vert \mathcal{C}) \le \frac{a' - 1/2}{a' - 1} \mathsf{div}_{2a'}(\mathcal{A} \Vert \mathcal{B}) + \mathsf{div}_{2a' - 1}(\mathcal{B} \Vert \mathcal{C})`$, which follows from the Cauchy–Schwarz inequality ([Mironov, 2017](../references.md#mironov17), Proposition 11 and Corollary 4). The shift costs at most $`2^{15} \cdot 150^2/2\varsigma^2 \lt 2^{-86}`$. The first step costs at most $`(1 + 2^{-14})(4 \cdot 2^{-92.4} + 2^{-91})`$, and the second pad value $`4 \cdot 2^{-93.4} + 2^{-91}`$. These two sum to less than $`8 \cdot 2^{-92.43} + 2^{-90}`$. ∎

**Game 8** is Rime's, at completion. Let $`\mathbf{w}`$ be the image of a hidden group, with masses at most $`e_{\rm s} q^{-1536}`$ given all other images. Each coefficient of the opened sum is the cell of a coefficient of $`\mathbf{w}`$ plus a known value modulo $`q`$, plus a shift modulo 1,024 that sum and the corrupt pad fixed before. This is all that the proof of Rime's Lemma 6 reads.

**Lemma 5 (one attempt).** Let $`\mathbf{A}`$ be good, take an attempt of a complete and extractable session with a pick, and let the aborts of Game 9 stand. In case I let $`\mathcal{Q}`$ draw a uniform image $`\mathbf{w}`$ and then, for the $`\mathsf{n}'`$ of its pick, an integer $`v`$ with the masses $`g(v)/\mathsf{wt}(\mathsf{n}')`$ on $`[0, W)`$ and $`f(v)/\mathsf{wt}(\mathsf{n}')`$ elsewhere, where

```math
g(v) = (1 - \varrho)\, \varrho^{v + \mathsf{n}'} e^{-\Lambda/3}, \qquad f(v) = \Pr\big[ E^\circ - \mathsf{n}^\circ - \mathsf{n}' = v \text{ and } \mathsf{n}^\circ + \mathsf{n}' \text{ in the range} \big],
```

and let it abort with the mass that is left. On the window it draws $`\bar{\mathbf{y}}`$ on the coset of $`\mathbf{w}`$ with weight $`\varphi_\Sigma(\bar{\mathbf{y}} + c\,\mathbf{x}_G)`$. Then each real mass of $`(\mathbf{w}, v)`$, with $`\bar{\mathbf{y}}`$ on the window, is at most $`(1 + \varepsilon_E) e_{\rm s} \mathsf{wt}(\mathsf{n}')`$ times its mass under $`\mathcal{Q}`$. In case II the same holds for three images and nonces, with $`\mathsf{n}' = 0`$, $`\Lambda`$ for $`\Lambda/3`$, three copies of $`\mathsf{n}^\circ`$, the constant weight and $`e_{\rm s}^3`$.<sup>proof</sup>

*Proof.* *The masses fit.* By Lemma 1, $`g(v)`$ is the mean of $`(1 - \varrho)\varrho^{v + \mathsf{n}}`$ over $`\mathsf{n} = \mathsf{n}' + \mathsf{n}^\circ`$. Fix $`\mathsf{n}`$ and sum over the window. In the range this exceeds the part of $`f`$ by nothing if $`\mathsf{n} \ge 0`$, and by at most $`\varrho^{\mathsf{n}} - 1`$ if not. Outside it is at most $`1 + (\varrho^{\mathsf{n}} - 1)^+`$, and $`f`$ has no mass there. So the total is at most wt.

*On the window.* In the range, $`\Pr[E = v + \mathsf{n}] \le (1 + \varepsilon_E)(1 - \varrho)\varrho^{v + \mathsf{n}}`$. Take the mean over pad and dither by Lemma 1. The mass of $`(\bar{\mathbf{y}}, v)`$ is at most $`(1 + \varepsilon_E) D_\Sigma(\bar{\mathbf{y}}) e^{\theta} g(v)`$, and $`\varphi_\Sigma(\bar{\mathbf{y}}) e^\theta = \varphi_\Sigma(\bar{\mathbf{y}} + c\,\mathbf{x}_G)`$. Rime's Lemma 3(a) bounds both normalisers.

*Off the window.* Put $`\mathbf{v} = c\,\mathbf{x}_G`$. The joint density of $`\bar{\mathbf{y}}`$ and $`\hat\theta = x`$ is $`\varphi_{B^2}(x + B^2/2)`$ times a normal density in $`\bar{\mathbf{y}}`$ of covariance $`\Sigma - \mathbf{v}\mathbf{v}^\top/B^2`$. This is $`\Sigma`$ scaled by $`1 - \nu^2/B^2 \ge \zeta`$ in one direction. By Rime's Lemma 3(a) its sum over a coset is at most $`(1 + 2^{-110}) q^{-1536}`$. So $`(\mathbf{w}, \mathsf{n}_G)`$ has at most $`e_{\rm s}`$ times the masses of a uniform image and an independent $`\mathsf{n}^\circ`$. Case II multiplies these steps over three independent groups. ∎

**Game 10** draws each such attempt from $`\mathcal{Q}`$ at completion, and all other images of hidden groups uniformly. The values $`o`$ of hidden groups are uniform given $`e_j + \sum o = v`$, by Lemma 2(d). In case II, Rime's Lemma 3(b) then turns three nonces into one summed response, at $`e_{\rm s}^3`$. So in both cases a release reads only $`\bar{\mathbf{z}} = c\,\mathbf{s}_\ast + \sum \bar{\mathbf{y}}_G`$ over the $`h = 1`$ or 3 hidden groups, with weight $`\varphi_{h\Sigma}(\bar{\mathbf{z}} + c\,\mathbf{s}')`$ on its coset, for a known $`\mathbf{s}'`$.

Let $`\pi_0`$ be the distribution of the pick's challenge when Steer reads exactly uniform cells and eight new oracle values. It lies on admitted challenges, has mass $`p_1 \ge 0.687`$ ([the all-live signer's Lemma 5](all-live.md#4-five-lemmas-on-the-new-parts), on a balanced table), and is fixed by the key and the table before any toss. A cell holds at most 8,185 values, so for a uniform image and any shift the pick has masses at most $`(8185 \cdot 1024/q)^{1536} \pi_0 \lt 1.207\, \pi_0`$.

**Lemma 6 (what a cheater can choose; Games 9 and 10).** (a) $`\mathrm{Pr}_8 \le \varepsilon_{\rm cut} + \mathrm{Pr}_9`$. (b) $`\mathrm{Pr}_9 \le ((1 + \varepsilon_E) e_{\rm s}^6)^{Q_a} (1 + 1.21\,\Omega_\alpha)^{Q_a/\alpha}\, \mathrm{Pr}_{10}^{1 - 1/\alpha}`$.<sup>proof</sup>

*Proof.* Both games abort unless $`\mathbf{A}`$ is good and all key checks hold, which is free. An honest party checked the share of each known group.

(b) The adversary's own factors cancel, as in Rime's Lemma 7. By Lemmas 3 and 5 a completed attempt $`k`$ contributes a ratio of at most $`(1 + \varepsilon_E) e_{\rm s}^6\, \mathsf{wt}_k`$, and all other steps are alike in both games. Hölder's inequality leaves $`\mathbb{E}_{10} \prod_k \mathsf{wt}_k^\alpha`$, cut to runs with no abort. In case II the weight is a constant. In case I put $`h_k(c) = (\mathsf{wt}(\mathsf{n}'_k(c))^\alpha - 1) 1[\mathsf{n}'_k(c) \ge \mathsf{n}'_{\min}]`$, a function of the streams of the known groups. Give each attempt a *stake*: $`1 + 1.21\,\Omega_\alpha`$ before its toss, $`1 + 1.21 \sum_c \pi_0(c) h_k(c)`$ after it, and $`1 + h_k(c_k)`$ after completion. At a toss the streams of different attempts are new and independent (Lemma 2(a)), and each $`h_k(c)`$ has mean at most $`\Omega_\alpha`$. At a completion the images and oracle values are new and independent, so each $`c_k`$ has masses at most $`1.21\,\pi_0`$. So, given the past, no step raises the mean of the product of all stakes, whatever pools and attempts the adversary drops. All stakes are at least 1, and at most $`Q_a`$ attempts are tossed.

(a) The same two steps bound the chance of each of three events for one attempt by $`1.21 e_{\rm s}^3`$ times its largest chance at a fixed admitted $`c`$. For exact normal scores each chance is at most $`2^{-200}`$, by the choice of range and cut. ∎

*From exact scores to the streams.* The strings of known groups are visible, so no game replaces them. For a fixed $`c`$ they are uniform, and their outputs lie within the divergence of Lemma 4 of exact draws, whose padded scores are within $`e_{\rm s}`$ of normal (Lemma 5, summed over cosets). Hölder's inequality at the order $`2^{14}`$ carries each mean over. It raises a chance of $`2^{-200}`$ by under 1%. On each row $`h_k \lt 2^{130}`$ and $`\Omega_\alpha \gt 2^{-70}`$, so $`\Omega_\alpha`$ rises by under 1% too. Our figures take exact scores and the factor 1.207, but the bits lost raise the term in $`\Omega_\alpha`$ by a further 1.2%, for the factor 1.21 and the streams.

So a cheater has three choices before $`c`$ that bear on the test: which tossed pools go on, which attempts are bound, and the shift of the sum. It cannot choose a nonce, a pad or the norm of its products, since an honest party expands the same streams, and the streams are new at the toss.

**Lemma 7 (simulation from the image; Games 11 and 12).** $`\mathrm{Pr}_{10} \le e_{\rm s}^{2Q_a}(\varepsilon_3 + \mathsf{Adv}_{\rm MLWE} + \mathsf{Adv}_{\rm ST})`$.<sup>proof</sup>

*Proof.* Drop the abort at the cut, since $`\mathcal{Q}`$ is defined for each $`\mathsf{n}'`$, and the abort on the key checks of hidden shares. Keep it for known shares, whose pads it defines and which read no hidden value. Let $`q(c)`$ be the mass of $`\mathcal{Q}`$ on the window. At completion make a *uniform trial* for each attempt: images, eight oracle values and $`v`$. Keep it unless it passes. Else repeat the simulated trials of Rime's Lemma 11, which draw an index, its value, $`\bar{\mathbf{z}}`$ and the other values, and solve for one hidden image from $`\mathbf{t}_\ast`$. A trial ends the loop if the pick is the drawn index and a coin of bias $`q(c)`$ falls. Then draw $`v`$ from $`g`$ on the window. A trial ends on a given outcome with an eighth of its mass under Game 10, within $`e_{\rm s}`$, so the kept outcomes are within $`e_{\rm s}^2`$.

Let $`\mathsf{n}'_{\rm top}`$ have the upper tail $`2^{-200}`$. By Markov's inequality, except with chance $`2^{-197.9}`$ at the toss, the challenges with a larger $`\mathsf{n}'`$ have mass under $`1/4`$ in $`\pi_0`$. A trial has a pick with chance $`p_1`$ under any shift, so it picks another challenge with chance $`p_1 - 1.207/4 \gt 0.38`$. There $`q(c) \ge 0.004`$ on each row, and $`2^{20}`$ trials fail with chance under $`2^{-280}`$.<sup>[computed](../code/calc/variants/committees_costs.py)</sup> Now only $`\mathbf{t}_\ast`$ reads $`\mathbf{s}_\ast`$, and Game 12 is Rime's. Each trial holds the $`\mu`$ of a complete session, so a win lies at an input that no trial held, and part (a) of Rime's Lemma 12 solves ST with at most $`Q_h + 2^{24} Q_a`$ queries. The inputs of cm and of masks have other lengths than 48 or 832 bytes, and no other input of this form is programmed. ∎

## 6. Rows

A row takes $`B`$ so that all $`3\binom{N}{3}`$ shares of a key pass but for 1.3%, by a union bound on a fitted tail. The rate at which a passing attempt combines is Rime's measured curve for hints times the chance that $`\mathbf{z}`$ fits its bound, less half a point, and less 0.6 to 1.6 points for the tighter filter.<sup>[measured](../code/calc/variants/committees_filter.py)</sup> Widths are those with the fewest bytes at four rounds. The measured and fitted rates set costs only.

**Table 2.** Rows, on stock pieces and, below, on Gaussian pieces. The stock rows from $`N = 13`$ take ten bits.<sup>[computed](../code/calc/variants/committees_costs.py)</sup>

| $`N`$ | hid | $`V/10^5`$ | $`B`$ | $`\Lambda`$ | range | $`n_c`$; $`W`$ | combines | attempts | order; bits lost |
|-|-|-|-|-|-|-|-|-|-|
| 3 | 20,500 | 1364 | 0.0761 | 1.208 | −44 to 157 | 13; 256 | 0.961 | 3.50 | 152; 2.0 |
| 5 | 20,500 | 1364 | 0.0855 | 1.357 | −50 to 176 | 13; 240 | 0.961 | 4.07 | 136; 2.1 |
| 7 | 20,500 | 1364 | 0.0938 | 1.488 | −54 to 193 | 13; 223 | 0.961 | 4.65 | 128; 2.2 |
| 10 | 20,750 | 1398 | 0.1038 | 1.646 | −60 to 213 | 13; 203 | 0.953 | 5.51 | 112; 2.4 |
| 13 | 21,000 | 1433 | 0.1125 | 1.784 | −65 to 231 | 16; 256 | 0.945 | 6.33 | 104; 2.6 |
| 25 | 22,000 | 1576 | 0.1386 | 2.196 | −80 to 285 | 17; 256 | 0.893 | 10.1 | 88; 3.0 |
| 3 | 20,000 | 1296 | 0.0552 | 0.878 | −32 to 114 | 12; 256 | 0.972 | 2.48 | 208; 1.6 |
| 5 | 20,250 | 1330 | 0.0608 | 0.967 | −36 to 125 | 12; 256 | 0.967 | 2.73 | 192; 1.7 |
| 10 | 20,500 | 1364 | 0.0730 | 1.159 | −43 to 150 | 13; 256 | 0.961 | 3.33 | 160; 1.9 |
| 25 | 20,750 | 1398 | 0.1013 | 1.607 | −59 to 208 | 13; 208 | 0.953 | 5.29 | 120; 2.4 |

## 7. What dropped rules give away

The moves of Table 3 run on [a toy](../code/calc/variants/committees_inputs.py) of section 3, with most tests of Tables A to C, at the parameters of ML-DSA-65. A dealer makes its key and boxes, and its check runs in $`\mathrm{GF}(2^{16})`$.

**Table 3.** Moves of a lying coordinator beside one cheater, at 3 of 5. Each worked with the rule of its row dropped, for the cheater at each of the three places unless the row says otherwise. *Zeros* marks a build that also reads an absent value as zero.<sup>[measured](../code/calc/variants/committees_inputs.py)</sup>

| Rule dropped | What showed or passed |
|-|-|
| $`T = 2`$, with zeros | a forgery, on a key of one piece |
| the gid at Toss; the gid of the pool in (S3); (S3); the length of ctx; a formed $`\mu`$ | a signature that nobody approved under this key |
| pools end at a restart; both own values in (P2); one Derive, Swap, Show or Keep; $`a \ge`$ next; $`K \ge 1`$ (a signed $`K`$); one Reveal; a pick in this state, with zeros | two responses on one nonce, then a forgery |
| three distinct parties; $`S`$ among 1 to $`N`$, with zeros (one place each) | a count on the hidden piece, under streams that the cheater knows |
| the own ct; the own ct'; the second toss | pid was known before Open; toss at Derive; the same |
| one Open; three $`r`$; (P3); three $`r'`$; the test of $`r'`$ | the cheater picked pid or toss among many |
| pads; a formed round; one answer to a layer; the sender in a pad | a gate, a sum of two gates, a bit of the chain, the levels of an honest proof, each in a pool that was kept |
| the MAC on the five levels | in three pools that ended, the final pairs ruled out 23 of 60 other values of the hidden bits, and none with no change; the cheater tried each point of the small field, and in a large field it would look for the roots of a polynomial of low degree |
| the MAC on the six digests; the same and earlier rounds in MACs; ST1 apart from ST2 | a sum on hidden bits, in a pool that ended; in a pool that was kept; the same |
| the final test (at 12 gates); $`J`$ a multiple of 16; the MAC on pairs and earlier rounds | a false bit (for the final test it moved $`E`$ at times) |
| the six digests in the MAC and the last points | a false bit, on two chains of 600 tries each |
| the six digests and earlier rounds in MACs | a changed layer between the honest two |
| the MAC on the clear bits; the MAC on their digest; the test of one on the other | one signer kept a false $`e_j`$ |
| both of these MACs; $`a + K \le J`$, with zeros for $`e_j`$ and masks read on from the streams; (S7) at the leader; (S7) at the other holder; (S8); the values $`o`$ in lb | a rejected or untested response |
| seals; the owner in the key of a seal; ssid and $`\tilde{c}`$ in lb (across up to 60 pools) | half of a rejected response |
| the own cm | each challenge was known before Reveal |
| gates; the giver in a gate | an sd, before its session was complete |
| $`\mu`$, the cm or sum in ssid; (S4) on others; (S4) on the own sd; (S5) or tags apart from gates, each beside one copy; (S5) and gates, or (S5) and (S4) on the own sd, with no copy | one nonce met two challenges |
| the common mask (a cheater outside $`S`$) | the first part of its missing piece modulo 3, from three releases |

The last row holds as well for a cheater outside $`S`$ that finds the common key $`k_S`$. The common mask $`R(k_S)`$ then comes off the halves, and three releases show the first part of the missing piece modulo 3. Some of these outcomes are one step from the key. With no tags, a signer reset to an earlier state on each of several pools scores one nonce on two challenges, and that leads to a forgery. Under two challenges the verdict of (S7) follows the share, and each pair of counts on the nonce of a released attempt is a noisy linear equation on the hidden piece. With no pad on scores the opened numbers follow the length of $`c`$ times the share, by 7 standard errors in four million.<sup>[measured](../code/calc/variants/committees_toy.py)</sup> One false bit raises $`\Pr[E \ge 64]`$ from a quarter to three quarters.<sup>[measured](../code/calc/variants/committees_pool.py)</sup> For a toss that the cheater picks we know of no attack under $`2^{128}`$ calls, but the bound then counts tries, and $`2^{128}`$ of them cost 1.7 times the attempts.<sup>[computed](../code/calc/variants/committees_costs.py)</sup> With one toss two requests to each honest signer add 4,096 attempts to $`Q_a`$, so the cap stands for only $`2^{58}`$ tosses.

In [the toy's runs](../code/calc/variants/committees_inputs.out), the four tests marked with zeros and the refusal of absent values cover each other. So do ssid and $`\tilde{c}`$ in lb, and with no copy the gates and (S4) on the own sd cover (S5). The prefix of H bars the suites of other forms, a missing row fails the key check, and a party outside $`S`$ fails (P3). A short list of ct, ct' or cm fails the openings in (P3), (P6) or (S4), also with zeros. A fourth entry is kept before $`r_i`$ or sd leaves and enters pid or ssid, so it gives no late choice. A tuple with four values $`o`$ is read by its first three, so on a rejected attempt it fails (S8). One with two fails (S7) at the holders of the third group, also with zeros, while a signer that lacks this group answers under its seals. The MAC on pairs, earlier rounds, the six digests and the last points cover each other as in Table 3. The six digests matter to the proof on their own as well: they bar a search for two chains with one last point, and the bound does not pay for such a search. A second Score with another sd or tag fails (S4) or (S5). The proof reads most of these rules, some only for its counts.

## 8. What the theorem does not cover

- **Two parties hold the key.** Any two stored seeds give all pieces. The threshold of three is a rule that honest parties keep, and a second corruption, at any time, ends it.
- **Cloned pools.** A pool is one-time state. If all honest signers serve an index twice, the key is exposed. A pool that is cloned while it is made can reveal bits of $`E`$, as [a row of the toy's runs](../code/calc/variants/committees_inputs.out) shows. So can one party that repeats the bytes of a toss when the cheater takes part, since the coordinator can replay the others. Corollary 2, a sketch, covers copies made after Keep, as long as one honest signer of each pool is never copied.
- **No identifiable abort.** A signer that sends false cells or halves causes the session to fail without being identified. Any signer can also end a pool.
- **One signer set per pool.** A pool serves one signer set, takes 30 or 31 rounds and is lost at a restart. Rime's repair is not a step here, so at $`N = 3`$ one lost seed ends signing.
- **Several signatures.** A session can release four attempts on its message. The released and strong notions are not treated, nor are quantum adversaries, faults and side channels.
- **The integer program.** Both holders of a group must agree bit for bit on [the integer program](glaze-committees-integers.md), which is run by [a script](../code/calc/variants/committees_integers.py) and implemented in no crate. An error in the program or in a constant leaves no trace in signatures, so an implementation must reproduce [the digest of its row](glaze-committees-integers.md#3-what-it-serves). The digest does not cover the product of challenge and share or the two weighted sums that the program takes as inputs, so an implementation must test these separately.
- **The Lean model.** [Glaze/Committees](../lean/Glaze/Committees/Statement.lean) proves Lemmas 1 and 5, Lemma 4 except for its step on masks, the conditions on the ten rows of Table 2, and Games 5 and 7 through 12 combined into a single bound, from an ideal key, ideal pools and ideal sessions to the lattice problems, for one static corruption and any score within $`2^7`$ units. In its game queries are classical, the matrix is uniform, the values $`e_j`$ and $`o`$ never show, the reductions' work is counted in hash calls only, and a message counts as signed as soon as it is named. Separate lemmas treat the circuit of one pool, on uniform streams, under an exact test and with $`e_j`$ read from honest stores, and the order of steps in Lemma 3 (part (a), the first clause of (c) without extraction, and the second sentence of (d)) on one pool kept once, with ideal tags, equal picks and equal $`e_j`$. The model does not state Theorem 1. No claim leads from the protocol to that game ([guide](../lean/GUIDE.md#glaze-on-vector-ole-and-on-committees)).

## Credit

The sequence of games follows that of [Rime's proof](rime.md), whose games, lemmas and corollaries are reused here under their numbers. The bits of the pool are proved by [Nunatak's check](../specs/nunatak.md#5-the-check) together with the lemmas of [its proof](nunatak.md#26-the-check). The step joining two Rényi steps of finite order on one variable comes from Mironov ([Mironov, 2017](../references.md#mironov17), Proposition 11 and Corollary 4).
