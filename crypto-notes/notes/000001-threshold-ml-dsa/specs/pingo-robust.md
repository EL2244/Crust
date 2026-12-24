# Robust Pingo: specification

Robust Pingo is [Pingo](pingo.md) with named cheaters. Any $`T = 2f + 1`$ of $`N = 3f + 1`$ parties sign, at most $`f`$ of them are corrupt, and the signature passes an unchanged ML-DSA-65 verifier. On timely links, when a step after key generation fails, an honest coordinator names or drops a party and carries on signing with the remaining parties. A false score shows only if its attempt is called, and a nonce outside the tests only if its attempt is audited. Cheaters that keep within the bounds of the tests can spoil blocks and releases without being named, and no bound on their share is proved. [A page](../ideas/test-hidden/pingo-robust.md) explains the idea behind Robust Pingo.

This file settles the byte layout, key generation and tests behind [the proof](../proofs/pingo-robust.md), and the rounds, messages and parameters that they read. It is written for readers of the proof and for implementers, and it has no implementation. It records only the points at which it departs from Pingo's specification, and refers to that specification as the base. Anything this file does not mention is as in the base's plain form, with $`T' = T`$.

The tests are (D0) to (D11), (E1) to (E7), (F1) to (F5), (G0) to (G14) and (Z). (G10), (E1) and (E2) are defined in this file. The tests under those labels in section 13 of the base are not the ones meant.

## 1. Overview

| Phase | Rounds | Who replies | What changes |
|-|-|-|-|
| Name, Coins, Roots | as in the base | all | the engine reads keys for this pool only, and a failed verdict is reported |
| Toss | 1 | all | each signer shows the polynomial of a value that it knows |
| Commit, Spin | 2 for a run of blocks | all; the first $`f + 1`$ | a toss after the commitments turns each nonce by a monomial |
| Reveal, Score | 2 | all | audited nonces open |
| Prove, Answer | 2 | all | the prover shows that its check value is zero, and each signer tests its own point |
| Disputes | 1 to 8 | a pair, or all | sections 8 to 10 |

Keepers and idle signers have no place here, and with them go their gates, keys, blinds and locks. Ready is sent with the first Commit of a pool, and Spun with the first Reveal of a run.

## 2. Conventions

**Hashes.** H, Hk and Stream are the base's. A label that this file writes with a star, such as H(view\*; ...), has the customization string "pingo-robust/" followed by its name, and "pingo-robust/key-" under Hk. Labels without a star are the base's, in the base's uses. Numbers take 2 bytes, as in the base; exponents and the number of a node are numbers in this sense. Kind, mode and role take one byte each, and a value outside its list is malformed, as is a flag other than 0 or 1. The number of a request and the number of a leaf take four bytes each. $`S`$ travels as its $`T`$ parties in order, and an owner or an end as a party.

**Groups and points.** $`G`$ is a holder set, of $`g = f + 1`$ parties. A value *over* $`S`$ has one piece for each $`G \subset S`$. Its points lie modulo $`P`$ at the places, with the base's weights $`\phi_U(j)`$ for $`U = S \setminus G`$. A value *over all parties* has one piece for each $`G`$, or for each $`G`$ of some list. Party $`i`$ is the point $`i + 1`$, and $`\varphi_G(l) = \prod_{u \notin G}(u - l)/u`$ modulo $`q`$, where the product runs over the points $`u`$ of the $`2f`$ parties outside $`G`$. With a party as its argument, $`\varphi_G`$, a row or a value over all parties reads the point of that party. An argument written as 0 is the point 0, except in $`\mathbf{F}(i, 0)`$, the row toward party 0. Lists of groups are in the lexicographic order of their members.

**The field** $`\mathbb{E}`$ is $`\mathbb{F}_q[X]/(X^8 - 10)`$. An element travels as pack(23) of its eight coefficients, lowest first, in 23 bytes, and a coefficient of $`q`$ or more is malformed. oct($`s`$) reads eight values from a stream, trying 3 bytes at a time with the top bit cleared, and keeps those below $`q`$. For a list $`\pmb{\omega}`$ in $`\mathbb{E}`$ and a vector $`\mathbf{x}`$ modulo $`q`$, $`\langle\pmb{\omega}, \mathbf{x}\rangle`$ is $`\sum_t x_t\omega_t`$, with $`t`$ running by polynomial and then by coefficient.

**Polynomials** travel as their coefficients, lowest first. A *whole* polynomial of degree $`d`$ has $`d + 1`$ of them, and a *zeroed* one has $`d`$, with its constant coefficient read as zero. The degree is $`f`$ over $`S`$ and $`2f`$ over all parties.

**Turns.** For $`a \in [0, 512)`$, to turn a vector by $`a`$ is to multiply each of its polynomials by $`X^a`$. On cells, pads and padded cells a turn moves places alike, and where the sign changes a cell or padded cell $`x`$ becomes $`1023 - x`$ and a pad $`y`$ becomes $`-y`$, modulo 1,024. The *centre* of a cell $`x`$ is $`8184x + 4092`$.

**Claims.** Sign($`i`$; $`x`$) is the hedged ML-DSA-87 signature (4,627 bytes) under the claim key of party $`i`$, in the context "pingo-robust/claim", on 32 fresh bytes. It runs until a try is accepted, or within bounds on its loops that FIPS 204 allows, and it tests hints after the low bits, as the base's signature of key generation does.

## 3. Parameters

Four rows of the base are used, with $`T' = T`$ and $`N = 3f + 1`$. The theorems cover the last three. The row 5 of 7 is for an implementer's tests only.

**Table 1.** The rows, with the bounds $`N_y`$ and $`N_e`$ on the norms of a nonce and the size $`m_y`$ of a coefficient of $`\mathbf{y}`$ as an entry. The bounds are those of [Table 4 of the proof](../proofs/pingo-robust.md#5-nonce-tests), and the same tail bound at the widths of 5 of 7 gives the first row.

| $`T`$ of $`N`$ | $`f`$ | $`N_y`$ | $`N_e`$ | $`m_y`$ | holder sets of a party; of a pair | depth of a pair's tree |
|-|-|-|-|-|-|-|
| 5 of 7 | 2 | 1,207,000 | 602,000 | 19 | 15; 5 | 3 |
| 7 of 10 | 3 | 1,020,000 | 529,000 | 19 | 84; 28 | 5 |
| 13 of 19 | 6 | 765,000 | 434,000 | 18 | 18,564; 6,188 | 13 |
| 17 of 25 | 8 | 669,000 | 399,000 | 18 | 735,471; 245,157 | 18 |

In a release that fails, an error beyond $`B_e = 400{,}000`$ draws a dispute (section 11). The shells keep their tail chances $`p_l`$, here those of $`\chi_{257}`$ cut at the quantile $`2^{-86}`$ on both sides. Write $`q_{-1}`$ for the lower cut, 9.1938. Latent takes $`\mathrm{LO}_l = \lceil 2^{112}q_{l-1} \rceil`$ for all $`l`$ and $`m_l = (1 - 2^{-85})(p_l - p_{l+1})`$, and HI and SC follow as in the base. The upper ends $`H_l`$ are the base's. The lower ends $`\underline{H}_l = \lfloor 2^{12}q_{l-1} \rfloor`$ are 37,657 for $`l = 0`$ and $`H_{l-1} - 1`$ above, and $`Mp_{16} = 0`$.

**The entries of a nonce** are the 1,280 coefficients of $`\mathbf{y}`$, the 1,536 of $`\mathbf{e}`$, and four roots for each of eleven bounds. Their sizes in the sense of the base's Table 4 are $`m_y`$, 16, and 24, 14, 14, 14 for each bound, and their centres are zero. (Each is the size in the proof plus 3, since the masks have eight times the step.)

## 4. The key

**Description.** It is the base's description, followed by the *claim key* of each party (2,592 bytes). The claim key is ML-DSA-87.KeyGen_internal on the *claim seed*, 32 bytes of cSHAKE256 on the lasting seed under "pingo-robust/enrol-claim". did = Hk(description\*; the byte 1, description), where the byte is the version of this file, which fixes all its numbers. (G0) asks for a row of Table 1, with 5 of 7 in tests only, and also that the $`2N`$ keys of ML-DSA-87 are distinct and that none has $`\mathbf{t}_1 = 0`$ (its last 2,560 bytes). A party under whose claim key anyone else can sign counts among the $`f`$. (G1) also tests the party's own claim key.

```text
chi_G     = Hk(check*; sid, G, Root(G); 32)          the check seed, for each holder set and each pair
sigma_G   = Hk(sigma*; kid, G, chi_G; 32)            the seed of a holder set or pair for signing;  the own seed is the base's
F(i, l)   = the sum over G that hold i and l of varphi_G(i) varphi_G(l) (the first part of the piece of G) 2^-10 mod q,   l = 0 .. N - 1
s(i)      = the value at 0 of the polynomial of degree 2f through the points F(i, l), formed from l = 0 .. T - 1
anchor_G  = Hk(anchor*; sid, G, chi_G)
salt_il   = Hk(salt*; sid, {i, l}, Root({i, l}); 32);    rowleaf_il = Hk(row*; sid, {i, l}, salt_il, pack(23) of F(i, l))
node      = Hk(node*; sid, {i, l}, its position in 4 bytes, left child, right child)
R_il      = the root of the tree over the anchors of all G that hold i and l, in order, then the anchor of {i, l}, then rowleaf_il
```

Positions, empty leaves and paths are those of the base's trees, for $`\binom{N - 2}{f - 1} + 2`$ leaves. In a signer set, the share of signer $`i`$ is $`\lambda_i\mathbf{s}(i)`$ modulo $`q`$, for $`\lambda_i = \prod_{l \ne i}l/(l - i)`$ over the points of the parties in $`S`$. Rests and Shape do not change.

**Key generation** has six rounds. Rounds 1 and 2 are the base's, on this did. A list of round 3 or 5 holds the whole message of each party, in order.

```text
Round 3   as in the base.   Also form all rows and pair roots, and send com_i || cov_i || R_ij for each j
Round 4   (G6) the own message stands at index i;   (G10) both ends of each pair list one root.   Send sd_i
Round 5   (G7);   form fr, t, lst and the base's record;   dl = Hk(image*; lst, all sd);   send Image(E) || Image(G)
Round 6   (G11) the own message stands at index i, and each element has its encoding;   (G12) and (G13) below, over both rings
          record = the base's record || R_jl for all j < l, in order || Hk(tested*; dl, all messages of round 5);   kid = Hk(id*; record)
          (G14) the claim seed gives the listed claim key, the held seeds and rows give R_il for each l other than i,
                and s(i) is the value at 0 through the first T rows other than the own
          write i || record || secrets || Hk(store*; kid, i, secrets; 32) to disk,
          for secrets = the held seeds || pack(23) of F(i, 0), ..., F(i, N - 1) || the claim seed;   sign as in the base
Load      as in the base, with this record, kid and tag;   (G14)
```

The record has $`8{,}224 + 64\binom{N}{2} + 64`$ bytes. A party keeps the claim seed when it erases its lasting seed. No root covers a party's own row, so (G14) tests that row only at parties below $`T`$, and a party from $`T`$ on uses it nowhere. The test over $`\mathbb{G}`$ has a residue field of $`2^{130}`$ elements, so a false fraction passes with chance about $`2^{-129}`$ for each hash call; a pass gains a certified key that honest sets cannot use, with nobody named.

**The test of the image** runs over two rings, each named by a byte $`\nu`$. Over $`\mathbb{E}`$ ($`\nu = 0`$) the *opened values* $`\mathbf{v}_l`$ of party $`l`$ are its 1,536 values img, the masks $`\mathbf{M}_{il}`$ are those of the base's step 8 on img, and a piece $`\mathbf{s}`$ enters as $`2^{-10}(\mathbf{A}\mathbf{s}_1 + \mathbf{s}_2)`$ modulo $`q`$. Over $`\mathbb{G} = \mathbb{Z}[z, Y]/(2^{10}, z^5 + z^2 + 1, Y^{26} + Y^4 + Y^3 + Y + 1)`$ ($`\nu = 1`$) they are its 2,816 values frac, the masks on frac, and the piece itself modulo $`2^{10}`$.

An element of $`\mathbb{G}`$ travels as pack(10) of the coefficients of $`z^aY^b`$ at index $`26a + b`$, in 163 bytes, and a stream gives one from 163 bytes, whose last four bits are not read. The point of party $`l`$ is $`\sum_a\beta_az^a`$ for the bits $`\beta_a`$ of $`l + 1`$, and $`\varphi_G`$ is formed on these points. A stream or hash gives elements one after the other, by oct over $`\mathbb{E}`$. The streams below read the check seed $`\chi_G`$ in place of a seed.

```text
omega     = one element for each opened value, from Hk(weights*; nu, dl)
Stream(key-cover*; chi_G, G, nu || dl) gives a piece of Gamma'_l for each l in G, rising, then a piece of r_jl for each pair j < l in G, in order
Stream(key-blind*; chi_G, G, nu || sm_l || l) gives a piece of Gamma_l
p_l       = the value over all parties whose pieces are those of the G that l deals;   Gamma'_l, Gamma_l and r_jl take all G that hold l, or j and l
a0_l      = the sum over j of +- psi_lj, less <omega, v_l>                               + if j > l and - otherwise
sm_l, then theta_l, from Hk(summary*; nu, dl, l, g'_l, a0_l);   chi_l from Hk(factor*; sm_l, g0_l)
Delta_l   = a0_l + <omega, p_l as it enters> + the sum over j of +- r_lj + theta_l (Gamma'_l - g'_l)

Image     psi_ij = <omega, M_ij> - r_ij(0);   g'_i = Gamma'_i(0);   (Z) Delta_i(0) = 0;   g0_i = Gamma_i(0)
          send psi_ij for each j, g'_i, g0_i and the zeroed polynomial Pi_i = chi_i Delta_i + Gamma_i - g0_i of degree 2f
(G12)     psi_jl = psi_lj for all j and l
(G13)     for each l other than i:   Pi_l(i) = chi_l Delta_l(i) + Gamma_l(i) - g0_l, on the own points
```

A failed test ends the run and names nobody.

## 5. Values from seeds

**Table 2.** Streams that are new or changed. The base's rows toss, key, blind, gate and pad fall away. Here $`i`$ and $`l`$ are parties.

| Label | Seeds | Input | Content |
|-|-|-|-|
| engine\* | each set seed and pair key | pid | 32 bytes, the *pool key* of the group |
| bit, coin-draw, coin-blind, coin-pad, coin-verdict | pool keys in place of seeds and pair keys | the base's | the base's |
| toss\*; spin\* | $`G \subset S`$ with $`i`$ | lst ‖ $`i`$; tl ‖ $`i`$ | one field piece, of $`\tau_i`$ |
| blind\* | $`G \subset S`$ with $`i`$, or all $`G`$ with $`i`$ for a tie | kind ‖ sm ‖ $`i`$ | one field piece, or oct, of $`\Gamma`$ |
| mask\* | pair key | vx | Vec, the mask $`\mathbf{M}_{il}`$ |
| nonce\* | $`G \subset S`$ with $`i`$ | vx ‖ $`i`$ | the 2,860 integer masks of a nonce's entries, then 25 field masks |
| sketch\* | $`G \subset S`$ with $`i`$ and $`l`$ | dl ‖ $`i`$ ‖ $`l`$ for $`i \lt l`$ | oct, of $`r_{il}`$ |
| cover\* | all $`G`$ with $`i`$ | dl ‖ $`i`$ | oct, of $`\Gamma'`$ |

The *term* of a group in a value is its piece. The term in a form $`a_0 + \sum_e\alpha_ex_e`$ of values $`x_e`$ with public $`\alpha`$ is $`\sum_e\alpha_e`$ times the piece in $`x_e`$. The *polynomial* of the form is $`a_0`$ plus the sum of all terms times their weights, and a party that holds all groups of the form can compute it whole.

```text
Show(kind, sm, Delta), by the owner i of a form Delta with the digest sm of its summary:
 1  (Z) Delta(0) = 0.   If it fails, nothing of this step is sent
 2  Gamma = the value blind* on kind || sm || i;   g0 = Gamma(0);   chi = fe, or oct for a tie, of H(factor*; kind, sm, g0)
 3  send g0 and the zeroed polynomial Pi = chi Delta + Gamma - g0
```

The kinds are one byte each: toss 1, turn 2, proof 3, norm 4, tie 5, sketch 6, pool key 7.

## 6. The relation, its summary and its form

For attempt $`k`$ of block $`b`$, signer $`i`$ has the exponent $`a`$ of section 7, and Score, Entries and the claim read $`c_i = X^{-a}c`$ in place of $`c`$. Two equations change, with lo and hi linear in the shell bits:

- (R3) $`4(r - \mathrm{lo})(\mathrm{hi} - r) + 1 = \mathrm{sq}_3`$ for $`\mathrm{lo} = \sum_le_lMp_{l+1}`$ and $`\mathrm{hi} = \sum_le_l(Mp_l - 1)`$. (R4) $`4(\tilde\varrho - \mathrm{lo}')(\mathrm{hi}' - \tilde\varrho) + 1 = \mathrm{sq}_4`$ for $`\mathrm{lo}' = \sum_le_l\underline{H}_l`$ and $`\mathrm{hi}' = \sum_le_lH_l`$.

In line 4 of Entries the roots for (R3) are Four and those for (R4) are Scan($`\cdot`$, 34, 98) of the left sides, at the shell $`l`$ of the latent. Test (E) covers both equations. The entries, their sizes, the 37 weights in their order and $`Z`$ are the base's. The vectors $`X`$ and $`Y`$ have 438 positions, and zeros up to 512. The first 434 are those of the base's Table 8, and the last four are these:

| $`X`$ | $`r - \mathrm{lo}`$ | $`\tilde\varrho - \mathrm{lo}'`$ | $`\tilde\varrho`$ | $`\mu_{18}`$ |
|-|-|-|-|-|
| $`Y`$ | $`4\gamma_3(\mathrm{hi} - r)`$ | $`4\gamma_4(\mathrm{hi}' - \tilde\varrho)`$ | $`\gamma_8\psi`$ | 0 |

Fold and Point are the base's, with the calls below. The masked entries enter $`h_0`$ as signed integers of 16 bytes each.

```text
name   = pid || b || i || ct || k || ctilde || mode              mode is one byte: sign 0, audit 1
h_0    = H(fold*; kind, the byte 0, name, o, the masked entries);   the weights of the equations by fe from H(weights*; kind, h_0)
h_(l+1), s_l from H(fold*; kind, the byte l + 1, h_l, F_2l, F_(2l+1));   gamma = fe of H(fold*; kind, the byte n + 1, h_n, F_2n),  for n levels
a0     = Point on the masked entries plus centres and on the masked kappa, with zeros for all points of masks and bit sums
brief  = o || h_0 || s_0 .. s_8 || gamma || x || a0               x = F_18;   2 + 64 + 12 * 32 bytes
fm     = H(form*; the 471 coefficients of Delta in the points of the masks early (258), late (53), mu (19) and kappa (128)
            and of the bit sums (13), in this order)
sm     = H(summary*; kind, ct, k || mode || i || ctilde, brief, fm)
Delta  = a0 + the part of Point that is linear in the points of the masks (early, late, kappa, mu) and of the bit sums
```

The linear part reads the brief, $`c_i`$ and Matrix only, so a signer computes its point of $`\Delta`$ with no sight of the proof. In the term of a group, the bits are those of its pool key.

## 7. The session

**Bundles.** In each round the coordinator sends a party one *bundle*, a list of requests, each preceded by its length in 4 bytes. The coordinator counts its rounds from 1, deliveries of Close alone included, and the link carries this number with the bundle. The number of a round takes 8 bytes. A party refuses a number at or below the last one that it took, with no reply and no change of state. It serves the requests in order and returns one reply for each, preceded by its length, or the length $`2^{32} - 1`$ for a request that it refuses. A request begins with its step in one byte. A bundle that is malformed or has too many requests gets no reply. A request that is empty, unknown or marked as refused is refused, and so is a second Name or Look in one bundle.

A party has one pool for each link, and each Name first drops the old pool and all ends. A pool keeps the share, the rest with its shape, the seeds and the places of the set on which its Name ran, and each later step reads these, whatever the caller loads in the meantime. A response that carries the weight $`\lambda_i`$ of another set [gives the key after a few releases](../proofs/pingo-robust.md#9-rules-attacks-and-limits). From the 64 fresh bytes of a bundle, request number $`r`$, counted from 0, takes the 64 bytes H(split\*; bytes, $`r`$); Name reads all of them, and Roots, Commit, Score and Sign the first 32.

**Table 3.** Requests and replies, after the byte of the step. Lists follow places, and "others" leaves out the receiver. A whole polynomial over $`S`$ has $`W = 32(f + 1)`$ bytes and a zeroed one $`32f`$. A proof has the base's $`\pi`$ bytes, and *end* is kind ‖ $`b`$ ‖ owner ‖ other end (7 bytes). A *head* is the first 16 bytes of pid and a round (1), which counts from 0 the Coins of a pool or the Halves of an end. A party tests it first, and refuses another head, or a Halve before the gate, with no change of state.

| Step | Request | Reply |
|-|-|-|
| 0 Name | the base's, which pid hashes, and kid | the base's |
| 1 Start; 2 Coins | the base's Coins: the list; *head* and the engine's replies | the base's |
| 3 Roots | the base's | 0 and the base's, which lst hashes, or 1 for a failed verdict |
| 4 Toss | the base's | the whole polynomial of $`\tau_i`$ |
| 5 Ready | the sum of these | 0, or 1 for a complaint |
| 6 Commit | $`b`$ | the base's |
| 7 Spin | the first block $`b_0`$, the count of blocks, dg (64) | the whole polynomial of $`\tau_i`$ |
| 8 Spun | the same, and the sum of the polynomials | 0 or 1 |
| 9 Reveal | $`b`$, $`\mu`$, all cm, the padded sum, the count and the rising list $`\mathcal{K}`$ of audited attempts | sd, and pack(20) of $`\mathbf{y} + 2^{19}`$ for each $`k \in \mathcal{K}`$ (3,200) |
| 10 Score | the base's | the base's, with 0 for audited attempts |
| 11 Prove | $`b`$, $`k`$, mode, and in the mode sign all scores of $`k`$ | the proof, $`g_0`$, $`\Pi_i`$ |
| 12 Answer | $`b`$; for each other signer $`o`$ ‖ proof ‖ $`g_0`$ if it is read, else brief ‖ $`g_0`$; a zeroed $`\Pi`$ | 0 and the response (3,680), 0 alone in the mode audit, or 1 |
| 13 Singles | kind, $`b`$, the single polynomials of the other owners | the owner (2), a claim |
| 14 Enter | $`b`$ | masked entries, folding (800), $`g_0`$, $`\Pi^{\rm N}_i`$ |
| 15 Tie | $`b`$, a digest (64) | a sketch for each other signer, $`g'`$, $`g_0`$, $`\Pi^{\rm T}_i`$ (23 bytes an element) |
| 16 Check | $`b`$; for each other signer its brief of Enter, $`g_0`$, $`\Pi^{\rm N}`$, then sl, $`a_1`$, $`g_0`$, $`\Pi^{\rm T}`$ | 0, or 1 ‖ kind ‖ owner ‖ a claim |
| 17 Look, to a party outside $`S`$ | kid, pid, $`b`$, $`S`$, vx, dl, $`\tilde{c}`$; for each signer $`a`$, sl, $`a_1`$, $`g_0`$, $`\Pi^{\rm T}`$ | the same |
| 18 Differ | end, the group for a pool key (8), the owner's value | a claim |
| 19 Claim | end, the group for a pool key, the claim of the other end | a claim, and the sums of the first round |
| 20 Gate | end, the claim of the owner | the own value, and the sums of the first round |
| 21 Halve | end, *head*, a part (2) | the sums of the next round |
| 22 Open | end, a part, a byte that asks for a signature (0 or 1) | the leaf, its path, and a last claim if asked |
| 23 Keys | none | the pool keys that the rule gives it, and a root |
| 24 Nodes; 25 Run | none; a node (2) | all nodes; the keys under the node |
| 26 Close | $`b`$ | empty |

```text
tl  = H(spin-label*; tr, b0 || count, dg)        tn = H(spin-seed*; tl, the coefficients of Spun)
a   = for attempt k and place p, the low 9 bits of the 2 bytes at byte 2 (k T + p) of H(exponents*; tn, b)
ct  = H(content*; tr, b, mu, all cm, sum, tn, count and list of audited attempts as they travel)
vw, then one weight gamma_p for each place by fe, from H(view*; ct, k || mode || ctilde, sm_0 || g0_0, ..., sm_(T-1) || g0_(T-1))
vx  = H(answer*; vw, Pi)
```

A pool and its blocks take their states as in the base. A block passes through Rooted, Committed, Labelled (at the first $`f + 1`$ places), Turned, Bound, Scored and Proved, and then becomes Answered or Objected; in the mode audit a pass uses it up. An answered block goes on through Entered, Tied and Checked. A Spin or Spun that fails uses up all blocks of its run, and uses up none if the count is not 1 to 4 or the run passes the last block. Enter, Tie and Check on a block that has not answered, Singles on one that has not objected, and a Reveal whose $`\mu`$, did, kid, signer set or party is not the approved one, are refused and leave the block as it is. Nodes and Run on a pool that is not dead, or for a second time, are refused and leave the pool as it is, and one that fails is spent and leaves the dead pool standing.

Each block keeps its own tn and exponents, and a closed block stays used up. Beside this state, a pool or block keeps what the signer has *shown* as an owner and what it has *tested*, for section 8, until Close or the next Name. The tests (C1) to (C4), (C6), (C7), (C9), (C10) and (C14), and the steps not listed below, are the base's.

```text
Name      (D0) kid is that of the own key, and a party loads only a key that its own store made
Start     derive the pool keys, and run the engine on them
Roots     if the base's (N3) fails, reply 1, and only Keys can follow.   The bit sums read the pool keys
Toss      form lst;   send the polynomial of tau_i;   from here on the pool cannot open
Ready     (D1) the polynomial passes through the sum of the own points of all tau_p.   If not, reply 1, and the pool never becomes ready
Commit    as in the base, with the shells of section 3;   keep the whole first part y of each nonce and the cells
Spin      (D2) the own place is at most f, the count is 1 to 4, and each block of the run is Committed
          form tl;   label the blocks;   send the polynomial of tau_i
Spun      (D3) the count is 1 to 4;   at a place up to f each block is Labelled with this tl, and elsewhere each is Committed
          (D4) the polynomial passes through the sum of the points of tau_p, p = 0 .. f.   If not, reply 1, and the blocks are used up
          form tn and the exponents
Reveal    (C14) on the did at the head of the own record, and the mu of the request equals the one that the signer forms,
          as in the base's step 9, from tr_pk and the approved context string and message.   A failure here changes nothing
          (D5) the list rises and lies below K;   (D6) each coefficient of an audited y is under 2^19 in size
          form ct;   send sd and the audited y;   erase latent, direction and nonce of each audited attempt
Score     remove the turned pads;   steer and score the attempts outside the list, on c_i
Prove     (D7) k < K is neither audited nor void;   in the mode sign (C8) holds
          run steps 13 and 14 of the base;   form brief and sm;   Show(proof, sm, Delta);   erase all other attempts,
          and in the mode audit this nonce too
Answer    in the mode sign the signer reads the places p - 1, ..., p - f modulo T, for its place p, and in the mode audit none
          (D8) each read proof passes (C11) and (C13), and no rotation of the attempt is void;   form the briefs of read proofs
          put the own brief and g0 at the own place;   form each sm with the own ct, k, mode and ctilde
          (D9) in the mode sign, d plus the scores of the briefs lies in the window
          form vw and the weights;   P_p = chi_p Delta_p(j) + Gamma_p(j) - g0_p for each place p, the own one too
          (D10) Pi(j) = the sum of gamma_p P_p.   If not, reply 1 and erase the nonce
          mode audit: reply 0.   Mode sign: send m = (y turned by a) + c share + the masks M toward higher places - those toward lower
Singles   from a state that replied 1 to Ready, Spun or Answer, once:   find the first owner whose polynomial misses the kept point
          (D11) there is one.   Form the question (section 8), and send the owner and the claim
Close     wipe the block, if the pool is ready, and the turn that begins at it, with all that they have shown and tested, and their ends, apart from
          those on a toss or pool key;   at b = 2^16 - 1 drop the pool and all ends
```

## 8. A pair and its root

**Questions.** A question is the string kind ‖ pid ‖ $`b`$ ‖ $`S`$ ‖ owner $`p`$ ‖ other end $`j`$ ‖ body ‖ $`a`$, where $`a`$ is the owner's value, and $`D`$ = H(question\*; kid, this string). Here $`b`$ is 0 for a toss and a pool key, and $`b_0`$ for a turn. A value has the form $`a_0`$ plus one term for each leaf.

**Table 4.** The questions. A term of $`G`$ is weighed by $`\phi_U(j)`$, or by $`\varphi_G(j)`$ in a tie, apart from the last two rows.

| Kind | Body | $`a`$ | $`a_0`$ | Leaves in order, with their terms |
|-|-|-|-|-|
| toss; turn | lst; tl | $`\tau_p(j)`$ | 0 | $`G \subset S`$ with both ends: the piece |
| proof | tr, ct, $`k`$, mode, $`\tilde{c}`$, the exponent, brief, fm, $`g_0`$ | $`\Pi_p(j)`$ | $`\chi a_0 - g_0`$ | the same: the term in $`\chi\Delta + \Gamma`$ |
| norm | vx, brief, $`g_0`$ | $`\Pi^{\rm N}_p(j)`$ | the same | the same |
| tie | vx, dl, $`\tilde{c}`$, the exponent, sl, $`a_1`$, $`g_0`$ | $`\Pi^{\rm T}_p(j)`$ | $`\chi a_1 - g_0`$ | all $`G`$ with both ends: the same; then the row: $`\chi\langle\pmb{\omega}, c\lambda_p\mathbf{F}(p, j)\rangle`$ |
| sketch | vx, dl | $`\psi_{pj}`$ | 0 | $`G \subset S`$ with both ends: minus the piece of $`r`$; then the pair: $`\langle\pmb{\omega}, \mathbf{M}_{pj}\rangle`$ |
| pool key | the group | the pool key | none | the group: its pool key |

The *number* of a leaf is its index in this order, from 0. The terms of a proof are refused if the form has another digest than fm. A leaf opens as the check seed (32 bytes), or as salt ‖ pack(23) of the row (3,712), with its path under $`R_{pj}`$; a row with a value of $`q`$ or more is malformed. For $`n`$ leaves let $`\rho`$ be the least number with $`81^\rho \ge n`$, and $`w`$ the least with $`w^\rho \ge n`$. Round $`t = 1, \dots, \rho`$ cuts the current range into parts of $`w^{\rho - t}`$ leaves, the last one shorter, and an end sends the sum of the terms of each part.

```text
claim      = Sign(i; kid || pid || b || kind || i || role || the other end || D)                        role: owner 0, complaint 1
last claim = Sign(i; kid || pid || b || kind + 128 || i || role || the other end || D || the number of the leaf in 4 bytes || its term)

Any end   (E1) p and j differ and are parties, p lies in S, and so does j but in a tie;  a group of a pool key is a set of f + 1 or two
               members of S that holds both;  in a sketch or pool key p < j
          (E6) before it signs a claim it builds the tree of the pair from its seeds and row, and the root is R_pj of the record.
               Kept tables of weights and the matrix A equal those that it makes anew, and its signature verifies under its listed key.
               It computes all terms from these leaves, and a0 plus their sum is a at p and is not a at j
Differ    at j, once Tie has replied and until Close (sketch) or from an opened pool (pool key), once for each kind, block and owner
          (E2) the own value differs from a.   Send the claim
Claim     at p, from what it has shown, once for each kind, block and other end:   form the question from the own state
          (E3) the claim of j verifies on this D in the role complaint, and then (E6).   Send the claim, and the sums of round 1
Gate      at j, once, after its complaint   (E4) the claim of p verifies on its D in the role owner.   Send the own value and the sums
Halve     after the gate, while rounds are left   (E5) the part exists.   It becomes the range
Open      after the last round, once   (E5), with the part 0 if there is no round;   (E7) the leaf and its path give R_pj.   Send both.   The end is used up
```

A Gate, Halve or Open that fails or comes out of turn uses the end up, and a refused Differ or Claim, or a Halve before the gate or under another head, leaves it as it was. A Differ or Claim that fails (E2), (E3) or (E6) has still spent its question. On a pool key, one that fails (E1) has spent the one question of its pair too. An end answers only on the link that made it. A new end replaces one of the same name, and a Look drops the end that the last Look left. A Differ, Claim, Singles, Check or Look that finds no room for its end is refused, so the party is late on it, and apart from a Look it has spent its question. Toward an honest party only the caller's bound on ends (section 13, item 3) keeps this from happening. The coordinator of section 11 needs at most $`4f + 4 \le 2N + 8`$ kept ends and $`4f + 20 \le 2N + 32`$ requests in a bundle, on links that deliver each Close in order ([Lemma L](../proofs/pingo-robust.md#62-progress)).

**The referee** forms each question and its $`D`$ from the bytes that it got and sent, under its own kid, and opens one question for each *end*, which passes (E1). It sends each step of an end once. It tests a complaint before it forwards it in Claim, and the claim of $`p`$ before it forwards it in Gate. An end that does not answer is late, and so is $`j`$ if its claim fails. The referee names $`p`$ if the claim of $`p`$ fails; an end whose last claim fails or whose message is malformed; $`j`$ if its value equals $`a`$; and an end whose sums do not add up to its last sum, which at first is its value less $`a_0`$. It takes the first part in which the sums differ. At the leaf it names each end whose path fails, and each end, silent or not, whose last sum differs from the term of a leaf with a valid path. With no round, the values stand for the sums.

A *certificate* is the question, the signer, the number of the leaf, the term, the last claim, the leaf and the path. It names the signer if the question passes (E1) and has the signer as an end, the signature and the path hold, and the leaf gives another term.

## 9. The dispute on responses

A signer that has answered attempt $`k`$ under vx takes Enter, Tie and Check once each and in order, and a step that fails ends the later ones. Here $`\mathbf{y}`$ is the first part of its nonce, not turned, $`\mathbf{w}^\circ`$ the centres of its cells, $`\mathbf{m}`$ its response as sent and $`a`$ its exponent. Signs $`\pm`$ are plus toward a higher place and minus toward a lower one.

**Norms.** Bound $`h \lt 10`$ reads the coefficients $`128h`$ to $`128h + 127`$ of $`\mathbf{y}`$ with $`N_h = N_y`$, and bound 10 reads $`\mathbf{e}`$ with $`N_{10} = N_e`$. Its equation says that four times the sum of these squares, plus the squares of its four roots, is $`4N_h^2 + 1`$. The vector $`X`$ lists the 2,860 entries and then $`\mu_{24}`$. At an entry $`x`$ of bound $`h`$ the vector $`Y`$ has $`4\gamma_hx`$, at a root $`\gamma_hx`$, and at the last place 0. Zeros fill both to 4,096 places, and $`Z = \sum_h\gamma_h(4N_h^2 + 1)`$. Fold and Point take twelve levels, on the hashes of section 6 with the kind norm. The masks are those of nonce\*, whose field masks are $`\mu_0, \dots, \mu_{24}`$, and $`\Delta`$ is the $`a_0`$ of the brief plus the part of Point that is linear in their points.

```text
h_0   = H(fold*; kind, the byte 0, vx || i, the masked entries as signed integers of 16 bytes each);   11 weights from H(weights*; kind, h_0)
brief = h_0 || s_0 .. s_11 || gamma || x || a0       a0 = Point on the masked entries, with zeros for all points of masks
sm    = H(summary*; kind, vx, i, brief)
dl    = H(dispute*; vx, the digest of the request)
omega = 1,280 elements by oct from H(row-weights*; dl);   omega_i = 1,536 from H(cell-weights*; dl, i)
sl    = H(seal*; kind, vx, dl, i, S, ctilde, a, g' || a0);   theta = oct of H(theta*; sl);   a1 = a0 - theta g'       for a tie
sm    = H(summary*; kind, vx, dl, i, S, ctilde, a, sl || a1)                                                          for a tie
```

**The tie** of signer $`i`$ is the value below, over all parties. Let $`\mathbf{v}_y`$, $`\mathbf{v}_e`$ be the masked entries and $`\mathbf{r}_y`$, $`\mathbf{r}_e`$ their masks, all read modulo $`q`$, and put $`\ell(\mathbf{y}, \mathbf{e}) = \langle\pmb{\omega}, X^a\mathbf{y}\rangle + \langle\pmb{\omega}_i, \mathbf{A}\mathbf{y} + \mathbf{e}\rangle`$. The point of the row at party $`l`$ is $`\mathbf{F}(i, l)`$, and its value at 0 is $`\mathbf{s}(i)`$.

```math
\begin{aligned}
a_0 &= \ell(\mathbf{v}_y, \mathbf{v}_e) - \langle\pmb{\omega}_i, \mathbf{w}^\circ\rangle - \langle\pmb{\omega}, \mathbf{m}\rangle + \textstyle\sum_l\pm\psi_{il}, \\
\Delta &= a_1 - \ell(\mathbf{r}_y, \mathbf{r}_e) + \textstyle\sum_l\pm r_{il} + \langle\pmb{\omega}, c\lambda_i\mathbf{F}(i, \cdot)\rangle + \vartheta\Gamma'.
\end{aligned}
```

```text
Enter   e = the centres of the cells - A y, centred modulo q;   the roots of bound h are Four(4 (N_h^2 - the sum of squares) + 1)
        (F1) each sum is at most N_h^2, and each equation holds;   mask the entries;   (F2) all fit
        send the masked entries and Fold;   Show(norm, sm, Delta);   erase y
Tie     form dl;   psi_il = <omega, M_il> - r_il for each other signer l;   g' = Gamma'(0);   form a0, sl, theta, a1 and sm
        send the sketches psi and g';   Show(tie, sm, Delta), with a polynomial of degree 2f
Check   read all values;   form each sm with the own vx, dl, S, ctilde and exponents
        for each other signer p in order:   (F3) Pi^N_p passes through the own point of chi Delta + Gamma - g0;   (F4) so does Pi^T_p
        at the first test that fails, form its question and reply with the claim;   else reply 0
Look    (F5) kid is the own, S lists T parties in rising order and not this one, and each exponent is below 512;   then as Check, with (F4) only
```

**The coordinator** asks all of $`S`$ for Enter. It forms each brief, and sends the digest H(entered\*; the response and the reply of place 0, ..., those of place $`T - 1`$), with two parts for each place. It compares $`\psi_{il}`$ with $`\psi_{li}`$. If some differ, it goes through the pairs in order, opens a question on each that differs and shares no signer with an earlier one, and ends. Otherwise it forms each $`a_0`$, sl and $`a_1`$, keeps $`g'`$ and $`a_0`$ to itself, sends Check to $`S`$ and Look to all other parties that are not named, and opens the questions of all complaints side by side.

A malformed reply names its sender, and so does a complaint on the sender's own values, on an owner outside $`S`$, on another kind, or on norms from outside $`S`$. A missing reply makes its party late. A missing or malformed reply to Enter or Tie ends the dispute.

## 10. A pool that fails

A signer lists the pool keys that it holds: those of its set seeds in the order of the base's sets $`U`$, as rising numbers with bit $`p`$ for place $`p`$, then those of its pairs by place. For $`n`$ keys, a *run* has $`\lceil n/128 \rceil`$ keys, the last one at most as many. Runs count from 0 and none is empty, so there are up to 128 of them. The key of a set is *sent* by the first place outside $`U`$, in cyclic order, from twice the sum of the places outside $`U`$ modulo $`T`$. The key of the pair of places $`p \lt p'`$ is sent by $`p`$ if $`p' - p \le f`$, and by $`p'`$ otherwise. So all signers send alike.

```text
node_x = H(pool-node*; pid, i, x, the keys of run x)        root = H(pool-root*; pid, i, all nodes)
Keys      from a pool that has run Start, has failed no step but the verdict in Roots, and has not run Toss.   Erase all but the pool keys, and mark the pool dead.
          Send the keys that the rule gives, in the order of the list, and the root
Nodes, Run   from the dead pool, once each;   a refusal, also before Keys, does not end the pool
```

After a report of a failed verdict the coordinator asks all signers for Keys, and builds the root of each from the keys that it got. Where a root differs it asks for Nodes, and then for Run on the first node that differs. It names a signer whose nodes or keys do not hash to what it sent, or which itself sent the first key that differs. Otherwise this key is a question between this signer and the sender of the key, and a pair has one such question. A signer that does not answer is late, and with no keys from it there is no replay.

If all roots fit, it runs the engine of each signer on these keys and on its own replies. It names each signer that sent another message, or that reported a failure on a reply that passes. A replay that is refused the memory of the engine's check names nobody on the rounds that it could not run and tells the caller, who stops the coordinator, since with no name the same set would follow and a cheater could draw the failure again.

## 11. The coordinator

At each start the coordinator, like whoever judges a certificate, takes description and kid from its caller, and reads the record of the key as a verifier does (section 4 of the base, with (G0), did, record and kid of section 4 here): the record names this description and hashes to this kid, and all $`N`$ signatures hold. Roots, $`\mathbf{A}`$, $`\mathbf{t}`$ and the fraction come from this record alone. Load makes these tests too, apart from the comparison with the named kid of the base's section 10. So the start of the coordinator and the judge's call take this kid from their caller again, beside the values that these tests or Load return, and refuse the values of another kid. **The record** of the coordinator lies in memory. It holds the *named* parties, a *queue* of late ones, and for each party its *stays*, its count of audits and its strikes. A party that becomes late, and is neither named nor in the queue, gains a stay, loses its strikes and joins the end of the queue. A party that is named leaves the queue for good. While the queue holds more than $`f`$ less the number of named parties, the entry with the fewest stays leaves, and the oldest of these first. Nine strikes among the last 1,024 audits of a party make it late. A new signer set takes $`T`$ parties that are neither named nor in the queue. Stays never lapse, so after an honest party has had $`s`$ of them each cheater can force $`s`$ events. Beside more than $`f`$ silent parties the coordinator goes on until its caller stops it.

**Its choices** are the layout of a pool, the blocks of a run (at most 4), the rates $`\rho_{\rm n}`$ (1/8) and $`\rho_{\rm s}`$ (1/2), and whether last claims are signed. No theorem reads the rates. At these values, with no cheater and five rounds, a signer at 17 of 25 sends 37.7 kB for a signature, beside 36.1 kB with no audits.<sup>[computed](../code/calc/variants/blame_costs.py)</sup> The coordinator's coins are fresh and stay hidden until they are used. They may be drawn from 32 fresh bytes for each start. An *event* is the first name or lateness of a member of $`S`$ in a pool, and a member becomes late once in a pool.

```text
Each round    send the requests of all that is open, side by side.   A refusal, no bytes or a missed deadline makes a party late, apart from
              Close and from a Commit or Reveal beside its own complaint.   A reply of another length, count or encoding names it,
              apart from the reply to a Close, whose bytes stay unread.
              At the steps from Name to Answer, a reply that is missing or names its sender ends the pool, run or block, and beside a
              missing one the others may stay unread.   All replies to Singles, Check, Look and the steps of ends are read
              each test on a reply comes before its bytes are forwarded, among them (C4), (C7), the lengths and encodings of (C11)
              and the paths of (C13).   No audited nonce is forwarded.   Each request goes once, under one number
              each reply 1 to Ready, Spun or Answer leads to Singles
Pool          on the first T parties of the record;   relay as the base does;   Ready holds the sum of the T polynomials
              Toss leaves only after T replies 0 to Roots
              a report of a failed verdict opens the pool (section 10)
Commit, Spin  for the next run, once no turned block is left, beside the last one or after it, and one run at a time
              a run in flight ends at a complaint of a member of S, unequal sketches or an event
              dg = H(committed*; pid, b0 || count, each message of Commit as one part, by block and then place);   Ready stands before
              the first Commit in its bundle, and Spun before the first Reveal
Reveal        on the next turned block;   with chance rho_n the list holds one uniform attempt;   send the sum of the turned padded cells
              name a signer whose sd does not open its cm;   test each audited nonce (section 12), where a failure at level 40 ends the block
Call          an attempt is callable if it is not audited, has a pick and no void rotation
              a uniform callable attempt whose sum lies in the window, in the mode sign;   if there is none, the next block starts,
              and with chance rho_s a uniform callable attempt is called beside it in the mode audit
Answer        name a signer whose path fails;   form each brief, fm and sm from the bytes received;   Pi = the sum of gamma_p Pi_p
              a complaint on a sum leads to Singles, and each reply to a question (section 8), or to a name if it lists no other owner
Release       z = the offset of the pick + the sum of the responses - c fr_1 2^-10, centred;   steps 1 (from r on) to 3 of Glaze's Combine
              if it gives nothing:  e = the sum of the turned centres + c t - A (z - the offset), centred
              if a coefficient of z has size gamma1 - beta or more, or one of e more than B_e, start the dispute on responses
```

**Order.** (L1) A block starts only after the block before it in its pool has its release, or has no callable attempt in the window. Reveal, Score, Prove and Answer of a block go out in four rounds in a row, in either mode.

No block, run or pool starts after an event, or while Singles, a replay or a question between two members of $`S`$ is open. Each of these is open from the round whose replies hold the complaint, the report or the unequal sketches, and a replay includes Keys, Nodes and Run. One dispute on responses runs at a time, with its questions. A dispute that waits counts as open, and no block or run starts while one waits. At most two blocks start while calls in the mode audit, disputes on responses or questions with a party outside $`S`$ are open with no break.

Once all that is open has ended, the coordinator drops the pool if it had an event or is used up, and makes a new one. (L2) It sends Close for a revealed block with the first round in which nothing needs this block, and not before. The steps from Reveal to Answer, Singles, a dispute on responses, also one that waits, the questions on the block and those on the turn that begins at it need the block. This Close goes to $`S`$, and after a dispute on responses to all parties that are not named. Blocks that were not revealed go with their pool. With a new pool it sends Close with $`b = 2^{16} - 1`$, which drops the pool and all ends, to all parties outside the new set that are not named. If fewer than $`T`$ parties are left, it stops and tells its caller, since more than $`f`$ names show a fault outside the model.

## 12. The nonce tests

The names (N1) to (N6) and the letters that this section defines are local to it, and (N3) in section 7 is the base's test on the verdict of the engine. The coordinator tests an audited nonce on $`\mathbf{y}`$, not turned, and on $`\mathbf{e} = \mathbf{w}^\circ - \mathbf{A}\mathbf{y}`$, centred modulo $`q`$, for the centres $`\mathbf{w}^\circ`$ of the signer's own cells. Put $`V = V_1 + 256`$ and $`W = V_2 + 256 + 5{,}592{,}406`$. Let $`c_j = C_j \gg 96`$ for $`0 \le j \le 128`$, with $`C_j`$ from Shape, and $`c_{256 - j} = -c_j`$, $`c_{512 - j} = c_j`$.

```text
x       = (max(|y| - 1, 0) isqrt(2^96 // V)) >> 24 for each coefficient y,   xb = min(x, 7 2^23)          24 bits;  pos(a) = max(a, 0)
Cosh(v) = e after:   w = v^2 >> 16;   e = 2^40;   for k = 12 down to 1:  e = 2^40 + (e w >> 32) // ((2k - 1) 2k)      40 bits
g_k     = (the sum over the six polynomials e_l of re^2 + im^2) >> 56,   k = 0 .. 127,
          for re and im the sums over t of e_l,t c_((2k + 1) t mod 512) and of e_l,t c_(((2k + 1) t + 384) mod 512)
(N1) the sums of Cosh(4 xb // 5) and of Cosh(6 xb // 5) are at most theta 2^32 in each polynomial, and 5 theta' 2^32 over all five
(N2) in each polynomial the sum of pos(xb - t 2^23) is at most h_t 2^16,   t = 0 .. 6
(N3) at most n_0 values x pass 7 2^23, and the sum of pos(x - (7 + t) 2^23) over all is at most H_t 2^18,   t = 0, 1, 2, 3, 4, 6
(N4) |e|^2 <= nu_2 W      (N5) the sum of g_k^2 is at most nu_4 W^2      (N6) each coefficient of e is at most nu_inf in size
```

**Table 5.** The thresholds, which round those of the proof up.<sup>[computed](../code/calc/variants/blame_levels.py)</sup>

| Level | $`\theta`$; $`\theta'`$ | $`h_0, \dots, h_6`$ | $`n_0`$ | $`H_t`$ | $`\nu_2`$ |
|-|-|-|-|-|-|
| 12 | 105,942, 192,937; 96,738, 157,501 | 65,157, 37,141, 18,984, 8,946, 4,063, 1,821, 712 | 6 | 209, 130, 91, 59, 27, 0 | 1,837 |
| 40 | 117,898, 241,293; 101,019, 173,714 | 73,459, 44,609, 24,693, 12,863, 6,555, 3,270, 1,369 | 13 | 502, 352, 273, 228, 196, 132 | 2,027 |

| Level | $`\nu_4`$; $`\nu_\infty`$ at 5 of 7 | 7 of 10 | 13 of 19 | 17 of 25 |
|-|-|-|-|-|
| 12 | 9,537; 56,052 | 10,278; 47,359 | 12,171; 36,180 | 13,405; 32,120 |
| 40 | 11,808; 79,008 | 12,726; 66,474 | 15,070; 50,356 | 16,597; 44,502 |

A nonce that fails a test at level 40 makes its signer late. One that passes level 40 and fails a test at level 12 gives it a *strike*.

## 13. What opens, and what the caller must ensure

At a party, every step above, Look included, follows the rule on fixed time in section 10 of the base, and in addition the values of Table 6 may be revealed through timing. The nonce tests, the record, the referee and the replay read public values only.

**Table 6.** What a step may open by timing, beyond the base.

| Step | It opens |
|-|-|
| oct | the count of tries, as a value that is kept does not depend on it |
| Sign | the commitment hash of each rejected try and the test that refused it, on as many claims as coordinators draw. [The theorem on rejected tries](../proofs/signer-tries.md#2-the-theorem) covers the claim keys too, if hints are tested after the low bits. Its part (b) adds four searches for 32 bytes, and an online error of about $`2^{-159}`$ for a claim key at $`2^{78}`$ signatures, the cap for each key of the description<sup>[computed](../code/calc/security/signer-tries.py)</sup> |
| Show, Enter, Tie, Image | (Z), (F1), (F2) and each value as it is sent; in Tie also sl and $`a_1`$ |
| Ready, Spun, Answer, Singles, Check, Look, round 6 | the verdict on each point, with no early exit inside a comparison |
| round 6, Load | in (G14), the claim key that the seed gives, the verdict on each root in turn and that on the point |
| Reveal | (D6), and the audited nonces |
| an end of a pair | $`D`$, (E2), (E6), and after the gate values, sums, (E7) and one leaf with its path |
| Keys, Nodes, Run | all pool keys of a dead pool |

The caller meets what section 10 of the base asks of it, with the 64 fresh secret bytes of a bundle, which are never kept, in place of those of single steps. It also ensures the following points.

1. **Links.** Each link is private and authenticated, and has a party state of its own: key, approved message, pool, keys for sets and ends. A state answers on no other link. The link binds each reply to its bundle, and drops a reply that comes after its deadline or answers a bundle that holds only Close, since a stray reply would name an honest party. One tag covers a bundle and its number, which the party's host takes from the link and never forms itself. So the party refuses each copy and each bundle that comes after a later one. A restarted party or coordinator takes a new link. A new link has new keys. A link keeps past traffic secret, since a recording under keys that are read later is a copy in the sense of item 5: its keys live in memory only and end with the link, and no lasting secret gives them, also beside the recording. While the link stands they can open all that was recorded on it, so a read of the coordinator's memory then gives the replies of each dispute on its links (limit 2 below). If the party cannot serve a bundle, the host sends nothing, since an error body names the party. For a retry the link keeps the last reply, until its deadline or the next bundle, and then wipes it. Under new numbers, a copy of Coins or Halve still changes nothing, since its head no longer fits, but a copy of another request can make the party late, and beside a request that was held back, or beside other copies, can have it named.
2. **Approval.** The caller loads a key only for a set that it approves. An approval names did, kid, the party and the set, and Reveal tests all four by (C14). did is the digest of the trusted description for whose parties the caller approves, never a copy from the group. All four come from the application's own record, never from the store, the link or a request. The theorems take one description, and [the proofs for several descriptions](../proofs/second-committees-pingo-glaze.md#the-game-of-lists) cover the base's forms only. For progress all honest parties approve the same messages, and approve them for each signer set that the coordinator picks, since a refusal makes a party late.
3. **Bounds.** The caller bounds pools, the bytes of bundles and replies, the requests of a bundle, kept ends, and the rate of bundles on a link, since Look needs no state. An end on a tie keeps one term for each leaf, 245,158 at 17 of 25. A run of key generation, a Load or the load of a signer set ends if the memory for a block over 110 kB is refused, as in the base. Toward an honest party the coordinator of section 11 needs at most $`2N + 8`$ kept ends and $`2N + 32`$ requests, with runs of four blocks ([Lemma L](../proofs/pingo-robust.md#62-progress)). Memory covers, for each link, one pool as in the base and all kept ends, up to $`2N + 8`$ of them, which a coordinator that closes nothing can fill alone, with one false polynomial in Check for each answered block. So the caller bounds the links too. For progress each bound admits the layouts that the coordinator picks, and the coordinator has the memory for a replay.
4. **Deadlines.** The deadline of a bundle is the sum of bounds for its requests, since $`f`$ cheaters can all complain on one honest owner. At a Name on a new set it also covers the load of the key for this set (the base's limit 5). A party sees no event and no restart of another, so for progress the caller does not cap the number of such loads. It bounds only their rate on each link, refused requests included, and deadlines cover this rate.
5. **Records.** The messages of Enter hide released nonces under masks over $`S`$. Whoever keeps them and later reads $`f + 1`$ stores of $`S`$ has the key, so the coordinator holds them in memory only and wipes them by the end of the dispute, apart from what Check sends on (brief, $`g_0`$ and $`\Pi^{\rm N}`$), and links keep no copy beyond the reply that waits for a retry (item 1). The same holds for $`g'`$, which the replies to Tie carry, and for the $`a_0`$ of a tie, either of which, beside sl and $`a_1`$, gives eight equations on the key to such stores. The base's rule on swap and core files binds the coordinator too. All this binds an honest coordinator only (limit 2 below). The coordinator forms $`a_0`$, sl and $`a_1`$ in fixed time. Parties and coordinator wipe the values that they keep, and the caller wipes the bytes of bundles and replies.
6. **Closing.** The coordinator's Close takes the place of the caller's duty to close blocks. A Close that a later round overtakes is refused and not repeated, so blocks keep their secrets until the next Name. Their ends stay too, so the bound of item 3 and Theorem 2 of the proof take links that deliver each Close, in order. A host that gives up a link drops the state of this link, which wipes all its blocks and makes the party late. Until then a lying coordinator can finish each block that an approval has bound, and one approval binds each block whose Reveal it meets.
7. **The store** keeps seeds, rows and the claim seed. For the rows, the tag store\* at Load takes the place of the tag kept in the base's limit 4. The tag has no key apart from the store, so Load also makes the test (G14), which a string passes only with the claim seed, each seed and row under the listed roots, and a point $`\mathbf{s}(i)`$ that these rows give. The caller files a string under the party's number and kid, and gives both to Load. Load reads a value of a row modulo $`q`$. A party still takes a store only from its own run. The claim seed serves all keys of a description, so each store on it, of a retired key or a stalled run too, counts as its party for all of them. A certificate holds a seed or a row of its signer, who counts among the $`f`$ for the life of the key. A thief who has only the claim seed can open the gate toward each honest party in the name of its holder, and so counts as a corrupt party. So does a party with a lasting fault that (E6) misses, or with a build that differs from the others in a term, since it can pass a gate toward an honest party and open any leaf. Whoever can write to a store of secrets counts as corrupting its party, since a false store can load and blind writes with loads read it, [also under a tag](definitions.md). So nobody else writes it.
8. **Fresh bytes.** The 64 bytes of a bundle never repeat on one store, over all links, processes and starts (limit 1 below). The caller writes over a fixed field of 16 of them a number that no two bundles on this store share: a counter or a clock that moves between any two bundles and that no restart, restore or peer sets back, beside a number for the link and the process. Where several stores read one source, the number also differs between them. It takes the place of the number in the base's limit 2. A number that is added does not serve, since a chosen source cancels it. Of a sound source 48 bytes stay, so the first hop in the proof of Theorem 1 takes $`Q_h2^{-384}`$ more for each store. This guards against a source that repeats, and not against a copied state. No step keeps a list of names or tests any of this.
9. **One worker.** Requests after Start name no pool, apart from Coins, Halve and Look, so all bundles of a link go to one party state. A second worker on the same store that keeps an old pool would answer from it, and an honest coordinator can name the party. A worker with no pool is only late.
10. **The coordinator's bytes.** The 32 bytes of a coordinator's start are fresh and secret at each start, since a repeat shows its audits ahead.

**Limits.** The base's limits 1 and 2 are wider in this design. Both cases lie outside the model.

1. *A repeat at Name opens a pool.* The list of Name fixes pid and all pool keys, and Keys needs no approval and no failed verdict. Let the bytes of Name repeat at one honest signer, with $`f`$ cheaters in $`S`$. One bundle of Name, Start, Keys and Run then gives the pool key of the one group of $`S`$ that holds no cheater. With it all coins and the scores of all honest signers are revealed, in a pool that has signed or that signs later. A state that is copied between Name and Toss does the same. About 270 such repeats at 7 of 10 and 2,000 at 17 of 25, each on a pool of about $`2^{16}`$ blocks of one attempt, give the rests of all honest signers of $`S`$, and with $`2^{29.4}`$ releases in all [the key](../security/randomness-joint-test.md#robust-pingo). The base with all seven active takes four such signers at 7 of 10.<sup>[computed](../code/calc/security/randomness-pingo-rests.py)</sup> This design does not take [the base's bound form](pingo.md#13-the-bound-form), whose gates and seals name nobody when they fail.
2. *The stores of $`f + 1`$ signers give the key.* Enter asks only that the block has answered, so any coordinator can draw it from each release, with no fault of any party. The replies to Answer and Enter of one release then give $`\mathbf{s}_1`$ to the stores of any $`f + 1`$ members of $`S`$, at any later time. So 7 stores serve at 13 of 19 and 9 at 17 of 25, where the base's limit 1 has 12 and 15. A gate on a failed release would not help against one cheater, who can make a release fail.

## 14. Where this form departs from the proof

**Table 7.** Each departure, and what covers it.

| Point | Proof | Here | Why it is covered |
|-|-|-|-|
| Names of messages | each names pool, block and step | requests name step and block, Coins and Halve also pool and round, Look also the pool, and a link has one pool | the link binds each reply to its bundle, replies follow its order, and a party refuses a bundle whose number does not rise |
| Bounds on a link | two pools, and $`N`$ ends for each pool, turn and block | one pool, $`2N + 8`$ ends and $`2N + 32`$ requests in a bundle | Lemma L (b) of the proof, on links that deliver each Close in order (section 13, item 6) |
| Fresh bytes | uniform for each step | hashed from the 64 bytes of a bundle | the first hop in the proof of Theorem 1 |
| Pools | the next one is tossed ahead | it starts once the last is dropped | a stricter order, which leaves 37 rounds between pools of 1,000 attempts |
| Audited nonces | open whole | (D6) refuses a value of size $`2^{19}`$ | chance under $`2^{-98}`$, which Theorem 2 (a) counts, and the verdict reads no key (Lemma A) |
| Copies in summaries | listed, and tested against the own values | left out of briefs; each signer puts in its own values, and in Answer its own brief and $`g_0`$ | the rule on own copies in section 2 of the proof |
| Summary of norms | a digest of the weights | none | these weights read no matrix |
| Entries | the changed (R3) and (R4) | the base's test runs first, and then the changed ones | the changed equations imply the old ones, so honest verdicts agree |
| A value that is not zero | $`g_0`$ and $`\Pi`$ are withheld | the whole reply is withheld | a refusal shows less |
| Order of a dispute | both sign, then both show | the owner tests the complaint, then signs and shows at once | each end still shows only on the other's claim on its own $`D`$ |
| A refused Differ or Claim | changes nothing | spends its question at (E2), (E3) or (E6), and on a pool key at (E1) too | a stricter rule, and the referee sends neither request twice, nor one that fails (E1) |
| Unequal sketches | all pairs side by side | pairs that share no signer, and no Check follows | each such pair holds a corrupt member of $`S`$ |
| Replay | the first false message names | each signer with a false message is named | an honest signer's messages follow from its keys and the replies |
| Nonce tests | real numbers | integers, with thresholds rounded up | Lemma N holds for these integers at 7 of 10, 13 of 19 and 17 of 25, and Theorem 1 reads no threshold |
| Tests of a store | none of these in its steps, and all in the tables of its section 3.5 | (G14), (E7) and the test of each own claim | they pass on each honest store, so a game drops them as the base drops the tests at load |
| 5 of 7 | not covered | a row for tests | no claim |

The theorems take static corruption and classical queries. The sketch on [quantum queries](../proofs/pingo-quantum.md#8-robust-pingo-and-glaze) asks for a rule that this form lacks: pid in each input under a pool key. Adaptive corruption is open.
