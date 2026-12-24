# Chained Moulin on the lighter layer: bytes

This file specifies, to the last byte, the programs in this folder and in [chained-44](../../chained-44), which implement threshold signing for ML-DSA-65 and ML-DSA-44 with an honest majority and with all signers of a batch answering. A committee of $`N \le 128`$ parties has a degree $`f \ge 1`$ and a threshold $`T`$ such that $`2f + 1 \le T \le N`$. The protocol is divided into key generation, packed batches of 32 nonces on the lighter layer, online phases of three rounds in which each nonce gets two challenges, and resharing. Parties exchange messages with an untrusted coordinator and with no one else, and the coordinator answers each round. Sections 1 to 9 quote the numbers for ML-DSA-65, section 10 gathers the values that change at ML-DSA-44, and section 11 treats the second program in Python.

The text is normative, but where it and [Enc](../lean/Moulin/Enc.lean), [Spec](../lean/Moulin/Spec.lean) and [Wire](../lean/Moulin/Wire.lean) differ, the Lean files decide. The protocol starts from [majority Moulin](../../../specs/moulin-majority.md), its [bytes](../../../specs/moulin-majority-bytes.md), its [packed form](../../../specs/moulin-packed.md) and [the lighter layer](../../../specs/moulin-lighter-layer.md), keeping their notation, and [the specification](../../../specs/moulin-quorum.md#11-chained-moulin) outlines it ([credit](../../../proofs/moulin-quorum.md#credit)). No step is to be taken from those pages or from others in their folder, for the protocol is stated completely here and in the Lean files, standards and rules that this file names.

Rules D1 to D10 of [RULES.md](../RULES.md) place obligations on the calling program, the machine, the operator, the application and the users of $`\mathsf{pk}`$. A committee with $`N \lt 2f + 3`$ gets a key but cannot sign, since a batch needs $`2f + 3`$ or more parties. The calling program refuses key runs toward such a committee, and the program itself does not. A secret (section 2) is tied to one party and one program (D1) and is erased at the same time as its last stored share (D9). A secret, a stored share or a store, taken with the recorded transcript, determines all dither of its party.

## 1. Notation and encodings

### 1.1 Places and byte strings

The moduli are $`q = 8380417`$ and $`P = 1944q + 1 = 16291530649`$. A *run* is a key generation, a batch or a resharing, and a *key run* is the first or the last. A *place* is the byte that names a party in a run: party $`i`$ (from 0) of the old or only committee has place $`i`$, and party $`i`$ of the new committee of a resharing has place $`128 + i`$. The point of place $`j`$ is $`\mathsf{pt}_j = (j \bmod 128) + 1`$. Rising means strictly rising. A list of byte strings stands for their concatenation.

| Encoding | Bytes |
|-|-|
| $`\mathsf{le}(n, x)`$ | $`x`$ in $`n`$ bytes, low byte first |
| $`\mathsf{encP}`$ | values modulo $`P`$ in pairs, $`\mathsf{le}(9, a + 2^{34} b)`$, and a last odd one as $`\mathsf{le}(5, a)`$ |
| $`\mathsf{encQ}`$ | $`\mathsf{le}(3, a)`$ for each value modulo $`q`$ |
| $`\mathsf{body}(v)`$ | $`\mathsf{encP}(v_P), \mathsf{encQ}(v_q)`$ for a *vector* $`v = (v_P, v_q)`$ of values modulo $`P`$ and values modulo $`q`$ |
| $`\mathsf{encV}(v)`$ | $`\mathsf{le}(4, \lvert v_P \rvert), \mathsf{le}(4, \lvert v_q \rvert), \mathsf{body}(v)`$ |
| $`\mathsf{encE}(e)`$ | for entries by place: $`\mathsf{le}(2, \text{count})`$, then $`j, \mathsf{encV}(e_j)`$ for each place $`j`$ with a non-empty entry, rising |
| $`\mathsf{enc5}(x)`$ | $`\mathsf{le}(5, x_k)`$ for each value $`x_k`$ modulo $`P`$ |

Readers refuse values at or above the modulus, and any string that is not the encoding of what they read.

### 1.2 Fields, interpolation and polynomials

$`\mathsf{lag}(G, i, x)`$ is the Lagrange weight of place $`i`$ in the list $`G`$ at $`x`$. For the dealers $`\mathcal{D}`$ of section 2.3, $`L_i = \mathsf{lag}(\mathcal{D}, i, 0)`$ for $`i \in \mathcal{D}`$ and $`L_i = 0`$ otherwise, modulo $`P`$ or $`q`$. The fields of the check are $`\mathbb{E} = \mathbb{F}_P[Z]/(Z^8 - 17)`$ and $`\mathbb{E}_q = \mathbb{F}_q[Z]/(Z^{16} - 5)`$, and $`\mathbb{E}'`$, $`\mathbb{E}'_q`$ have degrees 16 and 32 with the same constants. An element is written as its coefficients, constant term first.

- $`\mathsf{Comb}(\gamma, \hat{b}; a_0, \dots, a_{n-1}) = \hat{b} + \sum_k \gamma^{k+1} a_k`$.
- $`\mathsf{Fit}(G, \mathsf{dg})`$ tests that, for each position of the entries, the listed values over $`G`$ lie on a polynomial of degree at most $`\mathsf{dg}`$. Its value is the polynomial at 0.
- $`\mathsf{cen}(x)`$ is the representative of $`x \bmod P`$ in $`(-P/2, P/2)`$.

$`H`$ is SHAKE256 with 64 bytes of output. $`\mathbf{A} = \mathsf{ExpandA}(\rho)`$ reads the first 1,008 bytes of each stream, and $`\mathsf{SampleInBall}`$ the first 256 bytes of its stream. In both, entries that these bytes do not fill stay 0. All else is as in FIPS 204. A vector shaped like the key has 11 polynomials, 5 in its first part $`\mathbf{y}_1`$ and 6 in its second part $`\mathbf{y}_2`$, and $`\bar{\mathbf{A}}\mathbf{y} = \mathbf{A}\mathbf{y}_1 + \mathbf{y}_2`$.

Put $`\zeta = 17^{(P-1)/1944} = 16190263251`$ and $`\varsigma = \zeta^3 = 14924693152`$, of order 648. For a polynomial $`a`$ modulo $`P`$ let $`\mathsf{ev}_k(a) = a(\varsigma^k)`$, with $`k`$ modulo 648. For 648 values $`\mathsf{val}_k`$, $`\mathsf{Back}(\mathsf{val})`$ is the polynomial with coefficients $`\lambda_n - \lambda_{n+392}`$, $`n \lt 256`$, where $`\lambda_n = 648^{-1} \sum_k \mathsf{val}_k \varsigma^{-kn}`$. $`\mathsf{Back}`$ of the values $`\mathsf{ev}_k(a)\,\mathsf{ev}_{-k}(b)`$ is $`ab^\ast`$ modulo $`X^{256} + 1`$, with $`b^\ast = b(X^{-1})`$.

The lift is $`\Lambda = 486`$ for coefficients $`n \lt 1280`$ of a vector and $`\Lambda = 108`$ for the others. Rounding from $`P`$ to $`q`$ with dither $`\mathsf{dt}`$ is

```math
\mathsf{Round}(x, \mathsf{dt}) = \Bigl\lfloor \frac{2\,(q\,(\Lambda x \bmod P) + \mathsf{dt}) + P}{2P} \Bigr \rfloor \bmod q .
```

### 1.3 The oracle

Block $`b`$ of a call with a label, a key and an input is 4,096 bytes of cSHAKE256, with empty function name and the customization string `pair ML-DSA-65 v1`, on the label (one byte), $`\mathsf{le}(2, b)`$, the key and the input. The *stream* of a call is its blocks $`0, 1, \dots`$ in order, and a short output is its first bytes. $`C_{l}(\text{key}; \text{input})`$ denotes the call with label $`l`$.

- *Values.* A chunk of 64 bytes, read as a number $`x`$ with the low byte first, gives 8 digits $`\lfloor (xP^k \bmod 2^{512})\,P/2^{512} \rfloor`$, $`k \lt 8`$. Value $`n`$ modulo $`P`$ is digit $`n \bmod 8`$ of chunk $`\lfloor n/8 \rfloor`$. Modulo $`q`$ a chunk gives 16 digits in base $`q`$ in the same way.
- *Gaussian draws.* Draw $`k`$ of coefficient $`n`$ is $`\mathsf{Gauss}`$ of the number in the 16 bytes from $`16\,(n \bmod 256)`$ on of block $`11k + \lfloor n/256 \rfloor`$. $`\mathsf{Gauss}(x)`$ is the count of $`k \in \lbrace 1, \dots, 155 \rbrace`$ with $`\mathsf{tail}_k \gt \lfloor x/2 \rfloor`$, negated if $`x`$ is odd. Here $`\mathsf{tail}_k = M_k + \dots + M_{155}`$, $`M_k = \lfloor 2^{128} \varrho_k/(1 + 2\sum_{j=1}^{155} \varrho_j) \rfloor`$ and $`\varrho_k = e^{-k^2/348.48}`$. So $`\mathsf{tail}_1 = 164999023481687556270983098898619259518`$ and $`\mathsf{tail}_{155} = 11774187`$. The list is `Mlist` in [Iface](../lean/Model/Iface.lean).
- *Chains.* With $`\mathsf{a}_1 = 1`$, $`\mathsf{a}_2 = 6`$, $`\mathsf{a}_{i+1} = 7\mathsf{a}_i - \mathsf{a}_{i-1}`$ and draws $`G_0, G_1, \dots`$, put $`\mathsf{Chain}(n_0; \mathsf{a}) = \sum_{k \lt n_0} \mathsf{a}_{k+1} G_k + \mathsf{a}\,G_{n_0}`$.

**Table 1. Calls of the oracle.** Outputs have 64 bytes unless a length is given. Places and the numbers $`c`$, $`l`$, $`\mathsf{w}`$ and $`\mathsf{md}`$ take one byte each, $`\mathsf{md}`$ is 0 for values modulo $`P`$ and 1 for values modulo $`q`$, and $`\mathsf{lo} \lt \mathsf{hi}`$ are the two places of a pair.

| Label | Key | Input | Output |
|-|-|-|-|
| 64 | | task, nonces | run identifier $`\mathsf{rid}`$ |
| 65 | | $`\mathsf{rid}`$, nonces, list of hashes | first transcript hash $`\mathsf{th}`$ |
| 66 | | $`\mathsf{th}`$, common part, then the byte 1 and a list of hashes, or the byte 0 | next $`\mathsf{th}`$ |
| 67 | | $`\mathsf{th}`$, $`\lvert I \rvert`$, $`\mathsf{le}(2, \text{item})`$ for each item of $`I`$, $`M'`$ | $`\mathsf{th}`$ of a phase |
| 68 | | task | $`\mathsf{tk}`$ |
| 69 | | $`\mathsf{rid}`$, salt | bytes of the audit |
| 70 | | $`\mathsf{rid}`$, $`\mathsf{encP}(\mathsf{sd})`$, $`l`$ | row $`\mathbf{v}_l`$ |
| 72 | encapsulated secret | $`a`$, $`b`$, $`\mathsf{cx}`$, $`\mathsf{ct}_{\mathsf{lo}}`$, $`\mathsf{ct}_{\mathsf{hi}}`$ | half of a pairwise key |
| 73 | $`k_{ij}`$ | $`\mathsf{rid}`$, $`\mathsf{lo}`$, $`\mathsf{hi}`$ | run key $`\mathsf{rk}_{ij}`$ |
| 74 | $`k_{ij}`$ | $`\mathsf{th}`$, sender, receiver, name, $`\mathsf{encV}(x)`$ | echo tag (32 bytes) |
| 75 | $`k_{ij}`$ | $`\mathsf{rid}`$, $`\mathsf{lo}`$, $`\mathsf{hi}`$, $`\mathsf{md}`$ | values: late pads, pads and keys of phases |
| 76 | $`\mathsf{rk}_{ij}`$ | $`\mathsf{lab}`$, $`a`$, $`b`$, $`\mathsf{md}`$ | values: streams of deals and pads |
| 77 | $`\mathsf{rk}_{ij}`$ | $`\mathsf{rid}`$, $`\mathsf{lo}`$, $`\mathsf{hi}`$ | hash of a run key (192 bytes) |
| 78 | $`\mathsf{seed}_c`$ | nonce, $`i`$, $`c`$ | hash of a dither seed (192 bytes) |
| 79 | $`\mathsf{seed}_c`$ | $`\mathsf{rid}`$, salt, $`i`$, $`c`$ | Gaussian draws: dither |
| 80 | $`\mathsf{wk}`$ | | Gaussian draws: wide masks |
| 81 | $`k_{ij}`$ | $`\mathsf{th}`$, sender, receiver, $`\mathsf{w}`$ | tag on the view (48 bytes) |
| 82 | seal key | $`\mathsf{th}`$, $`i`$, $`\mathsf{w}`$ | stream that seals a message |
| 83 | tag on the view | $`\mathsf{th}`$, $`j`$, $`i`$ | hash of an expected tag |
| 84 | | ciphertexts | own hash in round 1 |
| 85 | | length of the seal key (one byte), seal key, private part | own hash in later rounds |
| 86 | hedge | kind, $`\mathsf{nw}`$, $`\mathsf{le}(8, \mathsf{per})`$, source bytes | draw $`\mathsf{dr}`$ |
| 87 | $`\mathsf{dr}`$ | $`\mathsf{le}(8, \mathsf{per})`$, $`\mathsf{ek}`$ | nonce of the run |
| 88 | $`\mathsf{dr}`$ | $`\mathsf{le}(8, \mathsf{per})`$, $`\mathsf{ek}`$ | $`\mathsf{sv}`$ |
| 89 | $`\mathsf{sv}`$ | $`i`$, $`j`$, $`\mathsf{ek}_j`$, task | coins of encapsulation (32 bytes) |
| 90 | $`\mathsf{sv}`$ | $`\mathsf{th}`$, $`i`$, $`c`$ | $`\mathsf{seed}_c`$, $`\mathsf{wk}`$ |

**Streams and pads.** The byte $`\mathsf{lab}`$ is 0 for points of the working deal, 1 for points of the output deal, 2 and 3 for the streams that hide pieces of the working and of the output deal (in a batch, 2 gives the full-degree masks), $`4 + r`$ for pads on sums of round $`r`$, and 36 for pads on rounding. The *pad* of $`i`$ over a set $`G`$ under a label adds value $`n`$ of the stream on $`(\mathsf{lo}, \mathsf{hi}) = (i, j)`$ for each $`j \in G`$ above $`i`$, and subtracts that of the stream on $`(j, i)`$ for each $`j \in G`$ below $`i`$. A *late pad* is formed in the same way from the streams of label 75.

**Names of echoes.** A name is one byte: *dealt* 0, *check* 1, *committed* 2, *coin* 3, *rows* 4, *seed* 5, *image* 6, *key* 7, *stored* 8, *load* 9, *loaded* 10, *late coin* 13 and *held* 15. (In Lean, 1, 2, 5, 6, 7 and 13 are `gate`, `locked`, `omega`, `Tz`, `T` and `wListed`. The bytes 11, 12 and 14 name no round.) The name *test values* (`gv`) is the byte 16, the count of challenges, and for each challenge $`c`$ the 256 bytes $`c_n \bmod 256`$.

### 1.4 The task

The *task* of a run is the string of

1. four bytes: the kind (7 key generation, 8 batch, 9 resharing), the number $`K`$ of nonces, the packing factor $`\kappa`$ and the number $`m_W`$ of signers, the last three 0 in key runs;
2. $`\mathsf{le}(8, \mathsf{ord}_{\rm old})`$, $`\mathsf{le}(8, \mathsf{ord}_{\rm new})`$, $`\lvert S \rvert`$ and the places of $`S`$;
3. the byte 0, or the byte 1 and the name of the sharing;
4. the byte 0, or the byte 1, $`\rho`$ and $`\mathsf{encQ}(\mathbf{t})`$;
5. in key generation and resharing, the 64 bytes $`H(255, \text{description of } \mathsf{ord}_{\rm new})`$.

The order numbers are equal except in a resharing. Name and key are absent only in key generation.

Rounds 25 and 26 of key generation must stay sealed, and seeds disclosed under `close` never serve an online phase. Each change of $`P`$, of a count, an order, the choice of challenges, a cap, the window, the weights or the rule on who sends shares of responses takes new kind bytes, in tasks and in draws.

## 2. Calls, stored shares and round 1

A party is a program with the calls `make`, `keygen`, `batch`, `leave`, `join`, `first`, `step`, `close`, `handed`, `begin`, `phase` and `free`, run by a calling program. A call takes a *store* of two arrays, one public and one secret, and the strings `inp`, `msg`, `priv` and `coins`. It returns one *answer*, with a public and a secret part. A *process* is one run at one party, and the calls `keygen`, `batch`, `leave` and `join` that begin one are *starts*. A *reply* is a message of the coordinator.

### 2.1 Description, secret and stored share

The *head* of a committee is $`\mathsf{le}(8, \mathsf{ord}), T, f, N`$ for its order number $`\mathsf{ord}`$, and its *description* is the head and the $`N`$ encapsulation keys.

`make` takes 128 bytes of `coins`. It forms $`(\mathsf{ek}, \mathsf{dk})`$ by ML-KEM-768.KeyGen_internal on the first 64 bytes, read as $`d`$ and $`z`$. In all calls of ML-KEM, SampleNTT reads 840 bytes and entries that are not filled stay 0. The public answer is $`\mathsf{ek}`$. The *secret* is the first 1,152 bytes of $`\mathsf{dk}`$, then $`z`$, then the *hedge*, the last 64 bytes of `coins`.

| Part of a stored share | Content | Bytes |
|-|-|-|
| public | name, $`\mathsf{pk}`$, $`\mathsf{encQ}(\mathbf{t})`$, head, index | 6,636 |
| secret | $`\mathsf{body}`$ of the share (2,944 values modulo $`P`$: $`\mathbf{s}`$, $`\Gamma`$; 1,280 modulo $`q`$: $`\mathbf{s}_1`$), then 128 slots of 64 bytes with the pairwise key of each other party and zeros elsewhere | 25,280 |

### 2.2 Starts

In a start, `msg` is $`\mathsf{ek}`$ followed by what operator and disk add, `priv` is the secret followed by the secret part of the stored share, if one is read, and `coins` is 64 source bytes followed by $`\mathsf{le}(8, \mathsf{per})`$ for the period $`\mathsf{per}`$. Write $`m = \lvert S \rvert`$.

| Start | `inp` | `msg` after $`\mathsf{ek}`$ |
|-|-|-|
| `keygen` | empty | index $`i`$, description |
| `batch` | name, $`K`$, $`\kappa`$, $`m_W`$, $`m`$, $`S`$ | public part of the stored share |
| `leave` (old party) | name, 0, 0, 0, $`m`$, $`S`$, $`\mathsf{pk}`$, $`\mathsf{encQ}(\mathbf{t})`$ | public part of the stored share, new description |
| `join` (new party) | the same | index $`i`$, own description, old description |

All places make these tests, helpers too, and refuse if one fails.

1. `inp`, `msg`, `priv` and `coins` have exact lengths. The secret part of a stored share has 25,280 bytes.
2. $`1 \le f`$ and $`2f + 1 \le T \le N \le 128`$ in each head that the call reads.
3. The store has room for the task (`fits` in [Fits](../lean/Moulin/Fits.lean)).
4. `keygen`, `join`: $`i \lt N`$.
5. `batch`, `leave`, `join`: $`S`$ is rising, lies below $`N_{\rm old}`$ and has $`m \ge T_{\rm old}`$ places.
6. `batch`, `leave`: the own index is in $`S`$, and the name is that of the stored share.
7. `batch`: $`K = 32`$, $`\kappa \ge 2`$, $`2(f + \kappa - 1) + 1 \le m`$ and $`T \le m_W \le m`$.
8. `leave`, `join`: the three bytes are zero, and $`\mathsf{ord}_{\rm old} \lt \mathsf{ord}_{\rm new}`$. At `leave` the key equals that of the stored share, and at `join` $`\mathsf{pk} = \mathsf{pkEncode}(\rho, \mathbf{t}_1)`$ for the high part $`\mathbf{t}_1`$ of $`\mathbf{t}`$.
9. Each key to which the party encapsulates passes the check of FIPS 203, section 7.2, and is not *blank*: its first 1,152 bytes, the vector $`\hat{\mathbf{t}}`$, are not all zero (`keyTaken` in [Refines](../lean/Moulin/Refines.lean)).

The order number, $`T`$, $`f`$, $`N`$, $`i`$ and the key of a batch are read from `msg`, never from `inp`. The values in the own stored share are not tested, and its closing hash is tested by the calling program (D3).

### 2.3 Sets

In key generation $`S`$ holds all parties. In a batch the *signers* $`W`$ are the first $`m_W`$ places of $`S`$ and the rest are *helpers*, and in a key run $`W = S`$. In a resharing $`S'`$ is the list of the places of all new parties. The places of a run are $`S`$, then $`S'`$.

- The *dealers* $`\mathcal{D}`$ are the first $`2f + 1`$ places of $`W`$, and all of $`S`$ in a resharing. In a batch they are also the *rounders*.
- The *partners* of $`i`$ are all other places if $`i \in \mathcal{D}`$ or the run is a batch, and else $`\mathcal{D}`$.
- The *key places* of $`i`$ are none in a batch, all other places in key generation and for a new party, and $`S'`$ for an old party.

The kind byte of the draw is 7 for key generation, 9 for resharing and 10 for a batch, and $`\mathsf{nw}`$ is 1 for a new party and 0 otherwise.

### 2.4 Stores

A start takes a store of zeros, both arrays whole, and later calls take the same arrays and lengths as the last call left them. The program tests neither and never clears the public array (D4). On a used public array old items can serve a nonce twice, which reveals the key. Old bytes of a secret array can enter messages, and the coordinator can then name this party.

A refused start changes nothing and has an empty answer. An end that the process reveals (a failed test, and also a report, a last message or `close`) wipes the secret array and stops all phases. Later calls change nothing, except that a start would pass, which D4 forbids.

Calls on a process run one at a time, on private copies of `inp` and `msg`. No byte leaves before a call returns, nor before its stored share or report is written (D5), and the calling program ends the process if a call does not run whole and return. A call brings its store up to date (marks, step, erasure) before its one answer leaves. The key can be lost if each honest signer of a batch (in key runs, each honest place) answers on two diverging clones of its process, or on two starts with the same source bytes and period (D5, D6). A clone here is a whole store taken between calls, or a snapshot as in D5. A party whose store is copied in any other way counts among the $`f`$, and a party that ever counts among the $`f`$, also later, is not honest (D7).

The public array and the values that a call reveals hold only public inputs, what follows from them alone ($`\mathsf{rid}`$, $`\mathsf{th}`$, state, marks, items, $`\mu`$, $`\mathbf{w}_a`$, challenges), revealed verdicts and finished messages. Expected tags and their sums, kept verdicts, pairwise keys and run keys, seeds, keys of phases, pads, shares and texts before their sealing are secret. After a failure, revealed or kept, no part of a message is revealed.

### 2.5 Rounds 1 and 2

**Round 1.** The start forms $`\mathsf{dr}`$, $`\mathsf{sv}`$ and the nonce by Table 1, and for each key place $`j`$ the pair $`(\mathsf{ct}, K_j)`$ by Encaps_internal on $`\mathsf{ek}_j`$ and the coins of label 89. The message is the nonce, then the ciphertexts by rising place.

**Reply to round 1.** It holds the nonces of all places, the ciphertexts for $`i`$ by rising sender, and a list of hashes with 64 bytes for each place. The process ends unless the length is exact, entry $`i`$ of the list is $`C_{84}`$ of the ciphertexts received and the own nonce stands at its place. `first` takes this reply once. Later it changes nothing, and neither do `step`, `close` and `handed` before it. Each reply of a run is taken once and in order, and no call but a forbidden start lowers the round.

The party then forms $`\mathsf{rid}`$ and $`\mathsf{th} = C_{65}`$. Put $`\mathsf{cx} = (0, \mathsf{le}(64, \mathsf{ord}))`$ in key generation and $`\mathsf{cx} = (1, \mathsf{tk})`$ in a resharing. For each key place $`j`$, with $`K'_j`$ the result of Decaps on the ciphertext from $`j`$ and $`\mathsf{ct}_{\mathsf{lo}}`$ the ciphertext sent by the lower place,

```math
k_{ij} = C_{72}(K_j;\ i, j, \mathsf{cx}, \mathsf{ct}_{\mathsf{lo}}, \mathsf{ct}_{\mathsf{hi}}) \oplus C_{72}(K'_j;\ j, i, \mathsf{cx}, \mathsf{ct}_{\mathsf{lo}}, \mathsf{ct}_{\mathsf{hi}}) .
```

All other pairwise keys come from the stored share. The party forms a run key for each partner, and a rounder forms $`\mathsf{seed}_c`$ for $`c \lt K_c = 40`$ on this $`\mathsf{th}`$.

**Round 2** is clear. The message is the text (section 3.1) of the deal, then in a batch the hashes $`C_{78}`$ of the party's seeds and the hashes $`C_{77}`$ of its run keys by rising partner.

## 3. Later rounds

### 3.1 Messages

A party sends values on these routes: a *Sum*, which the coordinator adds over its senders; an *entry*, which it copies to all in a *List* (with no tags) or an *Echo* (with tags), or hands on as symbols in a *Spread*; a *Tell*, which it keeps; a *Give*, from which it computes what it returns; and *pieces* of the working and the output deal for single receivers. The *text* of a party in a round is $`\mathsf{body}`$ of its Sum, of its entry, of its Tell and of its Give, then for each place $`j`$, rising, $`\mathsf{body}`$ of the working and of the output piece for $`j`$, then the echo tags by rising receiver.

From round 3 on messages are sealed. Let $`G`$ be the other places of the round (of $`W`$ after round 18 of a batch, of $`S'`$ in round 7 of a resharing, else of all places), $`\mathsf{th}`$ the current transcript hash and $`\mathsf{xt}_{ji} = C_{81}(k_{ij}; \mathsf{th}, j, i, 0)`$ the tag that $`i`$ expects from $`j`$. The *seal key* is the XOR of the $`\mathsf{xt}_{ji}`$ over $`j \in G`$. The message of $`i`$ consists of

1. the tags on the view $`C_{81}(k_{ij}; \mathsf{th}, i, j, 0)`$ for $`j \in G`$;
2. in a *last message* (round 6 of an old party, round 18 of a helper), the hashes $`C_{83}(\mathsf{xt}_{ji}; \mathsf{th}, j, i)`$ for $`j \in G`$;
3. 48 zero bytes, the opened seeds and the text, XORed with the stream $`C_{82}(\text{seal key}; \mathsf{th}, i, 0)`$.

Each party of a round sends in it, also an empty text.

### 3.2 Replies

A reply is the common part, the private part, the seal key and the list of hashes.

| Part | Content |
|-|-|
| common | $`\mathsf{encV}`$ of the Sum, $`\mathsf{encE}`$ of the entries, the *Word* of the coordinator |
| Word | the byte 0; or 1 and a salt of 64 bytes; or 2, $`\mathsf{le}(4, n)`$, $`\mathsf{encQ}`$; or 3, $`\mathsf{le}(4, n)`$, $`\mathsf{encP}`$ |
| private | $`\mathsf{encE}`$ of the working pieces, of the output pieces and of the symbols; $`\mathsf{encV}`$ of what is given for side $`S`$ (no values modulo $`q`$) and of what is given for side $`W`$; the echo tags as $`\mathsf{le}(2, \text{count})`$, then $`j`$ and 32 bytes for each sender, rising |
| seal key | 48 bytes, and none in the reply to round 2 |
| list of hashes | 64 bytes for each place, and only for $`W`$ from the reply to round 19 of a batch on |

All parts have valid encodings and exactly the senders and lengths that the round gives them (sections 4 to 9), and else the call changes nothing. In the reply to round 3 of key generation the Sum travels as roots $`0 \lt \varrho \lt P/2`$, and else the call changes nothing. There the common part means the string with the squares.

`step` makes these tests in order.

1. The own entry of the list of hashes is $`C_{85}`$ of seal key and private part.
2. The seal key is the own one.
3. The draw of the audit succeeds (in the reply to round 3 of a batch, section 6.2).
4. *Own:* the own entry of a List or Echo is unchanged.
5. The echo tags hold. In a batch the least false sender $`j`$ gives the answer $`[j]`$, a *complaint* of one byte, and the process ends.
6. The tests of the round pass. $`\mathsf{Fit}`$ over all senders of a value, at degree $`f`$ unless stated, on each List and Echo is a test of the round.

A failure ends the process with an empty answer (section 6.3 gives the exception at the reply to round 20 of a batch). After a pass $`\mathsf{th} \leftarrow C_{66}(\mathsf{th}, \text{common part}, 1, \text{list of hashes})`$.

An echo tag from $`a`$ to $`b`$ is on the $`\mathsf{th}`$ of its message and on the entry. In a Spread of a vector $`v`$ of $`n`$ values, the entry is $`v`$ and the tag for $`j`$ is on the *symbols* $`\mathsf{sym}_g(j) = \sum_{r \le f} v_{(f+1)g + r}\,\mathsf{pt}_j^r`$ for $`g \lt \lceil n/(f + 1) \rceil`$, with zeros past the end and each modulus apart. The coordinator hands $`j`$ the symbols of all others. Party $`j`$ takes its own symbols from its store, tests $`\mathsf{Fit}`$ at degree $`f`$ and echoes the values in the next round. After $`\mathsf{Fit}`$ at degree $`f`$ on this echo, value $`t`$ is coefficient $`t \bmod (f + 1)`$ of polynomial $`\lfloor t/(f + 1) \rfloor`$.

### 3.3 Disclosure and handed tags

`close` acts in a batch, after the reply to round 1 and before the echo *committed* is sent, on an empty `inp`. With $`G`$ all other places, it sends tags, hashes and stream as in a last message, with $`\mathsf{rid}`$ for $`\mathsf{th}`$ and $`\mathsf{w} = 1`$. Inside the seal stand the seeds, then the run keys. The process ends.

`handed` acts in a batch from round 3 on, before the party is ready and not at a helper after round 18, on 48 bytes for each $`j \in G`$. It answers the first $`j`$ whose tag is not $`\mathsf{xt}_{ji}`$, or nothing, and the process ends.

In any other run or state, or on another length, both calls change nothing.

## 4. The engine

This section gives the deal, relations and check of key generation. The deal also serves resharing, and Less and the folds of the check also serve batches.

### 4.1 Deal

A deal of $`n`$ values takes $`\lceil n/\mathsf{wd} \rceil`$ dealings $`\iota`$, with $`\mathsf{wd} = \lvert \mathcal{D} \rvert - f`$, each modulus apart. For degree $`\mathsf{dg}`$, the dealer $`i`$ at position $`x`$ of $`\mathcal{D}`$ is *seeded* at the positions $`x + 1, \dots, x + \mathsf{dg} + 1`$, cyclically, of $`\mathcal{D}`$ (of $`S'`$ for the output deal of a resharing). The polynomial $`\mathsf{p}_{i,\iota}`$ passes through value $`\iota`$ of the stream of points on $`(i, j)`$ at each seeded $`j`$. To each other receiver $`j`$ the dealer sends the piece $`\mathsf{p}_{i,\iota}(\mathsf{pt}_j)`$ plus value $`\iota`$ of the stream on $`(i, j)`$ that hides pieces. Value $`\mathsf{wd}\cdot\iota + h`$ of party $`j`$ is $`\sum_{i \in \mathcal{D}} \mathsf{pt}_i^h\,\mathsf{p}_{i,\iota}(\mathsf{pt}_j)`$.

| Deal | Receivers | Degree | Values modulo $`P`$ | Values modulo $`q`$ |
|-|-|-|-|-|
| working | $`\mathcal{D}`$ | $`f`$ | $`n_{\rm src} + n_{\rm mask} + 8(4 + 2M_1 + 2M_2)`$ | 16 |
| output | $`S`$ | $`f`$ | $`n_P + 8`$ | $`n_q + 16`$ |

Here $`M_1 = 972`$ and $`M_2 = \lceil M/972 \rceil`$ for the number $`M`$ of products. The last 8 and 16 output values are blinds. After the sources and the masks, the working values modulo $`P`$ are elements of $`\mathbb{E}`$: elements 0, 1 and 2 are the coins $`\gamma_c`$, $`\gamma_c'`$ and $`\gamma_c''`$, elements 3 to $`2M_1`$ the masks of the first fold, elements $`2M_1 + 1`$ and $`2M_1 + 2`$ are $`\mathsf{x}_0`$ and $`\mathsf{y}_0`$, the next $`2M_2`$ the masks of the second fold, and the last is a blind. The working values modulo $`q`$ are the coin $`\gamma_q`$.

### 4.2 Relations

A *relation* is a list of products $`x \cdot y`$, in which the left factor is named first, a linear part $`\mathsf{lin}`$ and a mask: the next working mask, the next output mask, or none. In round $`r`$ the dealers send as the Sum $`L_i (\sum xy + \mathsf{lin} - \text{mask})`$ plus the pad over $`\mathcal{D}`$ under the label $`4 + r`$. The result is the mask plus the opened value.

**Sources.** Round 3 holds the squares of all sources $`a_n`$ and the Echo *dealt*, empty, from all to all. With the root $`\varrho_n`$ from the reply, the sign is $`a_n/\varrho_n`$ and the bit is $`(1 + \text{sign})/2`$.

**Digits.** Digit $`d`$ of bits $`b`$ has the pair product $`\pi_d = b_{2d+1} \cdot b_{2d}`$. A function $`\mathsf{g}`$ of the digit is $`\mathsf{g}_0 + (\mathsf{g}_1 - \mathsf{g}_0) b_{2d} + (\mathsf{g}_2 - \mathsf{g}_0) b_{2d+1} + (\mathsf{g}_0 - \mathsf{g}_1 - \mathsf{g}_2 + \mathsf{g}_3) \pi_d`$.

**Less.** A comparison with a bound has segments $`(\mathsf{lt}, \mathsf{eq})`$, top digit first, against the digits of the bound in base 4. A step of Less on $`n`$ segments forms, for $`j \lt \lfloor n/2 \rfloor`$, the products $`\mathsf{eq}_{2j} \cdot \mathsf{lt}_{2j+1}`$ and, unless $`2j + 2 = n`$, $`\mathsf{eq}_{2j} \cdot \mathsf{eq}_{2j+1}`$, under working masks. Segment $`j`$ becomes $`\mathsf{lt}_{2j}`$ plus the first result, with the second result as $`\mathsf{eq}`$. An odd last segment moves up. Steps take the comparisons in order.

### 4.3 The check and the commit point (rounds 17 to 23)

Relations are numbered $`\mathsf{num} = 1, 2, \dots`$ over all rounds. The list $`\vec{\mathsf{x}}`$ holds $`\gamma_c^{\mathsf{num}} x`$ and the list $`\vec{\mathsf{y}}`$ holds $`y`$ for all products, with zeros up to $`M_1 M_2`$ entries, and $`\mathsf{z} = \sum \gamma_c^{\mathsf{num}} (\text{opened} - (\mathsf{lin} - \text{mask}))`$. Piece $`j`$ is the $`M_2`$ entries from $`jM_2`$ on. $`\mathsf{X}_e`$ and $`\mathsf{Y}_e`$ are the polynomials with entry $`e`$ of piece $`j`$ at $`\zeta^{2j}`$, and $`\mathsf{H} = \sum_e \mathsf{X}_e \mathsf{Y}_e`$.

| Round | Message | After the reply |
|-|-|-|
| 17 | List from $`\mathcal{D}`$: element 0 and the working values modulo $`q`$ | $`\gamma_c`$, $`\gamma_q`$ by $`\mathsf{Fit}(\mathcal{D}, f)`$ |
| 18 | Sum with pad: $`L_i(\mathsf{H}(\zeta^e) - \text{mask})`$ for $`e = 2, 4, \dots, 2M_1 - 2`$, then $`e = 1, 3, \dots, 2M_1 - 3`$, masks in order | $`[\mathsf{H}(\zeta^e)]`$ is mask plus Sum; $`[\mathsf{H}(1)]`$ is $`\mathsf{z}`$ less the sum of the values at even $`e`$ |
| 19 | List from $`\mathcal{D}`$: element 1 | $`\gamma_c'`$; $`\mathsf{z}_1 = [\mathsf{H}](\gamma_c')`$ from the $`2M_1 - 1`$ points $`\zeta^0, \dots, \zeta^{2M_1 - 2}`$ |
| 20 | Sum with pad: $`L_i(\mathsf{X}'\mathsf{Y}' - \text{mask})`$ at $`0, 2, 3, \dots, 2M_2`$ | $`[\mathsf{H}']`$ is mask plus Sum; $`[\mathsf{H}'(1)] = \mathsf{z}_1 - \sum_{j=2}^{M_2} [\mathsf{H}'(j)]`$ |
| 21 | List from $`\mathcal{D}`$: element 2 | $`\gamma_c''`$, which must not lie in $`\lbrace 1, \dots, M_2 \rbrace`$ |
| 22 | Echo *check* among $`S`$ | tests below |
| 23 | Echo *committed*, empty | erasure below |

$`\mathsf{X}'`$ and $`\mathsf{Y}'`$ take $`\mathsf{x}_0`$, $`\mathsf{y}_0`$ at 0 and $`\mathsf{X}_e(\gamma_c')`$, $`\mathsf{Y}_e(\gamma_c')`$ at $`e + 1`$. The entry of *check* starts with $`\mathsf{Comb}`$ on $`\gamma_c`$ of the output values modulo $`P`$ under their blind. A dealer adds $`\mathsf{x} = \mathsf{X}'(\gamma_c'')`$, $`\mathsf{y} = \mathsf{Y}'(\gamma_c'')`$, $`\mathsf{z}_2 = [\mathsf{H}'](\gamma_c'')`$ and $`\mathsf{Comb}`$ on $`\gamma_c`$ of the working values modulo $`P`$ but the blind, under this blind. The part modulo $`q`$ is $`\mathsf{Comb}`$ on $`\gamma_q`$ of the output values under their blind. The tests are $`\mathsf{Fit}(S, f)`$ on the first 8 values and on the part modulo $`q`$, $`\mathsf{Fit}(\mathcal{D}, f)`$ on the rest, and $`\mathsf{x}\mathsf{y} = \mathsf{z}_2`$.

Once the reply to *committed* has passed and the next message is formed, $`\mathsf{sv}`$, $`\mathsf{wk}`$, run keys, seeds and working values are erased. Outputs, pairwise keys, a loaded share, $`\mathsf{rid}`$, $`\mathsf{th}`$, the seal key and the own symbols stay. The same holds in a batch after the reply to round 18.

## 5. Key generation (28 rounds)

Rounds 1 and 2 are those of sections 2.5 and 4.1. The sizes are $`n_{\rm src} = 18728`$, $`n_{\rm mask} = 9186`$, $`n_P = 3204`$, $`n_q = 2865`$, $`M = 40925`$ and $`M_2 = 43`$. The output values modulo $`P`$ are 49 blinds $`\mathsf{bl}`$, the 12 values $`\mathsf{sd}`$ and 3,143 masks. Those modulo $`q`$ are $`\hat{\mathbf{s}}`$ (2,816 values) and 49 blinds $`\hat{\mathsf{bl}}`$. Pair $`j \lt 7800`$ has the bits $`b_{2j}`$ and $`b_{2j+1}`$. Mask candidate $`c \lt 92`$ has the 34 bits from $`15600 + 34c`$ on, in 17 digits, and $`r_c`$ is their number.

### 5.1 The key and its test (rounds 3 to 16)

| Round | Relations, in order | Mask | Length of the Sum |
|-|-|-|-|
| 3 | squares of the sources | none | 18,728 |
| 4 | $`b_{2j+1} \cdot b_{2j}`$ for $`j \lt 7800`$; the 1,564 pair products of the candidates | none; working | 9,364 |
| 5 | $`s_i`$ for $`i \lt 2816`$, with no product; 325 values for $`\Gamma`$; 325 values for $`\Gamma'`$; step 1 of Less on $`[r_c \lt P]`$, $`c \lt 92`$ | output; output; working; working | 4,938 |
| 6 | $`\xi_1, \dots, \xi_{64}`$; $`\xi'`$; step 2 | working | 801 |
| 7, 8, 9 | steps 3, 4, 5 | working | 368, 184, 92 |
| 10 | the 92 bits $`[r_c \lt P]`$ | none | 92 |
| 11 | $`o_n = \mathsf{val}_n + r_{c_n}`$ for $`n \lt 73`$ | none | 73 |
| 12 to 15 | steps 1 to 4 of Less on $`[r_{c_n} \lt o_n + 1]`$ and $`[r_{c_n} \lt o'_n]`$, by $`n`$ | working | 2,336, 1,168, 584, 292 |
| 16 | two sums of bits | output | 2 |

*Round 4.* The first 7,800 opened values must be bits, and at least 5,632 of them 0. Let $`\mathsf{gd}(n)`$ be the $`n`$-th pair with 0, from $`n = 0`$.

*Round 5.* Put $`t_j = b_{2j} - b_{2j+1}`$ and $`s_i = 3t_{\mathsf{gd}(2i)} + t_{\mathsf{gd}(2i+1)}`$. Let $`s_{(e)}`$ be polynomial $`e \lt 11`$ of these linear forms, with the scale $`g_e = 2`$ for $`e \lt 5`$ and $`g_e = 9`$ otherwise. For $`k \lt 325`$ the relation for $`\Gamma`$ has the 11 products $`g_e\,\mathsf{ev}_k(s_{(e)}) \cdot \mathsf{ev}_{-k}(s_{(e)})`$, and the relation for $`\Gamma'`$ the 5 products $`\mathsf{ev}_k(s_{(e)}) \cdot \mathsf{ev}_{-k}(s_{(e)})`$, $`e \lt 5`$. $`\Gamma`$ and $`\Gamma'`$ are $`\mathsf{Back}`$ of the first and of the second 325 results, where value $`k \lt 648`$ is result $`\min(k, 648 - k)`$.

*Round 6.* $`\xi_n = \Gamma_n \cdot \Gamma_n + \Gamma_{128-n} \cdot \Gamma_{128-n}`$ for $`n = 1, \dots, 63`$, $`\xi_{64} = \Gamma_{64} \cdot \Gamma_{64} + 0 \cdot 0`$ and $`\xi' = \sum_{j=1}^{127} \Gamma'_j \cdot \Gamma'_j`$.

*Round 10.* The opened values must be bits, and at least 73 of them 1. Let $`c_n`$ be the $`n`$-th candidate with 1.

*Round 11.* The values and their caps are these.

| $`n`$ | $`\mathsf{val}_n`$ | $`\mathsf{cap}_n`$ |
|-|-|-|
| 0 | $`\Gamma_0`$ | 114,679 |
| 1 to 64 | $`\xi_n`$ | 1,045,557,020 |
| 65 to 69 | the sums of $`\xi`$ over 1 to 15, 16 to 30, 31 to 45, 46 to 60 and 61 to 64 | 1,045,557,020 |
| 70 | the sum of $`\xi`$ over 1 to 64 | 1,045,557,020 |
| 71 | $`\Gamma'_0`$ | 9,204 |
| 72 | $`\xi'`$ | 11,500,000 |

*Rounds 12 to 15.* $`o'_n = (o_n - \mathsf{cap}_n) \bmod P`$, and the segments use the pair products of round 4.

*Round 16.* For each $`n`$ let $`(\mathsf{lt}, \mathsf{eq})`$ be the upper segment and $`\mathsf{lt}'`$ the value $`\mathsf{lt}`$ of the lower segment for the bound $`o_n + 1`$, and mark those for $`o'_n`$ with a tilde. Put

```math
\mathsf{bit}_n = \mathsf{eq} \cdot \mathsf{lt}' + (-\widetilde{\mathsf{eq}}) \cdot \widetilde{\mathsf{lt}}' + \mathsf{lt} - \widetilde{\mathsf{lt}} + [o_n \lt \mathsf{cap}_n] .
```

The two relations are $`\sum_{n \lt 37} \mathsf{bit}_n - 36`$ and $`\sum_{n=37}^{72} \mathsf{bit}_n - 35`$, with the products by $`n`$.

Rounds 17 to 23 are the check of section 4.3.

### 5.2 The public key (rounds 24 to 28)

- *Round 24.* Put $`\mathsf{wk} = C_{90}(\mathsf{sv}; \mathsf{th}, i, 0)`$ on the $`\mathsf{th}`$ after the reply to round 23. For $`n \lt 2865`$, $`\mathsf{wm}_n`$ is $`\mathsf{Chain}(9; 9437184)`$ on the draws $`k + 10\lfloor n/2816 \rfloor`$ of coefficient $`n \bmod 2816`$ under label 80. The Sum from $`S`$ is $`L_i(\mathbf{s}, \mathsf{bl}) - \mathsf{wm}`$ modulo $`P`$ and $`\mathsf{wm} - L_i(\hat{\mathbf{s}}, \hat{\mathsf{bl}})`$ modulo $`q`$, with late pads over $`S`$. The reply gives the sums $`\mathbf{e}`$ and $`\mathbf{e}'`$.
- *Round 25.* Echo *seed* of $`\mathsf{sd}`$ (12 values). Then $`\rho = \sum_{j \lt 12} \mathsf{sd}_j P^j \bmod 2^{256}`$, as 32 bytes with the low byte first. For $`l \lt 49`$ the row $`\mathbf{v}_l`$ is 2,816 bytes of $`C_{70}`$, each modulo 16, less 8, and $`\mathbf{V}`$ is the matrix of these rows.
- *Round 26.* Spread *image* of $`\bar{\mathbf{A}}\hat{\mathbf{s}}`$ modulo $`q`$ (1,536 values).
- *Round 27.* Echo *key*. Modulo $`P`$ it holds the two results of round 16 and $`\mathbf{V}\mathbf{s} + \mathsf{bl}`$ (51 values), and modulo $`q`$ the values that the Spread of round 26 gave this party and then $`\mathbf{V}\hat{\mathbf{s}} + \hat{\mathsf{bl}}`$ (49 values). Let $`o_l`$ and $`o'_l`$ be the opened values of row $`l`$ modulo $`P`$ and $`q`$, and read $`\mathbf{e}`$, $`\mathbf{e}'`$ in products on their first 2,816 entries. Then $`\mathbf{t}`$ is the value of the Spread plus $`\bar{\mathbf{A}}(\mathsf{cen}(\mathbf{e}) + \mathbf{e}')`$. The tests are that both sums are 1 (they reveal how many bounds fail) and, for each $`l`$,

```math
\mathsf{cen}(o_l - e_{2816+l}) - \langle \mathbf{v}_l, \mathsf{cen}(\mathbf{e}) \rangle = o'_l + \langle \mathbf{v}_l, \mathbf{e}' \rangle + e'_{2816+l} \pmod q .
```

- *Round 28.* The party forms the stored share. Its name is $`\mathsf{th}`$ after the reply to round 27, and it holds $`\mathbf{s}`$, $`\Gamma_0, \dots, \Gamma_{127}`$ and, as $`\mathbf{s}_1`$ modulo $`q`$, the first 1,280 values of $`\hat{\mathbf{s}} + \mathsf{cen}(\mathbf{e}) + \mathbf{e}'`$. The message is the Echo *stored*, empty. The public answer is the public part of the stored share, then the message, and the secret answer is the secret part.

The party *reports* once the reply to round 28 has passed, and never from the stored share alone. The report is the name, and the public array of the store then starts with the byte 5 and $`\mathsf{pk}`$.

## 6. Batch: constants, rounding, audit and loading the key

### 6.1 Constants

A batch prepares $`K = 32`$ nonces, $`K_t = 80`$ kits and $`n_{\rm u} = 24\,(10 + 60m_W)`$ uniform values for phases. Part 1 of a nonce is its polynomials 0 to 4, and part 2 its polynomials 5 to 10. The weights and the rows of the Hadamard matrices are

```text
part 1  wt   = (-1648, 1470, 228, -382)
        wt'  = (-273, 360, 297, 400)
        core = (0, 649753, 250931, 501861, 1003721, 958867, 869159, 689743, 330911, 661821,
                275067, 550133, 51691, 103381, 206761, 413521, 827041, 605507, 162439, 324877)
part 2  wt   = (1392, 1940, -1852, 1094, -818, -1104, 1722, 104, 986)
        wt'  = (177, -966, -64, 250, 833, -243, 441, -597, 279)
        core = (0, 2953, 1811, 3621, 3147, 2199, 303, 605, 1209, 2417, 739, 1477)
```

A *unit* is one polynomial of one nonce. Part 1 has 160 units and $`n_H = 8`$, and part 2 has 192 units and $`n_H = 16`$. For units $`u`$, $`u'`$ of a part, $`\mathbf{M}(u, u') = (-1)^{x}`$, where $`x`$ is bit $`\lfloor u'/n_H \rfloor`$ of $`\mathsf{core}_{\lfloor u/n_H \rfloor}`$ plus the number of ones in $`(u \bmod n_H) \wedge (u' \bmod n_H)`$. Within a unit, $`\mathbf{H}(a, b)`$ is $`-1`$ to the power of the number of ones in $`a \wedge b`$, for $`a, b \lt 256`$.

The cut points $`F`$ (44 entries) and $`A`$ (15 entries) are the lists of `row65p` in [Rows](../../shared/all/lean/Model/Lighter/Rows.lean): $`F_0 = 162 \cdot 2^{42} = 712483534798848`$, $`F_{43} = 192252687008565`$, $`A_0 = 71378065018238`$ and $`A_{14} = 1056531555180323`$. For a list $`\mathsf{l}`$, $`\mathsf{above}(\mathsf{l}, x)`$ is the number of its entries above $`x`$.

### 6.2 Rounding and audit (rounds 3 and 4)

A batch has $`K_c = 40`$ *rounding pairs* $`(\hat{\mathbf{x}}, \hat{\mathbf{y}})`$, of which $`K_a = 8`$ are audited. The Words of the replies to rounds 2 and 3 are the first and the second salt.

**Rounding.** In round 3 each rounder sends as its Tell, modulo $`q`$ and for all $`K_c`$ pairs,

```math
\mathsf{Round}(L_i\hat{\mathbf{x}} + \mathsf{pad}_P,\ \mathsf{dt}) - L_i\hat{\mathbf{y}} + \mathsf{pad}_q ,
```

with both pads over $`\mathcal{D}`$ under the label 36. The dither $`\mathsf{dt}`$ of pair $`c`$ is $`\mathsf{Chain}(n_0; \mathsf{a})`$ on the draws under $`\mathsf{seed}_c`$ and the first salt, with $`n_0`$ and $`\mathsf{a}`$ by part. Put

```math
\mathsf{sq} = \Bigl\lceil \frac{\alpha\cdot 4405800960 \cdot P^2}{174.24 \cdot 2g\,(f + 1)} \Bigr \rceil, \qquad (\alpha, 2g) = (9/2, 4) \text{ in part 1}, \quad (1/4, 18) \text{ in part 2} .
```

Then $`n_0`$ is the largest number up to 20 with $`\mathsf{rest} = \mathsf{sq} - \sum_{k \le n_0} \mathsf{a}_k^2 \ge 0`$, and $`\mathsf{a}`$ is the least positive multiple of $`2^{\mathsf{sh}}`$ whose square is at least $`\mathsf{rest}`$, with $`\mathsf{sh} = \lceil \mathrm{bitlength}(\mathsf{rest})/2 \rceil - 10`$.

**The draw** reads the stream $`C_{69}`$ on the second salt. Start with the list $`0, \dots, K_c - 1`$. $`K_a`$ times, with $`n`$ the length of the list that is left, read a byte, keep its low $`\mathrm{bitlength}(n)`$ bits, read again while the result is $`n`$ or more (and fail after 1,026 reads for one entry), and strike that entry. The struck entries are the audited pairs, in rising order. Then 40 rows of $`352K_a`$ bytes follow. Bit $`n`$ of a row is bit $`n \bmod 8`$ of byte $`\lfloor n/8 \rfloor`$, and multiplies value $`n \bmod 2816`$ of audited pair $`\lfloor n/2816 \rfloor`$. Nonce $`a`$ takes entry $`a`$ of the rest of the list as its pair $`\mathsf{live}(a)`$.

**Audit.** In round 4 the rounders open the seeds of the audited pairs, and all of $`W`$ send as their Tell the inner products of the rows with $`\Lambda \hat{\mathbf{x}}`$ (40 values modulo $`P`$) and with $`\hat{\mathbf{y}}`$ (40 values modulo $`q`$). Section 9.2 has the coordinator's test. For each nonce, $`\mathbf{w}^{\rm pub} = \bar{\mathbf{A}}(\bar{\mathbf{y}}^{\rm rnd} + \mathsf{Round}(\mathbf{x} - \hat{\mathbf{x}}, 0))`$, with $`\bar{\mathbf{y}}^{\rm rnd}`$ of its pair.

### 6.3 Loading the key (rounds 19 and 20)

Round 19 is the Spread *load* among $`W`$ of $`\mathbf{s} - \hat{\mathbf{s}}`$ modulo $`P`$ and of $`\bar{\mathbf{A}}\hat{\mathbf{y}}_a`$, $`a \lt K`$, modulo $`q`$, where $`\hat{\mathbf{y}}_a`$ belongs to the pair of nonce $`a`$. Round 20 is the Echo *loaded*. From its reply the signer reads $`\tilde{\mathbf{s}} = \mathbf{s} - \hat{\mathbf{s}}`$ and $`\mathbf{w}_a`$, the opened value plus $`\mathbf{w}^{\rm pub}_a`$.

To a reply of this form the answer is $`[j]`$ if the echo tags are the first test to fail (section 3.2). Otherwise the answer is empty and the signer is *ready*: `first`, `step`, `close` and `handed` change nothing. A failed test without $`[j]`$ is kept as a secret verdict, which no later pass lifts (section 8).

The set of unused items (section 8.1) is empty until then, and later only `free` adds to it. At this point it holds exactly $`a \lt K`$ and $`1024 + p`$ for $`p \lt \min(24, \lfloor n_{\rm v}/3 \rfloor)`$, where $`n_{\rm v}`$ is the number of valid kits $`t \lt K_t`$. Later slots hold no kits.

## 7. Batch: deal, circuit and check (20 rounds)

All of $`S`$ compute on packed values, each with $`\kappa`$ secrets, and the signers keep the outputs. Round 1 is that of section 2.5, and section 6 has the constants, the rounding and rounds 19 and 20.

### 7.1 Sizes, deals and index maps

The *slots* are the points $`\mathsf{sl}_0 = 0`$ and $`\mathsf{sl}_h = 128 + h`$ for $`1 \le h \lt \kappa`$.

| Symbol | Value |
|-|-|
| $`\bar{f}`$, $`\mathsf{wd}`$ | $`f + \kappa - 1`$, $`m - f`$ |
| $`\mathsf{c}`$, $`\mathsf{G}`$ | $`\lceil 256/\kappa \rceil`$, $`\lceil 80/\kappa \rceil`$ |
| $`\mathsf{b}`$, packed values of one vector over all nonces | $`352\mathsf{c}`$ |
| $`\mathsf{R}`$, sources | $`4128\mathsf{c} + 356\mathsf{G}`$ |
| $`n_{\rm mx}`$, mixing dealings | $`\mathsf{c}\lceil 352/\mathsf{wd} \rceil`$ |
| $`n_{\rm un}`$, unpacking dealings | $`\lceil (440\mathsf{c} + 246\mathsf{G})/\mathsf{wd} \rceil`$ |
| $`\mathsf{zr}_3, \dots, \mathsf{zr}_{11}`$, openings under zero masks | $`\mathsf{R}`$, $`3\mathsf{b} + 356\mathsf{G}`$, then 159, 187, 830, 66, 30, 14, 2 times $`\mathsf{G}`$ |
| $`\mathsf{st}_n`$ | $`\mathsf{zr}_3 + \dots + \mathsf{zr}_{n-1}`$ |
| $`n_{\rm zr}`$, zero dealings | $`\lceil \mathsf{st}_{12}/\mathsf{wd} \rceil`$ |
| $`M`$ | $`\max(17057\mathsf{c} + 5058\mathsf{G} + 1,\ 235224)`$ |

$`M_1`$ and $`M_2`$ follow as in section 4.1. The three deals hold these values, in this order.

| Deal | Side, degree, $`\mathsf{lab}`$ of points | Values |
|-|-|-|
| 0, modulo $`P`$ | $`S`$, $`\bar{f}`$, 0 | $`\mathsf{wd} \cdot n_{\rm mx}`$ mixing masks; $`\mathsf{R}`$ sources $`a_0, a_1, \dots`$; $`3\mathsf{b} + 1642\mathsf{G}`$ masks of products; $`\mathsf{x}_0`$, $`\mathsf{y}_0`$ and a blind in $`\mathbb{E}`$ |
| 1, modulo $`P`$ | $`W`$, $`f`$, 1 | $`\mathsf{wd} \cdot \kappa \cdot n_{\rm un}`$ values under unpacking masks; $`\hat{\mathbf{s}}`$ (2,816); $`648K`$ masks of $`u'`$; $`n_{\rm u}`$ uniform values; in $`\mathbb{E}`$, the coins $`\gamma_c`$, $`\gamma_s`$, $`\gamma_c'`$, $`\gamma_c''`$, $`2M_1 - 2`$ masks, $`\mathsf{x}'_0`$, $`\mathsf{y}'_0`$, $`2M_2`$ masks and a blind |
| 2, modulo $`q`$ | $`W`$, $`f`$, 1 | $`\hat{\mathbf{y}}`$ of the $`K_c`$ pairs; in $`\mathbb{E}_q`$, a blind and $`\gamma_q`$ |

For a side of $`m'`$ places, $`\mathsf{rank}(j, \iota)`$ is the position of $`j`$ in the side less $`\iota`$, modulo $`m'`$. Four maps fix where values stand.

- $`\mathsf{crd}(v, n) = \bigl(\mathsf{c}(11v + \lfloor n/256 \rfloor) + ((n \bmod 256) \bmod \mathsf{c}),\ \lfloor (n \bmod 256)/\mathsf{c} \rfloor\bigr)`$ gives packed value and slot of coefficient $`n`$ of vector $`v`$.
- $`\mathsf{mx}(p) = \mathsf{wd}\,(\mathsf{c}\lfloor u/\mathsf{wd} \rfloor + (p \bmod \mathsf{c})) + (u \bmod \mathsf{wd})`$ with $`u = \lfloor p/\mathsf{c} \rfloor`$.
- $`\mathsf{un}(n, h) = \mathsf{wd}\,(\kappa \lfloor n/\mathsf{wd} \rfloor + h) + (n \bmod \mathsf{wd})`$. Coefficient $`n`$ of $`\hat{\mathbf{x}}`$ of pair $`v`$ is the value of deal 1 at $`\mathsf{un}(\mathsf{crd}(v, n))`$.
- For $`p \lt \mathsf{b}`$ with $`\lfloor p/\mathsf{c} \rfloor = 11v + t`$, $`t \lt 11`$: $`\mathsf{src}(e, p) = \mathsf{c}(129v + o + e) + (p \bmod \mathsf{c})`$, where $`o = 9t`$ for $`t \lt 5`$ and $`o = 45 + 14(t - 5)`$ otherwise.

For such $`p`$ let $`n_w = 4`$ for $`t \lt 5`$ and $`n_w = 9`$ otherwise. The weights $`\mathsf{wt}`$, $`\mathsf{wt}'`$ are those of its part, with zeros from entry $`n_w`$ on, and $`e' = e`$ for $`e \lt n_w`$ and $`e' = 0`$ otherwise.

### 7.2 The deal (round 2)

All of $`S`$ deal. The Give of round 2 holds, modulo $`P`$, the corrections of deal 0, those of deal 1 and the offsets of the full-degree masks, and modulo $`q`$ the corrections of deal 2.

**Corrections.** A deal of $`n`$ values at degree $`\mathsf{dg}`$ on a side of $`m'`$ places takes $`\lceil n/\mathsf{wd} \rceil`$ dealings. Put $`\mathsf{op} = m' - \mathsf{dg} - 1`$, and let $`\mathsf{v}_{ij}`$ be value $`\iota`$ of the stream of points on $`(i, j)`$.

1. In dealing $`\iota`$, dealer $`i`$ *corrects* $`j \ne i`$ if $`\mathsf{rank}(j, \iota) \lt \mathsf{op}`$, except the place of rank 0 if $`i`$ is in the side with $`\mathsf{rank}(i, \iota) \ge \mathsf{op}`$. The other places of the side but $`i`$ fix $`\mathsf{p}_{i,\iota}`$.
2. It lists $`\mathsf{p}_{i,\iota}(\mathsf{pt}_j) - \mathsf{v}_{ij}`$ for the corrected places, by $`j`$ and then by $`\iota`$.
3. The coordinator gives $`j`$, for each value $`\mathsf{wd}\cdot\iota + h \lt n`$ with $`\mathsf{rank}(j, \iota) \lt \mathsf{op}`$, rising, the sum of $`\mathsf{pt}_i^h`$ times the corrections. Deal 0 is given for side $`S`$, and deals 1 and 2 for side $`W`$.
4. The share of $`j`$ is $`\mathsf{pt}_j^h\,\mathsf{p}_{j,\iota}(\mathsf{pt}_j) + \sum_{i \ne j} \mathsf{pt}_i^h\,\mathsf{v}_{ij}`$, plus that sum.

**Full-degree masks** take $`n_{\rm mx} + n_{\rm un} + n_{\rm zr}`$ dealings. In dealing $`\iota`$, $`Z_{i,\iota}(\mathsf{pt}_j)`$ is value $`\iota`$ of the stream with $`\mathsf{lab} = 2`$ on $`(i, j)`$ for each other $`j \in S`$, and $`Z_{i,\iota}`$ passes through these values and through $`\mathsf{tg}_0`$ at 0. The dealer lists the offsets $`Z_{i,\iota}(\mathsf{sl}_h) - \mathsf{tg}_h`$, $`h = 1, \dots, \kappa - 1`$, by $`\iota`$. The targets are these.

- Dealing $`\mathsf{c} u + r`$ with $`r \lt \mathsf{c}`$, below $`n_{\rm mx}`$: take the $`\mathsf{c}\kappa`$ entries in which entry $`\mathsf{c} h + r'`$ is $`\mathsf{p}_{i,\mathsf{c} u + r'}(\mathsf{sl}_h)`$ of deal 0, and apply $`\mathbf{H}/256`$ to the first 256 of them. Then $`\mathsf{tg}_h`$ is entry $`\mathsf{c} h + r`$.
- Dealing $`n_{\rm mx} + \iota`$ with $`\iota \lt n_{\rm un}`$: $`\mathsf{tg}_h = \mathsf{p}_{i,\kappa \iota + h}(0)`$ of deal 1.
- All other dealings: 0.

Mask $`\mathsf{wd}\cdot\iota + h'`$ of party $`j`$ is $`\sum_i \mathsf{pt}_i^{h'} Z_{i,\iota}(\mathsf{pt}_j)`$. The coordinator keeps $`\mathsf{off}_h`$, formed from the offsets in the same way.

### 7.3 Opening and returning (rounds 3 to 11)

In round $`n = 3, \dots, 11`$ each party of $`S`$ gives value $`j`$ of the round less a full-degree mask.

| Values | Number of the mask |
|-|-|
| $`j \lt \mathsf{b}`$ in round 5 | $`\mathsf{mx}(j)`$ |
| $`j \lt \mathsf{b}`$ in round 6 | $`\mathsf{wd} \cdot n_{\rm mx} + 11\mathsf{c} \cdot \mathsf{live}(\lfloor j/11\mathsf{c} \rfloor) + (j \bmod 11\mathsf{c})`$ |
| $`j \ge 2\mathsf{G}`$ in round 11 | $`\mathsf{wd} \cdot n_{\rm mx} + 11\mathsf{c} K_c + j - 2\mathsf{G}`$ |
| all others | $`\mathsf{wd}\,(n_{\rm mx} + n_{\rm un}) + \mathsf{st}_n + j'`$, with $`j' = j - \mathsf{b}`$ in rounds 5 and 6 and $`j' = j`$ elsewhere |

The coordinator interpolates each value over $`S`$, reads the slots and adds $`\mathsf{off}_h`$, which gives $`o_{j,h}`$. It returns a vector as polynomials. Polynomial $`\iota`$ is the one of least degree with its values in the slots (for $`W`$: its value at 0) and 0 at the places of rank below $`f`$. The places of rank $`f`$ and above get its points, by $`\iota`$, and the others take 0.

| Reply to round | Returned to $`S`$ | Returned to $`W`$ |
|-|-|-|
| 3 | roots $`\varrho_n`$, then their inverses $`\bar{\varrho}_n`$, as one vector of $`2\mathsf{R}`$; the coordinator picks the sign, and no party tests it | |
| 4, 7 to 10 | $`o_j`$ | |
| 5 | the first $`\mathsf{b}`$ with $`\mathbf{H}`$ applied on each unit (rows $`\mathsf{c} u + r`$, entry $`\mathsf{c} h + r`$), then the rest | |
| 6 | $`o_j`$ for $`j \ge \mathsf{b}`$ | $`o_{p,h}`$ as polynomial $`\kappa p + h`$, $`p \lt \mathsf{b}`$ |

### 7.4 Relations

$`\mathsf{sg}(w, n)`$ is the product $`(wa_n) \cdot \bar{\varrho}_n`$. A *masked* relation subtracts the next mask of products, and its result is the mask plus the returned share.

- *Round 3* gives the squares $`a_n^2`$. On its reply each party logs, for each source, the relations $`(a_n - \varrho_n) \cdot (a_n + \varrho_n)`$ and $`\bar{\varrho}_n \cdot \varrho_n - 1`$, which are never sent.
- *Round 4,* masked. For $`j = \mathsf{b} t + p`$ with $`p \lt \mathsf{b}`$: at $`t = 0`$, $`\sum_{e \lt 9} \mathsf{sg}(\mathsf{wt}'_e/4, \mathsf{src}(e', p))`$; at $`t = 1`$, $`\sum_{e \lt 4} \mathsf{sg}(1, \mathsf{src}(n_w + e, p))`$; at $`t = 2`$, $`\mathsf{sg}(1, \mathsf{src}(n_w + 4, p))`$. The results are $`\mathsf{sm}(t, p)`$. Then $`\mathsf{sg}(1/2, 4128\mathsf{c} + x) + 1/2`$ for $`x \lt 356\mathsf{G}`$, the bits of the $`\mathsf{G}`$ groups of kits.
- *Round 5.* For $`p \lt \mathsf{b}`$, not masked: $`\sum_{e \lt 9} \mathsf{sg}(\mathsf{wt}_e/4, \mathsf{src}(e', p)) + \mathsf{sm}(0, p) \cdot \mathsf{sm}(1, p)`$. Put $`\mathsf{mixed}_p`$ to value $`\mathsf{mx}(p)`$ of deal 0 plus the returned share. Then the relations of the kits.
- *Round 6.* For $`p \lt \mathsf{b}`$ with $`\lfloor p/\mathsf{c} \rfloor = 11v + t`$, not masked: $`\mathsf{sm}(2, p) \cdot \sum_{u'} \mathbf{M}(u, u')\,\mathsf{mixed}_{\mathsf{c}\,\mathsf{pl}(u') + (p \bmod \mathsf{c})}`$. In part 1, $`u = 5v + t`$ and $`\mathsf{pl}(u') = 11\lfloor u'/5 \rfloor + (u' \bmod 5)`$. In part 2, $`u = 6v + t - 5`$ and $`\mathsf{pl}(u') = 11\lfloor u'/6 \rfloor + 5 + (u' \bmod 6)`$. A signer's share $`\mathsf{nc}_{p,h}`$ is the value of deal 1 at $`\mathsf{un}(11\mathsf{c} \cdot \mathsf{live}(v) + (p \bmod 11\mathsf{c}), h)`$ plus the returned share. Then the relations of the kits.
- *Rounds 7 to 10.* The relations of the kits.
- *Round 11,* not masked. $`2\mathsf{G}`$ bits, then 123 values for each side, by group. Put $`\mathsf{td}_{j,h} = o_{j,h}`$, plus the value of deal 1 at $`\mathsf{un}(11\mathsf{c} K_c + j - 2\mathsf{G}, h)`$ for $`j \ge 2\mathsf{G}`$.

The vector $`\mathbf{x}`$ of nonce $`a`$ is $`\mathsf{nc}`$ at $`\mathsf{crd}(a, \cdot)`$. Kit $`t`$ is slot $`t \bmod \kappa`$ of group $`\iota = \lfloor t/\kappa \rfloor`$. Its side $`s`$ has bit $`2\iota + s`$ and the 123 values from $`2\mathsf{G} + 123(2\iota + s)`$ on. A kit is *valid* if both bits are 1.

### 7.5 The circuit of a group of kits

Group $`\iota \lt \mathsf{G}`$ has 356 bits, where bit $`k`$ is result $`x = 356\iota + k`$ of the last relations of round 4. Bits 0 to 49 are the number $`U`$. Side $`s \in \lbrace 0, 1 \rbrace`$ starts at $`o_s = 50 + 153s`$. It has the number $`U'_s`$ in bits $`o_s`$ to $`o_s + 49`$, three numbers of 23 bits from $`o_s + 50`$ on, and the mask $`r`$ in the 34 bits from $`o'_s = o_s + 119`$ on. The circuit compares $`U`$ (on side 1, its complement) with $`F`$, $`U'_s`$ with $`A`$ and $`r`$ with $`P`$.

**Monomials.** For a set $`\mathcal{X}`$ of bits of a string, read as a number, $`\mathsf{mon}_\mathcal{X}`$ is the product of these bits, and $`\mathsf{mon}_0 = 1`$. The one-hot bit $`\mathsf{oh}(x)`$ is the sum of $`(-1)^{\lvert \mathcal{X} \rvert - \lvert x \rvert}\,\mathsf{mon}_\mathcal{X}`$ over the sets $`\mathcal{X}`$ that contain the bits of $`x`$. $`\mathsf{Adj}(o, n)`$ stands for the products $`\mathsf{bit}(o + 2d + 1) \cdot \mathsf{bit}(o + 2d)`$, $`d \lt n`$. $`\mathsf{Join}(\mathsf{lo}, \mathsf{hi})`$ stands for the products $`\mathsf{mon}_\mathcal{X} \cdot \mathsf{mon}_\mathcal{Y}`$ for non-empty $`\mathcal{X}`$ in $`\mathsf{lo}`$, rising in the outer loop, and non-empty $`\mathcal{Y}`$ in $`\mathsf{hi}`$, rising in the inner loop.

**Buckets and digits.** $`U`$ has the bucket of bits 42 to 49 and the digits $`k \lt 7`$ of 6 bits. $`U'_s`$ has the bucket of bits $`o_s + 46`$ to $`o_s + 49`$ and the digits $`k \lt 16`$ of 3 bits $`b_0, b_1, b_2`$, where $`b_i`$ is bit $`o_s + 3k + i`$, or 0 if $`3k + i \ge 46`$. For a table ($`F`$ with $`\mathsf{sh} = 42`$, $`A`$ with $`\mathsf{sh} = 46`$), $`\mathsf{cut}(\beta)`$ is its entry $`x`$ with $`\lfloor x/2^{\mathsf{sh}} \rfloor = \beta`$, modulo $`2^{\mathsf{sh}}`$, or 0 if there is none, and $`\mathsf{base}(\beta)`$ is the count of entries $`x`$ with $`\lfloor x/2^{\mathsf{sh}} \rfloor \gt \beta`$. For digit $`k`$, let $`\mathsf{cd}(v)`$ be the sum of $`\mathsf{oh}(\beta)`$ of the bucket over the $`\beta`$ for which digit $`k`$ of $`\mathsf{cut}(\beta')`$ is $`v`$. With $`\mathsf{oh}`$ of digit $`k`$ and $`v`$ rising,

```math
\mathsf{lt} = \sum_v \mathsf{cd}(v) \cdot \sum_{x \lt v} \mathsf{oh}(x), \qquad \mathsf{eq} = \sum_v \mathsf{cd}(v) \cdot \mathsf{oh}(v) .
```

Here $`\beta' = \beta`$, except on side 1 of $`U`$, where $`\beta' = 255 - \beta`$ and $`\mathsf{oh}(x)`$ of a digit stands for $`\mathsf{oh}(63 - x)`$.

**Relations.** "For $`s`$" runs over the sides in order. All relations of rounds 5 to 10 are masked.

| Round | Relations of a group, in order | Count |
|-|-|-|
| 5 | $`\mathsf{Adj}(42, 4)`$; for $`k \lt 7`$, $`\mathsf{Adj}(6k, 3)`$; for $`s`$: $`\mathsf{Adj}(o_s + 46, 2)`$, for $`k \lt 16`$ the products $`b_1 \cdot b_0`$, $`b_2 \cdot b_0`$, $`b_2 \cdot b_1`$, and $`\mathsf{Adj}(o'_s, 17)`$ | 159 |
| 6 | $`\mathsf{Join}`$ of pairs 0, 1 and of pairs 2, 3 of the bucket of $`U`$; for $`k`$: $`\mathsf{Join}`$ of pairs 0, 1 of digit $`k`$; for $`s`$: $`\mathsf{Join}`$ of the two pairs of the bucket, for $`k \lt 16`$ the product $`(b_1 b_0) \cdot b_2`$, step 1 of Less on $`[r \lt P]`$ (17 digits), bit 27 of $`r`$ times $`\mathsf{mon}_\mathcal{Y}`$ of pair 14 (3 products), $`\mathsf{Join}`$ of pairs 15 and 16 of $`r`$ | 187 |
| 7 | first, for $`s`$ and $`k = 15`$ down to 0, $`\mathsf{lt}`$ and $`\mathsf{eq}`$ for $`A`$ (8 products each); then $`\mathsf{Join}`$ of the low and the high four bits of the bucket of $`U`$ (225); for $`k \lt 7`$, $`\mathsf{Join}`$ of the low four bits and pair 2 (45); for $`s`$: step 2 on $`r`$, $`\mathsf{Join}`$ of bits 27 to 29 and bits 30 to 33 of $`r`$ (105) | 830 |
| 8 | first, for $`s`$ and $`k = 6`$ down to 0, $`\mathsf{lt}`$ and $`\mathsf{eq}`$ for $`F`$ (64 products each); then for $`s`$: step 1 for $`A`$, step 3 on $`r`$ | 66 |
| 9 | for $`s`$: step 1 for $`F`$, step 2 for $`A`$, step 4 on $`r`$ | 30 |
| 10 | for $`s`$: step 2 for $`F`$, step 3 for $`A`$, step 5 on $`r`$ | 14 |

With $`\mathsf{cnt}`$ the count of the round, relation $`x`$ of group $`\iota`$ has this number in the round: $`\mathsf{b} + \mathsf{cnt}\cdot\iota + x`$ in rounds 5 and 6; in round 7, $`64\iota + x`$ for $`x \lt 64`$ and else $`64\mathsf{G} + 766\iota + x - 64`$; in round 8 the same with 28 and 38 for 64 and 766; and $`\mathsf{cnt}\cdot\iota + x`$ in rounds 9 and 10.

In round 11, value $`2\iota + s`$ is $`\mathsf{lt}`$ of the comparison on $`r`$, with no product. The first value from $`2\mathsf{G} + 123(2\iota + s)`$ on has two products and a linear part, on the two segments that are left of the comparisons for $`F`$ and for $`A`$:

```math
2^{27}\mathsf{eq}^F_0 \cdot \mathsf{lt}^F_1 + (-2^{23}\mathsf{eq}^A_0) \cdot \mathsf{lt}^A_1 + 2^{27}\Bigl(\sum_\beta \mathsf{base}(\beta')\,\mathsf{oh}(\beta) + \mathsf{lt}^F_0 - 1\Bigr) - 2^{23}\Bigl(\sum_\beta \mathsf{base}(\beta)\,\mathsf{oh}(\beta) + \mathsf{lt}^A_0 - 15\Bigr) + \text{the three numbers} + r .
```

It is the value $`E + r`$ of this side, in which the terms with $`2^{27}`$ count $`\mathsf{above}(F, \cdot)`$ and those with $`2^{23}`$ count $`\mathsf{above}(A, U'_s)`$. The next 122 values are the cells: for $`j \lt 122`$ the products $`\mathsf{lv} \cdot \mathsf{oh}(j)`$, with $`\mathsf{oh}`$ of bits 27 to 33 of $`r`$, and $`0 \cdot 0`$, where $`\mathsf{lv}`$ is the sum of $`\mathsf{oh}(\beta)`$ over $`\beta' \lt 162`$.

### 7.6 Other fields and the check

Echoes go from all of $`S`$ to $`W`$. Helpers make all tests but those of echo tags.

| Round | Fields beside the Give |
|-|-|
| 2 | Word: first salt |
| 3 | Echo *dealt*; rounding; Word: second salt |
| 4 | audit |
| 7 | Sum from $`\mathcal{D}`$, with pad under the label $`4 + 7`$, of $`648K`$ values $`u'`$: for nonce $`a`$ and $`k \lt 648`$ the 11 products $`\mathsf{ev}_k(x_e) \cdot \mathsf{ev}_{-k}(\hat{s}_e)`$, less mask $`648a + k`$; Word: $`\mathbf{w}^{\rm pub}`$, whole |
| 11 | Echo *held*; Word: $`o_{j,h}`$ at $`\kappa j + h`$, of which the first $`2\mathsf{G}\kappa`$ must be bits |
| 12 | List from $`\mathcal{D}`$: $`\gamma_c`$, $`\gamma_s`$ (which must not be 0), $`\gamma_q`$ |
| 13, 15 | Sum from $`S`$, with pad over $`S`$ under the label $`4 + r`$: $`L^s_i\,\mathsf{H}_{\rm first} + L_i(\mathsf{H}_{\rm second} - \text{mask})`$, with points and masks as in section 4.3 |
| 14, 16 | Lists from $`\mathcal{D}`$: $`\gamma_c'`$, then $`\gamma_c''`$, which must not lie in $`\lbrace 1, \dots, M_2 \rbrace`$ |
| 17 | Echo *check* |
| 18 | Echo *committed*; helpers end |
| 19, 20 | section 6.3 |

Let $`n_1`$ be the count of the relations of sections 7.4 and 7.5, numbered from 1 in order, $`n_4 = 2\mathsf{R} + \mathsf{zr}_4`$ and $`L^s_i = \sum_h \gamma_s^{h+1}\,\mathsf{lag}(S, i, \mathsf{sl}_h)`$.

- *First list.* All products, with $`\gamma_c^{\mathsf{num}}`$ on the left factor. Then the pair $`(\sum \gamma_c^{\mathsf{num}}\,\mathsf{lin}', 1)`$, where $`\mathsf{lin}'`$ is the linear part, less the result if the relation is masked. Then, for $`r \lt \mathsf{c}`$, the pair $`(-\gamma_c^{n_4 + 1} \sum_{u \lt 352} \gamma_c^{\mathsf{c} u}\,\mathsf{mixed}_{\mathsf{c} u + r},\ \Upsilon_r(\mathsf{pt}_i))`$. For $`\Upsilon`$, put $`\gamma_c^r \gamma_s^{h+1}`$ at entry $`\mathsf{c} h + r`$, apply $`\mathbf{H}/256`$ to the first 256 entries, divide entry $`\mathsf{c} h + r`$ by $`\gamma_s^{h+1}`$, and interpolate over the slots.
- *Second list,* at signers. The products of value $`t`$ of $`u'`$ with $`\gamma_c^{n_1 + t + 1}`$ on the left factor. Its piece $`j`$ is the products $`242j`$ to $`242j + 241`$, then zeros.
- *Target,* at signers, with $`u'_t`$ the mask plus the Sum:

```math
\mathsf{z} = \sum_t \gamma_c^{n_1 + t + 1} u'_t + \sum_h \gamma_s^{h+1} \Bigl(\gamma_c^{n_4 + \mathsf{b} + 159\mathsf{G}} \sum_p \gamma_c^{p+1}\,\mathsf{nc}_{p,h} + \gamma_c^{n_1 - 248\mathsf{G}} \sum_j \gamma_c^{j+1}\,\mathsf{td}_{j,h}\Bigr) .
```

$`\mathsf{H}_{\rm first}`$ and $`\mathsf{H}_{\rm second}`$ are the values of the fold at hand on the two lists, and a signer's share of their weighted sum is the mask plus the Sum. Both lists fold as in section 4.3, the first with $`\mathsf{x}_0`$, $`\mathsf{y}_0`$ and the second with $`\mathsf{x}'_0`$, $`\mathsf{y}'_0`$, and give $`\mathsf{x}`$, $`\mathsf{y}`$ and $`\mathsf{x}'`$, $`\mathsf{y}'`$. The entry of *check* holds $`\mathsf{x}`$, $`\mathsf{y}`$ and $`\mathsf{Comb}`$ on $`\gamma_c`$ of deal 0 but its blind and of all values returned to $`S`$, under this blind. A signer adds $`\mathsf{x}'`$, $`\mathsf{y}'`$, the folded target $`\mathsf{z}_2`$, $`\mathsf{Comb}`$ on $`\gamma_c`$ of deal 1 but its blind and of the values returned to $`W`$, under this blind, and modulo $`q`$ $`\mathsf{Comb}`$ on $`\gamma_q`$ of $`\hat{\mathbf{y}}`$ under the blind of deal 2. The tests are $`\mathsf{Fit}(S, \bar{f})`$ on the first 24 values, $`\mathsf{Fit}(W, f)`$ on the rest, and

```math
\sum_h \gamma_s^{h+1}\,\mathsf{x}(\mathsf{sl}_h)\,\mathsf{y}(\mathsf{sl}_h) + \mathsf{x}'\mathsf{y}' = \mathsf{z}_2 .
```

## 8. The online phase

A phase runs among the signers $`W`$ of a ready batch, and $`\mathsf{pos}`$ is the position of signer $`i`$ in $`W`$, from 0. Its replies carry no list of hashes, so the transcript hash moves by $`\mathsf{th} \leftarrow C_{66}(\mathsf{th}, \text{common part}, 0)`$.

### 8.1 Items, pair values and keys

An *item* is a nonce item $`a + 32\,\mathsf{gen}`$ (nonce $`a`$ after $`\mathsf{gen}`$ reclaims) or a phase number $`1024 + p`$. Number $`p`$ owns the valid kits $`3p`$, $`3p + 1`$, $`3p + 2`$ and the uniform values from $`(10 + 60m_W)p`$ on: the late coin $`\psi`$ (10 values), then the masks $`R_e`$, $`e \lt 60m_W`$. The nonces of a request are the places $`j \lt 3`$ of a chain, and place $`j`$ has the challenges $`g = 2j + s`$ for the sides $`s \lt 2`$.

*Pair value* $`n`$ of signers $`i`$ and $`j`$ is value $`n`$ of the stream $`C_{75}(k_{ij}; \mathsf{rid}, \mathsf{lo}, \mathsf{hi}, 0)`$.

- $`\mathsf{pad}_e`$ is the pad of $`i`$ over $`W`$ on the pair values $`n = 8192p + e`$.
- $`\mathsf{key}_e`$, $`e \lt 60`$, is the sum modulo $`P`$, over $`j \ne i`$ in $`W`$, of pair value $`o_{ij} + 8192p + 7680 + e`$, with $`o_{ij} = 2^{18}`$ if $`i \lt j`$ and $`o_{ij} = 2^{19}`$ otherwise.

The key of challenge $`g`$ is $`(\mathsf{key}_{10g}, \dots, \mathsf{key}_{10g+9})`$, formed from $`\mathsf{rid}`$, $`p`$ and the pairwise keys. Keys of challenges that do not open stay secret for ever, since the encrypted shares of responses are public. In calls of $`H`$ below, the argument after $`\mathsf{enc5}(\dots)`$ is one byte.

### 8.2 Round 1

`begin` takes as `inp` the list $`I`$ of items, $`\mathsf{le}(2, \text{item})`$ each, and as `msg` the message $`M'`$, which is approved before the call (D8). It requires that the process is ready, that $`I`$ is rising and consists of one to three items below 1024 with distinct nonces and then one item $`1024 + p`$ with $`p \lt 32`$, that all items are unused, and that $`M'`$ does not start with the byte 255. The empty $`M'`$ is taken. Otherwise, and also for an odd length of `inp`, the call changes nothing and the answer is empty. On a kept failure the process ends with an empty answer.

The call marks $`I`$ as used. The $`n`$ nonces $`a_0, \dots, a_{n-1}`$ are the nonce items modulo 32. It puts $`\mu = H(H(\mathsf{pk}), M')`$, $`\mathsf{th}_1 = C_{67}`$ on the $`\mathsf{th}`$ after the reply to *loaded*, and $`\mathsf{th}_2 = C_{66}(\mathsf{th}_1, \text{11 zero bytes}, 0)`$. Message 1 is sealed as in section 3.1 among $`W`$, on $`\mathsf{th}_1`$ and with $`\mathsf{w} = 2`$ in the tags on the view and in the stream. Its text is $`\mathsf{encP}`$ of the share of $`\psi`$, then the tags of the Echo *late coin* on $`\mathsf{th}_2`$.

### 8.3 Round 2

`phase` takes as `inp` one byte $`t`$, the number of calls of `begin` accepted before that of the phase, and then the reply. Another form changes nothing.

Reply 1 is the common and the private part of the Echo *late coin* (10 values) and the seal key (48 bytes). A false seal key ends the process with an empty answer, before the tags are tested. $`\psi`$ is read from the entries as received. The *late shift* $`\mathbf{d}_j`$ comes from $`H(255, \mathsf{enc5}(\psi), j)`$: its bit $`x`$ (bit $`x \bmod 8`$ of byte $`\lfloor x/8 \rfloor`$) is coefficient $`x \bmod 256`$ of polynomial $`2 + \lfloor x/256 \rfloor`$, and all other coefficients are 0.

**PickTwo** for place $`j`$ of the chain. Put $`\mathsf{rd}(w) = \lfloor (2^{15} w + q)/2q \rfloor \bmod 2^{14}`$ and $`\tilde{\mathbf{w}} = \mathsf{rd}((\mathbf{w}_{a_j} + \mathbf{A}\mathbf{d}_j) \bmod q)`$, and let $`\mathbf{a}_0`$, $`\mathbf{a}_1`$ be the first columns of $`\mathbf{A}`$.

1. For $`k \lt 8192`$ put $`\mathbf{p}_k = \tilde{\mathbf{w}} + \mathsf{rd}(X^{k \bmod 512}\mathbf{a}_0) + \mathsf{rd}(X^{\lfloor k/512 \rfloor}\mathbf{a}_1) \bmod 2^{14}`$, with the score $`\sum \max(0, \lvert x \bmod^{\pm} 1024 \rvert - 390)^2`$ over its entries $`x`$.
2. For each of the 32 best by score and then by $`k`$, put $`\mathbf{w}_1 = \lfloor ((\mathbf{p}_k + 512) \bmod 2^{14})/1024 \rfloor`$, let $`\tilde{c}`$ be the first 48 bytes of $`H(\mu, \mathsf{w1Encode}(\mathbf{w}_1))`$, and put $`c = \mathsf{SampleInBall}(\tilde{c})`$.
3. If two of the 32 strings $`\mathbf{w}_1`$ are equal, there is no pair.
4. Keep, in order, the $`c`$ with 49 nonzero coefficients and $`\sum_{l=1}^{127} (cc^\ast)_l^2 \le 1450`$.
5. Go through them, and for each $`c`$ take the first earlier $`c'`$ for which $`y = (c' + c)(c' + c)^\ast`$ and $`z = 13984475 - 114679\,y_0`$ satisfy $`z \ge 0`$ and $`4 \cdot 1045557020 \sum_{l=1}^{127} y_l^2 \le z^2`$. The first hit gives $`(c_{2j}, c_{2j+1}) = (c', c)`$.

If a place of the chain has no pair, the phase ends with an empty answer and reclaims no item.

Message 2, on the transcript hash $`\mathsf{th}_3`$ after reply 1, is the Echo *test values*, whose name lists the $`2n`$ challenges, of the shares of

```math
v_g = E + r - \langle c, u \rangle - (cc^\ast)_0 \Gamma_0 - 2\sum_{k=1}^{127} (cc^\ast)_k \Gamma_k, \qquad c = c_g, \quad g = 2j + s \lt 2n .
```

Here $`u = \mathsf{Back}(u') + \sum_e x_e \tilde{s}_e^\ast`$ belongs to nonce $`a_j`$, and $`E + r`$ is the first value of side $`s`$ of the valid kit $`3p + j`$. The other kits of $`p`$ are never used.

### 8.4 Round 3

Reply 2 is the common and the private part of the Echo *test values* ($`2n`$ values), with no seal key. Put $`W_{\rm lo} = 2657569003`$ and $`W_{\rm hi} = 9000416779`$. $`B_g`$ is the sum of the cells $`k \lt 122`$ (values $`1 + k`$) of the side of $`g`$ with $`W_{\rm lo} \le \mathsf{dn} \le \mathsf{up} \lt W_{\rm hi}`$, where $`\mathsf{up} = (v_g - 2^{27}k) \bmod P`$ and $`\mathsf{dn} = (v_g - \min(2^{27}(k + 1), P) + 1) \bmod P`$, and $`B_g = 0`$ for $`g \ge 2n`$. The verdict of place $`j`$ is $`b_j = B_{2j} - B_{2j+1}`$. Put

```math
\nu_{2j} = 1 - b_j + \sigma_j, \qquad \nu_{2j+1} = 1 + b_j + \sigma_j, \qquad \sigma_j = \sum_{j' \lt j} 3^{j'+1} b_{j'} .
```

Message 3 has two parts.

1. $`\mathsf{encP}`$ of the $`60m_W`$ values $`\mathsf{lag}(W, i, 0)\,R_e\,\nu_{\lfloor (e \bmod 60)/10 \rfloor} + \mathsf{pad}_e`$, plus $`\mathsf{key}_{e \bmod 60}`$ if $`\lfloor e/60 \rfloor = \mathsf{pos}`$.
2. For each $`g \lt 2n`$ with $`(\mathsf{pos} + (m_W - 1)(6p + g)(f + 1)) \bmod m_W \le f`$, rising, the encrypted share of the response: 32 zero bytes and $`\mathsf{encQ}`$ of the first 1,280 values of $`\hat{\mathbf{y}}_{a_j} + c_g\mathbf{s}_1`$, on the own shares modulo $`q`$, XORed with $`H(254, \mathsf{enc5}(\text{key of } g), 0), \dots, H(254, \mathsf{enc5}(\text{key of } g), 60)`$, cut to 3,872 bytes.

### 8.5 Failures

Both Echoes test Own, the tags (with the complaint $`[j]`$) and $`\mathsf{Fit}(W, f)`$. A failed test in `phase`, or a kept failure, which gives no $`[j]`$, ends the process. There is one exception: where $`\mathsf{Fit}`$ passes and a place of the chain has no pair, a failure without $`[j]`$, a false seal key too, is kept for the process. It is revealed only where a message is due, by a missing $`[j]`$, or at a call of `free` that tests a key.

### 8.6 Reclaim

`free` takes as `inp` the byte $`t`$, a byte $`g`$ and $`\mathsf{encP}(x)`$ for 10 values, always a valid encoding of 45 bytes, and else nothing changes. Its answer is empty. If $`g \ge 2n`$, the phase ends, at any step, and reclaims no item. Otherwise, before message 3 the call changes nothing and tests no key. After message 3, if no failure is kept and all of $`x`$ is the own key of challenge $`g`$ of this $`p`$, the items $`a + 32(\mathsf{gen} + 1) \lt 1024`$ of the places of the chain after $`\lfloor g/2 \rfloor`$ turn unused, if they were never used, and the phase ends. Else the process ends, which is revealed at once. No other item turns unused.

### 8.7 State and erasure

Phases interleave. Each keeps its own $`I`$, $`\mu`$, $`\mathsf{th}`$, seal key, own entries, challenges, step and mark of the end, of which the seal key and the share of $`\psi`$ are secret. It reads $`p`$ and the $`a_j`$ from its $`I`$ (the byte $`t`$ only finds the phase), and leaves the $`\mathsf{th}`$ of the batch as it is. A phase erases, once message 3 is formed or at its end, the late coin, the masks $`R_e`$ and the kits of its $`n`$ places, and at its end those of its nonces that are not reclaimed. Each reply is taken once and in order. `phase` after message 3, and `phase` or `free` on a phase that has ended or was never begun, change nothing. These tests precede all erasure, and the mark of the end outlasts it.

### 8.8 The coordinator in a phase

The coordinator opens the messages 1 with the tags on the view, and adds the first parts of the messages 3. Entries $`60l + 10g`$ to $`60l + 10g + 9`$ of the sum are the key of the signer at position $`l`$ of $`W`$ for the challenge $`g`$ with $`\nu_g = 0`$, at which the encrypted shares of $`f + 1`$ signers open to strings that start with zeros. With the offset number $`k`$, $`\mathbf{w}_1`$ and $`c`$ of this challenge, $`\mathbf{z}`$ is the centred sum of the interpolation of these shares at 0, the first part of $`\bar{\mathbf{y}}^{\rm rnd} + \mathsf{Round}(\mathbf{x} - \hat{\mathbf{x}}, 0)`$, $`\mathbf{d}_j`$ and $`(X^{k \bmod 512}, X^{\lfloor k/512 \rfloor}, 0, 0, 0)`$. The hint is $`\mathbf{h} = [\mathsf{HighBits}(\mathbf{A}\mathbf{z} - c\mathbf{t}_1 2^{13}) \ne \mathbf{w}_1]`$. The coordinator outputs the signature if $`\mathbf{h}`$ has at most 55 ones, $`\lvert z \rvert \lt 2^{19} - 196`$ for each coefficient and Verify accepts.

Before its next request it sends `free` to each signer, with this $`g`$ and the signer's key, or with $`g = 6`$ if no challenge has all its encrypted shares open. Any signer can add a false term to the sum of another, so an encrypted share that stays shut names nobody.

## 9. Resharing, and the coordinator in runs

### 9.1 Resharing (7 rounds)

Write $`\mathbf{k}`$ for the stored vector, $`(\mathbf{s}, \Gamma)`$ modulo $`P`$ or $`\mathbf{s}_1`$ modulo $`q`$, and $`f'`$ for the degree of the new committee. All of $`S`$ deal in round 2 as in section 4.1, with $`\mathsf{wd} = m - f`$. The working deal goes to $`S`$ at degree $`f`$ and holds a coin $`\gamma`$ and a blind $`\hat{b}`$, in $`\mathbb{E}'`$ (32 values) and in $`\mathbb{E}'_q`$ (64 values). The output deal goes to $`S'`$ at degree $`f'`$ and holds a mask $`\hat{\mathbf{k}}`$ and a blind $`\hat{b}'`$ (2,960 values modulo $`P`$ and 1,312 modulo $`q`$).

| Round | Message |
|-|-|
| 3 | Echo *dealt*, from all to all |
| 4 | Sum from $`S`$: $`L_i(\mathbf{k}, \hat{b})`$ less $`\mathsf{pt}_i^h\,\mathsf{p}_{i,\iota}(0)`$ of the output deal at value $`\mathsf{wd}\cdot\iota + h`$, with late pads over $`S`$; the reply gives $`(\mathbf{e}, e_b)`$ |
| 5 | Echo *coin* of $`\gamma`$ from $`S`$ to all, with $`\mathsf{Fit}(S, f)`$ |
| 6 | Echo *rows* to $`S'`$: $`\mathsf{Comb}(\gamma, \hat{b}; \mathbf{k})`$ from $`S`$ and $`\mathsf{Comb}(\gamma, \hat{b}'; \hat{\mathbf{k}})`$ from $`S'`$ |
| 7 | Echo *stored* among $`S'`$ |

The tests on the reply to round 6 are $`\mathsf{Fit}(S, f)`$, $`\mathsf{Fit}(S', f')`$ and that the old value less the new one is $`\mathsf{Comb}(\gamma, e_b; \mathbf{e})`$. The processes of old parties end with message 6, and their stored shares stay until D9 lets them go. New parties store $`\hat{\mathbf{k}} + \mathbf{e}`$ under the name $`\mathsf{th}`$, beside earlier stored shares (D3), and send message 7. They report once its reply has passed, and never from the stored share alone.

### 9.2 Replies and audit

The coordinator opens a round with the tags on the view: the seal key of $`i`$ is the XOR of the tags for $`i`$, and 48 zero bytes must come out. It adds Sums, copies entries, and hands on pieces, symbols and tags. It forms each list of hashes from the private parts. For a place that gets no reply, the entry is the hash of its seal key and of empty parts, which are 24 zero bytes. $`\bar{\mathbf{y}}^{\rm rnd}`$ is the sum of the Tells of $`\mathcal{D}`$ in round 3.

The audit passes if the seeds meet their hashes, the Tells of round 4 pass $`\mathsf{Fit}(W, f)`$, and for each row $`\mathbf{v}`$, with $`\phi`$ and $`\phi'`$ its values modulo $`P`$ and $`q`$, the number $`x = P(\langle \mathbf{v}, \bar{\mathbf{y}}^{\rm rnd} \rangle + \phi') - q\phi - \langle \mathbf{v}, \text{sum of dithers} \rangle`$, centred modulo $`Pq`$, has

```math
500\,x^2 \le 8027 \cdot 2816 \cdot K_a\,(2f + 1)\,P^2 .
```

A failed key generation starts again with new coins and approvals (D2). After round 27 stored shares may stand (D9).

### 9.3 Identification in batches

Identification is modelled on sections 9, 10 and 15 of [majority Moulin's specification](../../../specs/moulin-majority.md#9-identification). Findings convince the coordinator alone, and hold only if it has the true public part of the stored share and no store was cloned or rolled back. A place stands for the party or its link.

Before a reply the coordinator makes the public tests (roots, audit, bits, coins, last lists). If one fails up to round 17, it sends `close` in place of the reply.

- *Immediate findings.* Silence (also an empty answer in a round, to `close` or to `handed`), a complaint, which makes a dispute pair, and a false form or seed are findings at once and end the search. A sealed text is read only where its zero bytes come out. Silence proves no fault, and false lengths of more than $`f`$ texts read in a round give no finding.
- *After round 20.* Of the answers to the reply to *loaded*, $`[j]`$ for another signer $`j`$ names a pair, an empty one names nothing, and any other names its place.
- *Zero bytes that fail* lead to `handed`, or to the hashes $`C_{83}`$ of a last message or disclosure. On these hashes a miss names the pair. With no miss, the place whose zero bytes fail is named.
- *Disclosures that open.* Seeds and run keys are tested against their hashes. Then, each only while nothing is found, the two ends of each pair are compared, where a difference names the pair, and the steps of each place are replayed on its secrets and replies. The places whose text without tags differs first are cheaters. No text before *load* reads the share.
- *Loading the key.* The shares of *load* name a place only if it misses a polynomial of degree at most $`f`$ through $`2f + 1`$ of them, and the symbols of *loaded* are compared with those of the values of *load*.

The next set leaves out cheaters, each party in more than $`f`$ distinct pairs, a cover of the pairs and, while $`\max(T, 2f + 3)`$ parties stay, silent parties and both ends of disjoint pairs. Key runs and phases are not judged, since there an empty answer or a missing report may be that of a victim.

## 10. ML-DSA-44

The programs of [chained-44](../../chained-44) follow sections 1 to 9 with the values below, and their Lean text ([Enc](../../chained-44/lean/Moulin/Enc.lean), [Spec](../../chained-44/lean/Moulin/Spec.lean), [Wire](../../chained-44/lean/Moulin/Wire.lean), [Fits](../../chained-44/lean/Moulin/Fits.lean)) takes precedence in the same way. $`\mathbf{A}`$ is 4 by 4, and a vector has 8 polynomials, 4 in its first part. SampleInBall has $`\tau = 39`$ and takes $`\tilde{c}`$ of 32 bytes, and no party calls $`H`$ on 32 bytes outside SampleInBall. All values that are not listed are equal.

**Sections 1 and 2.**

| Value | ML-DSA-65 | ML-DSA-44 |
|-|-|-|
| lift $`\Lambda`$ | 486 for $`n \lt 1280`$, else 108 | 108 for $`n \lt 1024`$, else 54 |
| customization string | `pair ML-DSA-65 v1` | `pair ML-DSA-44 v1` |
| block of Gaussian draw $`k`$ | $`11k + \lfloor n/256 \rfloor`$ | $`8k + \lfloor n/256 \rfloor`$ |
| kind in the task: key generation, batch, resharing | 7, 8, 9 | 15, 16, 17 |
| kind in the draw: key generation, resharing, batch | 7, 9, 10 | 15, 17, 18 |
| stored share: public, secret bytes | 6,636; 25,280 | 4,460; 21,056 |
| share: values modulo $`P`$, modulo $`q`$ | 2,944; 1,280 | 2,176; 1,024 |

New kind bytes for a changed program (section 1.4) lie above 18 and are used by no other program (Moulin on a quorum has 52 to 59).

**Section 5.** The key is drawn from triples of bits. Triple $`j \lt 3550`$ has the bits $`b_{3j}`$, $`b_{3j+1}`$ and $`b_{3j+2}`$. Round 4 opens $`b_{3j+2} \cdot (b_{3j} + b_{3j+1})`$ for $`j \lt 3550`$, with no mask. Each value must be 0, 1 or 2, at least 2,048 of them must be 0, and $`\mathsf{gd}(n)`$ is the $`n`$-th triple with 0. Round 5 takes $`s_i = b_{3j} + 2b_{3j+1} + 4b_{3j+2} - 2`$ for $`j = \mathsf{gd}(i)`$, $`i \lt 2048`$.

| Value | ML-DSA-65 | ML-DSA-44 |
|-|-|-|
| $`n_{\rm src}`$; $`n_P`$, of which masks; $`n_q`$ | 18,728; 3,204, 3,143; 2,865 | 13,778; 2,436, 2,375; 2,097 |
| $`M`$; $`M_2`$ | 40,925; 43 | 30,425; 32 |
| first bit of candidate $`c`$ | $`15600 + 34c`$ | $`10650 + 34c`$ |
| length of the Sum in rounds 3, 4, 5 | 18,728; 9,364; 4,938 | 13,778; 5,114; 4,170 |
| products for $`\Gamma`$; scales $`g_e`$ | 11; 2 for $`e \lt 5`$, else 9 | 8; 9 for $`e \lt 4`$, else 18 |
| products for $`\Gamma'`$ | 5, $`e \lt 5`$ | 4, $`e \lt 4`$ |
| $`\mathsf{cap}_0`$; $`\mathsf{cap}_1`$ to $`\mathsf{cap}_{70}`$ | 114,679; 1,045,557,020 | 58,086; 301,269,196 |
| $`\mathsf{cap}_{71}`$; $`\mathsf{cap}_{72}`$ | 9,204; 11,500,000 | 2,224; 848,000 |
| length of $`\hat{\mathbf{s}}`$ and of a row $`\mathbf{v}_l`$, and 2,816 wherever it stands in rounds 24 to 27 | 2,816 | 2,048 |
| wide masks $`\mathsf{wm}_n`$ | $`n \lt 2865`$ | $`n \lt 2097`$ |
| values in the Spread *image* | 1,536 | 1,024 |
| values of $`\mathbf{s}_1`$ | 1,280 | 1,024 |

**Section 6.** Part 1 is the polynomials 0 to 3 of a nonce, and part 2 the polynomials 4 to 7. Each part has 128 units, and $`\mathbf{M}(u, u')`$ is $`-1`$ to the power of the number of ones in $`u \wedge u'`$. The weights are

```text
part 1  wt   = (-2888, -2838, -552, -2030, -1452, -1718, 322)
        wt'  = (-683, -459, 662, -54, -146, -94, -614)
part 2  wt   = (2198, 3044, -2926, 1730, -1294, -1778, 2698, 184, 1560)
        wt'  = (280, -1528, -102, 394, 1305, -392, 688, -941, 436)
```

The cut points are the lists of `row44p` in [Rows44p](../../chained-44/lean/Model/Lighter/Rows44p.lean).

| Value | ML-DSA-65 | ML-DSA-44 |
|-|-|-|
| entries of $`F`$; $`F_0`$ | 44; $`162 \cdot 2^{42}`$ | 27; $`150 \cdot 2^{42} = 659706976665600`$ |
| last entry of $`F`$ | $`F_{43} = 192252687008565`$ | $`F_{26} = 253634751988491`$ |
| $`A_0`$; $`A_{14}`$ | 71378065018238; 1056531555180323 | 71587957833963; 1056737372377867 |
| factor in $`\mathsf{sq}`$ | 4405800960 | $`10951958528/3`$, an exact fraction |
| $`(\alpha, 2g)`$ in parts 1 and 2 | $`(9/2, 4)`$, $`(1/4, 18)`$ | $`(1, 18)`$, $`(1/4, 36)`$ |
| bytes of a row of the audit | $`352K_a`$ | $`256K_a`$ |
| bit $`n`$ of a row multiplies | value $`n \bmod 2816`$ of pair $`\lfloor n/2816 \rfloor`$ | value $`n \bmod 2048`$ of pair $`\lfloor n/2048 \rfloor`$ |

**Section 7.**

| Value | ML-DSA-65 | ML-DSA-44 |
|-|-|-|
| $`\mathsf{b}`$; $`\mathsf{R}`$ | $`352\mathsf{c}`$; $`4128\mathsf{c} + 356\mathsf{G}`$ | $`256\mathsf{c}`$; $`3328\mathsf{c} + 356\mathsf{G}`$ |
| $`n_{\rm mx}`$ | $`\mathsf{c}\lceil 352/\mathsf{wd} \rceil`$ | $`\mathsf{c}\lceil 256/\mathsf{wd} \rceil`$ |
| $`n_{\rm un}`$ | $`\lceil (440\mathsf{c} + 246\mathsf{G})/\mathsf{wd} \rceil`$ | $`\lceil (320\mathsf{c} + 246\mathsf{G})/\mathsf{wd} \rceil`$ |
| $`M`$ | $`\max(17057\mathsf{c} + 5058\mathsf{G} + 1,\ 235224)`$ | $`\max(13057\mathsf{c} + 5058\mathsf{G} + 1,\ 171072)`$ |
| values of $`\hat{\mathbf{s}}`$ in deal 1 | 2,816 | 2,048 |
| $`11v`$ in $`\mathsf{crd}`$ and in $`\lfloor p/\mathsf{c} \rfloor = 11v + t`$; $`11\mathsf{c}`$ in masks and in $`\mathsf{un}(\dots)`$ | $`11v`$; $`11\mathsf{c}`$ | $`8v`$, with $`t \lt 8`$; $`8\mathsf{c}`$ |
| $`\mathsf{src}(e, p)`$ | $`\mathsf{c}(129v + o + e) + (p \bmod \mathsf{c})`$ | $`\mathsf{c}(104v + o + e) + (p \bmod \mathsf{c})`$ |
| $`o`$ | $`9t`$ for $`t \lt 5`$, else $`45 + 14(t - 5)`$ | $`12t`$ for $`t \lt 4`$, else $`48 + 14(t - 4)`$ |
| $`n_w`$ | 4 for $`t \lt 5`$, else 9 | 7 for $`t \lt 4`$, else 9 |
| first source of the bits of kits | $`4128\mathsf{c}`$ | $`3328\mathsf{c}`$ |
| $`u`$ in round 6, parts 1 and 2 | $`5v + t`$, $`6v + t - 5`$ | $`4v + t`$, $`4v + t - 4`$ |
| $`\mathsf{pl}(u')`$, part 1 | $`11\lfloor u'/5 \rfloor + (u' \bmod 5)`$ | $`8\lfloor u'/4 \rfloor + (u' \bmod 4)`$ |
| $`\mathsf{pl}(u')`$, part 2 | $`11\lfloor u'/6 \rfloor + 5 + (u' \bmod 6)`$ | $`8\lfloor u'/4 \rfloor + 4 + (u' \bmod 4)`$ |
| $`\mathsf{lv}`$ sums over | $`\beta' \lt 162`$ | $`\beta' \lt 150`$ |
| products of a value of $`u'`$ | 11 | 8 |
| units in the last pairs of the first list | $`u \lt 352`$ | $`u \lt 256`$ |
| piece $`j`$ of the second list | products $`242j`$ to $`242j + 241`$ | products $`176j`$ to $`176j + 175`$ |

**Sections 8 and 9.**

| Value | ML-DSA-65 | ML-DSA-44 |
|-|-|-|
| $`\mathsf{rd}(w)`$ | $`\lfloor (2^{15} w + q)/2q \rfloor \bmod 2^{14}`$ | $`\lfloor (90112w + q)/2q \rfloor \bmod 45056`$ |
| modulus of $`\mathbf{p}_k`$ and of $`\mathbf{p}_k + 512`$ | $`2^{14}`$ | 45,056 |
| margin in the score | 390 | 331 |
| bytes of $`\tilde{c}`$ | 48 | 32, with six bits for each entry of $`\mathbf{w}_1`$ |
| nonzero coefficients of $`c`$; bound in step 4 | 49; 1,450 | 39; 930 |
| $`z`$ in step 5 | $`13984475 - 114679\,y_0`$ | $`5744075 - 58086\,y_0`$ |
| factor in step 5 | $`4 \cdot 1045557020`$ | $`4 \cdot 301269196`$ |
| $`W_{\rm lo}`$; $`W_{\rm hi}`$ | 2657569003; 9000416779 | 1546657819; 5496951294 |
| encrypted share: values; last counter of $`H`$; bytes | 1,280; 60; 3,872 | 1,024; 48; 3,104 |
| offset | $`(X^{k \bmod 512}, X^{\lfloor k/512 \rfloor}, 0, 0, 0)`$ | $`(X^{k \bmod 512}, X^{\lfloor k/512 \rfloor}, 0, 0)`$ |
| ones in the hint; bound on $`\lvert z \rvert`$ | 55; $`2^{19} - 196`$ | 80; $`2^{17} - 78`$ |
| output deal of a resharing: values modulo $`P`$, modulo $`q`$ | 2,960; 1,312 | 2,192; 1,056 |
| factor in the bound of the audit | 2,816 | 2,048 |

## 11. The second program in Python

The folder [ref](ref) holds a second program for comparing answers in tests. It follows this file and, where this file is open, the Lean text. [moulin.py](ref/moulin.py) gives the answers of a party and the replies of a coordinator. It must not serve as a party: it has no store, no wipe, no test of room and no kept verdict, and it does not run in constant time (D10). Where it differs from this file, this file takes precedence.

| File | Content |
|-|-|
| [moulin.py](ref/moulin.py) | sections 1 to 9, but for identification |
| [coin.py](ref/coin.py) | the circuit of section 7.5, in its order, with the cut points of `row65p` |
| [num.py](ref/num.py), [mldsa.py](ref/mldsa.py), [mlkem.py](ref/mlkem.py), [kem.py](ref/kem.py) | arithmetic and samplers, and the parts of FIPS 204 and FIPS 203 that are used |
| [stock.py](ref/stock.py), [Verify.java](ref/Verify.java) | two stock verifiers, Python's cryptography and Bouncy Castle; `BC_JAR` names the jar |
| [selftest.py](ref/selftest.py) | key generation, batches at $`\kappa = 2, 3, 4, 5, 7`$, phases, resharing, faults and shifted values; `TRACES` names the folder for traces |
| [hints.py](ref/hints.py) | the share of responses with too many hints and of nonces without a pair, computed in the clear |

[The same program at ML-DSA-44](../../chained-44/moulin/ref) has the values of section 10, with the constants of the layer in [row.py](../../chained-44/moulin/ref/row.py) and a count of hints by offsets and margin in [margins.py](../../chained-44/moulin/ref/margins.py). It takes the same numbers as the program of that folder, so it is no independent reading of them. Results are in the tests' READMEs ([ML-DSA-65](tests/README.md), [ML-DSA-44](../../chained-44/moulin/tests/README.md)).
