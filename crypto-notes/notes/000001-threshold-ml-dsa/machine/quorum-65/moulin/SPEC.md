# Moulin on a quorum: bytes and calls

The byte formats and the steps of each call of the program for Moulin on a quorum, threshold ML-DSA with an honest majority, are given here. A committee has $`N`$ parties, a degree $`f \ge 1`$, a threshold $`T`$ of approvals and an overlap $`n_\cap`$. Setting $`N_0 = \max(T, 2f + 1)`$, the sizes obey $`N_0 \le N \le 128`$, $`f \lt T`$ and $`f \lt n_\cap \le N_0`$. The program handles key generation; packed batches of 32 nonces on the lighter layer among at least $`N_0`$ holders; three-round online phases with two challenges per nonce, where any quorum of the holders answers and any $`T`$ approve; disputes on tags; and resharing. Parties communicate solely with an untrusted coordinator, which replies to every round. All numbers in the text refer to ML-DSA-65. Every value that differs in [the program for ML-DSA-87](../../quorum-87/README.md) is listed in [Section 11](#11-values-at-ml-dsa-87).

[The specification](../../../specs/moulin-quorum.md) describes the protocol, and [the lighter layer](../../../specs/moulin-lighter-layer.md) its distributions and public algorithms. Where bytes and the steps of a call are concerned, this page overrides the specification, and the Lean text in turn overrides this page. The protocol is adapted from [majority Moulin](../../../specs/moulin-majority.md), its [signing layer](../../../specs/moulin-signing.md), [bytes](../../../specs/moulin-majority-bytes.md) and [packed form](../../../specs/moulin-packed.md), and from sections 1 and 5 of [helped Moulin](../../../specs/moulin-helped.md). Because every step is stated either here or in the `machine/` files named here, no step is to be taken from a page under `specs/`. The ideas are credited on [the idea page](../../../ideas/test-hidden/moulin-quorum.md#credit), and the check by columns on [the proof page](../../../proofs/moulin-quorum.md).

| Part | Lean text |
|-|-|
| encodings and inputs of the oracle | [Moulin/Enc](../lean/Moulin/Enc.lean) |
| a process, step by step | [Moulin/Spec](../lean/Moulin/Spec.lean) |
| replies, tasks, stored shares and calls as bytes | [Moulin/Wire](../lean/Moulin/Wire.lean) |
| disputes (Section 9) | [Moulin/Hear](../../shared/quorum/lean/Moulin/Hear.lean), [Model/RO/Hear](../../shared/quorum/lean/Model/RO/Hear.lean) |
| values of Section 8 | `keyO`, `partAt`, `TermOk`, `shut` and `form` in [Model/Vault](../lean/Model/Vault.lean); pair values in [Model/Run](../lean/Model/Run.lean); items in [Model/Ctrl](../lean/Model/Ctrl.lean); sets and counted openings in [Model/RO/RParty](../lean/Model/RO/RParty.lean) |
| the checks | [Model/Grid](../../shared/quorum/lean/Model/Grid.lean), [Model/Model](../../shared/quorum/lean/Model/Model.lean), [Model/Pre](../lean/Model/Pre.lean), [Model/Batch/Index](../lean/Model/Batch/Index.lean), [Model/Batch/PackedCheck](../../shared/quorum/lean/Model/Batch/PackedCheck.lean) |

Rules D1 through D13 of [RULES.md](../RULES.md), which follow the numbering of [section 12 of the specification](../../../specs/moulin-quorum.md#12-duties), are binding on the calling program, its machine, the operator, the application and the users of $`\mathsf{pk}`$. Each secret (Section 2) serves one party and one program, and is erased together with that party's last stored share (D1, D9). Combined with the recorded transcript, a party's secret, stored share or store reveals all of that party's rounding noise. The `hear` entry in Section 9 is part of both the program and its theorems. The [calling program](caller) never invokes it, and the coordinator deals with pairs of parties in dispute without it.

## 1. Notation

### 1.1 Places, encodings and fields

The moduli are $`q = 8380417`$ and $`P = 1944q + 1 = 16291530649`$. A *place* is the byte that names a party in a run: party $`i`$ (counted from 0) of the old or only committee has place $`i`$, and party $`i`$ of the new committee of a resharing has place $`128 + i`$. The point of place $`j`$ is $`\mathsf{pt}_j = (j \bmod 128) + 1`$. Rising means strictly rising. A comma between byte strings means concatenation, and a quotient of indices, as in $`n / 256`$, is rounded down.

| Encoding | Definition |
|-|-|
| $`\mathsf{le}(n, x)`$ | $`x`$ in $`n`$ bytes, low byte first |
| $`\mathsf{encP}`$ | values modulo $`P`$ in pairs, $`\mathsf{le}(9, a + 2^{34} b)`$, and a last odd value as $`\mathsf{le}(5, a)`$ |
| $`\mathsf{encQ}`$ | values modulo $`q`$, $`\mathsf{le}(3, a)`$ each |
| $`\mathsf{body}(v)`$ | for a vector $`v = (v_P, v_q)`$ with a part for each modulus: $`\mathsf{encP}(v_P), \mathsf{encQ}(v_q)`$ |
| $`\mathsf{encV}(v)`$ | $`\mathsf{le}(4, \lvert v_P \rvert), \mathsf{le}(4, \lvert v_q \rvert), \mathsf{body}(v)`$ |
| $`\mathsf{encE}(e)`$ | for entries by place: $`\mathsf{le}(2, \text{count})`$, then $`j, \mathsf{encV}(e_j)`$ for each place $`j`$ with a non-empty entry, rising |

Readers refuse values at or above the modulus, and any string that is not the encoding of what they read.

$`\mathsf{lag}(G, i, x)`$ is the Lagrange weight at $`x`$ of place $`i`$ in the list $`G`$. For the set $`\mathcal{D}`$ of Section 2, $`L_i = \mathsf{lag}(\mathcal{D}, i, 0)`$ if $`i \in \mathcal{D}`$ and 0 otherwise, modulo $`P`$ or $`q`$. The fields of the checks are $`\mathbb{E} = \mathbb{F}_P[Z]/(Z^{12} - 17)`$ and $`\mathbb{E}_q = \mathbb{F}_q[Z]/(Z^{32} - 5)`$, and $`\mathbb{E}'`$ and $`\mathbb{E}'_q`$ have the degrees 16 and 32 with the same constants. An element is the list of its coefficients, constant first, and a product of two elements is the product in the field, never by coefficient. For a coin $`\gamma`$ and a blind $`\hat{a}`$,

```math
\mathsf{Comb}(\gamma, \hat{a}; a_0, \dots, a_{n-1}) = \hat{a} + \sum_{k \lt n} \gamma^{k+1} a_k .
```

The test $`\mathsf{Fit}(G, d)`$ holds if, at each position, the listed values over $`G`$ lie on a polynomial of degree at most $`d`$. Its value is this polynomial at 0.

### 1.2 Functions of ML-DSA and products of polynomials

$`H`$ is SHAKE256 with 64 bytes of output. $`\mathbf{A} = \mathsf{ExpandA}(\rho)`$ reads the first 1,008 bytes of each stream and SampleInBall the first 256 bytes of its stream, and in both the coefficients that are not filled stay 0. Put $`\bar{\mathbf{A}}\mathbf{v} = \mathbf{A}\mathbf{v}_1 + \mathbf{v}_2`$. All else is as in FIPS 204. A vector shaped like $`\mathbf{s}`$ has 11 polynomials (2,816 coefficients), the first 5 (1,280 coefficients) in part 1.

Let $`\zeta = 17^{(P-1)/1944} = 16190263251`$. Its cube $`\zeta^3 = 14924693152`$ has order 648. For a polynomial $`a`$ modulo $`P`$ put $`\check{a}_k = a(\zeta^{3k})`$, with $`k`$ taken modulo 648. For 648 values $`\mathsf{val}_k`$, $`\mathsf{Back}(\mathsf{val})`$ is the polynomial with the coefficients $`\lambda_m - \lambda_{m+392}`$, $`m \lt 256`$, where $`\lambda_m = 648^{-1} \sum_k \mathsf{val}_k \zeta^{-3km}`$. $`\mathsf{Back}`$ of the values $`\check{a}_k \check{b}_{-k}`$ is $`ab^\ast`$ modulo $`X^{256} + 1`$, with $`b^\ast = b(X^{-1})`$.

The lift $`\Lambda`$ is 486 for coefficients $`n \lt 1280`$ and 108 for the others. $`\mathsf{cen}(x)`$ is the value of $`x`$ modulo $`P`$ in $`(-P/2, P/2)`$. Rounding with a dither $`\mathsf{dt}`$ is

```math
\mathsf{Round}(X, \mathsf{dt}) = \Bigl\lfloor \frac{2\bigl(q\,(\Lambda X \bmod P) + \mathsf{dt}\bigr) + P}{2P} \Bigr\rfloor \bmod q .
```

### 1.3 The oracle

Block $`b`$ of a call $`\mathsf{C}_{\mathsf{label}}(\mathsf{key}; \mathsf{rest})`$ is 4,096 bytes of cSHAKE256, with an empty function name and the customization string `pair ML-DSA-65 v1`, on the input $`\mathsf{label}, \mathsf{le}(2, b), \mathsf{key}, \mathsf{rest}`$. The label is one byte. The *stream* of a call is its blocks 0, 1, … in order, and a short output is the first bytes of the stream. A call with no key is written $`\mathsf{C}_{\mathsf{label}}(\mathsf{rest})`$.

*Values.* A chunk of 64 bytes, read as a number $`x`$, gives 8 digits $`\lfloor (x P^k \bmod 2^{512}) P / 2^{512} \rfloor`$, $`k \lt 8`$, so value $`n`$ modulo $`P`$ is digit $`n \bmod 8`$ of chunk $`\lfloor n/8 \rfloor`$. Modulo $`q`$ a chunk gives 16 digits in base $`q`$.

*Gaussian draws.* Draw $`k`$ of coefficient $`n`$ is the number $`x`$ in the 16 bytes from $`16(n \bmod 256)`$ on of block $`11k + \lfloor n/256 \rfloor`$. $`\mathsf{Gauss}(x)`$ is the count of $`k \in \lbrace 1, \dots, 155 \rbrace`$ with $`\mathsf{tail}_k \gt \lfloor x/2 \rfloor`$, negated if $`x`$ is odd, where

```math
\mathsf{tail}_k = M_k + \dots + M_{155}, \qquad M_k = \Bigl\lfloor \frac{2^{128} r_k}{1 + 2\sum_{j=1}^{155} r_j} \Bigr\rfloor, \qquad r_k = e^{-k^2/348.48} .
```

The ends are $`\mathsf{tail}_1 = 164999023481687556270983098898619259518`$ and $`\mathsf{tail}_{155} = 11774187`$, and `Mlist` in [Model/Iface](../lean/Model/Iface.lean) is the list of the $`M_k`$. With $`\mathsf{a}_1 = 1`$, $`\mathsf{a}_2 = 6`$, $`\mathsf{a}_{i+1} = 7\mathsf{a}_i - \mathsf{a}_{i-1}`$ and $`G_k`$ the value of $`\mathsf{Gauss}`$ on draw $`k`$, put $`\mathsf{Chain}(n_0; \mathsf{a}) = \sum_{k \lt n_0} \mathsf{a}_{k+1} G_k + \mathsf{a}\, G_{n_0}`$.

| Label | Key | Rest | Use (bytes, if not 64) |
|-|-|-|-|
| 64 | | task, nonces | run identifier $`\mathsf{rid}`$ |
| 65 | | $`\mathsf{rid}`$, nonces, hash list | first $`\mathsf{th}`$ |
| 66 | | $`\mathsf{th}, \mathsf{com}, \mathsf{aux}`$ | next $`\mathsf{th}`$ |
| 67 | | $`\mathsf{th}`$, $`\lvert I \rvert`$, $`\mathsf{le}(2, \text{item})`$ for each item, $`U, A, M'`$ | $`\mathsf{th}`$ of a phase |
| 68 | | task | $`\mathsf{tk}`$ |
| 69 | | $`\mathsf{rid}`$, salt | draw of the audit (bytes) |
| 70 | | $`\mathsf{rid}, \mathsf{encP}(\mathsf{sd}), l`$ | row $`\mathbf{v}_l`$ of key generation |
| 71 | | Section 9 | $`\mathsf{dg}`$, $`\mathsf{cx}`$ of a dispute |
| 72 | encapsulated secret | $`a, b, \mathsf{cx}, \mathsf{ct}_{\rm lo}, \mathsf{ct}_{\rm hi}`$ | half of a pairwise key |
| 73 | $`k_{ij}`$ | $`\mathsf{rid}, \mathsf{lo}, \mathsf{hi}`$ | run key $`\mathsf{rk}_{ij}`$ |
| 74 | $`k_{ij}`$ | $`\mathsf{th}`$, from, to, name, $`\mathsf{encV}(x)`$ | echo tag, ticket, note (32) |
| 75 | $`k_{ij}`$ | $`\mathsf{rid}, \mathsf{lo}, \mathsf{hi}, \mathsf{md}`$ | late pads and pair values (values) |
| 76 | $`\mathsf{rk}_{ij}`$ | $`\mathsf{lab}, a, b, \mathsf{md}`$ | streams of deals and pads (values) |
| 77 | $`\mathsf{rk}_{ij}`$ | $`\mathsf{rid}, \mathsf{lo}, \mathsf{hi}`$ | hash of a run key (192) |
| 78 | $`\mathsf{seed}_c`$ | nonce, $`i, c`$ | hash of a dither seed (192) |
| 79 | $`\mathsf{seed}_c`$ | $`\mathsf{rid}`$, salt, $`i, c`$ | dither (Gaussian draws) |
| 80 | $`\mathsf{wk}`$ | | wide masks (Gaussian draws) |
| 81 | $`k_{ij}`$ | $`\mathsf{th}`$, from, to, $`\mathsf{use}`$ | view tag |
| 82 | sum of view tags | $`\mathsf{th}, i, \mathsf{use}`$ | stream that encrypts a message |
| 83 | view tag | $`\mathsf{th}, j, i`$ | hash of a view tag |
| 84 | | ciphertexts | own hash in round 1 |
| 85 | | $`\lvert\mathsf{sum}\rvert, \mathsf{sum}, \mathsf{prv}`$ | own hash in later rounds |
| 86 | hedge | kind, $`\mathsf{nw}`$, $`\mathsf{le}(8, \mathsf{per})`$, source bytes | draw $`\mathsf{dr}`$ |
| 87 | $`\mathsf{dr}`$ | $`\mathsf{le}(8, \mathsf{per}), \mathsf{ek}`$ | nonce of the run |
| 88 | $`\mathsf{dr}`$ | $`\mathsf{le}(8, \mathsf{per}), \mathsf{ek}`$ | $`\mathsf{sv}`$ |
| 89 | $`\mathsf{sv}`$ | $`i, j, \mathsf{ek}_j`$, task | coins of an encapsulation (32) |
| 90 | $`\mathsf{sv}`$ | $`\mathsf{th}, i, c`$ | $`\mathsf{seed}_c`$, $`\mathsf{wk}`$ |

Labels 73 and 77 on the name of a sharing give fingerprints, and label 74 gives tickets on $`\mathsf{rid}`$ and notes on $`\mathsf{cx}`$. $`\mathsf{lo}`$ and $`\mathsf{hi}`$ are the lower and the higher place of a pair. Places, $`c`$, $`l`$, $`\mathsf{use}`$ (0 for a round, 1 for `close`, 2 for a phase) and $`\mathsf{md}`$ (0 modulo $`P`$, 1 modulo $`q`$) are one byte each. The byte $`\mathsf{lab}`$ names a stream of a run key: *point plain* 0, *point kept* 1, *deal plain* 2, *deal kept* 3, the pad of round $`r`$ is $`4 + r`$, and the pad of the rounding is 36. The *pad* of $`i`$ over $`G`$ under a label adds value $`n`$ of the stream with $`(\mathsf{lo}, \mathsf{hi}) = (i, j)`$ for each $`j \in G`$ above $`i`$, and subtracts value $`n`$ of the stream with $`(j, i)`$ for each $`j \in G`$ below $`i`$. A *late pad* is formed alike from label 75.

Each echo has a name of one byte.

| Byte | Echo | In Lean | Round |
|-|-|-|-|
| 0 | *dealt* | `dealt` | 3 of each run |
| 1 | *open* | `gate` | last step of a check: 22 of key generation, 17 of a batch |
| 2 | *committed* | `locked` | 23 of key generation, 18 of a batch |
| 3, 4 | *coin*, *rows* | `coin`, `rows` | 5 and 6 of a resharing |
| 5, 6, 7 | *omega*, *Tz*, *T* | `omega`, `Tz`, `T` | 25, 26 and 27 of key generation |
| 8 | *stored* | `stored` | 28 of key generation, 7 of a resharing |
| 9, 10 | *load*, *loaded* | `load`, `loaded` | 19 and 20 of a batch |
| 11, 12 | not used | `sign`, `w` | |
| 13 | *late coin* | `wListed` | 1 of a phase |
| 14 | no echo has this name | `acc` | tickets and notes |
| 15 | *held* | `held` | 11 of a batch |
| 16 | *test values* | `gv` | 2 of a phase |

The name 16 is followed by the count of challenges and by 256 bytes for each challenge, its coefficients modulo 256.

### 1.4 The task

The task is the concatenation of:

1. the four bytes kind (56 key generation, 57 batch, 58 resharing), $`K`$, $`\kappa`$ and $`m_W`$ (0 in key runs);
2. $`\mathsf{le}(8, d_{\rm old})`$, $`\mathsf{le}(8, d_{\rm new})`$, $`\lvert S \rvert`$ and $`S`$;
3. the byte 0, or the byte 1 and the name;
4. the byte 0, or the byte 1, $`\rho`$ and $`\mathsf{encQ}(\mathbf{t})`$;
5. except in a batch, the 64 bytes $`H(255, \mathsf{descr}(d_{\rm new}))`$.

The order numbers satisfy $`d_{\rm new} = d_{\rm old}`$ except in a resharing, and name and key are absent only in key generation.

Three rules hold for any change of the program. The encryption of rounds 25 and 26 of key generation must stay. Seeds that `close` discloses never serve an online phase. Each change of $`P`$, a field, a length, a count, an order, a position, PickTwo, a cap, the window, the quorum, a key polynomial or a key takes new kind bytes, above 59 and used by no other program, in tasks and draws; otherwise a share can open.

## 2. Calls, stored shares and round 1

### 2.1 Descriptions, secrets and stored shares

The *head* of the committee with order number $`d`$ is the 12 bytes $`\mathsf{le}(8, d), T, 192 + f, N, n_\cap`$. Its *description* $`\mathsf{descr}(d)`$ is the head followed by the $`N`$ encapsulation keys $`\mathsf{ek}`$.

`make` takes 128 bytes of coins. The first 64 are the inputs $`d, z`$ of ML-KEM-768.KeyGen_internal, which gives $`(\mathsf{ek}, \mathsf{dk})`$. In all calls of ML-KEM, SampleNTT reads 840 bytes and coefficients that are not filled stay 0. The party's *secret* is $`\mathsf{dk}[0{:}1152]`$, $`z`$ and the hedge, which is the last 64 bytes of the coins.

A *stored share* has two parts.

- The public part (6,637 bytes) is the name, $`\mathsf{pk}`$, $`\mathsf{encQ}(\mathbf{t})`$, the head and the index.
- The secret part (25,280 bytes) is the $`\mathsf{body}`$ of the share, with 2,944 values modulo $`P`$ ($`\mathbf{s}`$, then $`\Gamma`$) and 1,280 modulo $`q`$ ($`\mathbf{s}_1`$), followed by 128 slots of 64 bytes with the pairwise key of each other party and zeros elsewhere.

### 2.2 Starts

A call reads a store with a public and a secret array, the public inputs `inp` and `msg` and the secret inputs `priv` and `coins`. In a start, `msg` is $`\mathsf{ek}`$ followed by what the caller adds, `priv` is the secret followed by the secret part of the stored share, if the start reads one, and `coins` is 64 source bytes followed by $`\mathsf{le}(8, \mathsf{per})`$ for the period $`\mathsf{per}`$.

| Start | `inp` | The caller adds to `msg` |
|-|-|-|
| `keygen` | empty | index $`i`$, description |
| `batch` | name, $`K, \kappa, m_W, m, S`$ (exactly $`68 + m`$ bytes) | public part of the stored share |
| `leave` (old party) | name, $`0, 0, 0, m, S, \mathsf{pk}, \mathsf{encQ}(\mathbf{t})`$ | public part of the stored share, new description |
| `join` (new party) | as `leave` | index $`i`$, own description, old description |

A start refuses unless the following tests pass. All places make them, helpers too.

1. `inp`, `msg`, `priv` and `coins` have their exact lengths.
2. In each head that the call reads, in descriptions and in the stored share, the byte $`192 + f`$ is above 192, $`f \lt T`$, $`N_0 \le N \le 128`$ and $`f \lt n_\cap \le N_0`$.
3. (`batch`, `leave`, `join`) $`S`$ is rising and below the $`N`$ of the old committee, and $`m \ge N_0`$ for the $`N_0`$ of the old committee.
4. (`batch`, `leave`) The own index is in $`S`$, and the name equals that of the stored share.
5. (`batch`) $`K = 32`$, $`\kappa \ge 1`$, $`2(f + \kappa - 1) + 1 \le m`$ and $`N_0 \le m_W \le m`$.
6. (`leave`, `join`) The bytes $`K`$, $`\kappa`$ and $`m_W`$ are 0, and $`d_{\rm old} \lt d_{\rm new}`$. The key equals that of the stored share (`leave`), or $`\mathsf{pk} = \mathsf{pkEncode}(\rho, \mathbf{t}_1)`$ for the high part $`\mathbf{t}_1`$ of $`\mathbf{t}`$ (`join`).
7. (`keygen`, `join`) $`i \lt N`$.
8. Each key to which the party encapsulates passes the check of FIPS 203, section 7.2, and is not *blank*. A key is blank if its first 1,152 bytes, the vector $`\hat{\mathbf{t}}`$, are all 0 (`keyTaken` in [Moulin/Refines](../lean/Moulin/Refines.lean)).
9. The store has room for the task (`fits` in [Moulin/Fits](../lean/Moulin/Fits.lean)). No later call tests this.

The values $`d`$, $`T`$, $`f`$, $`N`$, $`n_\cap`$, $`i`$ and the key come from the stored share and the descriptions, and $`K = \kappa = m_W = 0`$ in the task of key generation. The caller tests the closing hash of the stored share (D3). The values in the stored share are not tested.

### 2.3 Sets

In key generation $`S`$ holds all parties. In a batch $`W`$ is the first $`m_W`$ places of $`S`$, the *holders*, and the other places are *helpers*. In key runs $`W = S`$. The quorum of a batch is

```math
n_{\mathrm{q}} = \max\bigl(N_0, \lceil (m_W + n_\cap)/2 \rceil\bigr),
```

formed from the stored share and the task and never from a request (the sum $`m_W + n_\cap`$ reaches 256). In a resharing $`S'`$ is the set of new places, one for each party of the new committee. The places of a run are $`S`$, then $`S'`$. $`\mathcal{D}`$ is the first $`2f + 1`$ places of $`W`$, and all of $`S`$ in a resharing. The *partners* of $`i`$ are all other places if $`i \in \mathcal{D}`$ or the run is a batch, and $`\mathcal{D}`$ otherwise. The *key places* of $`i`$ are none in a batch, all other places in key generation and for a new party, and $`S'`$ for an old party. The kind byte of the draw is 56 in key generation, 58 in a resharing and 59 in a batch, and $`\mathsf{nw}`$ is 1 for a new party and 0 otherwise.

### 2.4 Stores and the order of calls

A start takes a store of zeros in both arrays. It refuses unless byte 0 of the public array is 0, and the rest is rule D4; on a used public array the key can be lost. A refused start changes nothing and replies nothing. An answered start sets byte 0, and no call sets it back to 0. Later calls take the same arrays and lengths. An input that a call does not name is empty and is not read. An end that a call reveals, and also a report, a last message or `close`, wipes the secret array and stops all phases, and later calls change nothing and reply nothing.

Calls on a process run one at a time, on private copies of `inp` and `msg`. No byte leaves before the call returns, nor before its stored share or report is written (D5), and the caller ends the process if the call does not return. A call brings its store up to date (marks, step, erasure) before its one reply leaves.

The key can be lost (D5, D6) if $`2n_{\mathrm{q}} - m_W`$ holders of a batch are corrupt, answer on two diverging clones of a process, or answer on two starts with the same source bytes and period. This number is $`n_\cap`$ or more, and the coordinator picks $`m_W`$. In key runs the same holds if each honest place is cloned or repeats its start. A clone here is a copy of the whole store between calls, and a party that is copied in another way counts among the $`f`$. A party that ever counts among the $`f`$, also later, counts as corrupt here, except by the counts of D11 and, for callers of `hear`, D12 ([RULES.md](../RULES.md), opening of Section 3, D7 and Section 8).

### 2.5 Round 1

The party forms $`\mathsf{dr}`$, $`\mathsf{sv}`$ and its nonce by labels 86 to 88, and for each key place $`j`$ it forms $`(\mathsf{ct}, K_j)`$ by Encaps_internal on $`\mathsf{ek}_j`$ with the coins of label 89. A start that reads a blank key at a key place replies nothing, reveals nothing and starts no process (test 8 of Section 2.2, `blank_refused` in [Moulin/Blank](../lean/Moulin/Blank.lean)). The message is the nonce, then the ciphertexts by rising place.

The reply, taken by `first`, holds the nonces of all places, the ciphertexts for $`i`$ by rising sender, and the *hash list* with 64 bytes for each place. The length must be exact, entry $`i`$ of the hash list must be $`\mathsf{C}_{84}`$ of the received ciphertexts, and the own nonce must stand unchanged. A failed test ends the process. `first` is taken once, directly after the start. A later `first` changes nothing, and neither do `step`, `close` and `handed` before it. Each reply of a run is taken once and in order, and no call lowers the round.

The party then forms $`\mathsf{rid}`$ by label 64 and $`\mathsf{th}`$ by label 65. Put $`\mathsf{cx} = (0, \mathsf{le}(64, d))`$ in key generation and $`\mathsf{cx} = (1, \mathsf{tk})`$ in a resharing. For each key place $`j`$,

```math
k_{ij} = \mathsf{C}_{72}(K_j; i, j, \mathsf{cx}, \mathsf{ct}_{\rm lo}, \mathsf{ct}_{\rm hi}) \oplus \mathsf{C}_{72}(K'_j; j, i, \mathsf{cx}, \mathsf{ct}_{\rm lo}, \mathsf{ct}_{\rm hi}),
```

where $`K'_j`$ is the decapsulation of the ciphertext from $`j`$ and $`\mathsf{ct}_{\rm lo}`$ is the ciphertext sent by the lower place. All other pairwise keys come from the stored share. The party forms a run key for each partner. In a batch, each $`i \in \mathcal{D}`$ forms the dither seeds $`\mathsf{seed}_c`$, $`c \lt K_c = 40`$, on this $`\mathsf{th}`$.

Round 2 is sent in the clear. Its message is the text (Section 3.1) of the deal and, in a batch, the hashes of the party's seeds (label 78) and then the hashes of its run keys (label 77) by rising partner.

## 3. Later rounds of a run

### 3.1 Messages

The fields of a round travel by the routes of [majority Moulin's bytes](../../../specs/moulin-majority-bytes.md#3-rounds).

| Route | What the coordinator does with the field |
|-|-|
| Sum | adds the vectors and puts the sum in the common part |
| List | copies the entries to the common part; there are no tags |
| Echo | copies the entries to the common part, and hands each receiver the senders' tags |
| Spread | hands each receiver the senders' symbols and tags |
| Tell | reads it and hands nothing on |
| Give | computes a piece for each receiver (Section 7) |
| Word | adds an entry of its own to the common part |
| *plain*, *kept* | hands each piece of a deal to its receiver |

The *text* of a message is the $`\mathsf{body}`$ of the Sum, of the entry, of the Tell and of the Give, then for each place $`j`$, rising, the $`\mathsf{body}`$ of the pieces $`\mathsf{plain}_j`$ and $`\mathsf{kept}_j`$, and then the echo tags by rising receiver.

From round 3 on, messages are sealed. Let $`G`$ be the other places of the round: those of $`W`$ after round 18 of a batch, those of $`S'`$ in round 7 of a resharing, and all others otherwise. Let $`\mathsf{th}`$ be the current hash and $`a_{ji} = \mathsf{C}_{81}(k_{ij}; \mathsf{th}, j, i, 0)`$ the view tag that $`i`$ expects from $`j`$. The message of $`i`$ is:

1. the view tags $`\mathsf{C}_{81}(k_{ij}; \mathsf{th}, i, j, 0)`$ for $`j \in G`$;
2. in a *last message* (round 6 of an old party, round 18 of a helper), the hashes $`\mathsf{C}_{83}(a_{ji}; \mathsf{th}, j, i)`$ for $`j \in G`$;
3. 64 zero bytes, the opened seeds and the text, XORed with the stream $`\mathsf{C}_{82}(\mathsf{sum}; \mathsf{th}, i, 0)`$, where $`\mathsf{sum}`$ is the XOR of the expected tags $`a_{ji}`$.

Each party of the round sends in each round, also an empty text. In a batch this holds up to the echo *loaded*.

### 3.2 Replies

A reply, taken by `step`, is $`\mathsf{com}`$, $`\mathsf{prv}`$, $`\mathsf{sum}`$ and the hash list.

- The common part $`\mathsf{com}`$ is $`\mathsf{encV}`$ of the Sum, $`\mathsf{encE}`$ of the entries, and the Word. The Word is the byte 0; or 1 and a salt of 64 bytes; or 2, $`\mathsf{le}(4, n)`$ and $`\mathsf{encQ}`$ of $`n`$ values; or 3, $`\mathsf{le}(4, n)`$ and $`\mathsf{encP}`$ of $`n`$ values.
- The private part $`\mathsf{prv}`$ is $`\mathsf{encE}`$ of the pieces *plain*, of the pieces *kept* and of the symbols, then $`\mathsf{encV}(\mathsf{gS}, \text{none})`$ and $`\mathsf{encV}(\mathsf{gW})`$ for the pieces of a Give, then the tags: $`\mathsf{le}(2, \text{count})`$ and, rising, the sender $`j`$ and 32 bytes.
- $`\mathsf{sum}`$ has 64 bytes, and none in the reply to round 2.
- The hash list has 64 bytes for each place, and only for those of $`W`$ from the reply to round 19 of a batch on.

All parts must have valid encodings and exactly the senders and lengths that the round gives them (Sections 4 to 10). Otherwise the call changes nothing. In the reply to round 3 of key generation the Sum travels as roots $`0 \lt \varrho \lt P/2`$ (otherwise the call changes nothing), and $`\mathsf{com}`$ means the string with the squares.

The tests run in this order: the own entry of the hash list equals the hash of label 85; $`\mathsf{sum}`$ is the expected one; the draw of the audit, where there is one; Own (the own entry of a List or Echo is unchanged); the tags; then the tests of the round. In a batch, a false tag gives the reply of one byte $`[j]`$ for the least false sender $`j`$ and ends the process. Any other failure ends the process with an empty reply, except at the echo *loaded* (Section 6.3). After a pass, $`\mathsf{th} \leftarrow \mathsf{C}_{66}(\mathsf{th}, \mathsf{com}, 1, \text{hash list})`$.

An echo tag from $`a`$ to $`b`$ is on the $`\mathsf{th}`$ of its message and on the entry. Fit over all senders of a value, at degree $`f`$ unless another is stated, is a test of each List and Echo.

A *Spread* of a vector $`v`$ of $`n`$ values takes two rounds. The entry is $`v`$, and the tag for $`j`$ is on the symbols

```math
\mathsf{sym}_g(j) = \sum_{r \le f} v_{(f+1)g + r}\, \mathsf{pt}_j^{\,r}, \qquad g \lt \lceil n/(f + 1) \rceil ,
```

with zeros past the end of $`v`$ and each modulus apart. The coordinator hands $`j`$ the symbols of all others. Party $`j`$ takes its own symbols from its memory, tests Fit at degree $`f`$ and echoes the values. After Fit at degree $`f`$ on this echo, value $`t`$ is coefficient $`t \bmod (f + 1)`$ of polynomial $`\lfloor t/(f + 1) \rfloor`$.

### 3.3 Disclosure and handed tags

`close` acts in a batch, after the reply to round 1 and before the echo *committed* is sent, on an empty `inp`. $`G`$ is all other places. Tags, hashes and stream are those of a last message, with $`\mathsf{rid}`$ for $`\mathsf{th}`$ and $`\mathsf{use} = 1`$. Behind the zero bytes stand the seeds, then the run keys. The process ends.

`handed` acts in a batch from round 3 on, if the process is not ready and is not a helper after round 18, on 64 bytes for each $`j \in G`$. It replies the first $`j`$ whose tag is not $`a_{ji}`$, or nothing, and the process ends.

In any other run or state, and on any other length, both calls change nothing.

## 4. The engine

Key generation runs on this engine. The comparison Less and the folds of the check also serve batches, and the deal also serves resharing.

### 4.1 Deal

A deal of $`\mathsf{cnt}`$ values takes $`\lceil \mathsf{cnt}/\mathsf{wd} \rceil`$ dealings, with $`\mathsf{wd} = \lvert\mathcal{D}\rvert - f`$ and each modulus apart. Let $`\mathsf{deg}`$ be the degree of the deal. The *seeded* places of dealer $`i`$ at position $`x`$ of $`\mathcal{D}`$ are those at the positions $`x + 1, \dots, x + \mathsf{deg} + 1`$, cyclically, of $`\mathcal{D}`$ (of $`S'`$ for the deal *kept* of a resharing). The polynomial $`p_{i,u}`$ of dealing $`u`$ passes through value $`u`$ of the stream *point* $`(i, j)`$ at each seeded $`j`$. To each other receiver $`j`$ the dealer sends $`p_{i,u}(\mathsf{pt}_j)`$ plus value $`u`$ of the stream *deal* $`(i, j)`$. Value $`\mathsf{wd}\,u + h`$ of receiver $`j`$ is $`\sum_{i \in \mathcal{D}} \mathsf{pt}_i^{\,h}\, p_{i,u}(\mathsf{pt}_j)`$.

| Deal | Receivers | Degree | Values modulo $`P`$ | Values modulo $`q`$ |
|-|-|-|-|-|
| *plain* (working values) | $`\mathcal{D}`$ | $`f`$ | $`n_{\rm src} + n_{\rm mask} + 12(4 + 2M_1 + 2M_2)`$ | 32 |
| *kept* (output values) | $`S`$ | $`f`$ | $`n_P + 12`$ | $`n_q + 32`$ |

The last 12 and 32 values of *kept* are blinds. $`M_1 = 972`$, and $`M_2`$ is given in Section 5 (in a batch it is $`\lceil M/972 \rceil`$). After the sources and the working masks, *plain* holds elements of $`\mathbb{E}`$: elements 0, 1 and 2 are coins, elements $`3, \dots, 2M_1`$ are the masks of the first fold, elements $`2M_1 + 1`$ and $`2M_1 + 2`$ are $`\mathsf{x}_0`$ and $`\mathsf{y}_0`$, the next $`2M_2`$ are the masks of the second fold, and the last is a blind.

### 4.2 Relations, bits and comparisons

A *relation* has products $`x \cdot y`$, a linear part $`\mathsf{lin}`$ and a mask, which is the next working mask (marked W), the next output mask (marked O) or none. In round $`r`$ each dealer sends $`L_i(\sum xy + \mathsf{lin} - \mathsf{mask})`$ plus the pad of round $`r`$ over $`\mathcal{D}`$, as the Sum. The *result* is the mask plus the opened value.

Round 3 opens the squares of all sources $`a_n`$, beside the echo *dealt* (empty, from all to all). With $`\varrho_n`$ the root in the reply, $`a_n/\varrho_n`$ is a sign and $`(1 + a_n/\varrho_n)/2`$ a bit. Digit $`d`$ of a string of bits $`b`$ has the product $`\pi_d = b_{2d+1} \cdot b_{2d}`$, and a function $`g`$ of the digit, with values $`g_0, \dots, g_3`$, is

```math
g_0 + (g_1 - g_0)\, b_{2d} + (g_2 - g_0)\, b_{2d+1} + (g_0 - g_1 - g_2 + g_3)\, \pi_d .
```

A comparison with a bound has segments $`(\mathsf{lt}, \mathsf{eq})`$, top digit first, against the digits of the bound in base 4. A step of Less on $`n`$ segments forms, for $`j \lt \lfloor n/2 \rfloor`$, the product $`\mathsf{eq}_{2j} \cdot \mathsf{lt}_{2j+1}`$ and, unless $`2j + 2 = n`$, the product $`\mathsf{eq}_{2j} \cdot \mathsf{eq}_{2j+1}`$ (W). The new segment $`j`$ is $`\mathsf{lt}_{2j}`$ plus the first result, with the second result as its $`\mathsf{eq}`$, and an odd last segment moves up unchanged. Steps take the comparisons in order. "Less $`k`$" is step $`k`$.

### 4.3 The check

In key generation the check takes rounds 17 to 23. Relations are numbered 1, 2, … over all rounds. They lie in *segments* $`(n, \mathsf{pr})`$ of $`n`$ consecutive relations with $`\mathsf{pr}`$ products each. A segment starts after $`\iota_0`$ relations, where $`\iota_0`$ also counts segments with $`\mathsf{pr} = 0`$. Columns $`e = 0, 1, \dots`$ are ordered by segment, then by $`a \lt \lceil n/M_1 \rceil`$, then by $`i \lt \mathsf{pr}`$. Entry $`j \lt M_1`$ of a column is $`(\gamma_c^{\iota_0 + M_1 a + 1} x, y)`$ for product $`i`$ of relation $`\iota_0 + M_1 a + j + 1`$ if $`M_1 a + j \lt n`$, and $`(0, 0)`$ otherwise. Zero columns follow up to $`M_2`$. $`\mathsf{X}_e`$ and $`\mathsf{Y}_e`$ are the polynomials that take entry $`j`$ of column $`e`$ at $`\zeta^{2j}`$, and $`\mathsf{H} = \sum_e \mathsf{X}_e \mathsf{Y}_e`$. The target is $`\mathsf{z} = \sum_\iota \gamma_c^\iota\,(\mathsf{opened}_\iota - (\mathsf{lin}_\iota - \mathsf{mask}_\iota))`$ over the numbers $`\iota`$ of all relations.

- *Round 17.* List from $`\mathcal{D}`$: element 0 and the working values modulo $`q`$. After $`\mathsf{Fit}(\mathcal{D}, f)`$ these are the coins $`\gamma_c`$ and $`\gamma_q`$.
- *Round 18.* Sum, under the pad of the round: $`L_i(\mathsf{H}(\zeta^e) - \mathsf{mask})`$ for $`e = 2, 4, \dots, 2M_1 - 2, 1, 3, \dots, 2M_1 - 3`$, with the masks in order. Then $`[\mathsf{H}(\zeta^e)]`$ is mask plus Sum, and $`[\mathsf{H}(1)] = \mathsf{z} - \sum_{j=1}^{M_1 - 1} \gamma_c^{\,j} [\mathsf{H}(\zeta^{2j})]`$.
- *Round 19.* List of element 1, the coin $`\gamma'_c`$. Put $`\mathsf{z}_1 = [\mathsf{H}(\gamma'_c)]`$, interpolated from the $`2M_1 - 1`$ points $`\zeta^0, \dots, \zeta^{2M_1 - 2}`$. The polynomials $`\mathsf{X}'`$ and $`\mathsf{Y}'`$ take $`\mathsf{x}_0`$ and $`\mathsf{y}_0`$ at 0, and $`\mathsf{X}_e(\gamma'_c)`$ and $`\mathsf{Y}_e(\gamma'_c)`$ at $`e + 1`$. Put $`\mathsf{H}' = \mathsf{X}'\mathsf{Y}'`$.
- *Round 20.* Sum: $`L_i(\mathsf{H}' - \mathsf{mask})`$ at the points $`0, 2, 3, \dots, 2M_2`$. Then $`[\mathsf{H}'(1)] = \mathsf{z}_1 - \sum_{j=2}^{M_2} [\mathsf{H}'(j)]`$.
- *Round 21.* List of element 2, the coin $`\gamma''_c`$, which must not lie in $`\lbrace 1, \dots, M_2 \rbrace`$.
- *Round 22.* Echo *open* among $`S`$. Modulo $`P`$ each party lists $`\mathsf{Comb}`$ on $`\gamma_c`$ and the blind of *kept* over the values of *kept*, and a dealer adds $`\mathsf{x} = \mathsf{X}'(\gamma''_c)`$, $`\mathsf{y} = \mathsf{Y}'(\gamma''_c)`$, $`[\mathsf{H}'(\gamma''_c)]`$ and $`\mathsf{Comb}`$ on $`\gamma_c`$ and the blind of *plain* over all values of *plain* but this blind. Modulo $`q`$ each party lists $`\mathsf{Comb}`$ on $`\gamma_q`$ and the blind over the values of *kept*. The tests are $`\mathsf{Fit}(S, f)`$ on the first 12 values and on those modulo $`q`$, $`\mathsf{Fit}(\mathcal{D}, f)`$ on the rest, and $`\mathsf{x}\,\mathsf{y} = \mathsf{H}'(\gamma''_c)`$.
- *Round 23.* Echo *committed* (empty). Once its reply has passed and the next message is formed, $`\mathsf{sv}`$, $`\mathsf{wk}`$, run keys, seeds and working values are erased. The outputs, the pairwise keys, a loaded share, the own entry, the expected sum, $`\mathsf{rid}`$ and $`\mathsf{th}`$ stay. A batch erases in the same way after the reply to round 18.

## 5. Key generation (28 rounds)

The sizes are $`n_{\rm src} = 18728`$, $`n_{\rm mask} = 9186`$, $`n_P = 3241`$ (86 blinds $`\mathsf{bl}`$, 12 values $`\mathsf{sd}`$, 3,143 output masks), $`n_q = 2902`$ (2,816 values $`\hat{\mathbf{s}}`$, 86 blinds $`\hat{\mathsf{bl}}`$) and $`M_2 = 329`$. The segments are (28092, 1), (2816, 0), (325, 11), (325, 5), (1472, 1), (64, 2), (1, 127), (1380, 1), (165, 0), (4380, 1), (1, 74), (1, 72). Pair $`j \lt 7800`$ has the bits $`b_{2j}`$ and $`b_{2j+1}`$. Mask candidate $`c \lt 92`$ has the 34 bits (17 digits) from $`15600 + 34c`$ on, and $`r_c`$ is their number.

### 5.1 Key and key test (rounds 4 to 23)

- *Round 4.* The products $`b_{2j+1} \cdot b_{2j}`$, $`j \lt 7800`$ (no mask). They must be bits, at least 5,632 of them 0, and $`\mathsf{gd}(n)`$ is the $`n`$-th pair with 0, from $`n = 0`$. Then the 1,564 digit products of the candidates (W).
- *Round 5.* Coefficient $`n \lt 2816`$ of $`\mathbf{s}`$ is $`3\delta_{\mathsf{gd}(2n)} + \delta_{\mathsf{gd}(2n+1)}`$ with $`\delta_j = b_{2j} - b_{2j+1}`$ (O, no product). For $`k \lt 325`$, one relation with the 11 products $`g_i (\check{s}_i)_k \cdot (\check{s}_i)_{-k}`$ on these linear forms, with $`g_i = 2`$ for $`i \lt 5`$ and 9 otherwise (O). For $`k \lt 325`$, one relation with the 5 products $`(\check{s}_i)_k \cdot (\check{s}_i)_{-k}`$, $`i \lt 5`$ (W). Less 1 on $`[r_c \lt P]`$, $`c \lt 92`$. $`\Gamma`$ and $`\Gamma'`$ are $`\mathsf{Back}`$ of the first and of the second 325 results, where $`\mathsf{val}_k`$ is result $`\min(k, 648 - k)`$.
- *Round 6.* $`\xi_m = \Gamma_m \cdot \Gamma_m + \Gamma_{128-m} \cdot \Gamma_{128-m}`$ for $`m = 1, \dots, 63`$ and $`\xi_{64} = \Gamma_{64} \cdot \Gamma_{64} + 0 \cdot 0`$ (W); $`\xi' = \sum_{j=1}^{127} \Gamma'_j \cdot \Gamma'_j`$ (W); Less 2.
- *Rounds 7, 8, 9.* Less 3, 4, 5.
- *Round 10.* The 92 bits $`[r_c \lt P]`$ (no mask). They must be bits, at least 73 of them 1, and $`c_n`$ is the $`n`$-th candidate with 1.
- *Round 11.* $`\theta_n = \mathsf{val}_n + r_{c_n}`$ for $`n \lt 73`$ (no mask), with the values and caps of the table below.
- *Rounds 12 to 15.* Less 1 to 4 on $`[r_{c_n} \lt \theta_n + 1]`$ and $`[r_{c_n} \lt \theta'_n]`$, by $`n`$, with $`\theta'_n = (\theta_n - \mathsf{cap}_n) \bmod P`$ and the digit products of round 4.
- *Round 16.* Let $`(\mathsf{lt}, \mathsf{eq})`$ be the upper segment and $`\mathsf{lt}'`$ that of the lower segment of the comparison with $`\theta_n + 1`$, and let a tilde mark those of the comparison with $`\theta'_n`$. Put $`\mathsf{bit}_n = \mathsf{eq} \cdot \mathsf{lt}' + (-\tilde{\mathsf{eq}}) \cdot \tilde{\mathsf{lt}}' + \mathsf{lt} - \tilde{\mathsf{lt}} + [\theta_n \lt \mathsf{cap}_n]`$. The round has the two relations $`\sum_{n \lt 37} \mathsf{bit}_n - 36`$ and $`\sum_{n=37}^{72} \mathsf{bit}_n - 35`$ (O; products by $`n`$).
- *Rounds 17 to 23.* The check and the echo *committed* (Section 4.3).

| $`n`$ | $`\mathsf{val}_n`$ | $`\mathsf{cap}_n`$ |
|-|-|-|
| 0 | $`\Gamma_0`$ | 114679 |
| 1 to 64 | $`\xi_n`$ | 1045557020 |
| 65 to 69 | the sums of $`\xi_m`$ over 1 to 15, 16 to 30, 31 to 45, 46 to 60 and 61 to 64 | 1045557020 |
| 70 | the sum of $`\xi_m`$ over 1 to 64 | 1045557020 |
| 71 | $`\Gamma'_0`$ | 9204 |
| 72 | $`\xi'`$ | 11500000 |

### 5.2 Public key and stored share (rounds 24 to 28)

- *Round 24.* Put $`\mathsf{wk} = \mathsf{C}_{90}(\mathsf{sv}; \mathsf{th}, i, 0)`$ on the $`\mathsf{th}`$ after the reply to round 23. The wide mask $`\mathsf{wm}_n`$, $`n \lt 2902`$, is $`\mathsf{Chain}(9; 9437184)`$ on the draws $`k + 10\lfloor n/2816 \rfloor`$ of coefficient $`n \bmod 2816`$. Sum from $`S`$: $`L_i(\mathbf{s}, \mathsf{bl}) - \mathsf{wm}`$ modulo $`P`$ and $`\mathsf{wm} - L_i(\hat{\mathbf{s}}, \hat{\mathsf{bl}})`$ modulo $`q`$, with late pads over $`S`$. The reply holds the sums $`\mathbf{e}`$ and $`\mathbf{e}'`$.
- *Round 25.* Echo *omega* on $`\mathsf{sd}`$ (12 values). Then $`\rho = \sum_{i \lt 12} \mathsf{sd}_i P^i \bmod 2^{256}`$ (32 bytes, low byte first), and row $`\mathbf{v}_l`$, $`l \lt 86`$, is 2,816 bytes of label 70, each taken modulo 16, less 8.
- *Round 26.* Spread *Tz* of $`\bar{\mathbf{A}}\hat{\mathbf{s}}`$ modulo $`q`$ (1,536 values).
- *Round 27.* Echo *T*. Modulo $`P`$ it holds the two sums of round 16 and $`\langle\mathbf{v}_l, \mathbf{s}\rangle + \mathsf{bl}_l`$ (88 values). Modulo $`q`$ it holds the symbols, then $`\langle\mathbf{v}_l, \hat{\mathbf{s}}\rangle + \hat{\mathsf{bl}}_l`$ (86 values). $`\mathbf{t}`$ is the vector read from the symbols plus $`\bar{\mathbf{A}}(\mathsf{cen}(\mathbf{e}) + \mathbf{e}')`$, on the first 2,816 entries of $`\mathbf{e}`$ and $`\mathbf{e}'`$. Let $`o_l`$ be value $`2 + l`$ modulo $`P`$ and $`o'_l`$ value $`l`$ after the symbols. The tests are that both sums are 1 (the sums reveal how many bounds fail) and that the congruence below holds for all $`l \lt 86`$. The party then writes its stored share. The name is $`\mathsf{th}`$ after this reply, and the share is $`\mathbf{s}`$, $`\Gamma_0, \dots, \Gamma_{127}`$ and, as $`\mathbf{s}_1`$ modulo $`q`$, the first 1,280 values of $`\hat{\mathbf{s}} + \mathsf{cen}(\mathbf{e}) + \mathbf{e}'`$.
- *Round 28.* Echo *stored*. The call that forms it replies with the public part of the stored share and then the message. The party reports once the reply to this echo has passed, and never from the stored share alone. The report is the name, and the public array then starts with the byte 5 and $`\mathsf{pk}`$.

```math
\mathsf{cen}(o_l - e_{2816+l}) - \langle\mathbf{v}_l, \mathsf{cen}(\mathbf{e})\rangle \equiv o'_l + \langle\mathbf{v}_l, \mathbf{e}'\rangle + e'_{2816+l} \pmod q
```

## 6. Batch: constants, rounding, audit and loading the key

### 6.1 Constants

A batch prepares $`K = 32`$ nonces, 80 kits and 24 phase numbers, whose late coins take 240 uniform values. Part 1 of a nonce is its polynomials 0 to 4, and part 2 its polynomials 5 to 10. Each part has weights $`\mathsf{wt}`$ and $`\mathsf{wt}'`$ and a list $`\mathsf{core}`$ of rows of a Hadamard matrix.

```text
part 1  wt   = (-1648, 1470, 228, -382)
        wt'  = (-273, 360, 297, 400)
        core = (0, 649753, 250931, 501861, 1003721, 958867, 869159, 689743, 330911, 661821,
                275067, 550133, 51691, 103381, 206761, 413521, 827041, 605507, 162439, 324877)
part 2  wt   = (1392, 1940, -1852, 1094, -818, -1104, 1722, 104, 986)
        wt'  = (177, -966, -64, 250, 833, -243, 441, -597, 279)
        core = (0, 2953, 1811, 3621, 3147, 2199, 303, 605, 1209, 2417, 739, 1477)
```

A *unit* is one polynomial of 256 coefficients. The matrix that mixes the units of a part has the entry $`\mathbf{H}^{\rm un}(u, u') = (-1)^\epsilon`$, where $`\epsilon`$ is bit $`\lfloor u'/h \rfloor`$ of $`\mathsf{core}[\lfloor u/h \rfloor]`$ plus $`\mathsf{popcount}((u \bmod h) \wedge (u' \bmod h))`$, with $`h = 8`$ in part 1 (160 units) and $`h = 16`$ in part 2 (192 units). Within a unit, $`\mathbf{H}_{256}(a, b) = (-1)^{\mathsf{popcount}(a \wedge b)}`$.

The cut points $`F_m`$ (44 of them) and $`A_m`$ (15) are the lists of `row65p` in [Model/Lighter/Rows](../../shared/all/lean/Model/Lighter/Rows.lean), with $`F_0 = 162 \cdot 2^{42} = 712483534798848`$, $`F_{43} = 192252687008565`$, $`A_0 = 71378065018238`$ and $`A_{14} = 1056531555180323`$. The circuit of Section 7.4 counts the entries of each list above a number.

### 6.2 Rounding and audit

In round 3 each $`i \in \mathcal{D}`$ sends as a Tell, modulo $`q`$ and for all $`K_c`$ rounding pairs $`(\hat{\mathbf{x}}, \hat{\mathbf{y}})`$,

```math
\mathsf{Round}(L_i \hat{\mathbf{x}} + \mathsf{pad}_P, \mathsf{dt}) - L_i \hat{\mathbf{y}} + \mathsf{pad}_q ,
```

where both pads are pads of the rounding over $`\mathcal{D}`$. The dither is $`\mathsf{dt} = \mathsf{Chain}(n_0; \mathsf{a})`$ on the draws of $`\mathsf{seed}_c`$ and the first salt, by part. Put

```math
\mathsf{sq} = \Bigl\lceil \frac{\alpha \cdot 4405800960 \cdot P^2}{174.24 \cdot 2g \cdot (f + 1)} \Bigr\rceil , \qquad (\alpha, 2g) = (9/2, 4) \text{ in part 1}, \quad (1/4, 18) \text{ in part 2}.
```

Then $`n_0`$ is the largest value up to 20 with $`\mathsf{rest} = \mathsf{sq} - \sum_{k \le n_0} \mathsf{a}_k^2 \ge 0`$, and $`\mathsf{a}`$ is the least positive multiple of $`2^{\mathsf{sh}}`$ whose square is at least $`\mathsf{rest}`$, for $`\mathsf{sh} = \lceil \mathrm{bitlength}(\mathsf{rest})/2 \rceil - 10`$.

The draw of the audit reads the stream of label 69 on the second salt. It starts from the list $`0, \dots, K_c - 1`$ and strikes $`K_a`$ entries. For each, with $`n`$ the length of the list that is left, it reads a byte and keeps its $`\mathrm{bitlength}(n)`$ low bits, reads again while the value is $`n`$ or more (it fails after 1,026 reads for one entry), and strikes the entry at this position. The struck entries are the audited pairs. Then come 40 rows of $`352 K_a`$ bytes. Bit $`n`$ of a row is bit $`n \bmod 8`$ of byte $`n/8`$, and meets value $`n \bmod 2816`$ of audited pair $`n/2816`$, in rising order of the pairs. Nonce $`a`$ takes entry $`a`$ of the list that is left.

In round 4 the parties of $`\mathcal{D}`$ open the audited seeds, and all of $`W`$ send as a Tell the rows applied to $`\Lambda\hat{\mathbf{x}}`$ (40 values modulo $`P`$) and to $`\hat{\mathbf{y}}`$ (40 values modulo $`q`$). The salts come in the replies to rounds 2 and 3. For each nonce, $`\mathbf{w}^{\rm pub} = \bar{\mathbf{A}}(\bar{\mathbf{y}}^{\rm rnd} + \mathsf{Round}(\mathbf{x} - \hat{\mathbf{x}}, 0))`$, with the $`\bar{\mathbf{y}}^{\rm rnd}`$ of its pair (Section 10.2).

### 6.3 Loading the key

Round 19 is the Spread *load* among $`W`$ of $`\mathbf{s} - \hat{\mathbf{s}}`$ modulo $`P`$, for the mask $`\hat{\mathbf{s}}`$ of the batch, and of $`\bar{\mathbf{A}}\hat{\mathbf{y}}_a`$ modulo $`q`$ for $`a \lt K`$. Round 20 is the echo *loaded*. On its reply the holder reads $`\tilde{\mathbf{s}}`$ and $`\mathbf{w}_a`$ (the opened vector plus $`\mathbf{w}^{\rm pub}_a`$), forms $`u_a = \mathsf{Back}(u'_a) + \sum_i x_i \tilde{s}_i^\ast`$, and erases $`\mathbf{x}`$, $`u'`$, $`\hat{\mathbf{s}}`$ and each $`\hat{\mathbf{y}}`$ after its first 1,280 values.

The holder replies $`[j]`$ and ends, or replies nothing. A failed test that gives no $`[j]`$ is kept as a secret verdict and is never dropped. It ends the process, with an empty reply, at the first `begin` or `assist` that passes its public tests. (In the Lean text the process is dead at once, which becomes visible only then.) After an empty reply to a string of the right form the holder is *ready*, and `first`, `step`, `close` and `handed` change nothing.

The set of unused items (Section 8.1) is empty until this reply is taken. It is then exactly $`a \lt K`$ and $`1024 + p`$ for $`p \lt \min(24, \lfloor n_{\rm v}/3 \rfloor)`$, where $`n_{\rm v}`$ is the number of valid kits among the 80 (later slots are not kits). Only `free` adds to it.

## 7. Batch (20 rounds)

### 7.1 Sizes and layout

Put $`m = \lvert S \rvert`$. The *slots* of a packed value are the points $`\mathsf{sl}_0 = 0`$ and $`\mathsf{sl}_h = 128 + h`$, $`1 \le h \lt \kappa`$. The letters $`t`$, $`u`$, $`v`$ and $`\nu`$ are indices in this section.

| Symbol | Value | Meaning |
|-|-|-|
| $`\bar{f}`$ | $`f + \kappa - 1`$ | degree of packed values |
| $`\mathsf{c}`$ | $`\lceil 256/\kappa \rceil`$ | packed values of one unit |
| $`\mathsf{G}`$ | $`\lceil 80/\kappa \rceil`$ | groups of $`\kappa`$ kits |
| $`\mathsf{wd}`$ | $`m - f`$ | values of one dealing |
| $`\mathsf{b}`$ | $`352\mathsf{c}`$ | packed values of the 32 nonces |
| $`\mathsf{R}`$ | $`4128\mathsf{c} + 356\mathsf{G}`$ | sources |
| $`K_a`$, $`K_c`$ | 8, 40 | audited and all rounding pairs |
| $`\mathsf{nmx}`$ | $`\mathsf{c}\lceil 352/\mathsf{wd} \rceil`$ | dealings of mixing masks |
| $`\mathsf{nun}`$ | $`\lceil (440\mathsf{c} + 246\mathsf{G})/\mathsf{wd} \rceil`$ | dealings of unpacking masks |
| $`\mathsf{zr}_3, \dots, \mathsf{zr}_{11}`$ | $`\mathsf{R}`$, $`3\mathsf{b} + 356\mathsf{G}`$, then 159, 187, 830, 66, 30, 14 and 2 times $`\mathsf{G}`$ | zero masks by round |
| $`\mathsf{st}_n`$ | $`\mathsf{zr}_3 + \dots + \mathsf{zr}_{n-1}`$ | zero masks before round $`n`$ |
| $`\mathsf{nzr}`$ | $`\lceil \mathsf{st}_{12}/\mathsf{wd} \rceil`$ | dealings of zero masks |
| $`M`$ | $`\max(17056\mathsf{c} + 5058\mathsf{G} + 99043, 235224)`$ | fixes $`M_2 = \lceil M/972 \rceil`$ |

| Deal | Receivers, degree, stream | Values, in order |
|-|-|-|
| 0 | $`S`$, $`\bar{f}`$, *point plain* | $`\mathsf{wd}\cdot\mathsf{nmx}`$ mixing masks, $`\mathsf{R}`$ sources, $`3\mathsf{b} + 1642\mathsf{G}`$ masks, $`\mathsf{x}_0`$, $`\mathsf{y}_0`$, blind |
| 1 | $`W`$, $`f`$, *point kept* | $`\mathsf{wd}\cdot\kappa\cdot\mathsf{nun}`$ values, $`\hat{\mathbf{s}}`$ (2,816), $`648K`$ masks of $`u'`$, 240 uniform values, the elements $`\gamma_c, \varsigma, \gamma'_c, \gamma''_c`$, $`2M_1 - 2`$ masks, $`\mathsf{x}'_0`$, $`\mathsf{y}'_0`$, $`2M_2`$ masks, blind |
| 2 | $`W`$, $`f`$, *point kept* modulo $`q`$ | $`\hat{\mathbf{y}}`$ of the $`K_c`$ pairs, blind, $`\gamma_q`$ |

Four functions give positions.

```math
\begin{aligned}
\mathsf{crd}(v, n) &= \bigl(\mathsf{c}(11v + n/256) + (n \bmod 256) \bmod \mathsf{c},\; (n \bmod 256)/\mathsf{c}\bigr) \\
\mathsf{mx}(\nu) &= \mathsf{wd}\bigl(\mathsf{c}(u/\mathsf{wd}) + \nu \bmod \mathsf{c}\bigr) + u \bmod \mathsf{wd}, \qquad u = \nu/\mathsf{c} \\
\mathsf{un}(n, h) &= \mathsf{wd}\bigl(\kappa(n/\mathsf{wd}) + h\bigr) + n \bmod \mathsf{wd} \\
\mathsf{rank}(j, u) &= (\text{position of } j - u) \bmod m'
\end{aligned}
```

Here $`m'`$ is the number of receivers ($`S`$ or $`W`$), and the position is that of $`j`$ among them. The vector $`\hat{\mathbf{x}}`$ of pair $`v`$ is deal 1 at $`\mathsf{un}(\mathsf{crd}(v, n))`$. For $`\nu \lt \mathsf{b}`$ with $`\nu/\mathsf{c} = 11v + t`$, source number $`e`$ of $`\nu`$ is $`\mathsf{src}(e, \nu) = \mathsf{c}(129v + \mathsf{os} + e) + \nu \bmod \mathsf{c}`$, with $`\mathsf{os} = 9t`$ for $`t \lt 5`$ and $`\mathsf{os} = 45 + 14(t - 5)`$ otherwise. The number of weights is $`n_w = 4`$ for $`t \lt 5`$ and 9 otherwise. $`\mathsf{wt}`$ and $`\mathsf{wt}'`$ are those of the part of $`t`$, zero from entry $`n_w`$ on, and $`e' = e`$ for $`e \lt n_w`$ and 0 otherwise.

A stream is read to the end of its count (up to 854,768 dealings, at $`\kappa = 1`$ and $`m = 3`$), and no dealt value or mask stays 0 for want of blocks.

### 7.2 The deal (round 2)

The message is a Give. Its part modulo $`P`$ holds the corrections of deal 0, those of deal 1 and the offsets of the masks, and its part modulo $`q`$ holds the corrections of deal 2.

For a deal of $`\mathsf{cnt}`$ values at degree $`\mathsf{deg}`$, all of $`S`$ deal $`\lceil \mathsf{cnt}/\mathsf{wd} \rceil`$ dealings. Put $`\mathsf{op} = m' - \mathsf{deg} - 1`$, and let $`\mathsf{v}_{ij}`$ be value $`u`$ of the stream *point* $`(i, j)`$. In dealing $`u`$, dealer $`i`$ corrects $`j \ne i`$ if $`\mathsf{rank}(j, u) \lt \mathsf{op}`$, except the receiver of rank 0 if $`i`$ is itself a receiver with $`\mathsf{rank}(i, u) \ge \mathsf{op}`$. The other receivers, without $`i`$, fix the polynomial $`p_i`$. The dealer lists $`p_i(\mathsf{pt}_j) - \mathsf{v}_{ij}`$ by $`j`$, then by $`u`$. For each value $`\mathsf{wd}\,u + h \lt \mathsf{cnt}`$ with $`\mathsf{rank}(j, u) \lt \mathsf{op}`$, rising, the coordinator gives $`j`$ the sum of $`\mathsf{pt}_i^{\,h}`$ times the corrections (in $`\mathsf{gS}`$ for deal 0, in $`\mathsf{gW}`$ for deals 1 and 2). The share of $`j`$ is $`\mathsf{pt}_j^{\,h} p_j(\mathsf{pt}_j) + \sum_{i \ne j} \mathsf{pt}_i^{\,h} \mathsf{v}_{ij}`$ plus this sum.

The full-degree masks take $`\mathsf{nmx} + \mathsf{nun} + \mathsf{nzr}`$ dealings. In dealing $`u`$, $`Z_i(\mathsf{pt}_j)`$ is value $`u`$ of the stream *deal plain* $`(i, j)`$, and $`Z_i`$ passes through these values and through the target $`\mathsf{tg}_0`$ at 0. The dealer lists $`Z_i(\mathsf{sl}_h) - \mathsf{tg}_h`$ for $`h = 1, \dots, \kappa - 1`$, by $`u`$. At $`\kappa = 1`$ this list is empty, and the masks are still formed and subtracted. The targets are as follows.

- In dealing $`\mathsf{c}u + r \lt \mathsf{nmx}`$, $`\mathsf{tg}_h`$ is entry $`\mathsf{c}h + r`$ of a vector of $`\mathsf{c}\kappa`$ entries after $`\mathbf{H}_{256}/256`$ is applied to its first 256, where entry $`\mathsf{c}h + r'`$ is $`p_{i,\mathsf{c}u + r'}(\mathsf{sl}_h)`$ of deal 0.
- In dealing $`\mathsf{nmx} + u`$, $`u \lt \mathsf{nun}`$, $`\mathsf{tg}_h`$ is $`p_{i,\kappa u + h}(0)`$ of deal 1.
- In all other dealings the targets are 0.

Mask $`\mathsf{wd}\,u + h'`$ of $`j`$ is $`\sum_i \mathsf{pt}_i^{\,h'} Z_i(\mathsf{pt}_j)`$. The coordinator keeps the offsets $`\mathsf{off}_h`$, summed in the same way, with $`\mathsf{off}_0 = 0`$.

### 7.3 Openings and relations (rounds 3 to 11)

In round $`n`$ each party of $`S`$ sends as a Give each value $`j`$ less a full-degree mask. With $`\mathsf{rp}(a)`$ the rounding pair of nonce $`a`$, the number of the mask is:

| Round, values | Mask |
|-|-|
| 5, $`j \lt \mathsf{b}`$ | $`\mathsf{mx}(j)`$ |
| 6, $`j \lt \mathsf{b}`$ | $`\mathsf{wd}\cdot\mathsf{nmx} + 11\mathsf{c}\cdot\mathsf{rp}(j/11\mathsf{c}) + j \bmod 11\mathsf{c}`$ |
| 11, $`j \ge 2\mathsf{G}`$ | $`\mathsf{wd}\cdot\mathsf{nmx} + 11\mathsf{c}K_c + j - 2\mathsf{G}`$ |
| all others | $`\mathsf{wd}(\mathsf{nmx} + \mathsf{nun}) + \mathsf{st}_n + j'`$, with $`j' = j - \mathsf{b}`$ in rounds 5 and 6 and $`j' = j`$ otherwise |

The coordinator interpolates over $`S`$ and adds $`\mathsf{off}_h`$, which gives $`o_{j,h}`$. It *returns* a vector as shares. Polynomial $`u`$ has the values in the slots (at 0, for $`W`$), is 0 at the receivers of rank below $`f`$, and has least degree. Its values go to the receivers of rank $`f`$ or more, by $`u`$, and the others take 0. To $`S`$ it returns:

- in round 3 the roots and then their inverses, as one vector of $`2\mathsf{R}`$ (the coordinator picks the sign, and no party tests it);
- in rounds 4 and 7 to 10 the values $`o`$;
- in round 5 the first $`\mathsf{b}`$ values after $`\mathbf{H}_{256}`$ is applied on each unit, then the rest;
- in round 6 the values $`o_j`$ for $`j \ge \mathsf{b}`$.

To $`W`$ it returns in round 6 each $`o_{\nu,h}`$ as polynomial $`\kappa\nu + h`$.

Let $`a_n`$ be source $`n`$, $`\varrho_n`$ its returned root and $`\bar\varrho_n`$ the returned inverse, and write $`\mathsf{sg}(\lambda, n)`$ for the product $`(\lambda a_n) \cdot \bar\varrho_n`$. A masked relation subtracts the next mask of deal 0, and its result is this mask plus the returned value. The relations of round 4 and those of the kits in rounds 5 to 10 are masked.

- *Logged only.* For each source, $`(a - \varrho) \cdot (a + \varrho)`$ and $`\bar\varrho \cdot \varrho - 1`$.
- *Round 3* gives $`a^2`$ for each source.
- *Round 4.* Value $`j = \mathsf{b}t + \nu`$ is $`\sum_{e \lt 9} \mathsf{sg}(\mathsf{wt}'_e/4, \mathsf{src}(e', \nu))`$ for $`t = 0`$, $`\sum_{e \lt 4} \mathsf{sg}(1, \mathsf{src}(n_w + e, \nu))`$ for $`t = 1`$ and $`\mathsf{sg}(1, \mathsf{src}(n_w + 4, \nu))`$ for $`t = 2`$, with the results $`\mathsf{sm}(t, \nu)`$. Then follow $`\mathsf{sg}(1/2, 4128\mathsf{c} + x) + 1/2`$ for $`x \lt 356\mathsf{G}`$, the bits of the $`\mathsf{G}`$ groups of kits.
- *Round 5.* $`\sum_{e \lt 9} \mathsf{sg}(\mathsf{wt}_e/4, \mathsf{src}(e', \nu)) + \mathsf{sm}(0, \nu) \cdot \mathsf{sm}(1, \nu)`$, not masked; $`\mathsf{mixed}_\nu`$ is value $`\mathsf{mx}(\nu)`$ of deal 0 plus the returned value. Then the relations of the kits.
- *Round 6.* $`\mathsf{sm}(2, \nu) \cdot \sum_{u'} \mathbf{H}^{\rm un}(u, u')\, \mathsf{mixed}_{\mathsf{c}\,\mathsf{unit}(u') + \nu \bmod \mathsf{c}}`$, not masked. In part 1, $`u = 5v + t`$ and $`\mathsf{unit}(u') = 11(u'/5) + u' \bmod 5`$. In part 2, $`u = 6v + t - 5`$ and $`\mathsf{unit}(u') = 11(u'/6) + 5 + u' \bmod 6`$. $`\mathsf{nc}_{\nu,h}`$ is deal 1 at $`\mathsf{un}(11\mathsf{c}\cdot\mathsf{rp}(\nu/11\mathsf{c}) + \nu \bmod 11\mathsf{c}, h)`$ plus the returned value. Then the relations of the kits.
- *Rounds 7 to 10.* Relations of the kits.
- *Round 11.* $`2\mathsf{G}`$ bits, then 123 values for each side, by group. $`\mathsf{td}_{j,h}`$ is $`o_{j,h}`$, plus deal 1 at $`\mathsf{un}(11\mathsf{c}K_c + j - 2\mathsf{G}, h)`$ for $`j \ge 2\mathsf{G}`$.

The vector $`\mathbf{x}`$ of nonce $`a`$ is $`\mathsf{nc}`$ at $`\mathsf{crd}(a, \cdot)`$. Kit $`t`$ is slot $`t \bmod \kappa`$ of group $`t/\kappa`$. Its side $`s \lt 2`$ has bit $`2(t/\kappa) + s`$ and the values from $`2\mathsf{G} + 123(2(t/\kappa) + s)`$ on. The kit is *valid* if both bits are 1.

### 7.4 The circuit of the kits

Group $`\iota \lt \mathsf{G}`$ works on 356 bits, and its bit $`k`$ is the result $`x = 356\iota + k`$ of round 4. The number $`U`$ has the bits 0 to 49. For side $`s`$ put $`\mathsf{pos}_s = 50 + 153s`$. The number $`U'_s`$ has the bits $`\mathsf{pos}_s`$ to $`\mathsf{pos}_s + 49`$, three numbers of 23 bits start at $`\mathsf{pos}_s + 50`$, and the mask $`r_s`$ has the 34 bits from $`\mathsf{pos}_s + 119`$ on.

In a string of bits, $`\mathsf{mon}_X`$ is the product of the bits in the set $`X`$ (1 for the empty set), and the one-hot bit $`\mathsf{oh}(x)`$ is the sum of $`(-1)^{\lvert X \rvert - \lvert x \rvert} \mathsf{mon}_X`$ over the sets $`X`$ that contain the bits set in $`x`$. $`\mathsf{Prod}(o, n)`$ is the list of products of bit $`o + 2d + 1`$ and bit $`o + 2d`$, $`d \lt n`$. $`\mathsf{Join}(\mathsf{lo}, \mathsf{hi})`$ is the list of products $`\mathsf{mon}_X(\mathsf{lo}) \cdot \mathsf{mon}_Y(\mathsf{hi})`$, with nonempty $`X`$ rising in the outer order and nonempty $`Y`$ rising in the inner order.

Each side makes two comparisons with a table of cut points.

- *Comparison U* compares $`U`$ with the table $`F`$, at $`\mathsf{sh} = 42`$. Its *bucket* is the bits 42 to 49, and its digits $`k \lt 7`$ have 6 bits each.
- *Comparison A* of side $`s`$ compares $`U'_s`$ with the table $`A`$, at $`\mathsf{sh} = 46`$. Its bucket is the bits $`\mathsf{pos}_s + 46`$ to $`\mathsf{pos}_s + 49`$, and its digits $`k \lt 16`$ have 3 bits $`b_0, b_1, b_2`$, where $`b_i`$ is bit $`\mathsf{pos}_s + 3k + i`$, or 0 if $`3k + i \ge 46`$.

For a table, $`\mathsf{cut}(\beta)`$ is its entry $`x`$ with $`\lfloor x/2^{\mathsf{sh}} \rfloor = \beta`$, taken modulo $`2^{\mathsf{sh}}`$ (0 if there is none), and $`\mathsf{base}(\beta)`$ is the count of entries $`x`$ with $`\lfloor x/2^{\mathsf{sh}} \rfloor \gt \beta`$. For digit $`k`$, $`\mathsf{sel}(v)`$ is the sum of $`\mathsf{oh}(\beta)`$ of the bucket over the $`\beta`$ for which digit $`k`$ of $`\mathsf{cut}(\beta')`$ is $`v`$, and

```math
\mathsf{lt} = \sum_v \mathsf{sel}(v) \cdot \sum_{x \lt v} \mathsf{oh}(x), \qquad \mathsf{eq} = \sum_v \mathsf{sel}(v) \cdot \mathsf{oh}(v),
```

with $`v`$ rising and $`\mathsf{oh}`$ of digit $`k`$. Here $`\beta' = \beta`$, except in comparison U on side 1, where $`\beta' = 255 - \beta`$ and $`\mathsf{oh}(63 - x)`$ takes the place of $`\mathsf{oh}(x)`$. "Pair $`d`$" of a string is its bits $`2d`$ and $`2d + 1`$.

- *Round 5.* $`\mathsf{Prod}(42, 4)`$; for $`k \lt 7`$, $`\mathsf{Prod}(6k, 3)`$; for each $`s`$: $`\mathsf{Prod}(\mathsf{pos}_s + 46, 2)`$, then for $`k \lt 16`$ the products $`b_1 \cdot b_0`$, $`b_2 \cdot b_0`$, $`b_2 \cdot b_1`$, then $`\mathsf{Prod}(\mathsf{pos}_s + 119, 17)`$.
- *Round 6.* Join of pairs 0 and 1 and Join of pairs 2 and 3 of the bucket of U; for each $`k`$, Join of pairs 0 and 1 of digit $`k`$ of U; for each $`s`$: Join of the two pairs of the bucket of A, for $`k \lt 16`$ the product $`(b_1 b_0) \cdot b_2`$, Less 1 on $`[r_s \lt P]`$ (17 digits), Join of bit 27 and pair 14 of $`r_s`$ (3 products), and Join of pairs 15 and 16 of $`r_s`$.
- *Round 7.* First, for each $`s`$ and $`k = 15`$ down to 0, $`\mathsf{lt}`$ and $`\mathsf{eq}`$ of A (8 products each). Then Join of the low and the high four bits of the bucket of U (225); for $`k \lt 7`$, Join of the low four bits and pair 2 of digit $`k`$ (45); for each $`s`$: Less 2 on $`r_s`$, and Join of bits 27 to 29 and bits 30 to 33 of $`r_s`$ (105).
- *Round 8.* First, for each $`s`$ and $`k = 6`$ down to 0, $`\mathsf{lt}`$ and $`\mathsf{eq}`$ of U (64 products each). Then for each $`s`$: Less 1 on A, Less 3 on $`r_s`$.
- *Round 9.* For each $`s`$: Less 1 on U, Less 2 on A, Less 4 on $`r_s`$.
- *Round 10.* For each $`s`$: Less 2 on U, Less 3 on A, Less 5 on $`r_s`$.
- *Round 11.* Value $`2\iota + s`$ is the $`\mathsf{lt}`$ of $`r_s`$ (no product). From $`2\mathsf{G} + 123(2\iota + s)`$ on stand the value $`E + r`$ below and then, for $`j \lt 122`$, the relation with the two products $`\mathsf{live} \cdot \mathsf{oh}(j)`$ and $`0 \cdot 0`$, where $`\mathsf{oh}(j)`$ is of the bits 27 to 33 of $`r_s`$ and $`\mathsf{live}`$ is the sum of $`\mathsf{oh}(\beta)`$ of the bucket of U over $`\beta' \lt 162`$.

With the upper segment 0 and the lower segment 1 that are left of each comparison, $`E + r`$ is the relation with the products $`(2^{27}\mathsf{eq}^U_0) \cdot \mathsf{lt}^U_1`$ and $`(-2^{23}\mathsf{eq}^A_0) \cdot \mathsf{lt}^A_1`$ and the linear part

```math
2^{27}\Bigl(\sum_\beta \mathsf{base}(\beta')\,\mathsf{oh}(\beta) + \mathsf{lt}^U_0 - 1\Bigr) - 2^{23}\Bigl(\sum_\beta \mathsf{base}(\beta)\,\mathsf{oh}(\beta) + \mathsf{lt}^A_0 - 15\Bigr) + \text{the three numbers} + r_s ,
```

where the first sum is over the table $`F`$ and the bucket of U, and the second over the table $`A`$ and the bucket of A.

Let $`\mathsf{rel}`$ be the count of relations of one group in the round. Relation $`x`$ of group $`\iota`$ has the following number in its round.

| Round | Number |
|-|-|
| 5, 6 | $`\mathsf{b} + \mathsf{rel}\cdot\iota + x`$ |
| 7 | $`64\iota + x`$ for $`x \lt 64`$, else $`64\mathsf{G} + 766\iota + x - 64`$ |
| 8 | $`28\iota + x`$ for $`x \lt 28`$, else $`28\mathsf{G} + 38\iota + x - 28`$ |
| 9, 10 | $`\mathsf{rel}\cdot\iota + x`$ |

### 7.5 Further fields of rounds 3 to 11

Echoes go from all of $`S`$ to $`W`$. Round 3 also carries the echo *dealt* and the rounding, and round 4 the audit (Section 6.2). Round 7 also carries a Sum from $`\mathcal{D}`$, under the pad of round 7, of the $`648K`$ values of $`u'`$: for nonce $`a`$ and $`k \lt 648`$, the 11 products $`(\check{x}_i)_k \cdot (\check{\hat{s}}_i)_{-k}`$, less mask $`648a + k`$. The Word of its reply is all of $`\mathbf{w}^{\rm pub}`$. Round 11 also carries the echo *held*. The Word of its reply has $`o_{j,h}`$ at position $`\kappa j + h`$, and its first $`2\mathsf{G}\kappa`$ values must be bits.

### 7.6 The batch check (rounds 12 to 18)

The check has two parts. The *first part* has columns as in Section 4.3 on the segments $`(2\mathsf{R}, 1)`$, $`(\mathsf{b}, 9)`$, $`(\mathsf{b}, 4)`$, $`(\mathsf{b} + 356\mathsf{G}, 1)`$, $`(\mathsf{b}, 10)`$, $`(\mathsf{b} + 346\mathsf{G}, 1)`$, $`(64\mathsf{G}, 8)`$, $`(766\mathsf{G}, 1)`$, $`(28\mathsf{G}, 64)`$, $`(82\mathsf{G}, 1)`$, $`(2\mathsf{G}, 0)`$, $`(246\mathsf{G}, 2)`$. Its column $`M_2 - 1`$ is special. Entry 0 is $`(\sum_\iota \gamma_c^\iota \mathsf{lin}'_\iota, 1)`$, where $`\mathsf{lin}'`$ is $`\mathsf{lin}`$ less the result for a masked relation and $`\mathsf{lin}`$ otherwise. For $`r \lt \mathsf{c}`$, entry $`r + 1`$ is

```math
\Bigl(-\gamma_c^{\,n_4 - r} \sum_{u \lt 352} \gamma_c^{\,\mathsf{c}u}\, \mathsf{mixed}_{\mathsf{c}u + r},\; \Upsilon_r(\mathsf{pt}_i)\Bigr), \qquad n_4 = 2\mathsf{R} + \mathsf{zr}_4 ,
```

and the entries after entry $`\mathsf{c}`$ are zero. To form $`\Upsilon`$, put $`\gamma_c^{\,r}\varsigma^{h+1}`$ at position $`\mathsf{c}h + r`$, apply $`\mathbf{H}_{256}/256`$ to the first 256 positions, divide by $`\varsigma^{h+1}`$, and interpolate over the slots.

Let $`n_1`$ be the count of relations of the first part. The *second part* has the 242 columns of the one segment $`(648K, 11)`$ of the products of $`u'`$, as in Section 4.3 with $`\iota_0 = n_1`$, and then zero columns up to $`M_2`$, with no special last column. The target is

```math
\mathsf{z} = \sum_t \gamma_c^{\,n_1 + t + 1} u'_t + \sum_h \varsigma^{h+1} \Bigl( \gamma_c^{\,n_4 + \mathsf{b} + 159\mathsf{G}} \sum_\nu \gamma_c^{\,\nu + 1} \mathsf{nc}_{\nu,h} + \gamma_c^{\,n_1 - 248\mathsf{G}} \sum_j \gamma_c^{\,j + 1} \mathsf{td}_{j,h} \Bigr) .
```

- *Round 12.* List from $`\mathcal{D}`$ of $`\gamma_c`$, $`\varsigma`$ (which must not be 0) and $`\gamma_q`$.
- *Rounds 13 and 15.* Sum from $`S`$, under the pad of the round over $`S`$, of $`L^\varsigma_i \mathsf{H}_1 + L_i(\mathsf{H}_2 - \mathsf{mask})`$, where $`\mathsf{H}_1`$ and $`\mathsf{H}_2`$ are the polynomial of the fold ($`\mathsf{H}`$ in round 13, $`\mathsf{H}'`$ in round 15) for the first and the second part, and $`L^\varsigma_i = \sum_h \varsigma^{h+1} \mathsf{lag}(S, i, \mathsf{sl}_h)`$. Points, masks, the shares $`[\mathsf{H}]`$ (at $`W`$) and the values $`[\mathsf{H}(1)]`$, with the weights $`\gamma_c^{\,j}`$, and $`[\mathsf{H}'(1)]`$ are as in Section 4.3. The second part folds with $`\mathsf{x}'_0`$ and $`\mathsf{y}'_0`$.
- *Rounds 14 and 16.* Lists from $`\mathcal{D}`$ of $`\gamma'_c`$ and of $`\gamma''_c`$, which must not lie in $`\lbrace 1, \dots, M_2 \rbrace`$.
- *Round 17.* Echo *open*. Each party lists $`\mathsf{x}`$, $`\mathsf{y}`$ and $`\mathsf{Comb}`$ on $`\gamma_c`$ and the blind of deal 0 over deal 0 but its blind and over all values returned to $`S`$. A party of $`W`$ adds $`\mathsf{x}'`$, $`\mathsf{y}'`$, the folded target $`\mathsf{z}''`$, $`\mathsf{Comb}`$ on $`\gamma_c`$ and the blind of deal 1 over deal 1 but its blind and over the values returned to $`W`$, and modulo $`q`$ $`\mathsf{Comb}`$ on $`\gamma_q`$ and the blind of deal 2 over the $`\hat{\mathbf{y}}`$. The tests are $`\mathsf{Fit}(S, \bar{f})`$ on the first 36 values, $`\mathsf{Fit}(W, f)`$ on the rest, and $`\sum_h \varsigma^{h+1} \mathsf{x}(\mathsf{sl}_h)\mathsf{y}(\mathsf{sl}_h) + \mathsf{x}'\mathsf{y}' = \mathsf{z}''`$, where $`\mathsf{z}'' = \mathsf{H}'(\gamma''_c)`$. Helpers make all tests but those of tags.
- *Round 18.* Echo *committed*. Helpers end.

Rounds 19 and 20 load the key (Section 6.3).

## 8. The online phase

A phase runs among the holders $`W`$ of a ready batch. For holder $`i`$, $`G`$ is $`W`$ without $`i`$, rising. In Sections 8 and 9 parties are named by their indices, *place* means a place of the chain of attempts, $`U`$ and $`A`$ are sets of holders, and $`\mathbf{A}`$ is the matrix.

### 8.1 Items, sets and kits

An *item* is a nonce item $`a + 32\,\mathsf{gen}`$ (nonce $`a`$ after $`\mathsf{gen}`$ reclaims) or $`1024 + p`$ for the phase number $`p`$. Place $`j \lt 3`$ has the challenges $`g = 2j + s`$, $`s \lt 2`$. A phase number $`p \lt \min(24, \lfloor n_{\rm v}/3 \rfloor)`$ owns the late coin $`\psi_p`$ (the uniform values $`10p, \dots, 10p + 9`$ of deal 1) and the entries $`3p`$, $`3p + 1`$ and $`3p + 2`$ (counted from 0) of the rising list of valid kits. *Side $`g`$ of $`p`$* is side $`g \bmod 2`$ of entry $`3p + \lfloor g/2 \rfloor`$. Its value 0 is $`E + r`$, and its value $`1 + k`$ is $`\mathsf{cell}_k`$.

A set of parties is encoded in 16 bytes, with party $`k`$ at bit $`k \bmod 8`$ of byte $`\lfloor k/8 \rfloor`$ (by index, not by position). A set $`Y`$ is *a quorum for $`A`$ at $`i`$* if the holders that are $`i`$ or in $`Y`$ ($`i`$ counts once) number $`n_{\mathrm{q}}`$ or more, and $`T`$ or more of them are in $`A`$. The view tags of a phase are $`\mathsf{vt}(j, i) = \mathsf{C}_{81}(k_{ij}; \mathsf{th}_1, j, i, 2)`$. For ten values $`x`$, $`\mathsf{enc5}(x)`$ is $`\mathsf{le}(5, x_k)`$ for each value (`six` in Lean). In an input of $`H`$, the arguments before and after $`\mathsf{enc5}(\cdot)`$ are one byte each.

### 8.2 The request: `begin` and `assist`

`inp` is $`U`$, $`A`$ and the items $`I`$, as $`\mathsf{le}(2, \text{item})`$ each, and `msg` is $`M'`$. `begin` counts as the approval of $`(A, \mathsf{pk}, M')`$ and follows it (D8). `assist` needs no approval. Unless all of these tests pass, the call changes nothing and the reply is empty:

1. the process is a ready holder;
2. `inp` has an even length of 32 bytes or more;
3. $`I`$ is rising, with 1 to 3 items below 1024 that have distinct $`a`$ and then one item $`1024 + p`$, all unused;
4. all bits of $`U`$ and of $`A`$ are those of holders;
5. $`U`$ is a quorum for $`A`$ at $`i`$;
6. $`i \in A`$ for `begin`, and $`i \notin A`$ for `assist`;
7. $`M'`$ does not start with the byte 255.

Then the kept verdict applies (Section 6.3). Both calls mark $`I`$ as used. The $`n`$ nonces are $`a_0, \dots, a_{n-1}`$. Put $`\mu = H(H(\mathsf{pk}), M')`$, let $`\mathsf{th}_1`$ be the hash of label 67 on the $`\mathsf{th}`$ after the reply to *loaded*, and put $`\mathsf{th}_2 = \mathsf{C}_{66}(\mathsf{th}_1, \text{11 zero bytes}, 0)`$.

*Message 1* is $`\mathsf{vt}(i, j)`$ for all $`j \in G`$, then 64 zero bytes, $`\mathsf{encP}`$ of the share of $`\psi_p`$ and the tags of the echo *late coin* on $`\mathsf{th}_2`$ for all $`j \in G`$, these three XORed with $`\mathsf{C}_{82}(\mathsf{sum}; \mathsf{th}_1, i, 2)`$. The *seal key* $`\mathsf{sum}`$ is the XOR of $`\mathsf{vt}(j, i)`$ over $`j \in G \cap U`$. The turn is 1.

### 8.3 The steps of `phase`

`inp` is $`p`$ and $`r`$, one byte each, and then the rest. Before any write and any use of a secret the call tests that $`p \lt 24`$; that the phase with the item $`1024 + p`$ was begun (this has a mark of its own, and a blank entry is no phase) and has not ended; that $`r \le 3`$ and the turn equals $`\max(r, 1)`$; that lengths and encodings are exact; that $`\mathsf{lk} \lt 4^n`$ if $`r = 2`$; and that $`j \lt n`$ if $`r = 3`$. Otherwise nothing changes and the reply is empty. `phase` never ends a phase or a process and keeps no verdict. Its calls can be repeated without end, so all calls of Section 8 take time independent of secrets (all slots and bytes are compared, and neither the count nor the failed test becomes visible) and reveal only verdict and reply.

**Unseal ($`r = 0`$).** The rest is 64 bytes for each $`j \in G`$, and the call changes nothing. $`U'`$ is the set of $`j`$ whose slot is $`\mathsf{vt}(j, i)`$. The reply is the encoding of $`U'`$ and, only if $`U'`$ is a quorum for the $`A`$ of this phase, the seal key.

**Counted opening ($`r = 1, 2`$).** $`\mathsf{com}`$ has no Sum, the Word 0 and, for each holder, an entry of 10 or $`2n`$ values modulo $`P`$ and none modulo $`q`$. $`\mathsf{prv}`$ is 22 zero bytes and then the tags with the count $`m_W - 1`$: for each $`j \in G`$ the byte $`j`$ and a slot of 32 bytes. There is no hash list. The index bytes of $`\mathsf{com}`$ are exactly $`W`$, and those of $`\mathsf{prv}`$ exactly $`G`$ (never $`i`$). Where no tag came, only the 32 bytes of the tag are zero. The tests are that $`2f`$ or more slots hold the tag of $`j`$ for $`i`$ on this $`\mathsf{th}`$, the name and entry $`j`$ of $`\mathsf{com}`$; Own; and $`\mathsf{Fit}(W, f)`$ on all $`m_W`$ entries. A failed test (seal key, count, Own or Fit, in one verdict and with no complaint), or the lack of a pair of challenges, changes nothing and has an empty reply, and the call can come again. Before the verdict and, at $`r = 1`$, before all $`n`$ pairs stand, nothing is erased, no value that a later call reads is written, and no byte of a message stands outside the secret array.

**Reply 1 ($`r = 1`$).** The rest is $`\mathsf{com}`$, $`\mathsf{prv}`$ and $`\mathsf{sum}`$ (64 bytes). The holder tests $`\mathsf{sum}`$ and the counted opening *late coin* on $`\mathsf{th}_2`$. The verdict is revealed first, and PickTwo runs after a pass. $`\psi`$ is the list of values of $`\mathsf{com}`$. In the late shift $`\mathbf{d}_j`$, coefficient $`n \bmod 256`$ of polynomial $`2 + n/256`$ is bit $`n`$ (bit $`n \bmod 8`$ of byte $`n/8`$) of $`H(255, \mathsf{enc5}(\psi), j)`$. With $`\mathsf{rd}(w) = \lfloor (2^{15} w + q)/2q \rfloor \bmod 2^{14}`$, PickTwo runs for each $`j \lt n`$ as follows.

1. Put $`\tilde{\mathbf{w}} = \mathsf{rd}((\mathbf{w}_{a_j} + \mathbf{A}\mathbf{d}_j) \bmod q)`$. For each offset $`k \lt 8192`$ put $`\mathbf{p}_k = \tilde{\mathbf{w}} + \mathsf{rd}(X^{k \bmod 512}\mathbf{A}_0) + \mathsf{rd}(X^{k/512}\mathbf{A}_1) \bmod 2^{14}`$, where $`\mathbf{A}_0`$ and $`\mathbf{A}_1`$ are the first two columns of $`\mathbf{A}`$. Its score is the sum of $`\max(0, \lvert x \bmod^{\pm} 1024 \rvert - 390)^2`$ over the entries $`x`$ of $`\mathbf{p}_k`$.
2. For each of the 32 best offsets by (score, $`k`$), form $`\mathbf{w}_1 = \lfloor ((\mathbf{p}_k + 512) \bmod 2^{14})/1024 \rfloor`$, $`\tilde{c} = H(\mu, \mathsf{w1Encode}(\mathbf{w}_1))[0{:}48]`$ and $`c`$. If two of the 32 vectors $`\mathbf{w}_1`$ are equal, there is no pair.
3. Keep, in order, each $`c`$ with 49 nonzero coefficients and $`\sum_{l=1}^{127} (cc^\ast)_l^2 \le 1450`$.
4. Go through the kept $`c`$, and for each take the first earlier kept $`c'`$ for which $`y = (c' + c)(c' + c)^\ast`$ and $`z = 13984475 - 114679\, y_0`$ satisfy $`z \ge 0`$ and $`4 \cdot 1045557020 \sum_{l=1}^{127} y_l^2 \le z^2`$. The first hit gives $`(c_{2j}, c_{2j+1}) = (c', c)`$. With no hit there is no pair.

If one place has no pair, the phase has none. Otherwise *message 2* goes in the clear. It is $`\mathsf{encP}`$ of the shares of

```math
v_g = (E + r \text{ of side } g \text{ of } p) - \Bigl(\langle c_g, u_{a_j} \rangle + (c_g c_g^\ast)_0 \Gamma_0 + 2\sum_{k=1}^{127} (c_g c_g^\ast)_k \Gamma_k\Bigr), \qquad g \lt 2n,\; j = \lfloor g/2 \rfloor ,
```

followed by the tags of the echo *test values*, whose name lists the $`2n`$ challenges, on $`\mathsf{th}_3 = \mathsf{C}_{66}(\mathsf{th}_2, \mathsf{com}, 0)`$ for all $`j \in G`$. The turn is 2.

**Reply 2 ($`r = 2`$).** The rest is the byte $`\mathsf{lk}`$, $`\mathsf{com}`$ and $`\mathsf{prv}`$, with no $`\mathsf{sum}`$. The holder tests the counted opening *test values* on $`\mathsf{th}_3`$, and the $`v_g`$ are the values of $`\mathsf{com}`$. The value $`v_g`$ admits cell $`k \lt 122`$ if $`W_{\rm lo} \le \mathsf{dn} \le \mathsf{up} \lt W_{\rm hi}`$, where $`\mathsf{up} = (v_g - 2^{27}k) \bmod P`$, $`\mathsf{dn} = (v_g - \min(2^{27}(k + 1), P) + 1) \bmod P`$, $`W_{\rm lo} = 2657569003`$ and $`W_{\rm hi} = 9000416779`$. $`B_g`$ is the sum of the admitted cells of side $`g`$, the verdict is $`b_j = B_{2j} - B_{2j+1}`$, and $`x_j`$ is the own share of $`b_j`$. *Message 3* has at most 74,732 bytes and consists of:

1. part 0 in the clear;
2. for $`j = 1, \dots, n - 1`$, 64 zero bytes and part $`j`$, XORed with the blocks $`H(250 - 2j - \lfloor c/256 \rfloor, \mathsf{enc5}(K_{j-1}(0)), c \bmod 256)`$, $`c = 0, 1, \dots`$, cut to this length;
3. for $`g = 0, \dots, 2n - 1`$, the encrypted response of $`g`$, whole if bit $`g`$ of $`\mathsf{lk}`$ is set and otherwise its first 64 bytes.

The turn is 3.

**Check of terms ($`r = 3`$).** The rest is the byte $`j`$ and one string $`\mathsf{encP}`$ of $`11(m_W - 1)`$ values, 11 for each $`k \in G`$ in turn: $`x'_k`$, then $`y_{k,0}, \dots, y_{k,9}`$. The call changes nothing and reads no share. For each $`k \in G`$ the reply has 32 zero bytes if $`y_{k,e} = \mathsf{a}^{ik}_{j,e} x'_k + \mathsf{z}^{ik}_{j,e}`$ for all ten $`e`$. Otherwise it has the *ticket* $`\mathsf{C}_{74}(k_{ik}; \mathsf{rid}, i, i, 14, \mathsf{encV}(\cdot))`$ on the 14 values $`k, p, j, x'_k, y_k`$ modulo $`P`$. There is one verdict for each $`k`$, revealed by the reply alone, and no verdict, exit or time depends on a single $`e`$.

### 8.4 Pair values, keys and parts

For an owner $`\ell`$ and a peer $`k`$, the pair value $`\mathsf{pv}(\ell, k, n)`$ is value $`\mathsf{base} + 8192p + n`$ of the stream $`\mathsf{C}_{75}(k_{\ell k}; \mathsf{rid}, \mathsf{lo}, \mathsf{hi}, 0)`$, with $`\mathsf{base} = 2^{18}`$ if $`\ell \lt k`$ and $`2^{19}`$ otherwise, so that the two ends of a pair have separate ranges. For $`j \lt 3`$ and $`e \lt 10`$,

```math
\begin{aligned}
\mathsf{a}^{\ell k}_{j,e} &= \mathsf{pv}(\ell, k, 7740 + 20j + e), & \mathsf{ka}_{j,e} &= \textstyle\sum_{k \in G} \mathsf{pv}(i, k, 7680 + 20j + e), \\
\mathsf{z}^{\ell k}_{j,e} &= \mathsf{pv}(\ell, k, 7750 + 20j + e), & \mathsf{kz}_{j,e} &= \textstyle\sum_{k \in G} \mathsf{pv}(i, k, 7690 + 20j + e),
\end{aligned}
```

with sums modulo $`P`$. For each $`j`$ and $`e`$ apart, owner $`i`$ forms two key polynomials. The slope $`\mathsf{A}_{j,e}`$ has degree at most $`f`$ and passes through $`(0, \mathsf{ka}_{j,e})`$ and $`(\mathsf{pt}_k, \mathsf{a}^{ik}_{j,e})`$ for the first $`f`$ parties $`k`$ of $`G`$. The offset $`\mathsf{Z}_{j,e}`$ has degree at most $`2f`$ and passes through $`(0, \mathsf{kz}_{j,e})`$ and $`(\mathsf{pt}_k, \mathsf{z}^{ik}_{j,e})`$ for the first $`2f`$ parties of $`G`$ (up to 127 points). The points are those of Section 1.1 and never positions in a list. The key $`K_j(o)`$ has the ten values $`o\,\mathsf{ka}_{j,e} + \mathsf{kz}_{0,e} + \dots + \mathsf{kz}_{j,e}`$. The accept key of challenge $`2j`$ is $`K_j(1)`$, that of challenge $`2j + 1`$ is $`K_j(-1)`$, and the reject key $`K_j(0)`$ encrypts part $`j + 1`$.

*Part $`j`$* is one string $`\mathsf{encP}`$ of $`1 + 10(3m_W - 3f - 2)`$ values, with each group ordered by index and then by $`e`$:

1. $`x_j`$;
2. the terms $`\mathsf{a}^{\ell i}_{j,e} x_j + \mathsf{z}^{\ell i}_{j,e}`$ for $`\ell \in G`$;
3. the own point $`\mathsf{A}_{j,e}(\mathsf{pt}_i)\, x_j + \mathsf{Z}_{j,e}(\mathsf{pt}_i)`$;
4. the corrections $`\mathsf{A}_{j,e}(\mathsf{pt}_k) - \mathsf{a}^{ik}_{j,e}`$ for the parties of $`G`$ after the first $`f`$;
5. the corrections $`\mathsf{Z}_{j,e}(\mathsf{pt}_k) - \mathsf{z}^{ik}_{j,e}`$ for those after the first $`2f`$.

The *encrypted response* of challenge $`g`$, with $`j = \lfloor g/2 \rfloor`$ and $`K`$ its accept key, has 3,904 bytes. It is 64 zero bytes and $`\mathsf{encQ}`$ of the first 1,280 values of the share of $`\hat{\mathbf{y}}_{a_j}`$ plus $`c_g`$ times the share of $`\mathbf{s}_1`$ modulo $`q`$, XORed with $`H(254 - g, \mathsf{enc5}(K), 0), \dots, H(254 - g, \mathsf{enc5}(K), 60)`$.

Keys and key polynomials are formed from $`\mathsf{rid}`$, $`p`$ and the pairwise keys in each call that needs them, and are never stored. Except for the keys $`K_j(b_j)`$ that open, they are as secret as the share for ever, since the two responses of a place use one nonce and a reclaimed nonce is encrypted again. A pair $`(\mathsf{a}, \mathsf{z})`$ is applied to one share $`x`$ only.

### 8.5 Reclaim: `free`

`inp` has 48 bytes: $`p`$, $`g`$ and a bit, one byte each, and $`\mathsf{encP}(x)`$ of 10 values. Nothing changes unless $`p \lt 24`$, the phase was begun and has not ended, the bit is at most 1 and the encoding is valid, also for $`g \ge 2n`$.

- If $`g \ge 2n`$, the phase ends at any turn, no item is reclaimed and the reply is empty.
- Otherwise, before turn 3 nothing changes and no key is tested.
- At turn 3, suppose that all 10 values of $`x`$ are the own accept key of challenge $`g`$ of this $`p`$. The reply is the whole encrypted response of $`g`$, formed before the erasure (bit 1), or empty (bit 0). For the places after $`\lfloor g/2 \rfloor`$, the items $`a + 32(\mathsf{gen} + 1) \lt 1024`$ turn unused if they were never used. The phase ends.
- At turn 3, any other $`x`$ ends the process, and this is revealed at once.

An item $`1024 + p`$ and the places up to $`\lfloor g/2 \rfloor`$ are never reclaimed. A phase ends by `free` only.

### 8.6 State and erasure

A call *changes nothing* if it writes no value that a later call reads. Scratch in the public array may change, and the store keeps no reply. Phases interleave. Each keeps, in an area of its own that is found by $`p`$, its marks (begun, ended), the turn, $`I`$, $`A`$, $`\mu`$, $`\mathsf{th}_1`$ (up to reply 1), $`\mathsf{th}_2`$ or $`\mathsf{th}_3`$, the $`c_g`$ (up to its end), the entry of message 2 and, in the secret array, the seal key. No phase changes the $`\mathsf{th}`$ of the batch.

Message 3 erases the late coin of $`p`$ (ten values) and the kits of its $`n`$ places, and no others. The end of a phase, at any turn, erases the same values, and $`u`$ and $`\hat{\mathbf{y}}`$ of each listed nonce that is not reclaimed. The mark of the end outlasts the erasure.

The public array and the revealed values hold only $`\mathsf{ek}`$, head, task, key, nonce, $`\mathsf{rid}`$, $`\mathsf{th}`$, state, turns, marks, sets of parties, the list of valid kits, values of replies, $`\mathbf{w}_a`$, items, $`\mu`$, the $`c_g`$, revealed verdicts and finished messages. The seal key (until unseal reveals it), expected tags, the kept verdict, pair values, keys, shares and texts before their encryption are secret.

### 8.7 The coordinator in a phase

[COORDINATOR.md](COORDINATOR.md) gives the rules in full. The coordinator opens message 1 of $`i`$ with the XOR of the tags of $`U`$ for $`i`$, or with the seal key from unseal. It decodes the entries of each opening at degree $`f`$, on $`2f + 1`$ or more agreeing entries that came. It fills $`\mathsf{com}`$ with the values of the polynomials at all holders, and $`\mathsf{prv}`$ with the tags of the senders of true entries.

For $`j = 0, 1, \dots`$ it decodes $`b_j(X)`$ from the $`x_j`$ of the open parts. For each owner $`\ell`$ and each $`e`$, the release polynomial $`\mathsf{F} = \mathsf{A}_{j,e} b_j + \mathsf{Z}_{j,e}`$ has degree at most $`2f`$. Its value at $`\mathsf{pt}_\ell`$ is the own point. Its value at a peer with a true entry $`x`$ is the term, plus $`x`$ times the correction of $`\mathsf{A}_{j,e}`$, plus the correction of $`\mathsf{Z}_{j,e}`$, where a missing correction is 0. $`\mathsf{F}(0)`$ plus $`K_{j-1}(0)`$ (nothing for $`j = 0`$) is $`K_j(b_j)`$. This key is tested on the zero bytes of part $`j + 1`$ if $`b_j = 0`$ (at $`j = n - 1`$ the phase ends with $`g = 6`$), of the encrypted response $`2j`$ if $`b_j = 1`$, or of the encrypted response $`2j + 1`$ if $`b_j = -1`$. Where $`\mathsf{F}`$ does not decode, a check of terms sorts the terms.

At the first $`b_j \ne 0`$, with $`g`$ the challenge that it names, the coordinator interpolates at 0 over $`f + 1`$ opened responses of $`g`$ (`free` with bit 1 gives more). $`\mathbf{z}`$ is the centred sum of this vector, the first part of $`\bar{\mathbf{y}}^{\rm rnd} + \mathsf{Round}(\mathbf{x} - \hat{\mathbf{x}}, 0)`$, $`\mathbf{d}_j`$ and $`(X^{k \bmod 512}, X^{k/512}, 0, 0, 0)`$ for the offset $`k`$ of $`c_g`$. The hint is $`[\mathsf{HighBits}(\mathbf{A}\mathbf{z} - c_g \mathbf{t}_1 2^{13}) \ne \mathbf{w}_1]`$, with $`\mathbf{t}_1`$ from $`\mathsf{pk}`$. It may have at most 55 ones, and $`\lVert\mathbf{z}\rVert_\infty \lt 2^{19} - 196`$. The entry `j_asm` of the program runs these steps after the interpolation. The signature is output if Verify_internal accepts it, and D8 says how users of $`\mathsf{pk}`$ verify. `free` carries a tested key, or $`g = 6`$ with ten zeros for $`x`$.

## 9. Disputes: the entry `hear`

A dispute on a tag can open the pairwise key of a false accuser. It is the option of [section 8 of the specification](../../../specs/moulin-quorum.md#8-option-a-dispute-on-a-tag), which is off: the calling program never calls `hear` (D5). This section gives the bytes of the entry, which stays in the binaries.

A call of `hear` has no process, store, coins or approval, and changes nothing. `inp` is the name (64 bytes), the own index, the kind and the rest. `msg` and `priv` are the public and the secret part of the stored share. The values $`d`$, $`f`$, $`N`$ and the own index $`\mathsf{me}`$ come from the own, intact stored share and never from a request, since a lower $`f`$ or a higher $`N`$ opens pairwise keys (D3). The call tests the exact lengths of `msg` and `priv`, the head as at a start, $`\mathsf{me} \lt N`$, that name and index in `inp` are those of the stored share, and that the kind is at most 4. Indices are bytes and are tested to be below $`N`$, lists rise by index, and lengths are exact. A failed test gives an empty reply unless the table below says otherwise. $`k_l`$ is the key in the stored share for party $`l \ne \mathsf{me}`$. The own slot and the slots from $`N`$ on are never read.

- The *fingerprint* $`\mathsf{fp}(k; a, b)`$ is the first 64 bytes of $`\mathsf{C}_{77}(\mathsf{C}_{73}(k; \mathsf{name}, \mathsf{lo}, \mathsf{hi}); \mathsf{name}, \mathsf{lo}, \mathsf{hi})`$.
- The digest $`\mathsf{dg}`$ is $`\mathsf{C}_{71}(\mathsf{cl})`$ for a claim $`\mathsf{cl}`$, and $`\mathsf{C}_{71}(2, \mathsf{name}, \mathsf{me}, \text{the } N - 1 \text{ fingerprints})`$ for a row.
- The context is $`\mathsf{cx} = \mathsf{C}_{71}(1, \mathsf{le}(8, d), \mathsf{name}, \mathsf{dg})`$.
- A *note* is $`\mathsf{note}(k; \mathsf{from}, \mathsf{to}, \mathsf{who}) = \mathsf{C}_{74}(k; \mathsf{cx}, \mathsf{from}, \mathsf{to}, 14, \mathsf{encV}(\cdot))`$ on the one value $`\mathsf{who}`$ modulo $`P`$. Notes have $`\mathsf{from} \ne \mathsf{to}`$ and one value, while tickets have $`\mathsf{from} = \mathsf{to}`$ and 14 values.

A *claim* is the string $`\mathsf{cl} = 5, \mathsf{name}, i, j, \mathsf{fp}, \mathsf{ty}, X, \upsilon'`$, with a fingerprint of 64 bytes. It says that $`\upsilon'`$ is not the value $`\upsilon`$ that $`k_{ij}`$ gives.

| $`\mathsf{ty}`$ | $`X`$ | $`\upsilon`$ under the key $`k`$ | Bytes |
|-|-|-|-|
| 0 | $`y`$ (64 bytes), $`\mathsf{use} \le 2`$ | $`\mathsf{C}_{83}(\mathsf{C}_{81}(k; y, j, i, \mathsf{use}); y, j, i)`$ | 64 |
| 1 | $`\mathsf{th}`$ (64 bytes), the name of an echo, $`\mathsf{encV}(x)`$ | $`\mathsf{C}_{74}(k; \mathsf{th}, j, i, \text{name}, \mathsf{encV}(x))`$ | 32 |
| 2 | $`\mathsf{rid}`$ | $`\mathsf{C}_{77}(\mathsf{C}_{73}(k; \mathsf{rid}, \mathsf{lo}, \mathsf{hi}); \mathsf{rid}, \mathsf{lo}, \mathsf{hi})`$ | 192 |
| 3 | $`\mathsf{rid}`$, $`p \lt 24`$, $`h \lt 3`$, $`\mathsf{encP}(x')`$ (5 bytes) | $`\mathsf{encP}`$ of $`\mathsf{a}^{ij}_{h,e} x' + \mathsf{z}^{ij}_{h,e}`$, $`e \lt 10`$, in the run $`\mathsf{rid}`$ | 45 |

For $`\mathsf{ty} = 1`$ the name is at most 16 and not 14, the name 16 has a count of at most 6 and bytes in $`\lbrace 0, 1, 255 \rbrace`$, and $`\mathsf{encV}(x)`$ is read as in replies, with at most $`2^{15}`$ values for each modulus. For $`\mathsf{ty} = 3`$, $`x'`$ and $`\upsilon'`$ are valid encodings. *Accuse* and *show* first test the whole form of the claim (first byte, name, $`\mathsf{ty} \le 3`$, and all bounds, lengths and encodings above) and refuse alike. They form $`\upsilon`$ by one routine, from the claim and the key alone, with $`i`$ and $`j`$ from the claim and never from $`\mathsf{me}`$. No other value of a pairwise key is tested.

| Kind | Rest | Tests, in order | Reply |
|-|-|-|-|
| 0, row | | | $`\mathsf{fp}(k_l; \mathsf{me}, l)`$ for all $`l \ne \mathsf{me}`$, then $`\mathsf{note}(k_l; \mathsf{me}, l, \mathsf{me})`$ for all $`l \ne \mathsf{me}`$ |
| 1, accuse | $`\mathsf{cl}`$; for $`\mathsf{ty} = 3`$ then 32 bytes | $`i = \mathsf{me} \ne j`$; for $`\mathsf{ty} = 3`$ the bytes are the ticket $`\mathsf{C}_{74}(k_j; \mathsf{rid}, i, i, 14, \mathsf{encV}(j, p, h, x', \text{values of } \upsilon'))`$; $`\upsilon' \ne \upsilon`$ ($`\upsilon`$ is formed twice, and both are equal); $`\mathsf{fp}`$ is that of $`k_j`$; one verdict | $`\mathsf{note}(k_l; \mathsf{me}, l, \mathsf{me})`$ for all $`l \ne \mathsf{me}`$ |
| 2, witness | $`i, j, \mathsf{dg}`$, 32 bytes | $`i \ne \mathsf{me}`$, $`i \ne j`$ | if the bytes are $`\mathsf{note}(k_i; i, \mathsf{me}, i)`$: the byte 1 and, if $`\mathsf{me} \ne j`$, $`\mathsf{note}(k_j; \mathsf{me}, j, i)`$; else the byte 0 |
| 3, show | $`\mathsf{cl}`$, $`N`$ slots of 32 bytes | $`j = \mathsf{me} \ne i`$; slot $`i`$ holds $`\mathsf{note}(k_i; i, \mathsf{me}, i)`$, or $`f + 1`$ slots $`l \notin \lbrace i, \mathsf{me} \rbrace`$ hold $`\mathsf{note}(k_l; l, \mathsf{me}, i)`$; $`\mathsf{fp}`$ is that of $`k_i`$; $`\upsilon' = \upsilon`$; one verdict | $`k_i`$ (64 bytes, a public reply) |
| 4, held | $`i, \mathsf{dg}`$, $`N`$ slots of 32 bytes | $`i \ne \mathsf{me}`$ | the byte 1 if the slots pass as in show, else 0 |

Slot $`\mathsf{me}`$ is not read. All comparisons take constant time, on one copy of the claim and of each key, and a call reveals only its verdict and reply. Accuse, witness and show mask their reply by a second verdict, but a single fault in `hear` can still open a pairwise key (D10). Each change of the form of a claim, of $`\mathsf{ty}`$ or of $`\upsilon`$ takes a new first byte of claims, above 5, and a new form of head (such as $`64 + f`$ for the byte of $`f`$); otherwise pairwise keys can open. Notes, $`\mathsf{cx}`$ and fingerprints never change.

## 10. Resharing and the coordinator of runs

### 10.1 Resharing (7 rounds)

Let $`\mathbf{k}`$ be the stored vector of an old party and $`f'`$ the degree of the new committee. Each step runs once for each modulus.

- *Round 2.* All of $`S`$ deal as in Section 4.1, with $`\mathsf{wd} = m - f`$. The deal *plain* goes to $`S`$ at degree $`f`$ and holds a coin $`\gamma`$ and a blind $`\hat{b}`$, in $`\mathbb{E}'`$ (32 values) and in $`\mathbb{E}'_q`$ (64 values). The deal *kept* goes to $`S'`$ at degree $`f'`$ and holds a mask $`\hat{\mathbf{k}}`$ and a blind $`\hat{b}'`$ (2,960 values modulo $`P`$ and 1,312 modulo $`q`$).
- *Round 3.* Echo *dealt*, from all to all.
- *Round 4.* Sum from $`S`$ of $`L_i(\mathbf{k}, \hat{b})`$ less the dealer's parts $`\mathsf{pt}_i^{\,h} p_{i,u}(0)`$ of *kept*, with late pads over $`S`$. The reply holds $`(\mathbf{d}, d_b)`$.
- *Round 5.* Echo *coin* from $`S`$ to all, tested by $`\mathsf{Fit}(S, f)`$.
- *Round 6.* Echo *rows* to $`S'`$: $`\mathsf{Comb}(\gamma, \hat{b}; \mathbf{k})`$ from $`S`$ and $`\mathsf{Comb}(\gamma, \hat{b}'; \hat{\mathbf{k}})`$ from $`S'`$. The tests are $`\mathsf{Fit}(S, f)`$, $`\mathsf{Fit}(S', f')`$, and that the old value less the new one is $`\mathsf{Comb}(\gamma, d_b; \mathbf{d})`$. The processes of old parties end, and their stored shares stay until D9 lets them go.
- *Round 7.* New parties write $`\hat{\mathbf{k}} + \mathbf{d}`$ under the name $`\mathsf{th}`$, beside earlier stored shares (D3), and send the echo *stored* among $`S'`$. They report once its reply has passed, and never from the stored share alone.

### 10.2 The coordinator of a run

The coordinator opens a round with the view tags: $`\mathsf{sum}`$ for $`i`$ is the XOR of the tags for $`i`$, and 64 zero bytes must come out. It adds Sums, copies entries, and hands on pieces, symbols and tags. It forms each hash list from the private parts; for a place that gets no reply, the hash is of its $`\mathsf{sum}`$ and of an empty private part, which is 24 zero bytes. $`\bar{\mathbf{y}}^{\rm rnd}`$ is the sum of the Tells of $`\mathcal{D}`$ in round 3.

In the audit the seeds must meet their hashes and the shares of each row must pass $`\mathsf{Fit}(W, f)`$. For a row $`\mathbf{v}`$ with the values $`\phi`$ modulo $`P`$ and $`\phi'`$ modulo $`q`$, and $`\mathbf{dt}`$ the sum of the recomputed dithers, the value $`x = P(\langle\mathbf{v}, \bar{\mathbf{y}}^{\rm rnd}\rangle + \phi') - q\phi - \langle\mathbf{v}, \mathbf{dt}\rangle`$, centred modulo $`Pq`$, must satisfy

```math
500\, x^2 \le 8027 \cdot 2816 \cdot K_a (2f + 1) P^2 .
```

A failed key generation starts again with new coins and new approvals (D2), and after round 27 stored shares may stand (D9). Runs need all their places, so a place that is silent before its last message ends the run without a result.

### 10.3 Findings in a batch

These rules adapt sections 2, 9, 10 and 15 of majority Moulin's specification. Findings convince the coordinator only. They hold only if it has the true public part of the stored share and no store was cloned or rolled back without its hash chain (D11). The theorems on names in batches cover runs without clones only ([RULES.md](../RULES.md), Section 7). A place stands for the party or its link.

Before a reply the coordinator makes the public tests (roots, audit, bits, coins, the last lists of shares). If one fails up to round 17, it sends `close` in place of the reply. Three kinds of event are findings at once and end the search.

- *Silence,* which includes an empty answer in a round, to `close` or to `handed`. Silence is no evidence of a fault.
- *A complaint,* which gives a pair in dispute. A complaint on a sender with no tag in the last reply is a false form.
- *A false form or a false seed.* A seed is false at once if it meets none of its sender's hashes, and any other mismatch leads to `close`. A sealed text is read only where its zero bytes come out.

Among the answers to the reply to *loaded*, $`[j]`$ for another holder $`j`$ names a pair, an empty answer names nothing, and any other answer names its place. Zero bytes that fail lead to `handed` (under the option of Section 9, to a dispute on each tag), or to the hashes of label 83 in a last message or disclosure. There a miss names the pair, and if no tag misses, the place whose zero bytes fail is named.

On disclosures the coordinator tests seeds and run keys against their hashes. (The hashes from the two ends of a pair are compared in round 2, and a difference names the pair.) If all disclosures came and none names, it replays the steps of each place whose disclosure opens, on its secrets and replies, and the places whose text without tags differs are cheaters. No text before the Spread *load* reads the share. The shares of *load* name a place only if it misses a polynomial of degree at most $`f`$ through $`2f + 1`$ of them, which never happens if $`\lvert W \rvert = 2f + 1`$. The symbols of *loaded* are compared with those of the values of *load*.

[COORDINATOR.md](COORDINATOR.md) gives the rules on pairs (under the option they go to a dispute), on the openings and strings of phases, on the next set and on returns of parties. Key runs are not judged, since there an empty answer or a missing report may be that of a victim.

## 11. Values at ML-DSA-87

The program in [quorum-87](../../quorum-87/README.md) follows Sections 1 to 10 with the values below. All other constants, labels, lengths and rounds are equal. Its Lean files have the same names under `quorum-87/lean` or are the same files under `shared/`, and its cut points and weights are those of `row87p` in [Model/Lighter/Rows87p](../../quorum-87/lean/Model/Lighter/Rows87p.lean).

### 11.1 Dimensions

These values replace those of ML-DSA-65 wherever they occur in Sections 1 to 10, also inside the formulas of Section 7.

| Quantity | ML-DSA-65 | ML-DSA-87 |
|-|-|-|
| rows and columns of $`\mathbf{A}`$ | 6, 5 | 8, 7 |
| polynomials of a vector; part 1; part 2 | 11; 0 to 4; 5 to 10 | 15; 0 to 6; 7 to 14 |
| coefficients of a vector | 2,816 | 3,840 |
| coefficients of part 1 | 1,280 | 1,792 |
| coefficients of part 2, of $`\mathbf{t}`$ and of $`\mathbf{w}`$ | 1,536 | 2,048 |
| units of 32 nonces; part 1; part 2 | 352; 160; 192 | 480; 224; 256 |

### 11.2 Functions, keys and stored shares (Sections 1 and 2)

| Quantity | ML-DSA-65 | ML-DSA-87 |
|-|-|-|
| customization string | `pair ML-DSA-65 v1` | `pair ML-DSA-87 v1` |
| SampleInBall: $`\tau`$; bytes of $`\tilde{c}`$; bytes read | 49; 48; 256 | 60; 64; 384 |
| lift $`\Lambda`$, part 1; part 2 | 486; 108 | 486; 81 |
| block of Gaussian draw $`k`$ | $`11k + \lfloor n/256 \rfloor`$ | $`15k + \lfloor n/256 \rfloor`$ |
| kind bytes of tasks: key generation, batch, resharing | 56, 57, 58 | 52, 53, 54 |
| kind bytes of draws: key generation, resharing, batch | 56, 58, 59 | 52, 54, 55 |
| KEM | ML-KEM-768 | ML-KEM-1024 |
| bytes of $`\mathsf{ek}`$; of a ciphertext | 1,184; 1,088 | 1,568; 1,568 |
| first bytes of $`\mathsf{ek}`$ that are 0 in a blank key | 1,152 | 1,536 |
| part of $`\mathsf{dk}`$ in the secret; bytes of the secret | $`\mathsf{dk}[0{:}1152]`$; 1,248 | $`\mathsf{dk}[0{:}1536]`$; 1,632 |
| bytes of $`\mathsf{pk}`$; of a signature | 1,952; 3,309 | 2,592; 4,627 |
| stored share, bytes: public; secret | 6,637; 25,280 | 8,813; 31,424 |
| stored share, values: modulo $`P`$; modulo $`q`$ | 2,944; 1,280 | 3,968; 1,792 |

At ML-DSA-87 the input of SampleInBall has 64 bytes, and no other call of $`H`$ by a party is on 64 bytes.

### 11.3 Key generation (Section 5)

| Quantity | ML-DSA-65 | ML-DSA-87 |
|-|-|-|
| $`n_{\rm src}`$ | 18,728 | 22,628 |
| $`n_P`$; output masks | 3,241; 3,143 | 4,265; 4,167 |
| $`n_q`$, also the count of wide masks | 2,902 | 3,926 |
| $`M_2`$ | 329 | 338 |
| first four segments | (28092, 1), (2816, 0), (325, 11), (325, 5) | (30692, 1), (3840, 0), (325, 15), (325, 7) |
| draws for the key | pairs $`j \lt 7800`$, bits $`2j, 2j + 1`$ | triples $`j \lt 6500`$, bits $`3j, 3j + 1, 3j + 2`$ |
| first bit of candidate $`c`$ | $`15600 + 34c`$ | $`19500 + 34c`$ |
| product of round 4 | $`b_{2j+1} \cdot b_{2j}`$ | $`b_{3j+2} \cdot (b_{3j} + b_{3j+1})`$ |
| values allowed; zeros needed | 0, 1; 5,632 | 0, 1, 2; 3,840 |
| coefficient $`n`$ of $`\mathbf{s}`$ | $`3\delta_{\mathsf{gd}(2n)} + \delta_{\mathsf{gd}(2n+1)}`$ | $`b_{3j} + 2b_{3j+1} + 4b_{3j+2} - 2`$ for $`j = \mathsf{gd}(n)`$, the $`n`$-th triple with 0 |
| products of a relation for $`\Gamma`$; for $`\Gamma'`$ | 11; 5 | 15; 7 |
| scales $`g_i`$, part 1; part 2 | 2; 9 | 2; 12 |
| $`\mathsf{cap}_0`$ | 114679 | 58701 |
| $`\mathsf{cap}_1`$ to $`\mathsf{cap}_{70}`$ | 1045557020 | 219442995 |
| $`\mathsf{cap}_{71}`$; $`\mathsf{cap}_{72}`$ | 9204; 11500000 | 3822; 1434000 |

### 11.4 Batch (Sections 6, 7 and 10.2)

```text
part 1  wt   = (-1500, 1200, 140, -312)
        wt'  = (-224, 394, 178, 396)
        core = (2, 178956971, 51376328, 161831534, 205505312, 110455226, 16714892, 173385446,
                66859568, 156670874, 267438272, 89812586, 264446732, 90814886, 252480572,
                94824086, 204615932, 110860886, 13157372, 175008086, 52629488, 163161434,
                210517952, 115774826, 36765452, 194663846, 147061808, 241784474)
part 2  wt   = (1458, 2030, -1940, 1140, -854, -1146, 1802, 106, 1036)
        wt'  = (186, -1014, -65, 263, 871, -255, 458, -623, 293)
        core = (0)
```

| Quantity | ML-DSA-65 | ML-DSA-87 |
|-|-|-|
| $`h`$ of $`\mathbf{H}^{\rm un}`$, part 1; part 2 | 8; 16 | 8; 256 |
| count of cut points $`F_m`$ | 44 | 36 |
| $`F_0`$ | $`162 \cdot 2^{42} = 712483534798848`$ | $`152 \cdot 2^{42} = 668503069687808`$ |
| last $`F_m`$ | $`F_{43} = 192252687008565`$ | $`F_{35} = 252395488546346`$ |
| $`A_0`$; $`A_{14}`$ | 71378065018238; 1056531555180323 | 71290442621891; 1056445409979684 |
| bound on $`\beta'`$ in $`\mathsf{live}`$ | 162 | 152 |
| constant in $`\mathsf{sq}`$ | 4405800960 | 4822802432 |
| $`(\alpha, 2g)`$, part 1; part 2 | (9/2, 4); (1/4, 18) | (4, 4); (1/4, 24) |
| bytes of a row of the audit | $`352K_a`$ | $`480K_a`$ |
| bound of the audit, factor | $`8027 \cdot 2816`$ | $`8027 \cdot 3840`$ |
| $`\mathsf{b}`$ | $`352\mathsf{c}`$ | $`480\mathsf{c}`$ |
| $`\mathsf{R}`$; first source of the kits | $`4128\mathsf{c} + 356\mathsf{G}`$; $`4128\mathsf{c}`$ | $`5600\mathsf{c} + 356\mathsf{G}`$; $`5600\mathsf{c}`$ |
| $`\mathsf{nmx}`$ | $`\mathsf{c}\lceil 352/\mathsf{wd} \rceil`$ | $`\mathsf{c}\lceil 480/\mathsf{wd} \rceil`$ |
| $`\mathsf{nun}`$ | $`\lceil (440\mathsf{c} + 246\mathsf{G})/\mathsf{wd} \rceil`$ | $`\lceil (600\mathsf{c} + 246\mathsf{G})/\mathsf{wd} \rceil`$ |
| $`M`$ | $`\max(17056\mathsf{c} + 5058\mathsf{G} + 99043, 235224)`$ | $`\max(23200\mathsf{c} + 5058\mathsf{G} + 99043, 320760)`$ |
| first term of $`\mathsf{crd}(v, n)`$ | $`\mathsf{c}(11v + n/256)`$ | $`\mathsf{c}(15v + n/256)`$ |
| $`\nu/\mathsf{c}`$ | $`11v + t`$ | $`15v + t`$ |
| first term of $`\mathsf{src}(e, \nu)`$ | $`\mathsf{c}(129v + \mathsf{os} + e)`$ | $`\mathsf{c}(175v + \mathsf{os} + e)`$ |
| $`\mathsf{os}`$ | $`9t`$ for $`t \lt 5`$, else $`45 + 14(t - 5)`$ | $`9t`$ for $`t \lt 7`$, else $`63 + 14(t - 7)`$ |
| $`n_w`$ | 4 for $`t \lt 5`$, else 9 | 4 for $`t \lt 7`$, else 9 |
| packed values of one nonce, in the masks of rounds 6 and 11, $`\mathsf{nc}`$ and $`\mathsf{td}`$ | $`11\mathsf{c}`$ | $`15\mathsf{c}`$ |
| $`u`$ in round 6, part 1; part 2 | $`5v + t`$; $`6v + t - 5`$ | $`7v + t`$; $`8v + t - 7`$ |
| $`\mathsf{unit}(u')`$, part 1 | $`11(u'/5) + u' \bmod 5`$ | $`15(u'/7) + u' \bmod 7`$ |
| $`\mathsf{unit}(u')`$, part 2 | $`11(u'/6) + 5 + u' \bmod 6`$ | $`15(u'/8) + 7 + u' \bmod 8`$ |
| products for a value of $`u'`$ | 11 | 15 |
| range of $`u`$ in column $`M_2 - 1`$ | $`u \lt 352`$ | $`u \lt 480`$ |
| second part of the check: segment; columns | $`(648K, 11)`$; 242 | $`(648K, 15)`$; 330 |
| longest streams, in dealings at $`\kappa = 1`$ and $`m = 3`$ | 854,768 | 1,129,200 |

### 11.5 Online phase and resharing (Sections 8 and 10.1)

| Quantity | ML-DSA-65 | ML-DSA-87 |
|-|-|-|
| test 7 of a request | $`M'`$ does not start with 255 | $`M'`$ is not empty and does not start with 255 |
| $`\tilde{c}`$ | first 48 bytes of $`H`$ | all 64 bytes of $`H`$ |
| nonzero coefficients of $`c`$; bound on $`\sum (cc^\ast)_l^2`$ | 49; 1450 | 60; 2200 |
| $`z`$ of the pair test | $`13984475 - 114679\, y_0`$ | $`8514670 - 58701\, y_0`$ |
| factor of the pair test | $`4 \cdot 1045557020`$ | $`4 \cdot 219442995`$ |
| $`W_{\rm lo}`$; $`W_{\rm hi}`$ | 2657569003; 9000416779 | 2149932420; 7385635176 |
| encrypted response: bytes; last counter | 3,904; 60 | 5,440; 84 |
| longest message 3, bytes | 74,732 | 83,948 |
| offset vector | $`(X^{k \bmod 512}, X^{k/512}, 0, 0, 0)`$ | $`(X^{k \bmod 512}, X^{k/512}, 0, \dots, 0)`$ |
| ones in the hint; bound on $`\mathbf{z}`$ | 55; $`2^{19} - 196`$ | 75; $`2^{19} - 120`$ |
| deal *kept* of a resharing, modulo $`P`$; modulo $`q`$ | 2,960; 1,312 | 3,984; 1,824 |

At ML-DSA-87, Verify_internal is taken as false on an empty $`M'`$. The coordinator opens no phase on it, and `j_asm` returns nothing. Users of $`\mathsf{pk}`$ run ML-DSA.Verify or HashML-DSA.Verify (D8), which never form an empty $`M'`$.

## 12. The reference in Python

[ref/moulin.py](ref/moulin.py) is a second implementation of this page, for tests. It is not constant time and never serves as a party. It takes some answers from the Lean text and the program, so it is not an independent reading of this page. Like the Lean text, it writes `w` for $`m_W`$ and `b` for $`n_\cap`$. Its names for the coins $`\gamma_c, \gamma'_c, \gamma''_c, \gamma_q, \varsigma`$ are `g`, `g1`, `g2`, `gq` and `s`.

| File in `ref/` | Content |
|-|-|
| `moulin.py` | parties, the coordinator of runs and phases, and a driver that writes traces |
| `coin.py` | the circuit of the kits (Section 7.4) |
| `num.py` | arithmetic modulo $`P`$ and $`q`$, extension fields, transforms and samplers |
| `mldsa.py`, `mlkem.py`, `kem.py` | the parts of FIPS 204, cSHAKE256 and FIPS 203 that the reference uses |
| `stock.py`, `Verify.java` | two stock verifiers: the Python package `cryptography` and Bouncy Castle |
| `selftest.py` | the self-test, whose parts are listed at its end |
| `phasecoord.py` | a port by hand of [PhaseCoord](../lean/Coordinator/PhaseCoord.lean) and [DisputeCoord](../lean/Coordinator/DisputeCoord.lean), with a decoder of its own (subsets, or elimination), run by [tests/stage.py](tests/stage.py) |
| `row.py` (ML-DSA-87 only) | weights, window and cut points of `row87p` |

The reference differs from the program only in ways that its traces do not show.

- A kept verdict that failed (Section 6.3) ends the process at once. All later replies are empty in both readings.
- Starts test the ranges of the values in the own stored share, and no trace depends on this. `hear` does not test them, and is traced on shares with arbitrary bytes.
- There is no store, so neither its room nor byte 0 is tested.
- The value $`\upsilon`$ of a claim is formed once.
- The coordinator decodes by trying subsets, takes a release polynomial only if all its points fit (otherwise after a check of terms), and makes no findings in batches.

A *trace* is a sequence of records, which [tests/replay.py](tests/replay.py) replays on the program. A record is the entry (one byte, in the order `make`, `keygen`, `batch`, `leave`, `join`, `first`, `step`, `begin`, `phase`, `close`, `handed`, `free`, `assist`, `hear`), the number of the process (4 bytes), and then `inp`, `msg`, `priv`, `coins` and the public and the secret part of the reply, each after its length in 4 bytes. The entry byte 255 clones a process, and the numbers of clones, from 1,000,000 on, are reused. `hear` has the number $`2^{32} - 1`$. A trace `NAME@X.bin` goes on from `pre-NAME.bin`.

A list with no pair of challenges is rare (none of 4,000 sampled sets of 32 challenges lacks one, [at each parameter set](../../../code/calc/moulin/lighter-layer.py)), so the traces reach it by moving $`\mathbf{w}_a`$ in an echo *loaded* under forged tags. The traces do not reach parts of over 256 blocks ($`m_W - f \ge 122`$), two equal vectors $`\mathbf{w}_1`$, $`\mathsf{gen} = 31`$, or batches and phases with $`f \gt 2`$. [tests/edge/robust.py](tests/edge/robust.py) and [tests/edge/lone.py](tests/edge/lone.py) run long parts and large $`f`$ at a single party. [The tests](tests/README.md) give the results.
