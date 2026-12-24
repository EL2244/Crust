# The stateless signer for four parties: specification

One ML-DSA-65 key is held by four parties, one of whom may be corrupt. Any three of them produce stock signatures, that is, signatures of unmodified FIPS 204 that every stock verifier accepts. They output a single signature per message, and apart from their stored keys they hold no state from one request to the next. For implementers, this file sets out the construction's data, steps and checks. [code/nunatak-stateless](../code/nunatak-stateless) contains the implementation; the security argument is given in [the protocol and proof](../proofs/stateless-four.md). Two components are reused from [the three-party specification](nunatak.md): the distributed proof, and the dealt adder that computes the top bits of a sum of indices ([section 7](#7-the-adder-on-a-plan)).

## 1. Overview and notation

The parties are numbered 0, 1, 2 and 3. Every secret is written as four *pieces* that add up to it modulo $`q`$. Piece $`j`$ of the key, $`\mathbf{s}_j`$, together with the *seed* $`k_j`$, is held by every party except $`j`$. Any two parties $`i \ne l`$ share a *pair key* $`K_{i,l}`$, and each party $`i`$ also holds an individual *cookie key* $`C_i`$.

A *lasting* key is the long-term key under which a verifier checks key tags (4.1).

A *session* specifies a message, a *kind*, a list of *items* and three *roles*. The roles are a *dealer* $`D`$ and two *evaluators* $`E_1`$ and $`E_2`$, and three distinct parties fill them. The remaining party, $`O`$, is not involved. A session for nonces computes the rounding $`\mathbf{g}`$ of every listed nonce $`\nu`$, that is, the top bits of the sum of its pieces' indices ([5.2](#52-indices-and-roundings)). A session for attempts computes the commitment $`\mathbf{w}_1`$ of every listed [attempt](../terms.md#attempt) $`(\nu, a)`$, a nonce used with one challenge, tests those attempts and releases no more than one response. *Seed A* is $`k_{E_2}`$, held by $`D`$ and $`E_1`$; *seed B* is $`k_{E_1}`$, held by $`D`$ and $`E_2`$. Piece $`E_1`$ is missing at $`E_1`$ but present at $`E_2`$, and piece $`E_2`$ is missing at $`E_2`$ but present at $`E_1`$.

All messages pass through an untrusted *coordinator*. In every *round*, the coordinator sends a request to each live party of the session. A party's reply consists of an encrypted message for each other role that is due, the [facts](#10-facts-cookies-and-directed-macs) it reports, that is, verdicts that a later session needs, and, at the end, a signature. Messages are encrypted under a *view* $`V`$, the hash of the session and of all ciphertexts up to that point. The view is an input to every mask, pad and share of a round. The pieces of nonces and attempts and the masks of the [dealer's tags](#91-who-sends-what), its tags on the values of the piece that an evaluator lacks, item by item, instead have the message and the item as inputs, and the lasting masks of key tags (4.1) depend on neither. Hence a party asked again on a changed input replies under fresh masks. A party asked again on the same input and on the same stored keys returns the same reply; 6.2 explains how views fix keys that a repair changes.

Because pieces of nonces and attempts are labelled by the message, the output for a given message is fixed. That output is the signature $`\mathsf{sig}(\mu)`$ of section 5.4, a single one per message, per dealing of the key and per version of the rules. The coordinator of section 11 runs triples of parties in the three roles one after another until one of them produces it.

The ML-DSA symbols are those of FIPS 204: $`q = 8380417`$, $`(k, \ell) = (6, 5)`$, $`\eta = 4`$, $`\tau = 49`$, $`\beta = 196`$, $`\gamma_1 = 2^{19}`$, $`\gamma_2 = (q-1)/32`$, $`d = 13`$, $`\omega = 55`$, $`\mathbf{A} = \mathrm{ExpandA}(\rho)`$, and $`\mu = H(\mathit{tr} \Vert M', 64)`$ for the formatted message $`M'`$ of FIPS 204 (Algorithm 2). Further, $`G = (q-1)/16 = 523776`$. There are 1280 values in a vector of $`\ell`$ polynomials, 1536 in a vector of $`k`$ polynomials and 2816 in a piece of the key. In a piece, value $`c \lt 1280`$ is coefficient $`c \bmod 256`$ of polynomial $`\lfloor c/256 \rfloor`$ of $`\mathbf{s}_1`$, and value $`1280 + c`$ is the corresponding coefficient of $`\mathbf{s}_2`$. Polynomial $`p \lt 11`$ of a piece consists of values $`256p`$ through $`256p + 255`$.

**Bytes.** $`\Vert`$ denotes concatenation of byte strings. $`\mathsf{le}_{32}(n)`$ and $`\mathsf{le}_{64}(n)`$ encode $`n`$ little-endian in 4 and 8 bytes respectively. Within messages a string is encoded as $`\mathsf{str}_4(x) = \mathsf{le}_{32}(\lvert x \rvert) \Vert x`$, and within a hash input as $`\mathsf{str}_8(x) = \mathsf{le}_{64}(\lvert x \rvert) \Vert x`$. An optional string is written as the byte 0 or as the byte 1 followed by $`\mathsf{str}_4(x)`$. $`\mathsf{Pack}(v, w)`$ encodes every value of $`v`$ in $`w`$ bits, starting with the first value in the lowest bits, and fills out the final byte with zero bits. $`\mathsf{Unpack}`$ is its inverse. In a signing message a value below $`q`$ occupies 23 bits, and in a key-generation message 3 bytes (Table 15). A *tag* consists of 9 values below $`q`$ at 3 little-endian bytes each, 27 bytes in total. An element of $`\mathrm{GF}(2^{256}) = \mathrm{GF}(2)[x]/(x^{256} + x^{10} + x^5 + x^2 + 1)`$ occupies 32 bytes. With those bytes taken in little-endian order, bit $`i`$ gives the coefficient of $`x^i`$.

**Planes.** The adder operates on bits, packing 64 coordinates into each 64-bit word. In a session the coordinates are laid out one item after another, with 1280 per item in a session for nonces and 1536 per item in a session for attempts. This makes a *plane* of a session with $`n`$ items $`\mathsf{W} = 20n`$ or $`24n`$ words long. Coordinate $`c`$ occupies bit $`c \bmod 64`$ of word $`\lfloor c/64 \rfloor`$, and each word is transmitted as 8 bytes in little-endian order.

**Refusals.** When a party fails a check, it refuses the request, citing one of the reasons of Table 1 (`Abort` in [lib.rs](../code/nunatak-stateless/src/lib.rs)), and sends no reply to it. In key generation, such a check is one for which section 14 gives a reason. Algorithm 8 specifies the cases in which the party goes on to discard the session it holds. A later Start or Replay, the [requests](#63-requests-and-replies) that begin a session or convey a whole session up to that point, gets a fresh answer from the party. Any one request may consequently recur arbitrarily often, in key generation (section 14) no less than in signing. For this reason, during signing a party compares every MAC, cookie and tag, and every hash of the verdicts of section 8, in constant time. It also checks a proof without branching on its values. During key generation it compares each MAC in constant time.

**Table 1. Reasons to refuse** (sections 4.3, 11 and 14 add cases of the import, of a coordinator's inputs and of key generation)

| Code | Reason | When |
|-|-|-|
| 0 | Malformed | a length, a range or an encoding is wrong |
| 1 | Order | a session breaks its rules, gives the party no role, or runs out of order |
| 2 | Link | a MAC or a name on a link fails, a slot disagrees with what was sent or received, or a message is missing or not due |
| 3 | Fact | at an evaluator of a session for attempts, a given fact does not hold or a fact that the session needs is missing (Algorithm 21) |
| 4 | Proof | a distributed proof fails |
| 5 | Tag | a tag of the dealer, or the MAC on a mask, fails |
| 6 | Claim | another party's verdict on a test is false, an entry it owes is missing, or an entry of step 8 is not due or of no known kind |
| 7 | Verify | the assembled signature does not verify |
| 8 | Cache | the party holds no state for a request that needs it |
| 9 | Key | stored keys, a disk or a key to import do not decode or fit, or the stored keys lack a key that the session needs; in key generation also a coordinator's fresh bytes of zeros, or an identity signature that fails its tests |
| 10 | Unapproved | the session names a message that the party's caller did not approve, or the caller's context and message have no form |

## 2. Parameters

**Table 2. Constants** ([params.rs](../code/nunatak-stateless/src/params.rs))

| Name | Value | Meaning |
|-|-|-|
| PARTIES | 4 | parties that hold the key |
| K, L | 6, 5 | rows and columns of $`\mathbf{A}`$ |
| NONCE_LEN, COMMIT_LEN | 1280, 1536 | values of a nonce $`\mathbf{y}`$ and of a commitment $`\mathbf{w}`$ |
| KEY_POLYS | 11 | polynomials of a piece of the key: 5 of $`\mathbf{s}_1`$, then 6 of $`\mathbf{s}_2`$ |
| G | 523776 | $`(q-1)/16`$, twice $`\gamma_2`$ |
| GAMMA2, GAMMA1, BETA, OMEGA | 261888, $`2^{19}`$, 196, 55 | $`\gamma_2`$, $`\gamma_1`$, $`\beta`$, $`\omega`$ |
| MASK_LOW, MASK_VALUES | $`-126`$, 252 | a piece of the mask $`\mathbf{m}`$ lies in $`[-126, 125]`$ |
| MASK2_LOW, MASK2_VALUES | $`-9`$, 18 | a piece of the mask $`\mathbf{m}'`$ lies in $`[-9, 8]`$ |
| T1_LOW, T1_END | 3728, $`q - 3728`$ | window of (T1): $`[592 + 16\beta, q - 592 - 16\beta)`$ |
| HINT_UP, HINT_DOWN | 576, 572 | the offsets of (T2) |
| T3_LOW, T3_END | 1696, $`q - 1632`$ | window of (T3): $`[128 + 8\beta, q - 64 - 8\beta)`$ |
| LIMIT | 1024 | nonces, and attempts on one nonce, are numbered below it |
| MOST_NONCES | 8 | nonces in a session for nonces |
| MOST_ATTEMPTS | 16 | attempts on one nonce in a session for attempts |
| NONCE_SPAN | 4 | in a session for attempts, each nonce lies below the least listed one plus 4 |
| DRAWS | 4 | draw numbers of key generation lie below it ($`D`$ of section 14.1) |
| PK_LEN, SIG_LEN | 1952, 3309 | bytes of a public key and of a signature |

The three-party signer fixes the remaining constants: tags have 9 rows, and a proof has 16 lanes and 5 levels over $`\mathrm{GF}(2^{256})`$.

**Table 3. Limits on what a party reads** ([link.rs](../code/nunatak-stateless/src/link.rs), [coordinator.rs](../code/nunatak-stateless/src/coordinator.rs))

| Limit | Value |
|-|-|
| bytes of $`M'`$ in a session | $`2^{16}`$ |
| items in an encoded session | 64 |
| bytes of an encrypted message; the longest that a session sends is $`D`$'s first deal on 64 attempts, 491,552 bytes, and 64 more with a name | $`2^{19}`$ |
| bytes of the session's string in a request; the longest session takes 66,061 | $`2^{17}`$ |
| facts given in a request | 5120 |
| facts reported in a reply: one for each of 64 attempts and 4 nonces | 68 |
| deliveries in a replayed session: $`E + 7`$ to $`E_1`$, with $`E = 5`$ | 12 |
| bytes of a signature in a reply | $`2^{16}`$ |

**Plans.** The adder splits the low $`b`$ places of an index into *digits* of 1 to 3 places and joins them in *nodes*. A node lists its children from low to high. Child $`c`$ is digit $`c`$ if $`c`$ is below the number of digits. Otherwise it is node $`c`$ minus that number, which is an earlier node. The last node is the root. A session's plan byte picks one plan for each side (`adder::Plan`, `Session::plans`).

**Table 4. The plans** (`NONCE_SERIAL`, `COMMIT_SERIAL`, `NONCE_PAIRS`, `COMMIT_GROUPS` in [adder.rs](../code/nunatak-stateless/src/adder.rs))

| Plan byte | Side | $`b`$, $`\kappa`$ | Digits, low first | Nodes | Exchanges $`E`$ |
|-|-|-|-|-|-|
| 0 | nonce | 17, 3 | 2, 3, 3, 3, 3, 3 | (0, 1), (6, 2), (7, 3), (8, 4), (9, 5) | 6 |
| 0 | commitment | 15, 4 | 3, 3, 3, 3, 3 | (0, 1), (5, 2), (6, 3), (7, 4) | 5 |
| 1 | nonce | 17, 3 | 2, 3, 3, 3, 3, 3 | (0, 1), (2, 3), (4, 5), (6, 7, 8) | 3 |
| 1 | commitment | 15, 4 | 3, 3, 3, 3, 3 | (0, 1, 2), (5, 3, 4) | 3 |

An index has $`b + \kappa`$ bits: 20 on the nonce side and 19 on the commitment side. A node opens at the exchange after the latest exchange of its child nodes. A node whose children are all digits opens at exchange 1. The carry into place $`b`$ opens one exchange later, so $`E`$ is the root's exchange plus one. Table 5 counts what each exchange carries for one coordinate, and section 7 derives these counts.

**Table 5. Dealt values and openings for one coordinate**

| Plan, side | Dealt in round 0 | Dealt at exchanges $`1, \dots, E`$ | Openings at exchanges $`1, \dots, E`$, then the top | Dealt in all; openings in all |
|-|-|-|-|-|
| 0, nonce | 41 | 1, 1, 1, 1, 1, 2 | 2, 2, 2, 2, 2, 1; 3 | 48; 14 |
| 0, commitment | 40 | 1, 1, 1, 1, 3 | 2, 2, 2, 2, 1; 4 | 47; 13 |
| 1, nonce | 41 | 5, 5, 2 | 8, 4, 1; 3 | 53; 16 |
| 1, commitment | 40 | 5, 5, 3 | 4, 4, 1; 4 | 53; 13 |

## 3. Oracles

Each call of the five functions below goes through one function of [oracle.rs](../code/nunatak-stateless/src/oracle.rs); the stream of the weights, the hashes of FIPS 204 and the MAC on masks lie elsewhere. Each of these calls but those of Coin names a *purpose* $`p`$, which is a byte string. It takes an input $`x`$ that is an injective code of its fields: fixed fields as they are, numbers as $`\mathsf{le}_{32}`$ (the count of a stamp as $`\mathsf{le}_{64}`$), and strings as $`\mathsf{str}_8`$. encode_string is that of SP 800-185: a left_encode of the length in bits, then the bytes.

- $`\mathsf{F}(k; p, x)`$ = KMACXOF256 with key $`k`$, customization "nunatak-stateless/prf", on $`\mathsf{le}_{32}(R) \Vert`$ encode_string(<i>p</i>)‖ encode_string(<i>x</i>): the *stream* of a key for one purpose (`prf`). Here $`R = 1`$ is the version of the rules (`RULES`), which each call of F, Key, G' and MAC reads, but for those that Tables 6 and 14 put under a stored or named version, so that two versions of the code never share a nonce.
- $`\mathsf{Key}(k; p, x)`$ = the first 32 bytes of $`\mathsf{F}(k; p, x)`$ (`derive`).
- $`\mathsf{G}'(p, x)`$ = the first 64 bytes of cSHAKE256 with an empty function name and customization "nunatak-stateless/view", on $`\mathsf{le}_{32}(R) \Vert`$ encode_string(<i>p</i>)‖ encode_string(<i>x</i>) (`view`).
- $`\mathsf{Coin}(h)`$ = cSHAKE256 with customization "nunatak-stateless/coin" on the 64 bytes $`h`$: the stream from which a point of a proof is drawn by CoinDraw (`coin_stream`; `coin_point` gives the point's 32 bytes). It reads $`R`$ through $`h`$, a value of $`\mathsf{G}'`$.
- $`\mathsf{MAC}(k; p, x)`$ = the first 32 bytes of KMACXOF256 with key $`k`$, customization "nunatak-stateless/mac", on $`\mathsf{le}_{32}(R) \Vert`$ encode_string(<i>p</i>)‖ encode_string(<i>x</i>) (`mac`).

Under Fiat-Shamir, the proof of the three-party signer draws its weights by Draw from $`H'(V_P, h_0)`$, whose inputs are the prover's view and the first digest of the coin chain (`Coin::Oracle` of [proof.rs](../code/nunatak/src/proof.rs)). This stream is cSHAKE256 with an empty function name and customization "nunatak/coin" on $`V_P \Vert h_0`$, which section 2 of the three-party specification names $`\mathsf{Chain}`$. The signer also calls FIPS 204's $`H`$ for $`\mathit{tr} = H(\mathsf{pk}, 64)`$, $`\mu`$ and $`\tilde{c}`$, SampleInBall and ExpandA. SampleInBall and ExpandA read a bounded stream, above the least bounds of Appendix C of FIPS 204. ExpandA fails if 336 candidates do not give the 256 values of an entry. SampleInBall reads 256 bytes. If they run out (chance under $`2^{-425}`$ for a random $`H`$, [computed](../code/calc/all-live/constants.py)), the signer goes on with the terms placed so far, where Appendix C stops with an error. A signature on this challenge then fails the coordinator's test.

**Samplers** read a stream in order ([draw.rs of Nunatak's code](../code/nunatak/src/draw.rs); Small and the shifted Below of Algorithms 3 and 4 run from copies in [oracle.rs](../code/nunatak-stateless/src/oracle.rs)). *BelowQ* takes three bytes as a little-endian number, keeps its low 23 bits and repeats until the value is below $`q`$. *Below*$`(n, \mathit{mask})`$ takes two bytes as a little-endian number, keeps the bits under the mask and repeats until the value is below $`n`$. *Small*$`(w)`$ takes one byte and keeps its low $`w`$ bits. A *word* is 8 bytes, least byte first. *Draw* takes 32 bytes as an element of $`\mathrm{GF}(2^{256})`$, and *CoinDraw* repeats Draw until the element is not a *node*, that is until some coefficient of $`x^{16}`$ or above is set.

**Table 6. Every call of signing and of the import** (Table 14 has those of key generation; $`V_0`$, $`V`$: views; $`V_P`$: a prover's view; $`\mathsf{kd}`$: the key's digest; $`\mathit{item}`$: the code of an item, section 6.1)

| Function, purpose | Key | Input | Caller |
|-|-|-|-|
| F, "nonce" | $`k_j`$ | $`\mathsf{kd} \Vert \mu \Vert \mathsf{le}_{32}(\nu)`$ | `oracle::nonce_piece`, for `pieces::Nonce::expand` |
| F, "attempt" | $`k_j`$ | $`\mathsf{kd} \Vert \mu \Vert \mathsf{le}_{32}(\nu) \Vert \mathsf{le}_{32}(a)`$ | `oracle::attempt_piece`, for `pieces::Masks::expand` |
| F, "adder" | seed A or B | $`V`$ | `adder::Adder::key` |
| F, "proof-v1" | the key of the prover and its first verifier | $`V_P`$ | `check::shared` |
| F, "proof-v2" | the key of the prover and its second verifier | $`V_P`$ | `check::shared` |
| F, "pad" | $`K_{i,l}`$ | $`V \Vert \mathsf{le}_{32}(i) \Vert \mathsf{le}_{32}(l)`$ | `link::encrypt`, `link::decrypt` |
| F, "tag-key" | $`k_P`$ | $`\mathsf{kd} \Vert \mathsf{le}_{32}(W)`$, read under the version $`R_k`$ of the stored keys (Table 7) in place of $`R`$ | `oracle::lasting`, for `tags::lasting` |
| F, "tag-mask" | $`k_P`$ | $`\mathsf{kd} \Vert \mu \Vert \mathsf{str}_8(\mathit{item}) \Vert \mathsf{le}_{32}(p) \Vert \mathsf{le}_{32}(W)`$ | `oracle::item_mask` |
| F, "eta-mac" | $`k_{E_1}`$ or $`k_{E_2}`$ | $`V`$ | `link::eta_mac` |
| F, "dealing" | the dealer's seed | $`\mathsf{tr}`$ | `keys` (`Dealing::draw`) |
| Key, "proof-salt" | $`K_{E_1,E_2}`$ (the evaluators' salt $`\sigma`$), or $`k_{E_1}`$ (the dealer's salt $`\sigma_D`$) | $`V_0`$ | `party::Run::start` |
| Key, "stamp" | the fresh bytes of the coordinator's caller | $`\mathsf{kd} \Vert \mu \Vert \mathsf{le}_{64}(\mathit{count})`$ | `link::stamp` |
| Key, "stock-key" | the seed of `keys::generate` | empty | `keys::generate` |
| Key, "dealer" | the seed of `keys::generate` | empty | `keys::generate` |
| G', "V0" | | $`\mathsf{kd} \Vert \mu \Vert \mathsf{str}_8(\text{session without } M')`$ | `link::Session::first_view` |
| G', "V" | | $`V \Vert`$ six slots | `link::next_view` |
| G', "slot" | | $`\mathsf{kd} \Vert \mathsf{str}_8(\text{a ciphertext with its MAC, after the name of its key if it has one})`$ | `link::slot_hash` |
| G', "pair-name" | | $`\mathsf{kd}_0 \Vert p_{i,l} \Vert p_{l,i}`$ for $`i \lt l`$, values of key generation | `keys::pair_name` |
| G', "prover" | | $`D`$: $`\mathsf{le}_{32}(0) \Vert V`$; $`E_\epsilon`$: $`\mathsf{le}_{32}(\epsilon) \Vert V \Vert \sigma \Vert \mathsf{str}_8(\text{top shares})`$ | `party::dealer_prover_view` (D), `party::evaluator_prover_view` (the evaluators) |
| G', "coins-start" | | $`s \Vert V_P`$ | `check::Chain` |
| G', "coins" | | $`s \Vert h \Vert \mathsf{str}_8(\text{level})`$ | `check::Chain` |
| Coin | | $`h`$, a value of $`\mathsf{G}'`$ of the chain | `oracle::coin_point`, on `oracle::coin_stream` |
| Nunatak's $`H'`$ | | $`V_P \Vert h_0`$: the stream of the weights | `nunatak::hash::coin`, through `Coin::Oracle` |
| G', "stored-keys" | | the stored bytes before the digest, read under the version $`R_k`$ that they store in place of $`R`$ | `keys` (`stored_digest`) |
| G', "verdict" | | $`\mathsf{kd} \Vert V_P \Vert \mathsf{str}_8(\text{coins})`$ | `party::verdict_hash` |
| G', "coins-used" | | $`\mathsf{kd} \Vert \mathsf{str}_8(\text{the 224 bytes of coins})`$ | `party::coins_used` |
| G', "held-set" | | $`V \Vert`$ the evaluator's set of key tags from $`D`$, 27 bytes for each of 2816 tags | `party::set_hash` |
| G', "request" | | $`\mathsf{kd} \Vert \mathsf{str}_8(\text{a request})`$ | `party::Party::stop_notice` |
| G', "answers" | | $`\mathsf{kd} \Vert \mathsf{str}_8(\text{a request})`$ | `link::answers` |
| G', "key-digest" | | $`\mathsf{pk} \Vert \mathbf{t} \Vert`$ the digest of the dealer's draws | `keys::import` |
| G', "dealer-draws" | | the dealer's draws (section 4) | `keys` (`Dealing::digest`) |
| MAC, "link" | $`K_{i,l}`$ | $`V \Vert \mathsf{le}_{32}(i) \Vert \mathsf{le}_{32}(l) \Vert \mathsf{str}_8(\text{ciphertext})`$ | `link::encrypt`, `link::decrypt` |
| MAC, "cookie" | $`C_i`$ | $`\mathsf{kd} \Vert \mu \Vert \mathsf{str}_8(\text{fact})`$ | `link::cookie` |
| MAC, "fact" | $`K_{i,l}`$ | $`\mathsf{kd} \Vert \mu \Vert \mathsf{str}_8(\text{fact}) \Vert \mathsf{le}_{32}(i) \Vert \mathsf{le}_{32}(l)`$ | `link::directed` |
| MAC, "stop" | $`K_{i,x}`$ | $`\mathsf{G}'(\text{"request"}, \mathsf{kd} \Vert \mathsf{str}_8(\mathit{rq})) \Vert \mathsf{le}_{32}(i) \Vert \mathsf{le}_{32}(\mathit{code})`$ | `party::Party::stop_notice` |

In a link or a MAC, $`i`$ and $`l`$ are party numbers (0 to 3), not roles.

**The MAC on masks** (`link::eta_mac`). A one-time MAC over $`\mathrm{GF}(2^{256})`$ authenticates a byte string $`x`$ under a seed $`k`$ and a view $`V`$. Let $`\Delta`$ and $`\beta`$ be the first two Draws of $`\mathsf{F}(k; \text{"eta-mac"}, V)`$. Split $`x`$ into blocks $`x_1, \dots, x_B`$ of 32 bytes, the last padded with zeros, and let $`L`$ be $`\mathsf{le}_{64}(\lvert x \rvert)`$ padded with zeros to 32 bytes. Then

~~~math
\mathsf{EtaMAC}(k, V, x) = \sum_{j=1}^{B} x_j \Delta^{B + 2 - j} + L\Delta + \beta .
~~~

A false string passes with chance at most $`(B + 1)/2^{256}`$, where $`B`$ counts the blocks of the longer string.

## 4. Stored keys and their import

### 4.1 What a party stores

Party $`i`$ stores its number; the key's digest $`\mathsf{kd}`$ (64 bytes), which every draw reads, directly or through the view; the seeds $`k_j`$ and the pieces $`\mathbf{s}_j`$ for $`j \ne i`$; its pair keys $`K_{i,l}`$ for $`l \ne i`$, with a flag on each one that it lacks and, after key generation, a name for each one that it holds (6.2); its cookie key $`C_i`$; the public key $`\mathsf{pk}`$ and $`\mathbf{t}_0`$; its *key tags*; and the version $`R_k`$ of the rules under which these were made, which the lasting keys below read in place of $`R`$. Everything else can be computed again from these values and a Start or a Replay, and the session that a party holds in memory is a cache (6.3). `keys::Keys` holds these values, with zeros and empty vectors at the party's own place.

**Key tags** ([tags.rs](../code/nunatak-stateless/src/tags.rs)). A *prover* $`P`$ shows a *verifier* $`W`$ values of piece $`W`$, which $`P`$ holds and $`W`$ lacks. The seed $`k_P`$, which $`W`$ holds and $`P`$ lacks, gives $`W`$ a *lasting key*: $`\chi`$, 9 rows of 2816 values, drawn by BelowQ row after row from $`\mathsf{F}(k_P; \text{"tag-key"}, \mathsf{kd} \Vert \mathsf{le}_{32}(W))`$, and then from the same stream 2816 masks $`\mathbf{K}_{p,k}`$ of 9 values each, at place $`256p + k`$ (`tags::lasting`). Block $`\chi_p`$ is columns $`256p`$ to $`256p + 255`$ of $`\chi`$. $`P`$ stores, for each $`W \ne P`$, the 2816 key tags

~~~math
\mathbf{U}_{p,k} = \chi_p\big(f_p X^k \mathbf{s}_{W,p}\big) + \mathbf{K}_{p,k} \bmod q, \qquad f_p = 8 \text{ for } p \lt 5, \quad f_p = -16 \text{ for } p \ge 5,
~~~

where $`\mathbf{s}_{W,p}`$ is polynomial $`p`$ of piece $`W`$ and $`X^k`$ multiplies in $`R_q`$ (`tags::key_tags`). The map is linear, so $`\sum_k c_k \mathbf{U}_{p,k} = \chi_p (f_p c\mathbf{s}_W)_p + \sum_k c_k \mathbf{K}_{p,k}`$ for a challenge $`c`$ with coefficients $`c_k \in \lbrace 0, 1, -1 \rbrace`$.

The two parties outside $`(P, W)`$ are the *givers* of these tags in key generation, and one of them may lie or stay silent. So $`P`$ keeps the set of each giver apart, or nothing for a giver whose set it lacks, and proves with the set of the session's dealer, who is one of the two. The import gives both givers' places the same set.

### 4.2 The encoding

**Table 7. Stored keys of party** $`i`$ (with $`n`$ sets of key tags; $`n = 3`$ and 258,885 bytes in the *short form* of an import, which leaves out names and marks; `Keys::encode`)

| Offset | Bytes | Field |
|-|-|-|
| 0 | 1 | $`i`$ |
| 1 | 64 | $`\mathsf{kd}`$ |
| 65 | 128 | $`k_0, \dots, k_3`$, 32 bytes each; $`k_i`$ is zero |
| 193 | 128 | $`K_{i,0}, \dots, K_{i,3}`$; $`K_{i,i}`$ is zero, and so is a key that the party lacks |
| 321 | 32 | $`C_i`$ |
| 353 | 1952 | $`\mathsf{pk}`$ |
| 2305 | 3072 | $`\mathbf{t}_0`$: 1536 values, each stored as $`4096 - t_0`$ in 2 bytes, least byte first |
| 5377 | 25,344 | the three pieces $`\mathbf{s}_j`$, $`j \ne i`$, in increasing $`j`$: 2816 values, 3 bytes each, least byte first |
| 30,721 | $`76{,}032\,n`$ | the sets of key tags, in increasing $`W`$, the lower giver's first: 2816 tags at place $`256p + k`$ |
| next | 256 or 0 | the names of $`K_{i,0}, \dots, K_{i,3}`$, 64 bytes each; zeros for $`K_{i,i}`$ and for a key that the party lacks |
| next | 4 or 0 | the *marks*: a byte of flags, with bit $`l`$ set if the party lacks $`K_{i,l}`$, then for each $`W \ne i`$ in increasing $`W`$ the form of its key tags: 0 no set, 1 the lower giver's alone, 2 the higher giver's alone, 3 two sets that differ, 4 one set for both givers |
| next | 4 | $`R_k`$, the version of the rules under which the key tags were made |
| next | 64 | $`\mathsf{G}'(\text{"stored-keys"}, \text{all bytes before})`$ |

**Algorithm 1 (decode stored keys)** (`Keys::decode`).

~~~text
 1. If the length is below 31,049 or byte 0 is 4 or more: refuse (Key). At the length 258,885 the
    marks are 0, 4, 4, 4 and no key has a name. At another length read names and marks, and refuse
    (Key) if a flag names a party above 3 or i itself, a form is above 4, the length is not
    31,049 + 76,032 n for the n sets that the forms name, or a name is zero for a held pair key or
    not zero elsewhere.
    If the version R_k in the 4 bytes before the digest lies above R, or the last 64 bytes differ
    from G'("stored-keys", the bytes before them), taken under R_k and compared in constant time:
    refuse (Key). So a bit that flips in storage is refused, not used.
 2. If pk does not expand (pkDecode, then ExpandA): refuse (Key). Form tr <- H(pk, 64).
 3. Read t0; read the secrets with no branch on their values, and form one flag.
 4. Refuse (Key) if a stored 4096 - t0 is 8192 or more, 2^13 t1 + t0 lies outside [0, q) at a place
    (t1 from pk's 10-bit fields), a value of a piece or a tag is q or more, k_i, K_{i,i} or a flagged
    pair key is not all zeros, or another pair key is all zeros.
~~~

The lasting keys of tags (4.1) are drawn in the same way under $`R_k = 0`$, which only tests use, and under $`R_k = 1`$, except that $`\mathsf{F}`$ reads $`R_k`$. A later version may draw them in another way, so step 1 refuses an $`R_k`$ above $`R`$. A later version keeps the draw of each version whose keys it loads. Nobody but the party writes its stored keys. A writer who sees whether a load passes can read them byte by byte: 4,534 loads read a seed of 32 bytes, which together with one corrupt party and one signature gave a forgery ([measured](../code/experiments/attacks-stateless/tests/signing-stores.rs)). For the same reason a refused load stops the host until a person looks, since a restart is one more load. In the play, a host that stops at a refused load allowed one load and no forgery.

### 4.3 Import by a dealer

The code implements Algorithm 2 and `keys::generate`, which the end of this section specifies. The rest of the section binds their callers, the dealer's program and each holder's. [Tables D and E of the proof](../proofs/stateless-four.md#9-the-hand-over-of-dealt-keys) list the same steps with their inputs and tests, and they bind as well. Key generation with no trusted party is section 14.

**Handing over.**

1. The dealer splits a stock secret key by Algorithm 2. The caller carries each party's bytes on a private and authenticated link, and the party files them under the dealer of that link. The link follows [the rule on a dealer's links](definitions.md#dealt-and-imported-keys). It is therefore confidential in both directions and has forward secrecy.

2. A party takes stored keys under a given $`\mathsf{kd}`$ once, and only from that key's dealer. It never replaces them on another party's word, since anyone can copy the digest and the decoder accepts whatever the bytes hold. Suppose a party first files false keys under the true dealer and $`\mathsf{kd}`$. They load and bar the true keys, every triple with this party fails, and no repair serves dealt keys. Nothing secret is revealed, but the three honest parties cannot sign while the fourth withholds. In a play of this, no signature came in 3 passes ([measured](../code/experiments/attacks-stateless/tests/signing-dealings.rs)).

3. A holder has one key of a link in all dealings of one job, drawn for this job alone. A job is one imported key, or drawn keys until one is given out. The dealer identifies the holder by this key, and the key counts among the holder's stored keys.

4. The caller gives each job a cap on its dealings. The dealer deals only while its count of dealings lies under the cap, and before it sends, it stores the raised count and which holder has which number. A retry hands the same bytes to the same holder under the same number, since a holder of two parties' keys has all of $`\mathbf{s}`$. A new holder at a number needs a new dealing on a fresh seed.

5. Before bytes leave, the dealer opens them again as sealed for this link. It sends nothing unless their digest is the one it stored with the dealing for the key that authenticated this link. Without this test, a fault in the dealer's machine followed by a retry would give a cheater both strings unseen. Bytes of another number that reach a cheater give it the key, at once or at a retry, and no report shows it.

6. The dealer refuses a list with two equal keys of links. It also refuses a $`\mathsf{kd}`$ that it has dealt before.

**Reports and the erasure of the stock key.**

7. A party reports stored bytes only after a durable store. The report is a digest of the bytes as the party reads them back from its store, under a label of its own, and names its $`\mathsf{kd}`$. The dealer drops a report of stored bytes on a $`\mathsf{kd}`$ other than the present one, and such a report ends nothing. The dealer counts four reports on one $`\mathsf{kd}`$.

8. The dealer erases the stock key only after all four parties have reported on these links and it has found each digest equal to that of the bytes it dealt. With the key it erases its seed, the dealt bytes, the digests, all copies and the memory of its process. It does the same when a drawn key is given up. On disks each erasure of dealer and holders keeps [the rule on erasure](definitions.md#erasure), except that a void waits for the erasure in the store alone, and copies, also of void dealings, go with the last erasure (Table E).

9. After the four reports the dealer also erases the key of its links, since a later thief of it could have all holders erase. The dealer draws this key for one job and uses it in no other. This key and the stock key, with its seed $`K`$ for nonces, each lie under [a digest of their own](../proofs/stateless-one-key.md#the-rules-on-digests-and-on-backups). Each digest goes with its key and is tested at each read. Each deal reads the key of the links. A step that needs one of the two keys deals, signs and sends nothing if its read of this key fails. For the stock key a failed read is a failure of its test (item 15).

10. The dealer answers no retry after the holder's report. A holder answers a retry with a report on the bytes that it stores.

**Dropping a dealing.**

11. All that the dealer stores for a dealing ends with one digest, which the dealer tests at each read. This includes the map of holders and any seed, bytes or key of a link. A seed or a map with a hole of zeros can meet all reports and give the key.

12. The dealer hands out nothing more of this dealing after any of these: a refusal, a report that does not match, a failure of this digest, or a string on a wrong link. It then deals anew on a fresh seed. A seed that is known gives a drawn key to anyone and an imported key to holder 0, 1 or 2, and a seed that repeats over two jobs deals one drawn key to two lists. The dealer may form each seed by [the hedge on the dealer's seed](../proofs/stateless-one-key.md#the-bound-with-this-hand-over), which covers a source that fails at the deal alone, since the keys and coins of links still need a sound one. After a wrong link it deals anew only on a list that its caller gives again. The new deal shares no secret, coin or key with the dropped one, except an imported key itself and the keys of links.
13. A holder that got two strings of one dealing has the key. An imported key is then given up, also if this dealing is already void. The same holds after a string has reached anyone outside the list, since this string and that of one corrupt holder give the key.

14. Before it asks for an erasure, and in the step that finds a false report or a string on a wrong link, the dealer stores that the old $`\mathsf{kd}`$ is void. It counts no report of stored bytes on a void $`\mathsf{kd}`$, also after a restart. The seed, the bytes and the digests of this dealing lie, with a drawn key, in a record of their own. The dealer erases them just before this write and after the test of item 15 (Table E).

15. Before this erasure and write, and before each word to erase, the dealer tests an imported key as it reads it from its store in this step. The tests are steps 1 to 4 of Algorithm 2 (with no seed) and a test on $`\mathsf{pk}`$. On a failure it erases, voids and sends nothing, since the holders then have the only good copy.
16. After such a failure at a void, the dealer stores that it has stopped, still stores that the job is given up on a word that the key has shown, at this failure or later, and takes no other step until a word of its caller. This word either ends the job on a retired key or carries again the caller's earlier words to drop a dealing (Table E). It carries each such word that names the key of a wrong link or a key of a link that has leaked, and that met this failure or came during the stop. Otherwise the dealing is live again on this link. The dealer takes these words first and ends the stop only in the last write of this act, so the stop stays after a crash or a new failure. Beside a torn key, such a word keeps the dealer stopped with all that it stores, and a holder that lacks its bytes does not get them. A void on other grounds is not carried, so this dealing then goes on after the stop.
17. Outside a stop, a crash can come inside a word to drop that names the key of a wrong link or a leaked key of a link. The crash can leave the dealing or the list in place, and bytes can leave on this link until the caller gives the word again. The repeated word says all that the first one said. No store of the dealer shows a send that got no report. So the repeated word also says that the key has shown (Table E), unless the caller knows two things. No bytes have left on this link since the crash, as when the link stayed shut, and no thief took any before it. A first word on a leaked key meets the same doubt, so it too says that the key has shown unless the caller can rule out that anyone off the list got bytes.

**Re-dealing an imported key.**

18. For an imported key, the dealer hands a new dealing out only after erasure reports, as Table E asks at each deal. Three holders of each earlier dealing must have reported their erasure. Among them must be each holder that stands on the new list, unless all four do. A leaving holder counts for good as the one corrupt party of each earlier dealing on whose list it stood and whose erasure it does not report.
19. A holder that stays may withhold its report of erasure, and an honest holder may be unable to report beside it, as while a write of its keys can still land. Then no new dealing of an imported key starts on any list until one of the two reports.

**Words to erase.**

20. The dealer's word to erase names $`\mathsf{kd}`$ and the holder. The dealer sends no such word once it has erased an imported key or the key of its links. A holder takes the word only on the authenticated link of the dealer under which it filed these keys, so it takes none on generated keys. It erases only the keys under this $`\mathsf{kd}`$.
21. A holder that filed nothing under this dealer and $`\mathsf{kd}`$ takes the word too. It erases nothing that it filed under another dealer, and it reports.
22. An erasure takes the running signer, its cache, each copy and the list of approvals with the keys. The first word on a name ends each open handing with this dealer.
23. A party reports an erasure only once it is complete and no write of these keys can still land. It never erases them on a timeout or at a restart. A report of erasure names $`\mathsf{kd}`$ and the dealer whose word it answers. A holder that sends it never again takes keys under this $`\mathsf{kd}`$ from this dealer. The word bars no keys from another dealer and no repair of generated keys.

**The dealer's record.**

24. The dealer's record of numbers and voids is never restored, and it ends with a digest of its own. A note that the record may be old lies apart from it (Table E). After one failed read of the record or of the field of this note, the dealer writes the note before the step goes on. The note stays for the rest of the job and after its end, since otherwise a word of the caller that met a passing failure is lost.
25. Each write and erasure of the dealer must land before its step goes on. If one does not, the process stops as in a crash and the caller gives its word again. This write or erasure must not land after the next start. A read must give what the last write or erasure left, or fail its test. Loading a copy under the note counts as a write. A store that drops a write or an erasure unseen, or gives an older or erased form that passes its test, can lose a word or a void, and with the void an imported key. It can also lose a drawn key that the dealer then gives out.
26. A dealer whose record fails its digest or may be old counts no report and counts no holder out. It makes no mark, hands out no bytes and sends no word to erase, so an imported key then stays with it. The end of a job with no mark, here or with no live dealing, [leaves such a key and its copies](../proofs/stateless-one-key.md#the-rules-on-digests-and-on-backups) unless the key is retired. The dealer reads the kind of the job, import or draw, from a field apart from the record, under a digest of its own, and a kind that fails its digest counts as an import. A dealer on such a record erases a drawn key, with its seed, its bytes, all copies and the key of its links. The one exception is a stored string for outsiders (item 27) that passes its authentication. The dealer then erases either kind of key, and it sends the string unless a record that passes its digest shows the job given up.

**The string for outsiders.**

27. Dealt keys name no holder and carry no signature. An outsider therefore takes the public key from the dealer in one authenticated string, with the list of holders, their keys of links, $`\mathsf{kd}`$ and $`R_k`$. The levels of an imported key take one more duty. The caller of each holder takes the list of the dealing from an authentic source, such as this string, and approves only for this list with its party at the filed number ([proof](../proofs/levels.md#the-stateless-signer-on-imported-keys)). This string leaves only after four reports match, since a false report can still end the deal. The dealer stores the string, already authenticated, with a mark of the match. It then erases the key, and only then sends the string. After the mark, or once it has stored four matches, it weighs no report and voids nothing.

28. A string that is found on a wrong link after the mark or four matches shows the key of its dealing, so the dealer counts a drawn key as shown only on a word that names the dealing of this key or the key of a link in it. The dealer then erases at once, the stored string and its copies included. With no mark it keeps an imported key. On a record that may be old, with no string that passes its authentication, it looks up no name and erases the stored string and its copies alone. It marks no job that is given up, and only the key's users can retire the key.

**Algorithm 2 (import)** (`keys::import(sk, seed)`).

~~~text
 1. If len(sk) is not 4032, or the seed is all zero: refuse (Key).
 2. (rho, K, tr, s1, s2, t0) <- skDecode(sk); s <- s1 then s2, 2816 values mod q.
 3. A <- ExpandA(rho); t <- A s1 + s2 mod q; (t1, t0') <- Power2Round(t); pk <- pkEncode(rho, t1).
 4. Refuse (Key) unless ExpandA succeeded, each value of s lies in [-4, 4] mod q, t0' = t0,
    H(pk, 64) = tr, and pk expands.
 5. From S = F(seed; "dealing", tr), in order: pieces s_0, s_1, s_2 by 2816 BelowQ each, and
    s_3 <- s - s_0 - s_1 - s_2 mod q; seeds k_0 to k_3; pair keys K_{0,1}, K_{0,2}, K_{0,3},
    K_{1,2}, K_{1,3}, K_{2,3}; cookie keys C_0 to C_3 (32 bytes each).
 6. dd <- G'("dealer-draws", the join over j = 0 to 3 of the 2816 values of s_j in 3 bytes each,
    k_j, C_j, and K_{j,l} for l = j + 1 to 3).
 7. kd <- G'("key-digest", pk || t as 1536 values in 4 bytes each, least byte first || dd).
 8. Give party i its stored keys (Table 7), with t0 centred and the key tags of 4.1 on
    piece W under the lasting key of k_i for W, for each W other than i, in the short form,
    and R_k = R.
~~~

`keys::generate(seed)` runs ML-DSA.KeyGen_internal on $`\mathsf{Key}(\mathit{seed}; \text{"stock-key"}, \varepsilon)`$, then Algorithm 2 with the dealer's seed $`\mathsf{Key}(\mathit{seed}; \text{"dealer"}, \varepsilon)`$. The seed serves only as a key, and a seed of zeros is refused (Key).

Two dealings of one key under different seeds of the dealer have different digests and seeds, and so give different signatures of a message. In a play, two seeds gave 2 valid signatures of it and one seed gave 1 ([measured](../code/experiments/attacks-stateless/tests/signing-dealings.rs)). Under one seed the dealings are equal, so a second dealing that is to retire the first needs a fresh seed. The dealing reads $`\mathsf{tr}`$, so that one dealer's seed used for two keys gives two unrelated dealings. With the same stream, the pieces of the two keys would satisfy a linear system that each of the parties 0 to 2 could solve. In a play each of them then forged under both keys, and party 3, by this move, under none ([measured](../code/experiments/attacks-stateless/variants/signing-dealing-tr.toml)).

**Limits of the hand-over**, worst first.

1. For classical calls of the oracles, the bound covers several dealings of an imported key on fresh seeds, with counts that add. This holds if the adversary names one number before each dealing and reads no other ([proof](../proofs/stateless-one-key.md#an-imported-key)). A number that it picks later costs a factor 4 for each dealing ([proof](../proofs/stateless-one-key.md#the-bound-with-this-hand-over)). Earlier signatures of an imported key on known messages, hedged or deterministic, add to the calls of the stock signer and cost two terms for SHAKE256, provided they come from a loop of at most 13,107 passes and the secret key stays unread ([proof](../proofs/stateless-one-key.md#an-imported-key)). A message can have one signature from each dealing. Under quantum queries the bound covers one dealing of a key with no earlier signature ([the bound under quantum queries](../proofs/stateless-four-adaptive-quantum.md#the-bound-under-quantum-queries)).

2. A corrupt party can withhold its report of stored bytes for good. The whole key then stays at the dealer while the other three sign. Three reports do not suffice, since the silent party may be an honest one that lacks its keys, and a corrupt party that has reported can then stop signing. No rule of the dealer that ensures three honest holders with their keys gives out the string for outsiders (item 27) on this list. This holds while the adversary only withholds and nothing but openings of links comes from this party. A drop, three reports of erasure and a list without the silent party cost one dealing of the cap. They end the stall if the four holders of the new list report. The bound covers both dealings if the adversary holds the bytes of one number in each ([proof](../proofs/stateless-one-key.md#the-bound-with-this-hand-over)). Likewise, where another holder of an imported key leaves, a holder that stays can withhold its report of erasure after the others have erased. Nobody then signs until it is replaced too.

3. One false report makes the honest holders erase, and such a report can come in each dealing ([proof](../proofs/stateless-one-key.md#an-imported-key)). Once words to erase have left, and until honest holders have stored the next dealing, only the dealer's store and its copies keep an imported key. A fault that takes these loses the key.

4. A key that the dealer drew may be given up for want of a report or on a false one, and the party that withheld or falsified the report then chooses among deals. The bound for the key in use is therefore that of one dealing, with one more PRF term, two terms for SHAKE256 and the term of the links, times a bound on the deals of all jobs that draw a seed. This count is the sum of the caps if each such deal leaves a dealing. All of this holds under the premises of Theorem H4 ([proof](../proofs/stateless-one-key.md#the-bound-with-this-hand-over)).

## 5. Pieces, indices and roundings

### 5.1 Pieces

**Algorithm 3 (the piece of a nonce)** (`pieces::Nonce::expand`). From $`\mathsf{F}(k_j; \text{"nonce"}, \mathsf{kd} \Vert \mu \Vert \mathsf{le}_{32}(\nu))`$: $`\mathbf{Y}_j`$ by 1280 calls of BelowQ, then the dither $`\mathbf{u}_j`$ by 1280 calls of Small(3). Put $`X_j = 8\mathbf{Y}_j + \mathbf{u}_j \in [0, 8q)`$ and $`\xi_j = X_j \bmod q`$.

**Algorithm 4 (the piece of an attempt)** (`pieces::Masks::expand`). From $`\mathsf{F}(k_j; \text{"attempt"}, \mathsf{kd} \Vert \mu \Vert \mathsf{le}_{32}(\nu) \Vert \mathsf{le}_{32}(a))`$: $`\mathbf{m}_j = -126 + \text{Below}(252, 255)`$ 1280 times, $`\mathbf{m}'_j = -9 + \text{Below}(18, 31)`$ 1536 times, then $`\mathbf{u}'_j`$ by 1536 calls of Small(4).

**Algorithm 5 (commitment pieces and the shift)** (`pieces::commit_piece`, `pieces::shift`).

1. $`\mathbf{W}_j = \mathbf{A}(\mathbf{Y}_j - \mathbf{m}_j) + \mathbf{m}'_j \bmod q`$, and $`X'_j = 16\mathbf{W}_j + \mathbf{u}'_j \in [0, 16q)`$, $`\xi'_j = X'_j \bmod q`$.
2. For the rounding $`\mathbf{g}`$ of the nonce, the public *shift* is $`X'_{\mathsf{sh}} = 16\big({-\mathbf{A}}(2G\mathbf{g} + G) \bmod q\big) + 8G \bmod 16q`$, and $`\xi'_{\mathsf{sh}} = X'_{\mathsf{sh}} \bmod q`$.

### 5.2 Indices and roundings

The *index* of a summand $`X`$ at precision $`b`$ is $`I_b(X) = \lfloor 2^b X/q \rfloor`$ (`pieces::index`): 20 bits for a nonce piece at $`b = 17`$, and 19 bits for a commitment piece or the shift at $`b = 15`$. The roundings are

~~~math
\mathbf{g} = \Big\lfloor \big(\textstyle\sum_{j=0}^{3} I_{17}(X_j) + 1\big)/2^{17} \Big\rfloor \bmod 8, \qquad \mathbf{w}_1 = \Big\lfloor \big(I_{15}(X'_{\mathsf{sh}}) + \textstyle\sum_{j=0}^{3} I_{15}(X'_j) + 2\big)/2^{15} \Big\rfloor \bmod 16 .
~~~

In a session, $`D`$ forms $`I_A = I_b(X_{E_2})`$ from seed A and $`I_B = I_b(X_{E_1})`$ from seed B, with $`X'`$ in place of $`X`$ on the commitment side; $`E_1`$ also forms $`I_A`$, and $`E_2`$ forms $`I_B`$. Both evaluators hold $`k_D`$ and $`k_O`$ and form

~~~math
r = I_{17}(X_D) + I_{17}(X_O) + 1 \quad \text{(nonce side)}, \qquad r = I_{15}(X'_D) + I_{15}(X'_O) + I_{15}(X'_{\mathsf{sh}}) + 2 \quad \text{(commitment side)},
~~~

modulo $`2^{b+\kappa}`$ (`party::Run::make_adder`). The rounding is the top $`\kappa`$ bits of $`I_A + I_B + r \bmod 2^{b+\kappa}`$, which the adder of section 7 computes. Every index is that of one piece or of the shift, so every choice of roles adds the same numbers.

### 5.3 Tests and the response

With $`c\mathbf{s}`$ taken in $`R_q`$ (`sign::times_c`) and $`c\mathbf{t}_0`$ over the integers (`sign::ct0`), put

~~~math
\psi = \sum_{j=0}^{3} \xi_j + 8c\mathbf{s}_1 \bmod q, \qquad \psi' = \xi'_{\mathsf{sh}} + \sum_{j=0}^{3} \xi'_j - 16c\mathbf{s}_2 \bmod q, \qquad Y = \psi' + \mathbf{w}_1 - 8G .
~~~

- (T1) Each value of $`\psi'`$ lies in $`[3728, q - 3728)`$.
- (T2) At most 55 coefficients have $`\lfloor (Y + 576)/16 \rfloor + c\mathbf{t}_0 \gt \gamma_2`$ or $`\lceil (Y - 572)/16 \rceil + c\mathbf{t}_0 \le -\gamma_2`$.
- (T3) Each value of $`\psi`$ lies in $`[1696, q - 1632)`$.

*LowTest*$`(\psi', \mathbf{w}_1, c\mathbf{t}_0)`$ (`sign::low_test`) gives Window($`p`$) for the first polynomial $`p \lt 6`$ of $`\psi'`$ with a value outside the window of (T1); else Hints if (T2) fails; else Pass. *HighTest*$`(\psi)`$ (`sign::high_test`) gives the first polynomial $`p \lt 5`$ of $`\psi`$ with a value outside the window of (T3), or none. Neither branches on a value; only the verdict is opened.

*Response* (`sign::response`): $`z_i = (\psi_i + g_i - \sum_j u_{j,i})/8 - G - \sum_j m_{j,i}`$ over the integers, refused (Verify) unless every division is exact.

*Signature* (`sign::challenge`, `sign::signature`): $`\tilde{c} = H(\mu \Vert \mathrm{w1Encode}(\mathbf{w}_1), 48)`$ and $`c = \mathrm{SampleInBall}(\tilde{c})`$. Refuse (Verify) unless $`\lVert \mathbf{z} \rVert_\infty \lt \gamma_1 - \beta`$. With $`\mathbf{w}' = \mathbf{A}\mathbf{z} - c\mathbf{t}_1 2^d`$, set $`h_i = 1`$ where $`\mathrm{HighBits}(w'_i) \ne w_{1,i}`$. Refuse (Verify) unless $`\mathrm{UseHint}(\mathbf{h}, \mathbf{w}') = \mathbf{w}_1`$ and $`\mathbf{h}`$ has at most 55 ones. The signature is $`\mathrm{sigEncode}(\tilde{c}, \mathbf{z}, \mathbf{h})`$.

### 5.4 The signature of a message

**Algorithm 6 ($`\mathsf{sig}(\mu)`$)** (`reference::sign_in_clear`, from all four parties' keys).

~~~text
For nu = 0, 1, ..., 1023:
  g <- the rounding of nonce nu.
  For a = 0, 1, ..., 1023: w1, c and psi' of attempt (nu, a); stop at the first with LowTest = Pass.
  If none passes, nonce nu fails. Else if HighTest(psi) names a polynomial, nonce nu fails.
  Else output the signature of z (5.3) for this attempt.
Output nothing if every nonce fails.
~~~

The attempt that Algorithm 6 stops at is $`a^\ast(\nu)`$, and the nonce that signs is $`\nu^\ast`$. An attempt that passes all three tests is one pass of FIPS 204's loop on $`\mathbf{y} = \sum_j(\mathbf{Y}_j - \mathbf{m}_j) - 2G\mathbf{g} - G`$ (Lemma 2 of the [proof](../proofs/stateless-four.md#4-lemmas)), so $`\mathsf{sig}(\mu)`$ verifies under any stock verifier. Sessions give this signature for every choice of roles and triples.

## 6. Sessions, views, slots and links

### 6.1 Sessions

A session is encoded (`link::Session::encode`) as

~~~text
kind (1 byte: 0 nonces, 1 attempts) || plan (1 byte) || D || E1 || E2 (1 byte each)
|| str4(M') || le32(n) || n items, each le32(nu) || le32(a)
~~~

A decoder refuses (Malformed) a kind other than 0 or 1, an $`M'`$ of more than $`2^{16}`$ bytes, or more than 64 items. A party then refuses (Order) a session that breaks a rule (`Session::valid`): the roles are three distinct parties below 4; the plan byte is 0 or 1; there is at least one item, and the items increase strictly in $`(\nu, a)`$; in a session for nonces there are at most 8 items, each with $`\nu \lt 1024`$ and $`a = 0`$; in a session for attempts each $`\nu`$ and $`a`$ is below 1024, each $`\nu`$ is below $`\nu_0 + 4`$ for the first item's $`\nu_0`$, the attempts of one nonce are consecutive, and no nonce has more than 16.

The *first view* is $`V_0 = \mathsf{G}'(\text{"V0"}, \mathsf{kd} \Vert \mu \Vert \mathsf{str}_8(e))`$, where $`e`$ is the session's encoding with an empty $`M'`$, since $`\mu`$ stands for it (`Session::first_view`). The *code of an item* (`party::item_code`) is $`\mathsf{le}_{32}(0) \Vert \mathsf{le}_{32}(\nu) \Vert \mathsf{le}_{32}(a)`$ for an attempt and $`\mathsf{le}_{32}(1) \Vert \mathsf{le}_{32}(\nu)`$ for a nonce.

### 6.2 Links and slots

A party encrypts each message to another party under the view $`V`$ of the round (`link::encrypt`, `link::decrypt`):

~~~text
Encrypt(K, V, i, l, m):                 # K = K_{i,l}; i, l party numbers
  label <- V || le32(i) || le32(l)
  ct <- m XOR the first len(m) bytes of F(K; "pad", label)
  return ct || MAC(K; "link", label || str8(ct))

Decrypt(K, V, i, l, x):
  If len(x) < 32: refuse (Malformed).
  If the MAC on label || str8(ct) differs from the last 32 bytes (compared in constant time): refuse (Link).
  Return ct XOR the pad.
~~~

A pair key from key generation can change in a repair, so it has a public *name* of 64 bytes, stored beside it (Table 7). The sender puts the name in front of the ciphertext, and the receiver refuses (Link) a message that does not start with the name of the key that it holds (`link::encrypt_named`, `link::decrypt_named`). The name thus enters the slot, and the view fixes the key under which a party opened each message. A dealt pair key never changes and has no name, and its messages are the bare ciphertexts.

The name does not fix a party's sets of key tags, which a repair after a loss can replace. In a session for attempts under a named key, each evaluator therefore ends its message to $`D`$ in reply $`E + 1`$ with $`\mathsf{G}'(\text{"held-set"}, V \Vert \text{its set from } D \text{ for the other evaluator})`$, a hash over the 76,032 bytes of the set. The slot of this message makes each later view fix the set, which only steps 6 to 8 read. This one message can itself differ under one pad, and it goes to the giver alone. $`D`$ gave the set or can form it, so the hash shows it nothing, and $`D`$ tests only its length. Without the hash, a corrupt giver could hand over another set under an unchanged name and, as dealer, replay one view, so that the prover seals two tags under one pad. The crate refuses this replay (Link) ([measured](../code/nunatak-stateless/tests/held_sets.rs)). With the hash dropped, the dealer formed the XOR of the two tags from $`c`$ and its own values ([measured](../code/experiments/attacks-stateless/variants/pairs-sets.out), one case). The bound holds with this hash and without it ([proof](../proofs/stateless-four-signing.md#sets-of-key-tags-and-names-of-keys)).

Roles are placed 0 for $`D`$, 1 for $`E_1`$ and 2 for $`E_2`$. A *delivery* holds the ciphertext from each role, if any, and six *slots*, one for each ordered pair of roles: the slot of a message from place $`x`$ to place $`y`$ is $`2x + y`$ if $`y \lt x`$ and $`2x + y - 1`$ otherwise (`link::slot_place`), so the slots are $`D \to E_1`$, $`D \to E_2`$, $`E_1 \to D`$, $`E_1 \to E_2`$, $`E_2 \to D`$ and $`E_2 \to E_1`$. A slot holds $`\mathsf{G}'(\text{"slot"}, \mathsf{kd} \Vert \mathsf{str}_8(x))`$ of the message $`x`$, which is the ciphertext with its MAC and any name, or nothing (`link::slot_hash`). After each delivery every party of the session sets

~~~math
V \leftarrow \mathsf{G}'\big(\text{"V"}, V \Vert \sigma_0 \Vert \dots \Vert \sigma_5\big), \qquad \sigma_s = \texttt{01} \Vert \text{the hash in slot } s, \text{ or } \texttt{00} \text{ for an empty slot}
~~~

(`link::next_view`). So reply $`r`$ of a session is encrypted under $`V_r`$, and delivery $`r`$ moves every party to $`V_{r+1}`$. A delivery is encoded (`link::Delivery::encode`) as an optional string for each role in place order, then for each slot the byte 0, or the byte 1 and the 64-byte hash.

**Algorithm 7 (open a delivery)** (`party::Run::open_delivery`), at a party in place $`y`$ with view $`V`$.

~~~text
 1. If the delivery holds a message from place y: refuse (Link).
 2. For each other place x:
    a. The slot of y -> x must hold the hash of what y sent x in its last reply, or nothing if it
       sent nothing; else refuse (Link).
    b. If the delivery holds a message from x: its slot x -> y must hold its hash, and the message
       must be due (Table 11); else refuse (Link). Test and strip the name of the pair key of the
       two parties, if it has one, and decrypt with that key under V, from x's party to y's.
    c. If it holds none: the slot x -> y must be empty and no message due; else refuse (Link).
 3. V <- the next view over the delivery's slots.
~~~

### 6.3 Requests and replies

A request is a *stamp* of 32 bytes and then one encoding of Table 8. The coordinator gives each request a new stamp (section 11). A party takes any stamp, and only the digests of the whole request read it.

**Table 8. Requests** (`link::Request`; a decoder refuses (Malformed) unless it reads every byte)

| Request | Encoding after the stamp | Meaning |
|-|-|-|
| Start | $`\texttt{00} \Vert \mathsf{str}_4(\text{session}) \Vert`$ facts | the start of a session, with the facts that the party needs |
| Next | $`\texttt{01} \Vert V' \Vert`$ delivery | the next round, with the view $`V'`$ after this delivery |
| Replay | $`\texttt{02} \Vert \mathsf{str}_4(\text{session}) \Vert`$ facts $`\Vert \mathsf{le}_{32}(n) \Vert n`$ deliveries | a whole session so far, for a party that holds no state; $`n \le 12`$ |

Facts are $`\mathsf{le}_{32}(n)`$ and $`n \le 5120`$ given facts (section 10). The session's string must hold one session and nothing more. A *reply* (`link::Reply`) is the digest $`\mathsf{G}'(\text{"answers"}, \mathsf{kd} \Vert \mathsf{str}_8(\mathit{rq}))`$ (64 bytes) of the request $`\mathit{rq}`$ that it answers, stamp included; an optional ciphertext to each role in place order; $`\mathsf{le}_{32}(n)`$ and $`n \le 68`$ reports, each a fact, the party's cookie on it (32 bytes) and a directed MAC to each of the four parties (32 bytes each, zeros at the reporter's own place and where it lacks the pair key); an optional signature of at most $`2^{16}`$ bytes; and a byte 1 if the party has finished the session, else 0. Its decoder refuses a flag other than 0 or 1, and bytes left over. A *refusal* (`link::Stop`) is the code of Table 1 (1 byte) and the same digest of the request that it refuses, 65 bytes in all; its decoder refuses a code above 10 and another length. The caller's transport tells a refusal from a reply, and drops a refusal that does not decode.

**Algorithm 8 (answer a request)** (`party::Party::answer(request, ctx, M)`). The caller passes the context and the message that it approves, and the party forms $`M'`$ (`link::formatted`) and $`\mu`$ itself. A request names no key, so an approval is for the pair $`(\mathsf{kd}, M')`$, and a caller with two keys keeps two lists. Anyone can hand over stored keys under a copied $`\mathsf{kd}`$ (4.3), also before a key generation or a repair ends in it. So a list belongs to the keys that one dealer or one purpose gave, is never found by $`\mathsf{kd}`$ or $`\mathsf{pk}`$ alone, and ends with these keys. This call has the interface of ML-DSA.Sign, so the author of a message picks neither the context nor whether HashML-DSA is used; the code has no HashML-DSA form.

~~~text
 1. Decode the request (Malformed). Form the approved M' = 00 || the length of ctx (1 byte) || ctx || M,
    and refuse (Unapproved) if ctx passes 255 bytes or M' passes 2^16.
 2. Start or Replay: refuse (Unapproved) unless the session's M' equals the approved one.
    Next: refuse (Cache) if the party holds a session whose M' differs, since Next names no
    message and the party lacks the state it needs; the coordinator then sends Replay.
 3. Start(S, facts): start S (Algorithm 12) and hold the session in memory.
 4. Next(V', d): refuse (Cache) unless the party holds a session that has not ended and the next
    view of its V over the slots of d is V'. Then take d (Algorithm 13).
 5. Replay(S, facts, ds): drop any session held; start S; take each delivery of ds in turn,
    refusing (Order) if the session ends before the last. The reply is that of the last.
 6. On a refusal in steps 3 to 5 other than Cache, drop the session held. A refusal in step 1 or 2
    leaves it.
 7. The reply names the digest of the request that it answers.
~~~

The session held in memory is a cache, and it belongs to one value of the stored keys: new stored keys, as after a repair, make a new party that holds no session (`Party::decode`), so the salt $`\sigma`$ follows the named pair key. A party that lost it refuses Next with Cache, and the coordinator sends Replay; the party then computes the same replies again, since it draws nothing at random. For a coordinator that is itself a party, `Party::stop_notice` gives a MAC under $`K_{i,x}`$ for each other party $`x`$ whose pair key it holds (zeros for the others) on $`\mathsf{G}'(\text{"request"}, \mathsf{kd} \Vert \mathsf{str}_8(\mathit{rq})) \Vert \mathsf{le}_{32}(i) \Vert \mathsf{le}_{32}(\mathit{code})`$, with the code of Table 1.

## 7. The adder on a plan

The adder computes, for every coordinate of a session, the top $`\kappa`$ bits of $`a + r \bmod 2^{b+\kappa}`$, where $`D`$ knows $`a`$'s summands $`I_A`$ and $`I_B`$, and both evaluators know $`r`$. It is the adder of the three-party signer with four changes: it runs on a plan that is data, every draw is keyed by the view of its round, the products on a mask are dealt in the round of that mask, and the top bits open under masks ([adder.rs](../code/nunatak-stateless/src/adder.rs)).

### 7.1 Wires and draws

A *wire* holds one bit for each coordinate, as one plane, in two XOR halves: half (1) held by $`E_1`$ and half (2) by $`E_2`$. $`D`$ holds both. A public constant goes to half (1). A *linear value* is a constant plane plus a sum of wires, each times a coefficient plane. The evaluators know the constant and the coefficients; $`D`$ knows which wires take part, and nothing else.

In each round the adder reads two streams under that round's view $`V`$: stream A $`= \mathsf{F}(k_{E_2}; \text{"adder"}, V)`$, which $`D`$ and $`E_1`$ read, and stream B $`= \mathsf{F}(k_{E_1}; \text{"adder"}, V)`$, which $`D`$ and $`E_2`$ read (`Adder::key`). Both are read in the order in which values are made:

- A *mask* is a new wire whose half (1) is the next $`\mathsf{W}`$ words of stream A and whose half (2) the next $`\mathsf{W}`$ words of stream B (`Adder::mask`).
- A *dealt* value $`x = yz \oplus l`$, for wires or halves $`y`$, $`z`$ and $`l`$, is a new wire whose half (1) is the next $`\mathsf{W}`$ words of stream A. $`D`$ computes $`x`$ and sends $`E_2`$ the plane $`x^{(2)} = x \oplus x^{(1)}`$; $`E_2`$ takes the next plane of $`D`$'s message (`Adder::deal`, `Adder::take`). A product is dealt with $`l = 0`$.

In every dealt product $`x = yz`$ of this section the left factor is $`y`$; this fixes the order of the two products of its relation (Table 9). $`E_2`$ refuses (Malformed) a message of $`D`$ whose length is not a whole number of words, that runs out, or that has planes left over, when the round's values are made.

### 7.2 Round 0: the deal

**Algorithm 9 (the deal)** (`Adder::deal_round`), under $`V_0`$, with $`w = b + \kappa`$ and $`A_i`$, $`B_i`$ the bits of $`I_A`$ and $`I_B`$.

~~~text
 1. k_0 <- 0.
 2. For i = 0, ..., w - 1:
      a_i <- the wire with halves (A_i XOR k_i^(1), B_i XOR k_i^(2)); nothing is dealt.
      If i < w - 1: deal the carry k_{i+1} = y z XOR k_i, with y = (A_i XOR k_i^(1), k_i^(2))
      and z = (k_i^(1), B_i XOR k_i^(2)), so that k_{i+1} = maj(A_i, B_i, k_i).
 3. For each digit, with bits a_{p}, ..., a_{p + width - 1}, and each pattern s from 1 to 2^width - 1 that
    is not a power of two, in increasing order: deal the monomial m_s = m_{low(s)} m_{s - low(s)}, where
    low(s) is the lowest bit of s and m_{2^j} = a_{p + j}.
 4. pre_1 <- a_b. For i = 2, ..., kappa - 1: deal pre_i = a_{b+i-1} pre_{i-1}.
~~~

So round 0 deals $`w - 1`$ carries, the monomials of each digit and $`\kappa - 2`$ prefix products: 41 values for a coordinate on the nonce side and 40 on the commitment side. The $`E_1`$ half of a dealt value comes from stream A under $`V_0`$, in this order.

### 7.3 Digits, nodes and exchanges

**Digit values** (`Adder::digit_value`). For digit $`d`$ of width $`u`$, let $`\varrho`$ be $`r`$'s digit in the same places. The digit *generates* if $`a_d + \varrho \ge 2^u`$ and *propagates* if $`a_d + \varrho = 2^u - 1`$. Each is a function of the digit's bits of $`a`$; written over $`\mathbb{F}_2`$ as $`\sum_S \mathsf{co}_S(\varrho) a_S`$, with $`a_\emptyset = 1`$ and $`a_S`$ the monomial of the bits in $`S`$, its coefficients are the Möbius transform of its table (`normal_form`). So $`G_d`$ and $`P_d`$ are linear values in the monomials: the evaluators form the coefficient planes of each coordinate from $`r`$, and the constant is $`\mathsf{co}_\emptyset`$.

**Which P is needed** (`Plan::needs_p`). The root's P is never needed. A child needs its P if it is not the first child of its node, or if its node's P is needed.

**Openings** (`Adder::openings_of`, `Adder::say`, `Adder::hear`). Node $`k`$, with children $`x_0, \dots, x_{m-1}`$ from low to high, opens at its exchange, in order: $`G`$ of $`x_0, \dots, x_{m-2}`$, then $`P`$ of $`x_i`$ for each $`i \ge 1`$, or for each $`i \ge 0`$ if node $`k`$'s P is needed. Nodes of one exchange open in increasing order of $`k`$. To *open* a linear value $`v = c_0 \oplus \bigoplus_t \kappa_t w_t`$, the evaluators draw a mask $`m`$, and $`E_\epsilon`$ sends its share

~~~math
o^{(\epsilon)} = [\epsilon = 1] c_0 \oplus \bigoplus_t \kappa_t w_t^{(\epsilon)} \oplus m^{(\epsilon)} .
~~~

Each learns $`e = o^{(1)} \oplus o^{(2)} = v \oplus m`$ from the other's share.

**Node values** (`Adder::hear`, `Adder::expand`). After its exchange, node $`k`$'s values are

~~~math
G_k = G_{x_{m-1}} \oplus \bigoplus_{i \lt m-1} \prod_{t \in T_i} (e_t \oplus m_t), \qquad P_k = \prod_{t \in T_P} (e_t \oplus m_t),
~~~

where $`T_i`$ is the opening of $`G`$ of $`x_i`$ with those of $`P`$ of each $`x_j`$, $`j \gt i`$, and $`T_P`$ is the openings of every child's $`P`$ (formed only if needed). A product expands as $`\prod_{t \in T}(e_t \oplus m_t) = \bigoplus_{S \subseteq T} \prod_{t \in S} m_t \prod_{t \in T \setminus S} e_t`$, which is linear in the products of masks, with coefficients that the evaluators know. The root's $`G`$ is the carry $`c_b`$ into place $`b`$.

**Products of masks** (`Adder::deal_products`, `Adder::mask_product`). In the round of exchange $`e`$, after drawing its masks, $`D`$ deals the products that its nodes need, in order: node by node; for each node the lists $`T_0, \dots, T_{m-2}`$, then $`T_P`$ if needed, each in the order of its openings; for each list every subset $`S`$ of two or more masks, in increasing order of $`S`$ as a bit pattern in which bit $`i`$ stands for the $`i`$-th mask of the list. A product of $`n \ge 2`$ masks, taken in the order drawn, is dealt as $`x = yz`$ with $`z`$ its last mask and $`y`$ its first mask ($`n = 2`$) or the product of its first $`n - 1`$ masks, which is dealt first if new. A product already dealt in the session is not dealt again.

**The carry** (`Adder::open`, `Adder::deal_products` at $`e = E`$). At exchange $`E`$ the evaluators open the root's $`G`$ under a mask $`m_c`$, and $`D`$ deals $`t_i = \mathit{pre}_i m_c`$ for $`i = 1, \dots, \kappa - 1`$.

Exchange $`e`$ draws its masks and deals its products under $`V_e`$; the masked shares and the dealt halves go out in reply $`e`$. Table 5 counts them for each plan.

### 7.4 The top

**Algorithm 10 (the top)** (`Adder::top`, `Adder::hear_top`, `Adder::output`), under $`V_{E+1}`$, with $`e_c`$ the opened carry.

~~~text
 1. Open, each under a fresh mask eta_i:
      s_0 = a_b XOR m_c XOR e_c,   s_i = a_{b+i} XOR e_c pre_i XOR t_i  for i = 1, ..., kappa - 1.
    These are the bits of a_top + c_b. Each evaluator learns o_i = s_i XOR eta_i from the other's share.
 2. In the unmask round each evaluator sends its halves of the eta_i (section 9).
 3. s_i = o_i XOR eta_i^(1) XOR eta_i^(2), and the rounding is (sum of s_i 2^i) + floor(r / 2^b) mod 2^kappa.
~~~

### 7.5 The relations that each proof covers

Each dealt half and each share of an opening satisfies a relation of degree two between the two parties that did not send it: for each coordinate, $`\bigoplus_t u_t v_t \oplus l_1 \oplus l_2 = 0`$, where the first verifier $`V_1`$ knows the $`u_t`$ and $`l_1`$, and the second verifier $`V_2`$ knows the $`v_t`$ and $`l_2`$ (`adder::Rel`).

**Table 9. The relations of a session**

| Proof ($`V_1`$, $`V_2`$) | One relation for | $`u`$ | $`v`$ | $`l_1`$; $`l_2`$ |
|-|-|-|-|-|
| $`D`$'s ($`E_1`$, $`E_2`$) | each dealt value $`x = yz \oplus l`$, in the order dealt | $`y^{(1)}`$, $`z^{(1)}`$ | $`z^{(2)}`$, $`y^{(2)}`$ | $`y^{(1)}z^{(1)} \oplus l^{(1)} \oplus x^{(1)}`$; $`y^{(2)}z^{(2)} \oplus l^{(2)} \oplus x^{(2)}`$ |
| $`E_\epsilon`$'s ($`D`$, the other evaluator) | each opening of $`v = c_0 \oplus \bigoplus_t \kappa_t w_t`$ under a mask $`m`$, in the order opened, the top included | $`w_t^{(\epsilon)}`$ for each $`t`$ | $`\kappa_t`$ for each $`t`$ | $`m^{(\epsilon)}`$; $`o^{(\epsilon)} \oplus [\epsilon = 1] c_0`$ |

The wires of a value, and so the products of its relation, come in this order: a digit's value lists $`m_s`$ for $`s = 1, \dots, 2^u - 1`$; a product expanded over a list $`T`$ lists, for $`S = 1, \dots, 2^{\lvert T \rvert} - 1`$ with bit $`i`$ for the $`i`$-th opening of $`T`$, the mask ($`\lvert S \rvert = 1`$) or the dealt product of the masks in $`S`$; a node's $`G`$ lists the wires of $`G_{x_{m-1}}`$, then those of $`T_0, \dots, T_{m-2}`$; $`s_0`$ lists $`a_b`$ and $`m_c`$, and $`s_i`$ lists $`a_{b+i}`$, $`\mathit{pre}_i`$ and $`t_i`$. A wire with a zero coefficient stays, and a wire that appears twice is not merged. A relation of $`D`$'s proof has two products. A relation of an evaluator's proof has one product for each wire of the opened value: $`2^u - 1`$ for a digit of width $`u`$; for a node's $`G`$, those of $`G_{x_{m-1}}`$ plus $`2^{\lvert T_i \rvert} - 1`$ for each $`i`$; $`2^{\lvert T_P \rvert} - 1`$ for its $`P`$; 2 for $`s_0`$ and 3 for each other top bit.

## 8. The three proofs

Each party proves that its dealt halves or its shares of openings were true, by the distributed proof of [the three-party specification](nunatak.md), section 5, over $`\mathbb{E}_2 = \mathrm{GF}(2^{256})`$ with five levels ([check.rs](../code/nunatak-stateless/src/check.rs)). $`D`$'s proof covers every dealt value; $`E_\epsilon`$'s covers every opening, the top included.

**Lanes** (`check::lanes`). Coordinate $`c`$ goes to lane $`c \bmod 16`$, so a lane has $`4\mathsf{W}`$ coordinates. A lane takes its coordinates in increasing order, and for each coordinate every relation of the proof, in the order of Table 9. All lanes have one shape: the list of products of the relations, repeated for each coordinate. The levels' sizes follow from the slots of a lane by Algorithm C1 of the three-party specification: the prover sends $`15`$, $`2L_2 - 2`$, $`2L_3 - 2`$, $`2L_4 - 2`$ and $`2L_5`$ elements, 32 bytes each (`check::levels_bytes`). With plan 1, a session for one nonce has levels of 2784 bytes in each proof, and a session for two attempts 3360 in $`D`$'s and 3296 in each evaluator's.

**Table 10. Keys of the proofs** ($`V = V_{E+1}`$; $`\sigma = \mathsf{Key}(K_{E_1,E_2}; \text{"proof-salt"}, V_0)`$; $`\sigma_D = \mathsf{Key}(k_{E_1}; \text{"proof-salt"}, V_0)`$; the top shares are the bytes of the prover's top message)

| Proof | Prover's view $`V_P = \mathsf{G}'(\text{"prover"}, \cdot)`$ of | $`\mathsf{ST}_1`$, with $`V_1`$ | $`\mathsf{ST}_2`$, with $`V_2`$ | Salt $`s`$ |
|-|-|-|-|-|
| $`D`$'s | $`\mathsf{le}_{32}(0) \Vert V`$ | $`\mathsf{F}(k_{E_2}; \text{"proof-v1"}, V_P)`$ | $`\mathsf{F}(k_{E_1}; \text{"proof-v2"}, V_P)`$ | $`\sigma_D`$ |
| $`E_1`$'s | $`\mathsf{le}_{32}(1) \Vert V \Vert \sigma \Vert \mathsf{str}_8(\text{top shares})`$ | $`\mathsf{F}(k_{E_2}; \text{"proof-v1"}, V_P)`$ | $`\mathsf{F}(K_{E_1,E_2}; \text{"proof-v2"}, V_P)`$ | $`\sigma`$ |
| $`E_2`$'s | $`\mathsf{le}_{32}(2) \Vert V \Vert \sigma \Vert \mathsf{str}_8(\text{top shares})`$ | $`\mathsf{F}(k_{E_1}; \text{"proof-v1"}, V_P)`$ | $`\mathsf{F}(K_{E_1,E_2}; \text{"proof-v2"}, V_P)`$ | $`\sigma`$ |

**Coins** (`check::Chain`). Each proof takes its coins by Fiat-Shamir from a chain under its salt, which the prover and $`V_2`$ hold and $`V_1`$ lacks.

~~~text
 1. h_0 <- G'("coins-start", s || V_P). The weights come from the oracle's stream H'(V_P, h_0).
 2. For level i = 1, ..., 5: M_i <- the prover's message of level i;
      h_i <- G'("coins", s || h_{i-1} || str8(M_i)); the point pt_i <- CoinDraw(Coin(h_i)).
    pt_1, ..., pt_4 fold before levels 2 to 5, and pt_5 is the last point.
 3. The coins are h_0 || pt_1 || ... || pt_5: 64 + 5 x 32 = 224 bytes. The first verifier is sent
    all of h_0.
~~~

**Algorithm 11 (a proof)** (`check::prove`, `check::first`, `check::second`, `check::misses`).

~~~text
Prover:  run the five levels at the coins of the chain, with ST_1 and ST_2. It sends V_2 the levels'
         messages in order, and V_1 the coins; an evaluator also sends D its V_P, which D cannot form.
V_1:     run its levels at the coins it was sent, with ST_1, and Finish at pt_5: the pair (u', z1').
V_2:     derive the coins from the levels it was sent, run its levels with ST_2, and Finish at pt_5:
         the pair (v', z2'). Refuse (Malformed) unless the levels have exactly the length that the
         shape fixes.
Test:    u' v' = z1' + z2' in GF(2^256).
~~~

Each party refuses (Malformed) coins of another length and, as Table C4 of the three-party specification says, a point that is a node.

**Verdicts.** On an evaluator's proof, $`D`$ is $`V_1`$: it sends the other evaluator, $`V_2`$, its pair and $`\mathsf{G}'(\text{"verdict"}, \mathsf{kd} \Vert V_P \Vert \mathsf{str}_8(\text{coins}))`$ of the view and coins that it used. $`V_2`$ refuses (Proof) unless this hash equals that of its own $`V_P`$ and coins and the test holds. On $`D`$'s proof both evaluators test: each sends the other its pair and $`\mathsf{G}'(\text{"coins-used"}, \mathsf{kd} \Vert \mathsf{str}_8(\text{coins}))`$, and each refuses (Proof) unless the other's hash equals that of its own coins and the test holds, with $`E_1`$'s pair as $`V_1`$'s. An evaluator makes both comparisons (`check::differs`) and both tests, whichever fails, and opens one verdict on all four.

## 9. The rounds of a session

### 9.1 Who sends what

Let $`E`$ be the exchanges of the plan on the session's side (Table 4), $`n`$ the items, $`n_\nu`$ the listed nonces, $`\mathsf{W}`$ the words of a plane, and $`\kappa`$ the top bits. Reply $`r`$ is encrypted under $`V_r`$. A message is *due* in delivery $`r`$ exactly when Table 11 lists it in reply $`r`$, and no other message may arrive (Algorithm 7).

**Table 11. Replies** (for $`\epsilon \in \lbrace 1, 2 \rbrace`$, $`\bar\epsilon`$ is the other evaluator)

| Reply | $`D`$ | $`E_\epsilon`$ |
|-|-|-|
| 0 | to $`E_2`$: the dealt halves of round 0 | nothing |
| $`1, \dots, E`$ | to $`E_2`$: the dealt halves of exchange $`r`$ | to $`E_{\bar\epsilon}`$: its shares of the openings of exchange $`r`$ |
| $`E + 1`$ | to $`E_1`$: the coins of its proof, the MAC on $`E_1`$'s halves of the top masks and, for attempts, $`E_1`$'s tags; to $`E_2`$: the levels of its proof, the MAC on $`E_2`$'s halves and, for attempts, $`E_2`$'s tags | to $`E_{\bar\epsilon}`$: its top shares and the levels of its proof; to $`D`$: its $`V_P`$, the coins and, for attempts under a named key, the hash of its set from $`D`$ |
| $`E + 2`$ | to each evaluator: its pair on the other evaluator's proof and the verdict hash; $`D`$ has finished | to $`E_{\bar\epsilon}`$: its pair on $`D`$'s proof and the hash of the coins it used |
| $`E + 3`$ | | to $`E_{\bar\epsilon}`$: its halves of the top masks and $`D`$'s MAC on them |
| $`E + 4`$ | | for nonces: nothing; both have finished and report the roundings. For attempts: $`E_2`$ to $`E_1`$, step 6; $`E_1`$ nothing |
| $`E + 5`$ | | $`E_1`$ to $`E_2`$: step 7, and $`E_1`$ reports the failures it found; $`E_2`$ nothing |
| $`E + 6`$ | | $`E_2`$ to $`E_1`$: step 8; $`E_2`$ has finished and reports |
| $`E + 7`$ | | $`E_1`$ has finished; it reports what step 9 found, and gives the signature if step 9 made one |

A session for nonces takes replies 0 to $`E + 4`$, and one for attempts replies 0 to $`E + 7`$. A live party that owes nothing in a round still replies, with no message.

**Table 12. Plain messages** (the ciphertext adds 32 bytes, and a name 64 more)

| Message | Layout | Bytes |
|-|-|-|
| dealt halves | the planes in the order dealt | $`8\mathsf{W}`$ times the count of Table 5 |
| shares of an exchange | one plane for each opening, in order | $`8\mathsf{W}`$ times the count of Table 5 |
| $`E_\epsilon`$ to $`E_{\bar\epsilon}`$ in reply $`E + 1`$ | $`\kappa`$ planes of top shares $`\Vert`$ levels | $`8\mathsf{W}\kappa`$ + levels |
| $`E_\epsilon`$ to $`D`$ in reply $`E + 1`$ | $`V_P \Vert`$ coins, and in a session for attempts under a named key $`\Vert \mathsf{G}'(\text{"held-set"}, V \Vert \text{set})`$ | 288, or 352 |
| $`D`$ to $`E_1`$ in reply $`E + 1`$ | coins $`\Vert`$ MAC $`\Vert`$ tags | $`224 + 32 + 27(6n + 5n_\nu)`$ |
| $`D`$ to $`E_2`$ in reply $`E + 1`$ | levels $`\Vert`$ MAC $`\Vert`$ tags | levels $`+ 32 + 27(6n + 5n_\nu)`$ |
| a pair and a hash | $`u'`$ or $`v'`$ $`\Vert z'`$ $`\Vert`$ hash | 128 |
| halves of the top masks | $`\kappa`$ planes $`\Vert`$ $`D`$'s MAC | $`8\mathsf{W}\kappa + 32`$ |

Tags are sent in sessions for attempts alone. The MAC on $`E_\epsilon`$'s halves is $`\mathsf{EtaMAC}(k, V_{E+1}, x)`$ of the bytes $`x`$ of its $`\kappa`$ planes, where $`k`$ is the seed that the other evaluator holds and $`E_\epsilon`$ lacks: $`k_{E_1}`$ for $`E_1`$'s halves and $`k_{E_2}`$ for $`E_2`$'s.

**The dealer's tags** (`party::Run::dealer_tags_for`). For a prover $`P`$, one of the evaluators, and the other evaluator $`W`$, let $`\chi`$ be the lasting key of $`k_P`$ for $`W`$. For each item $`(\nu, a)`$ in order, and $`p = 0, \dots, 5`$: $`\chi_{5+p} \xi'_{W,p} + \mathbf{K}`$, where $`\xi'_{W,p}`$ is polynomial $`p`$ of $`\xi'_W`$ of that attempt and $`\mathbf{K}`$ is 9 BelowQ from $`\mathsf{F}(k_P; \text{"tag-mask"}, \mathsf{kd} \Vert \mu \Vert \mathsf{str}_8(\mathit{item}) \Vert \mathsf{le}_{32}(5 + p) \Vert \mathsf{le}_{32}(W))`$ with the attempt's code. Then for each listed nonce in order, and $`p = 0, \dots, 4`$: $`\chi_p \xi_{W,p} + \mathbf{K}`$ with the nonce's code and $`p`$. $`D`$ holds both seeds of the evaluators and every piece but its own, so it can form them.

### 9.2 Start and each round

**Algorithm 12 (start)** (`party::Run::start`).

~~~text
 1. Refuse (Order) unless the session follows its rules and names this party in a role.
    Refuse (Key) if the party lacks the pair key of a party in a role or, as an evaluator in a
    session for attempts, the dealer's set of key tags for the other evaluator.
 2. mu <- H(tr || M', 64); V <- V_0.
 3. An evaluator in a session for attempts takes its facts (Algorithm 21), which give g of each
    listed nonce.
 4. For each listed nonce, expand the nonce piece of every held seed (Algorithm 3). For each attempt,
    expand the attempt and commitment pieces of every held seed (Algorithms 4 and 5); an evaluator
    also forms the shift of the attempt's nonce.
 5. D forms I_A and I_B; E1 forms I_A and r, and E2 forms I_B and r (5.2). An evaluator forms
    sigma, and D and E2 form sigma_D (Table 10), both under V_0.
 6. D deals round 0 (Algorithm 9) and sends E2 the dealt halves. This is reply 0.
~~~

**Algorithm 13 (a round)** (`party::Run::step`), on delivery $`r`$.

~~~text
 1. Refuse (Order) if the party has finished the session.
 2. Open the delivery under V = V_r (Algorithm 7); V becomes V_{r+1}.
 3. Run the role's round (Algorithm 14 or 15), and encrypt each message under V_{r+1}.
 4. The reply carries the facts recorded since the party's last reply (section 10) and, once the
    party has finished, any signature.
~~~

**Algorithm 14 (the dealer's rounds)** (`party::Run::dealer_round`), after delivery $`r`$, with $`V = V_{r+1}`$.

~~~text
 r < E:    for r >= 1, form the node values of exchange r. Open exchange r + 1: draw its masks and
           deal its products (7.3). Send E2 the dealt halves.
 r = E:    draw the top masks (Algorithm 10). Prove its relations (Algorithm 11).
           To E1: coins || EtaMAC(k_E1, V, E1's halves) || E1's tags (attempts only).
           To E2: levels || EtaMAC(k_E2, V, E2's halves) || E2's tags (attempts only).
 r = E + 1: for each evaluator: read V_P || coins (288 bytes, or 352 for attempts under a
           named key, whose last 64 D passes over; else Malformed), and run V_1 of its proof.
           Send the other evaluator the pair || G'("verdict", kd || V_P || str8(coins)). Finish.
~~~

**Algorithm 15 (an evaluator's rounds up to the rounding)** (`party::Run::evaluator_round`, `proof_round`, `hear_proofs`, `verdicts`, `unmask`), for $`E_\epsilon`$ after delivery $`r`$, with $`V = V_{r+1}`$.

~~~text
 r = 0:     E2 takes D's dealt halves. Deal round 0 under V_0 (Algorithm 9). Open exchange 1; send
            the shares.
 1 <= r <= E: E2 takes D's halves of exchange r. Take the products of exchange r. Read the other's
            shares, one plane for each opening (else Malformed), and form the node values.
            r < E: open exchange r + 1; send the shares.
            r = E: open the top (Algorithm 10); prove its relations (Algorithm 11). Send the other
            evaluator the top shares || levels, and D its V_P || coins, followed for attempts
            under a named key by G'("held-set", V || its set from D).
 r = E + 1: from the other: kappa planes of top shares, then its levels. Form its V_P from these
            shares and run V_2 of its proof.
            From D: E1 reads 224 bytes of coins and runs V_1 of D's proof; E2 reads the levels, of
            the length that D's shape fixes, and runs V_2 of D's proof. Then D's 32-byte MAC on this evaluator's halves
            of the top masks, and in a session for attempts 6n + 5 n_nu tags (Malformed if a value is q or more). Nothing
            may follow (Malformed).
            Send the other: its pair on D's proof || G'("coins-used", kd || str8(the coins it used)).
 r = E + 2: from D: pair || hash; from the other: pair || hash (Malformed on another length).
            Refuse (Proof) unless both verdicts of section 8 hold.
            Send the other: its halves of the top masks || D's MAC on them.
 r = E + 3: from the other: kappa planes || MAC (else Malformed). Refuse (Tag) unless the MAC is
            EtaMAC(k, V_{E+1}, planes) for k the seed that the other lacks. Form the rounding of
            each coordinate (Algorithm 10).
            Nonces: record the fact "g of nu is this value" for each item; finish.
            Attempts: prepare (Algorithm 16); E2 sends step 6.
 r = E + 4: E1 runs step 7.    r = E + 5: E2 runs step 8 and finishes.
 r = E + 6: E1 runs step 9 and finishes.
~~~

### 9.3 Steps 6 to 9

After the rounding of $`\mathbf{w}`$, each evaluator knows $`\mathbf{w}_1`$ and $`c`$ of each attempt. Each step sends values of the one piece that the receiver lacks, with a tag that the sender forms from the dealer's tags and its key tags, and the receiver adds them to its own sums. The dithers and masks of a release carry no tag, so only the tests of step 9 on the masks, the response and the signature (5.3) cover them.

**Algorithm 16 (prepare)** (`party::Run::prepare_attempts`, `nonce_side`). For each item $`i = (\nu, a)`$, with $`x`$ the piece that the other evaluator lacks ($`x = E_2`$ at $`E_1`$, $`x = E_1`$ at $`E_2`$), and sums over the three pieces $`j`$ that this evaluator holds:

~~~math
\psi'_{\mathrm{own}} = \xi'_{\mathsf{sh}} + \sum_j \big(\xi'_j - 16c\mathbf{s}_{2,j}\big), \quad \psi'_{\mathrm{show}} = \xi'_x - 16c\mathbf{s}_{2,x}, \quad \psi_{\mathrm{own}} = \sum_j \big(\xi_j + 8c\mathbf{s}_{1,j}\big), \quad \psi_{\mathrm{show}} = \xi_x + 8c\mathbf{s}_{1,x},
~~~

all mod $`q`$, with the item's $`c`$ and its nonce's pieces.

**Tags on a list $`\Pi`$ of polynomials of item** $`i`$ (`Run::show_tag`, `Run::check_tag`, `tags::prove`, `tags::expect`). The prover sends $`\tau = \sum_{p \in \Pi} \big(\text{the dealer's tag on } p + \sum_k c_k \mathbf{U}_{p,k}\big)`$, where $`\mathbf{U}`$ is the set that it stores from the dealer as giver, and the dealer's tag on $`p \ge 5`$ is the attempt's tag $`6i + p - 5`$ and on $`p \lt 5`$ the tag of its nonce, at $`6n + 5 \cdot \mathrm{place}(\nu) + p`$. Here $`i`$ is the index of the item among the items, and $`\mathrm{place}(\nu)`$ that of $`\nu`$ among the listed nonces, both from 0. The verifier forms, from the lasting key $`(\chi, \mathbf{K}_{p,k})`$ of the prover's seed for itself and the masks $`\mathbf{K}_p`$ of the dealer's tags ("tag-mask" with the attempt's code for $`p \ge 5`$ and the nonce's for $`p \lt 5`$), $`\sum_{p \in \Pi}\big(\chi_p v_p + \mathbf{K}_p + \sum_k c_k \mathbf{K}_{p,k}\big)`$ on the values $`v`$ it received, and refuses (Tag) unless it equals $`\tau`$.

Values are sent as $`\mathsf{Pack}(\cdot, 23)`$ and refused (Malformed) if one is $`q`$ or more, and so is a tag with such a value or a message of section 9 that ends before a field that is due. Tags, and the sums of received and own values in Algorithms 18 to 20, are taken mod $`q`$. A polynomial takes 736 bytes, $`\psi'`$ 4416 and $`\psi`$ 3680.

**Algorithm 17 (step 6, $`E_2`$)** (`Run::step_six`). For each item: $`\mathsf{Pack}(\psi'_{\mathrm{show}}, 23) \Vert \tau`$ on polynomials 5 to 10.

**Algorithm 18 (step 7, $`E_1`$)** (`Run::step_seven`).

~~~text
 1. For each item i: read 1536 values and a tag; check the tag on polynomials 5 to 10;
    psi'_i <- values + psi'_own. Nothing may follow (Malformed).
 2. For each item i = (nu, a) in order, skipping those of a nonce that already passed here:
      LowTest(psi'_i, w1, c t0) =
        Window(p): send 00 || p (1 byte) || polynomial p of psi'_show || tag on {5 + p}; record that
                   (nu, a) failed, and that nu failed if a = 1023.
        Hints:     send 01 || psi'_show || tag on 5 to 10; record as above.
        Pass:      send 02 || psi'_show || tag on 5 to 10 || psi_show || tag on 0 to 4; nu has passed
                   at a.
~~~

**Algorithm 19 (step 8, $`E_2`$)** (`Run::step_eight`).

~~~text
free <- true
For each listed nonce nu in order:
  decision <- empty; refused <- false; passed <- false
  For each item (nu, a) in order, while not passed:
    kind <- the next byte
    kind 0: p <- the next byte (Malformed if 6 or more); read 256 values and a tag on {5 + p}, and
            check the tag (Tag); refuse (Claim) unless (T1) fails on polynomial p of values + psi'_own. Record as step 7.
    kind 1: read 1536 values and a tag on 5 to 10, and check the tag (Tag); refuse (Claim) if LowTest on values + psi'_own
            passes. Record as step 7.
    kind 2: read 1536 values and a tag on 5 to 10, and check the tag (Tag); refuse (Claim) unless
            LowTest passes. passed <- true.
            Read 1280 values and a tag on 0 to 4, and check the tag (Tag); psi <- values + psi_own.
            If HighTest(psi) = p: decision <- 01 || le32(a) || p || polynomial p of psi_show || tag on
            {p}; record that nu failed; refused <- true.
            Else if free: decision <- 02 || le32(a) || psi_show || tag on 0 to 4 || Pack(u_x, 3)
            || Pack(m_x + 126, 8), the dither and mask of piece x for (nu, a).
            Else the pass waits: decision stays empty.
    other:  refuse (Malformed).
  Send decision, or the byte 00 if it is empty.
  free <- free and (refused or (not passed and all(nu)))
Nothing may follow (Malformed).
~~~

Here all($`\nu`$) holds when the session lists attempt $`(\nu, 1023)`$, $`\nu`$ did not pass in it, and this party recorded in it that $`\nu`$ failed. A release takes $`1 + 4 + 3680 + 27 + 480 + 1280 = 5472`$ bytes, and a refusal on (T3) $`1 + 4 + 1 + 736 + 27 = 769`$.

**Algorithm 20 (step 9, $`E_1`$)** (`Run::step_nine`, `Run::assemble`).

~~~text
free <- true
For each listed nonce nu in order:
  kind <- the next byte
  kind 0: refuse (Claim) if free, nu passed in step 7 and no signature is formed yet.
          free <- free and all(nu).
  else:   a <- le32; refuse (Claim) unless nu passed in step 7 at a.
    kind 1: p <- byte (Malformed if 5 or more); read 256 values and a tag on {p}, and check the tag
            (Tag); refuse (Claim) unless (T3) fails on polynomial p of values + psi_own. Record that nu failed.
    kind 2: refuse (Claim) unless free and no signature is formed yet. Read 1280 values and a tag
            on 0 to 4, and check the tag (Tag); then read 1280 dithers of 3 bits and 1280 masks of 8 bits.
            psi <- values + psi_own; refuse (Claim) if HighTest(psi) names a polynomial.
            Refuse (Malformed) if a mask is 252 or more. With the released u_x and m_x + 126 and the
            held pieces' dithers and masks, z <- Response (5.3), then the signature (5.3); either
            refuses (Verify). free <- false.
    other:  refuse (Claim).
Nothing may follow (Malformed).
~~~

all($`\nu`$) is as in Algorithm 19. A nonce whose first passing attempt in the session passes (T3) is released only if every lower listed nonce failed in this session; otherwise the pass waits and the coordinator lists it again later. Unlisted lower nonces have failed by the facts that the session needed.

## 10. Facts, cookies and directed MACs

A *fact* is a verdict that an earlier session established and a later one needs ([link.rs](../code/nunatak-stateless/src/link.rs)).

**Table 13. Facts** (`link::Fact`)

| Kind | Encoding | Meaning |
|-|-|-|
| rounding | $`\texttt{00} \Vert \mathsf{le}_{32}(\nu) \Vert \mathsf{Pack}(\mathbf{g}, 3)`$ (485 bytes in all) | $`\mathbf{g}`$ is the rounding of nonce $`\nu`$ |
| attempt failed | $`\texttt{01} \Vert \mathsf{le}_{32}(\nu) \Vert \mathsf{le}_{32}(a)`$ | attempt $`(\nu, a)`$ fails (T1) or (T2) |
| nonce failed | $`\texttt{02} \Vert \mathsf{le}_{32}(\nu)`$ | the first passing attempt of $`\nu`$ fails (T3), or all 1024 attempts fail (T1) or (T2) |

The *cookie* of party $`i`$ on a fact is $`\mathsf{MAC}(C_i; \text{"cookie"}, \mathsf{kd} \Vert \mu \Vert \mathsf{str}_8(\text{fact}))`$, and the *directed MAC* from $`i`$ to $`l`$ is $`\mathsf{MAC}(K_{i,l}; \text{"fact"}, \mathsf{kd} \Vert \mu \Vert \mathsf{str}_8(\text{fact}) \Vert \mathsf{le}_{32}(i) \Vert \mathsf{le}_{32}(l))`$ (`link::cookie`, `link::directed`).

**Reports** (`party::Run::reported`). A party records only what it checked itself: both evaluators record the roundings of a session for nonces; in a session for attempts $`E_1`$ records failures in steps 7 and 9 and $`E_2`$ in step 8, with "ν failed" when attempt 1023 of $`\nu`$ fails (T1) or (T2). $`D`$ records nothing. Each reply reports the facts recorded since the party's last reply, in the order recorded, each with its cookie and a directed MAC to each other party whose pair key it holds (zeros for the others): roundings in item order; at $`E_1`$ the facts of step 7 in item order ("(ν, <i>a</i>) failed" before "ν failed"), then those of step 9; at $`E_2`$ those of step 8 in the order met.

**Given facts** (`link::Given`). In a request a fact travels as $`\text{fact} \Vert \texttt{00} \Vert \text{cookie}`$, or as $`\text{fact} \Vert \texttt{01} \Vert \mathit{mac}_x \Vert \mathit{mac}_y`$ with the directed MACs from the two other parties $`x`$ and $`y`$ of the session, in the order of their roles.

**Algorithm 21 (the facts that a session needs)** (`party::needed_facts`, `party::holds`), at an evaluator of a session for attempts.

~~~text
A given fact holds if it carries this party's own cookie on it, or the directed MACs to this party
from both other parties of the session.
 0. Refuse (Fact) if any given fact does not hold: a false fact is refused, not skipped, so that
    one request tests at most one guess at a cookie or a MAC.
 1. For each listed nonce nu:
      g_nu <- the value of the first given rounding of nu that holds; refuse (Fact) if none.
      For each a below nu's least listed attempt: refuse (Fact) unless "(nu, a) failed" holds.
 2. For each nonce below the greatest listed one that is not listed: refuse (Fact) unless
    "nu failed" holds.
~~~

The facts that an evaluator takes are a function of $`V_0`$, and it takes no other. One of the two parties that direct a MAC is honest, so a fact that holds is true. Both are parties of the session, so the evaluator holds both pair keys (Algorithm 12).

## 11. The coordinator

The coordinator ([coordinator.rs](../code/nunatak-stateless/src/coordinator.rs)) holds no key of a party. It runs one session at a time on one triple of an ordered list, carries every request and reply, and keeps for each party a *jar* of facts: the party's own cookie on each fact it reported, and the directed MACs that other parties sent it. A fact *counts* for the party in a place of the current triple if the jar holds its cookie on it, or MACs from both other parties of the triple (`Coordinator::proof_of`). The coordinator cannot check a cookie or a MAC; the parties do.

Progress needs five things of the coordinator's caller. It carries requests and replies on links that are authentic to each party; a false report in an honest party's name would file a false cookie in its jar and cost one failed triple for each such party, and beside a silent party, false reports on each link gave no signature in 4 passes ([measured](../code/experiments/attacks-stateless/tests/signing-progress.rs)). It gives 32 fresh secret bytes for the stamps. It reports a party's silence as a refusal (Link) that names the request when the timer of Algorithm 23 runs out. It passes an order that holds all four triples. It hands each party's report of new stored keys to `Coordinator::rekeyed`. [Theorem T1](../proofs/stateless-progress.md#premises-on-signing) proves progress under these, timely honest answers and the other premises of its Table T1. Among those are complete keys, the $`\mathsf{pk}`$ and $`\mathsf{kd}`$ of the stored keys in `new`, no set number of passes or sessions, stored reports that the party made for this $`\mathsf{kd}`$, message and version, and callers of parties that pass a context and message with a form with each request, and the approved ones with each Start and Replay. A party authenticates no requester, so for progress its caller serves known coordinators alone, at a bounded rate.

Request number $`n`$, counted from 0 over all parties, bears the stamp $`\mathsf{Key}(\mathit{fresh}; \text{"stamp"}, \mathsf{kd} \Vert \mu \Vert \mathsf{le}_{64}(n))`$. Without the stamp, a request of a later pass could repeat the bytes of an earlier one, and an old refusal that comes again would fail its triple in each pass ([measured](../code/nunatak-stateless/tests/mutants.tsv), row s-count-frozen). Fresh bytes that leak, or that serve twice on one message, let answers that were kept or asked for ahead fail one triple each: 5 kept refusals failed the honest triple 5 times, and none did under other fresh bytes ([measured](../code/experiments/attacks-stateless/tests/signing-progress.rs)). They reveal nothing else.

`Coordinator::new(pk, kd, ctx, M, fresh, plan, live, spare, attempts, order)` refuses (Key) a public key that does not expand, and (Order) unless $`1 \le \mathit{live} \le 4`$, $`\mathit{live} + \mathit{spare} \le 8`$, $`1 \le \mathit{attempts} \le 16`$, the order is not empty and each of its triples holds three distinct parties below 4. It also refuses (Order) a context and message that have no form (Algorithm 8) and a plan byte above 1, since every party would refuse such a session at once and the signing would not end, and fresh bytes that are all zero. It forms $`M'`$ and $`\mu`$ itself.

**Algorithm 22 (plan a session)** (`Coordinator::plan_session`, `facts_for`).

~~~text
 1. The order is gone through again and again (or as many times as `with_passes` sets), so that
    a triple that failed on a late answer of an honest party gets another turn; the caller's timer,
    which grows, decides when a silent party counts as late. If a set number of turns is used up:
    the signing fails. A triple's sessions
    are bounded by the rule of progress (Algorithm 23, step 5), since a message has at most 1024
    roundings, 1024 failed nonces and 1024 failed attempts a nonce; the cap is that bound.
 2. base <- the least nu below 1024 whose failure does not count for both evaluators; if there is
    none, the signing fails.
 3. The live nonces are those in [base, base + live), below 1024, whose failure does not count for both.
 4. fresh <- the live nonces that lack, at either evaluator, a rounding that counts for it. If fresh
    is not empty, add the nonces in [base + live, base + live + spare), below 1024, whose failure
    does not count for both and that lack, at either evaluator, a rounding that counts for it.
    The session is for nonces, with the items (nu, 0) of fresh.
 5. Else the session is for attempts: for each live nonce, the attempts a, ..., a + attempts - 1
    below 1024, from the least a whose failure does not count for both. If that lists no item (the
    failure of every attempt of the live nonces counts for both, but the failure of the nonce does
    not, which honest reports never give), the triple fails.
 6. For attempts, give each evaluator the facts of Algorithm 21 that count for it: for each listed
    nonce its rounding, then "(nu, a) failed" for a increasing; then "nu failed" for each unlisted
    nu increasing. A rounding is the first in the jar, in the order filed, that counts; a cookie is
    given where the jar holds one, else the pair. D, and every party of a session for nonces, is
    given no fact.
 7. Note the number of facts that count for both evaluators.
~~~

**Algorithm 23 (run a session)** (`Coordinator::requests`, `take`, `take_reply`, `take_refusal`, `advance`, `end_session`).

~~~text
 1. Send each party of the session that has not finished, has not replied in this round and has no
    request open: Start in round 0; Replay if it refused a request of this round with Cache; else
    Next(V', its last delivery), with V' the view after it. Each request bears the next stamp, in
    place order. Each answer names the request that it answers: a reply carries its digest, and a
    refusal over a network does too (`link::Stop`, `Party::answer_named`, `take_named`); a caller
    in the same process hands back the request
    (`take(party, request, reply)`). Bytes that do not decode as a reply name a request by their
    first 64 bytes, or none if they are shorter. An answer that names another request than the last one sent
    to that party, or an answer from a party with
    no open request, is dropped, and the last request to that party stays as it was. `take` and
    `take_named` say whether the answer was taken. The caller starts a timer with each request it
    sends, and a new request to a party stops its old timer; a timer also stops once an answer to
    its request is taken or the party leaves `Coordinator::open` (the parties whose request in the
    session in progress is open), and if it runs out first the caller reports the party's silence
    as a refusal (Link) that names the request.
 2. Cache in answer to Next leads to Replay. Cache in answer to Start or Replay, any other refusal,
    and a reply that does not decode fail the triple. The caller reports a party's silence as a
    refusal other than Cache (the tests' driver uses Link), which fails the triple. On a refusal
    with Fact, first take out of that party's jar, for each fact that it was given in this session,
    its cookie and the MACs of the two other parties of the triple: if the party is honest, a proof
    is false and would be given again. With "nu failed" take those on "(nu, 1023) failed" too, so
    that a nonce whose every attempt failed is listed again.
 3. Test each reply r as it is taken. It fits if it holds no message to its own sender; if it
    reports only where Table 11 has a report (an evaluator's last reply, and reply E + 5 of E1 for
    attempts), only roundings of listed nonces in a session for nonces and failures of listed
    attempts and nonces in a session for attempts, and nothing on which this party has already
    reported in the session (the same fact, or a rounding of the same nonce); and if it says that
    the party has finished exactly when r is its last reply (E + 2 for D, E + 4 for nonces, and for
    attempts E + 6 for E2 and E + 7 for E1). If it fits, file its reports at once (the reporter's
    cookie in its own jar, each directed MAC but an entry of zeros in its receiver's jar).
    If the reply carries a signature: the signing ends with it if it verifies under mu, whether or
    not the reply fits, and else the triple fails (Verify). A reply with no signature that does
    not fit fails the triple (Order if only the mark of its end is wrong, else Malformed). The
    receivers test which messages are due (Algorithm 7).
 4. Once each party that has not finished has replied: fill the slots from the replies' messages;
    give each party that has not finished its delivery; move to the next view.
 5. When all three have finished with no signature, the triple fails if the two evaluators did not
    report the same facts in the session; if, in a session for attempts, the first listed nonce
    that was not reported as failed has a listed attempt that was not reported as failed, since
    E2 then released it and E1 owes the signature; or if no new fact counts for both evaluators.
 6. A failed triple gives way to the next in the order. No fact comes in while triples start no
    session, so as many triples in a row as the order holds, and one more, that start no session
    (at their cap on sessions, or with no item to list) fail the signing.
~~~

Honest parties meet steps 3 and 5: both evaluators form the same roundings, and steps 7 to 9 make both record the same failures. A session with one corrupt party therefore either ends the signing with a signature that verifies, fails its triple within the replies of Table 11, or adds the facts that an honest session adds. The one exception is the failure of a nonce that waits behind an open one, which a corrupt $`E_2`$ can hold back until that nonce is free. A corrupt evaluator can file at most one false fact for each item and listed nonce of a session whose triple then fails, so the jars grow by at most 8 false roundings per failed triple. A false MAC from it is refused (Fact) by the honest evaluator that it names, and can cost that evaluator the facts that it was given beside that MAC, in each pass through the order; a later session finds them again, and the signing survives the loss ([measured](../code/nunatak-stateless/tests/coordinator.rs)). Within a turn of the honest triple, nothing that counts is dropped unless a stored report is false, or a member draws anew or loses its parts.

A new draw of party $`x`$ (section 14) replaces $`C_x`$, and replaces $`K_{i,x}`$ as each peer $`i`$ takes the new part. The caller of party $`i`$ therefore reports on its link each time a signer on new stored keys begins to serve, the first one included, once any old one has gone. An earlier report would use up the number while old proofs are still filed. The report gives $`\mathsf{kd}`$ and the draw numbers on its disk: $`d_i`$ is its own, and $`d_x`$ that of the part from $`x`$, or 0 for none.

`Coordinator::rekeyed(i, d)` acts on each $`d_x`$ that lies above 0, below 4 (the number of draws, section 14.1), and above every number on which the call has acted for $`i`$ and $`x`$, so a report that comes again does nothing. For $`x = i`$ the call takes $`i`$'s cookies and each MAC to or from $`i`$ out of the jars. For $`x \ne i`$ it takes out the MACs between $`i`$ and $`x`$. So nobody is given a proof under a replaced key. The call also closes the open request of $`i`$, whose reply may hold such MACs, so $`i`$ is asked anew once the caller calls `requests`. The caller does so after each report, and a cheater can restart its timer this way up to 3 times for each $`x`$. In a test, three reports on the party outside the triple failed nothing, a fourth did nothing, and one on a member failed the triple ([measured](../code/experiments/attacks-stateless/tests/signing-progress.rs)). If the present triple holds $`i`$ and such an $`x`$, and has started a session in this turn, it fails. The draws and reports of a cheater therefore fail only its own triples ([measured](../code/nunatak-stateless/tests/rekeyed.rs)). A new draw of an honest party fails the honest triple by this call at most once for each member's report, and in each pass until all members hold the new part.

The numbers start at zero for each message. The caller therefore keeps each party's highest numbers below 4 for each $`\mathsf{kd}`$, drops a report that names another $`\mathsf{kd}`$, and hands the numbers in before the first request and before `file_cookie`, when no triple fails. Otherwise the first report of each member counts all earlier draws and can fail the honest triple (3 failed triples in a test, and none with the numbers handed in first ([measured](../code/nunatak-stateless/tests/rekeyed.rs))), and a draw of the cheater or a repeat can bring that first report. Until a report is in, an old cookie or MAC costs a failed triple when it is given, since the party refuses it (Fact) ([measured](../code/nunatak-stateless/tests/rekeyed.rs)). So does a MAC under an old part, which a party can take first after a loss of its parts. The call does nothing once the signing has ended.

`Coordinator::with_sessions` sets the cap on a triple's sessions, for tests, and `Coordinator::refusals` gives the last 64 refusals. The caller reads the failed triples (`Coordinator::failed`) and puts them last for its next message, and takes the triple that signed (`Coordinator::signer`) out of its list; the list orders triples and names no party. `Coordinator::file_cookie` files a fact that a party reported earlier, with its cookie, for a coordinator that resumes from stored reports; a fact of another form (a rounding that is not 1280 values below 8) is dropped. For progress the caller files them before the first request, and files "(ν, 1023) failed" only beside "ν failed".

## 12. Test vectors

[vectors/nunatak-stateless.txt](../code/nunatak-stateless/vectors/nunatak-stateless.txt) holds one signing from fixed seeds, as [tests/vectors.rs](../code/nunatak-stateless/tests/vectors.rs) forms it. A seed is $`\mathsf{Seed}(l)`$, the first 32 bytes of SHAKE256 on "harness/seed" $`\Vert \mathsf{le}_{64}(0) \Vert l`$. The key is that of `keys::generate` on $`\mathsf{Seed}(\text{"nunatak-stateless/vectors/key/0"})`$. The coordinator takes the fresh bytes $`\mathsf{Seed}(\text{"nunatak-stateless/vectors/stamps/0"})`$, plan 1, one live nonce, no spare nonce and two attempts a session, and the order of triples $`(D, E_1, E_2) = (0, 1, 2)`$, $`(3, 0, 1)`$, $`(2, 3, 0)`$, $`(1, 2, 3)`$; the message is "message" under the context "context". The file gives:

- the public key and $`\mathsf{kd}`$;
- for nonce 0 of the seed $`\mathsf{Seed}(\text{"nunatak-stateless/vectors/piece/0"})`$ under a zero $`\mathsf{kd}`$ and a zero $`\mu`$ (Algorithm 3), the first 32 bytes of SHAKE256 on $`\mathbf{Y}_j`$ as 4-byte values, least byte first, and its first 16 dithers;
- the first 32 bytes of SHAKE256 on the transcript. Each request and each reply adds $`\texttt{02} \Vert b \Vert \mathsf{le}_{64}(\mathit{round}) \Vert \mathsf{le}_{64}(\mathit{party}) \Vert \mathsf{le}_{64}(\mathit{length}) \Vert`$ its bytes, with $`b`$ = 00 for a request and 01 for a reply, and rounds counted from 0 over the whole signing. In each round the requests come first, in place order of the parties that have not finished, then the replies in the same order; a refusal adds nothing;
- the signature, which the stock verifiers accept and which Algorithm 6 gives from the four parties' keys;
- for one key generation when nobody cheats (section 14): $`\pi`$, $`\mathsf{kd}`$, the same digest of its transcript, with $`\texttt{00}`$ in place of $`\texttt{02}`$ and the last delivery as round 9, whose replies are the digests that name the deliveries, each followed by the byte 255, and the first 32 bytes of SHAKE256 on the public key, on each party's disk and stored keys at the end, and on the coordinator's disk. The task is "a key for the stateless signer". Party $`i`$'s identity key comes by ML-DSA.KeyGen_internal from $`\mathsf{Seed}(\text{"nunatak-stateless/vectors/identity/}i\text{"})`$, and its fresh bytes from the same with "purpose". Each party is given the names of four coordinators, whose keys come from the seeds of 32 bytes of value 200 to 203, and the first one runs, on fresh bytes of value 100. It shows all four hellos to each party, lists the dealers 0 and 1, and hands each party the items and ends of the three other parties, and all four final signatures, by increasing sender. Key and Final show the vector of the lowest other party, and a delivery holds the given sets and hashes by giver and then $`W`$, with *last* 0. Section 14.9 gives its windows, certificate and commits.

## 13. Differences from the design

The code and this file differ from [the protocol and proof](../proofs/stateless-four.md) as follows.

1. Key generation with no trusted party is section 14, with its differences in 14.10. The dealer's import (Algorithm 2) makes every key tag itself, where key generation has the two parties outside a pair give them; $`\mathsf{kd}`$ then covers $`\mathsf{pk}`$, $`\mathbf{t}`$ and a digest of the dealer's draws. The code has no release at a quorum and no beacon.
2. Each proof is the five-level proof of the three-party signer, folded as its Algorithm C1 says, and not 16 lanes followed by halving in 14 to 20 levels.
3. With plan byte 1 the commitment side joins digits 0 to 2 at its first exchange and that group with digits 3 and 4 at its second, where the design joins neighbouring digits first. The code also offers plan byte 0, one digit at each exchange.
4. A session for nonces spends a reply of its own on its report, and the deal of the next session does not overlap it, so with plan 1 the first signature takes at least $`8 + 11 = 19`$ rounds, not 17.
5. A tag takes 27 bytes, 3 for each value, and not 26. A party stores 76,032 bytes for each set of key tags, and 258,885 bytes in all after an import. A prover that lacks the dealer's set refuses the session, and the coordinator does not fetch the set.
6. The coordinator holds no key of a party and no timer, and runs one session at a time. It fails a triple on a refusal (but Cache in answer to Next); on a reply that does not decode, that does not fit its round or whose signature does not verify (Algorithm 23, step 3); on a session that ends with no signature where the evaluators report unlike facts, owe a signature or add no fact for both (step 5); where a session for attempts would list no item; and on a member's report to `Coordinator::rekeyed` of a new draw of a member while the triple is at work. An honest triple can therefore fail with all answers on time. Of these the design has only the refusal and the rule on new facts; the other tests keep a corrupt party from stretching a session, from adding only one fact per session and from filling the jars (with these tests dropped, 2 sessions became 10 to 26 ([measured](../code/experiments/attacks-stateless/variants/signing-progress-alone.toml))). The coordinator also drops the facts that a party refuses (step 2) and those under keys that a reported draw has replaced, where the design drops a message's facts only in its form with key generation, after a sweep in which each triple failed. It goes through its order of triples with no limit, so that a triple that failed on a late honest answer gets another turn, but as many triples in a row as the order holds, and one more, that start no session fail the signing, since no fact comes in meanwhile. Progress thus needs authentic links, fresh secret bytes for the stamps, an order with all four triples, the calls of `Coordinator::rekeyed`, whose numbers the caller keeps across messages, and honest answers that eventually arrive within the caller's timer, which grows. Under these and the other premises of [Theorem T1](../proofs/stateless-progress.md#premises-on-signing), the status is never Failed and the signing ends. A turn of a triple has at most $`2R(\mu) + 1`$ sessions and $`75(2R(\mu) + 1) + 9`$ requests, for the size $`R(\mu)`$ of the reach of $`\mu`$. With complete keys from the first request, timely honest answers, no stale proof and no late report of a draw, at most three triples of an order of four fail, each with the cheater ([proof](../proofs/stateless-progress.md#premises-on-signing)). Triples and roles rotate over messages only if the caller changes its order. The memory of failed triples across messages only orders them: a failed triple goes last, none is left out, the caller takes a triple out of it once it signs (`Coordinator::signer`), and it names no party.
7. A party that refuses returns its reason with the digest of the request (`link::Stop`, section 6.3), also on a message that it does not approve, where the design's party is silent; such a refusal approves nothing. The MAC on the hash of the request is formed only for a coordinator that is itself a party, and the coordinator of section 11 does not use it.
8. $`\mathsf{kd}`$ enters directly the first view, the hashes of slots, verdicts, coins used and requests, and the calls that draw stamps, pieces of nonces and attempts, tags and facts; the later views carry it through $`V_0`$. The calls of `keys::generate` before the import, and those of the import up to step 7 of Algorithm 2, carry no $`\mathsf{kd}`$, since they make it. The design has every call carry $`\mathsf{kd}`$.
9. The design puts a MAC of the party on each reply, over the request and the reply. The crate leaves authentic links between the coordinator and each party to its caller (section 11), and a reply names its request by digest alone.

## 14. Key generation with no trusted party

This section fixes the bytes and steps of [key generation on subset seeds](../proofs/stateless-keygen.md#2-key-generation) at four parties, as [keygen.rs](../code/nunatak-stateless/src/keygen.rs) and its modules build it. It ends with stored keys in the long form of Table 7. Every layout below must be followed exactly: a receiver complains of bytes that it reads differently, and two implementations that differ in one layout can thereby open the hidden seed. In a test, a party that ordered the sets of an item differently complained of true items and gave away the key, both in a deal and in a repair ([measured](../code/experiments/attacks-stateless/variants/identity-item-faults.toml)).

### 14.1 Setting

$`N = 4`$, $`f = 1`$, $`Q = 3`$ and $`D = 4`$. Party $`i`$ holds the point $`x_i = i + 1`$, and *set* $`l`$ is every party but $`l`$. A *purpose* names a task of at most 4096 bytes, four distinct identity keys $`\mathit{id}_0, \dots, \mathit{id}_3`$, none of them blank, and a version of the rules. A key is *blank* if more than 96 coefficients of its $`\mathbf{t}_1`$ are 0 or 1023 ([definitions](definitions.md#blank-keys)). A party and a coordinator refuse (Key) a purpose that breaks these bounds or whose version is not their $`R`$, and each call that starts a party refuses (Key) an identity secret that does not fit $`\mathit{id}_i`$ (below). Each call that starts a coordinator refuses (Key) a key of another length than 1952 bytes, or a secret that does not fit this key. Draw numbers $`d`$ run from 0 to $`D - 1`$.

Identity keys are ML-DSA-65 keys, and an *identity secret* is the seed of 32 uniform bytes from which ML-DSA.KeyGen_internal makes the key. It *fits* a key with the same hash $`H(\mathit{pk}, 64)`$. $`\mathsf{Sig}_i(\mathit{kind}, x)`$ is the deterministic signature of FIPS 204 (zero $`\mathit{rnd}`$) under the context "nunatak-stateless/keygen" on the 64 bytes $`\mathsf{G}'(\text{"signed"}, \pi \Vert \mathsf{le}_{32}(i) \Vert \mathsf{str}_8(\mathit{kind}) \Vert \mathsf{str}_8(x))`$. Each start makes the key afresh from the seed. Each signature is made twice, each time from the seed on, and leaves only if both are equal and verify under $`\mathit{id}_i`$ (for a coordinator, under the key with which it started). If a party's own signature fails, its step refuses (Key), and what the step wrote before stays.

These rules answer the following faults.

*Only the seed is stored.* On a variant of the crate that stores the encoded secret key and drops the test under the public key, a bit that changes in store (one bit of $`\rho`$ is enough) makes a request that is asked again show two signatures on one nonce, and so the identity key and, with one corrupt party, the group's key: 16 of 16 flips did so, each on 21 requests that are asked again, of which one in six met its old nonce (56 of 336) ([measured](../code/experiments/attacks-stateless/variants/identity-encoded-key-no-verify.toml)). With the test kept, a $`K`$ overwritten at rest in the encoded key gives both keys from one request ([measured](../code/experiments/attacks-stateless/variants/identity-encoded-key.toml)). An encoded key without its seed therefore cannot serve.

*Each signature is verified under $`\mathit{id}_i`$.* A seed that changed gives another key, which starts no party and, after a start, signs nothing. A signature under it would reveal its unknown bytes to a search if most are overwritten by known values: with the test under $`\mathit{id}_i`$ dropped, 32 overwrites of 31 bytes gave all 32 bytes, the identity key and the group's key, and with the test kept all 32 were refused ([measured](../code/experiments/attacks-stateless/variants/identity-faults-no-verify.toml)).

*Each signature is made twice and compared.* A fault that sets the seed $`K`$ for nonces to a known value gives a valid signature, which reveals $`c\,\mathbf{s}_1`$, so only the second run catches it: $`K`$ set to zero in one run gave the identity key and the group's key from one signature with the comparison dropped ([measured](../code/experiments/attacks-stateless/variants/identity-faults-one-run.toml)), and was refused with it kept ([measured](../code/experiments/attacks-stateless/variants/identity-faults.toml)). The same fault in both runs passes, as a persistent fault does, and so does one in the first run together with one in the comparison: under all rules, $`K`$ set to zero in both runs, or in the first run beside a fault in the comparison, gave the identity key and the group's key from one signature ([measured](../code/experiments/attacks-stateless/variants/identity-faults.toml)).

*Refusals and timing.* A refusal shows that a fault changed a value, so 256 single faults that each clear a chosen bit, on a request that is asked again, read $`K`$ or the seed. Under all rules, 256 faults read $`K`$ (129 refusals) and 256 read the seed (112 refusals), and each reading gave the identity key and the group's key ([measured](../code/experiments/attacks-stateless/variants/identity-faults.toml)). The time of a refused signature reveals the number of attempts of a faulty run, which under a known $`K`$ are tests on $`c\,\mathbf{s}_1`$ and $`c\,\mathbf{s}_2`$.

*The signed digest.* The 64 bytes are formed once, so a fault in them gives a valid signature on other bytes, under another nonce: under all rules 84 flips gave 84 other signatures and no pair on one nonce. A party that stores such a final signature refuses its disk at the next restart, and parties refuse such a certificate ([measured](../code/experiments/attacks-stateless/variants/identity-faults.toml)); a coordinator that stores one refuses its own disk in the same way, so only another coordinator goes on.

*Writers of the store.* A writer of the store who puts a guess in place of a byte and sees whether the party starts tests this byte, so the store is kept from writers too (duty 7): 4,117 writes read the seed, and gave the identity key and the group's key ([measured](../code/experiments/attacks-stateless/tests/identity.rs)). One blind write of a head with a chosen purpose seed also gives the group's key beside one corrupt party, with no start seen, since the digest of a head has no key ([measured](../code/experiments/attacks-stateless/tests/identity_complaints.rs)).

*Blank keys.* Anyone signs under a key whose $`\mathbf{t}_1`$ was left blank or erased, since $`2^{13}\mathbf{t}_1`$ then has entries 0 or $`-1`$ modulo $`q`$. With the test dropped, a hello in the name of such a place gave the group's key beside one corrupt party, for fills of 0 and of 255 ([measured](../code/experiments/attacks-stateless/variants/identity-blank.toml)). In Theorem G1 such a place is the corrupt one, so the test guards against slips and moves no bound. It refuses an honest key with negligible chance ([definitions](definitions.md#blank-keys)), and weak keys of other forms pass it. The key of a named coordinator is not tested and bears on progress alone.

*Other uses of the key.* One signature on 64 bytes that an asker chose gave the group's key beside one corrupt party after key generation had ended, under a context that the asker picked and on a $`\mu`$ from outside. Under a fixed context of another program it was refused ([measured](../code/experiments/attacks-stateless/tests/identity_uses.rs)). Duty 8 bars the first two.

A coordinator signs under the number 4, and its *name* is $`H(\mathit{key}, 64)`$ of FIPS 204. The KEM is ML-KEM-1024: a key comes from a seed of 64 bytes ($`d`$, then $`z`$, of FIPS 203) by KeyGen_internal, a ciphertext from 32 bytes of coins by Encaps_internal, and the shared key of a ciphertext by Decaps_internal under the key of that seed.

Values with a 0 on top belong to key generation: the seeds $`k^0_l`$ and pair keys $`K^0_{i,j}`$, from which the signer's $`k_l`$ and $`K_{i,j}`$ follow.

**Duties of the callers.** Each caller of an honest party meets the duties below. [Theorem G1](../proofs/stateless-engine.md#the-setting-of-key-generation) holds for this code under duties 3, 5, 7 and 8 as its Table G1 reads them, for a key that two final signatures show. Duty 6 asks for three, and the third serves progress. A breach of duty 1, 2 or 4, or a second process on a disk, raises its counts $`c`$ and $`N_G`$. Duties 1 to 4 hold these counts to 4 and to the number of purposes, while no disk is cloned or set back unreported (Lemma G5). The names of coordinators serve progress alone. Progress (14.9) needs these duties too.

1. It approves the purpose, and no purpose serves twice. It names each coordinator that the callers appoint (`Party::name_coordinator`, which refuses (Key) a key of another length than 1952 bytes or a 65th name), and names them again after a loss.
2. After each call, a refused one too and those that start, name or restore, it writes the disk's bytes (14.7) in one atomic and durable step before any reply, refusal or outcome leaves, unless they equal those of the last completed write. If a write does not complete, it sends nothing, drops the party and restores it from the last write.
3. One process runs on a disk, and takes one call at a time.
4. After a restart it calls `Party::restore` on the last write. A disk that is refused, or that may be older than the last write (a backup), goes to `Party::after_loss`. If the head is lost too, or the backup is of an earlier draw, it calls `Party::redraw` with a draw number above all earlier ones. It keeps the purpose, the last draw number and a note of each loss in a record apart from the disk, and writes the note before a backup takes the place of the last write. It makes this record, with no draw number, in the act that approves the purpose, and no start makes it. The record ends with a digest, has no other writer and is never restored. Each write of it is one atomic and durable step, and what it guards waits until it is complete. If a read of it fails its digest or finds no record, the caller stops the party until a read passes or a person has looked, and calls none of `Party::new`, `restore`, `after_loss` and `redraw`. A signer on stored keys may go on. Read as empty, the record would let the caller erase a disk with a final state and start unbanned at draw 0, which costs a repair and can open a second list. So unless the person knows that no reply, refusal or outcome has left, a new record holds a note as for a backup and the last draw number. If this number is not known, it holds $`D - 1`$, and the disk in place goes to `Party::after_loss`. The caller clears the note once the write after `Party::after_loss` or `Party::redraw` is complete, and not before. While a note that was written for a backup stands, the disk in place counts as a backup, also at a restart. It raises the draw number before it calls `Party::redraw`. It calls `Party::new` only on a record that passes its digest and holds no draw number, and so only while no reply, refusal or outcome has left under the purpose, and first erases each disk and backup of an earlier such call, a refused one too. Once the write of this call is complete it reads no earlier write: it takes no backup before it has stored the number 0. So it stores the number 0 after the first write and before the first reply, refusal or outcome, and from then on a missing disk with no backup counts as a lost head. A refusal (Key) does not name its cause. If `Disk::head` reads the head and `after_loss` refuses it, then the purpose, the party, the version or the identity secret is wrong, so the caller mends its inputs and does not draw anew on this ground. The last write then goes to `restore` again, and a backup to `after_loss`, or to `redraw` if it is of an earlier draw.
5. After each call it reads `Party::stored`. If the keys changed, it drops its signer and builds a new one on them, in one step with the write. While it gives none, as after a loss, the old signer may stay, since it holds its keys by value. Dealt keys under the same $`\mathsf{kd}`$ are false, since a dealing forms it under another label, so the caller first removes them with their list of approvals (Algorithm 8). For progress it reports to the coordinators of signing once the new signer serves, and not while the old one stays (section 11).
6. It puts the public key to use only once $`2f + 1`$ final signatures show it (14.8).
7. It keeps the identity secret, the stored keys, each write of the disk and each backup secret and out of reach of other writers, and erases a write once a later one is complete. Once a reply, refusal or outcome has left, a refused disk is kept aside until the party has stored keys again, since a wrong input at all parties would otherwise erase the key. The head of an old disk opens all bytes of its party, also after a new draw, since peers serve any valid hello: beside one corrupt party, the old head gave the group's key by a replay of the old hello, and also from the recorded deals with no replay ([measured](../code/experiments/attacks-stateless/tests/identity_complaints.rs)).
8. It uses the identity secret only for purpose seeds, for the signatures that the steps of a party or a coordinator of this section make (in any purpose, and under the number 4), for votes of a beacon under their own context, and for the use below. It never signs under this key on a kind and body that an asker gives, in a context that an asker picks, on a $`\mu`$ from outside, or by ML-DSA.Sign_internal on bytes from outside. One such signature on 64 chosen bytes is a hello, which peers serve also after the end and with no word of a caller, so beside one corrupt party it gives the group's key. Another use is allowed under a fixed context apart from those of key generation and of votes, if it makes each signature as above: by pure ML-DSA with zero $`\mathit{rnd}`$, from the seed, twice, and verified, since one fault under any context can show the key. [The proof](../proofs/stateless-engine.md#from-the-run-to-hidden-keys) covers such a use.

The caller of a coordinator writes the coordinator's disk in the same way, after each call of `requests` and before the requests leave. It restarts the coordinator on its last write: an older disk under the same key passes, and anyone can form the digest, so whoever can write this disk counts as corrupting the coordinator. It gives each start 32 fresh secret bytes for its stamps (14.9, rule 1), has authentic links to the parties, calls `deliveries` in the status Deliver alone, files the outcome of a delivery under the digest that the party sent with it (14.3), and lets a round last until honest answers are in (14.9). The links may repeat messages, so the caller waits on a party while `Coordinator::awaits` holds, until its timer runs out: an answer that names another message does not end the wait, nor does a refusal of a request, which names none. It reports a timeout on a delivery as a refusal (Link) under the delivery's digest. A reply names its request, with the stamp, and its party, since a host can swap the links of two parties, and two replies to Prove that were taken in each other's place would name both honest parties ([measured](../code/nunatak-stateless/tests/keygen_senders.rs)). The name guards against a slip in filing and against a repeat, and not against a forger, since whoever reads the request can form it; so the caller still takes a reply only from the link of its party. It gives a coordinator that takes over or restarts the keys of all named coordinators, and it repairs each party that the coordinator names for repair or whose caller reports a loss or a new draw. Anyone may send a party any request at any time: a party authenticates no requester. So for progress the caller of a party serves known coordinators alone, at a bounded rate.

### 14.2 Oracle calls

**Table 14. The calls of key generation** ($`\kappa_i`$: the first 32 bytes of $`\mathsf{G}'(\text{"own"}, \sigma_i)`$; $`[n] = \mathsf{le}_{32}(n)`$; $`[v]`$ for a vector $`v`$ of $`n`$ values is $`[n] \Vert [v_0] \Vert \dots \Vert [v_{n-1}]`$; byte forms are those of Table 15)

| Function, purpose | Key | Input | Gives |
|-|-|-|-|
| G', "purpose" | | $`\mathsf{str}_8(\text{task}) \Vert [4] \Vert [1] \Vert \mathsf{str}_8(\mathit{id}_0) \Vert \dots \Vert \mathsf{str}_8(\mathit{id}_3)`$, under the purpose's version | $`\pi`$ |
| G', "purpose-seed" | | $`\mathsf{str}_8(\text{identity secret}) \Vert \pi \Vert [d] \Vert`$ 32 fresh bytes | $`\sigma_i`$ |
| G', "own" | | $`\sigma_i`$ | $`\kappa_i`$ |
| F, "kem" | $`\kappa_j`$ | $`[i] \Vert [d_j]`$ | 64 bytes: the seed of $`\mathsf{ek}_{j,i}`$ |
| Key, "contribution" | $`\kappa_i`$ | $`[l]`$ | $`b_{i,l}`$ |
| Key, "part" | $`\kappa_i`$ | $`[j]`$ | $`p_{i,j}`$ |
| Key, "coins" | $`\kappa_i`$ | $`\pi \Vert [i] \Vert [j] \Vert \mathit{hk}`$ | coins of an item from $`i`$ to $`j`$ |
| Key, "cookie" | $`\kappa_i`$ | $`\mathsf{kd}`$ | $`C_i`$ |
| G', "kem-key" | | $`\mathsf{ek}`$ | $`\mathit{hk}`$ |
| G', "signed" | | 14.1 | what a signature covers |
| G', "hello" | | the body that a hello signs | the count of hellos served |
| G', "table-entry" | | $`\pi \Vert [i] \Vert [l] \Vert b_{i,l}`$ | $`T_{i,l}`$ |
| G', "table" | | $`\pi \Vert [i]`$, then $`T_{i,l}`$ for each $`l \ne i`$ in increasing $`l`$ | $`\tau_i`$ |
| G', "item" | | $`[j] \Vert \mathit{hk} \Vert \mathit{ct} \Vert \mathsf{str}_8(\text{masked bytes})`$ | the hash of an item |
| F, "deal" | shared key | $`\pi \Vert [i] \Vert [j] \Vert \mathit{hk} \Vert \tau_i`$ | the pad of a deal |
| F, "forward" | shared key | $`\pi \Vert [i] \Vert [j] \Vert \mathit{hk} \Vert \Lambda`$ | the pad of a forward |
| G', "list" | | $`\pi \Vert [n]`$, then $`([i] \Vert \tau_i)`$ for each of the $`n`$ dealers in order | $`\Lambda`$ |
| G', "kd0" | | $`\pi \Vert \Lambda`$ | $`\mathsf{kd}_0`$ |
| G', "set-seed" | | $`\mathsf{kd}_0 \Vert [l]`$, then $`([i] \Vert b_{i,l})`$ for each listed $`i \ne l`$ in order | $`k^0_l`$: the first 32 bytes |
| G', "pair-key" | | $`\mathsf{kd}_0 \Vert p_{i,j} \Vert p_{j,i}`$ for $`i \lt j`$ | $`K^0_{i,j}`$: the first 32 bytes |
| G', "key-start" | | $`\mathsf{kd}_0 \Vert [0]`$, the index | $`U_0`$ |
| G', "key-view" | | $`U_r \Vert [o_{r+1}]`$, with $`o_4 = \mathbf{t}`$ | $`U_{r+1}`$ |
| F, "rand" | $`k^0_l`$ | $`\mathsf{str}_8(\mathit{name}) \Vert \mathit{view} \Vert [e]`$, the *label* $`(\mathit{name}, \mathit{view}, e)`$ | a stream, read by BelowQ |
| G', "check" | | $`U_2 \Vert`$ windows | $`\mathit{ctx}`$ |
| G', "proof-start" | | $`\mathit{ctx} \Vert [h] \Vert \nu_h`$ | the first link of a chain |
| G', "proof-level" | | a link $`\Vert`$ two elements of a proof | the next link |
| Coin | | $`\mathit{ctx}`$, or a link after the first | $`\gamma`$ or a challenge, by 16 BelowQ |
| G', "proof" | | $`\mathit{ctx} \Vert [h] \Vert`$ proof | the view of a "vanish" label |
| G', "proofs" | | $`\mathit{ctx}`$, then $`([h] \Vert \mathsf{str}_8(\text{proof of } h))`$ for each prover in order | $`\mathit{dp}`$ |
| G', "values" | | $`[v]`$ | $`\mathit{dv}(v)`$ |
| MAC, "proof" | $`K^0_{h,j}`$ | $`\mathit{ctx} \Vert [h] \Vert [j] \Vert \mathsf{str}_8(\text{proof})`$ | from $`h`$ to $`j`$ |
| MAC, "ends" | $`K^0_{i,j}`$ | $`\mathit{ctx} \Vert \mathit{dp} \Vert [i] \Vert [j] \Vert \mathit{dv}(\text{ends})`$ | from $`i`$ to $`j`$ |
| MAC, "open" | $`K^0_{i,j}`$ | $`\mathsf{kd}_0 \Vert [s] \Vert U_{s-1} \Vert [i] \Vert [j] \Vert \mathit{dv}(v)`$, $`s = 3`$ (cubes) or 4 ($`\mathbf{t}`$) | from $`i`$ to $`j`$ |
| G', "kd" | | $`\mathsf{kd}_0 \Vert U_4`$ | $`\mathsf{kd}`$ |
| G', "public-key" | | $`\rho \Vert [\mathbf{t}]`$ | $`\mathit{hp}`$ |
| Key, "signing-seed" | $`k^0_l`$ | $`\mathsf{kd}`$ | $`k_l`$ |
| Key, "signing-pair" | $`K^0_{i,j}`$ | $`\mathsf{kd}`$ | $`K_{i,j}`$ |
| G', "key-tags" | | $`\mathsf{kd} \Vert [P] \Vert [W] \Vert`$ the 76,032 bytes of a set | the hash of a set |
| F, "key-tags" | $`K_{g,P}`$ | $`\mathsf{kd} \Vert [\mathit{kind}] \Vert [g] \Vert [P] \Vert [W] \Vert [p]`$ | the pad of block $`p`$ |
| MAC, "key-tags" | $`K_{g,P}`$ | $`\mathsf{kd} \Vert [\mathit{kind}] \Vert [g] \Vert [P] \Vert [W] \Vert \mathsf{str}_8(\text{masked bytes})`$ | from $`g`$ to $`P`$ |
| Key, "keygen-stamp" | the coordinator's fresh bytes | $`\pi \Vert \mathsf{le}_{64}(n)`$ | the stamp of its message number $`n`$ |
| G', "keygen-answers" | | $`\pi \Vert [i] \Vert \mathsf{str}_8(\text{a request or delivery to } i \text{, with its stamp})`$ | the digest that an answer of $`i`$ names |
| G', "disk-head", "disk" | | the bytes before the digest, under the stored version | digests of a party's disk |
| G', "coordinator-disk" | | $`\mathsf{str}_8(\text{its identity key})`$, then the bytes before the digest | the digest of a coordinator's disk |

The name of a pair key is the call "pair-name" of Table 6, and lasting keys are its call "tag-key" on $`k_P`$. Signatures cover these bodies: "hello", the byte $`d`$ and the three keys; "deal", $`[d] \Vert \tau_i \Vert`$ the hashes of the items; "forward", $`\Lambda \Vert`$ the hash of the item; "accept" and "commit", $`\Lambda`$; "proof", $`\mathit{ctx} \Vert \mathsf{str}_8(\text{proof})`$; "final", $`\mathsf{kd} \Vert \mathit{hp}`$; "certificate", the coordinator's name $`\Vert \Lambda`$.

### 14.3 Byte forms

**Table 15. Fields** (a party's number is a byte below 4, a draw number is any byte, a count or a flag is a byte, a flag is 0 or 1, and a reader refuses (Malformed) anything else)

| Field | Layout |
|-|-|
| values | $`[n]`$ with $`n \le 2^{14}`$, then $`n`$ values below $`q`$ in 3 bytes each, least byte first |
| element of $`\mathbb{K}`$ | 16 values below $`q`$ in 3 bytes each, lowest coefficient first |
| signatures | a count of at most 4, then for each the signer and 3309 bytes |
| MACs | 32 bytes for each of the four places, zeros where there is none; in a reply place $`j`$ holds the MAC for $`j`$, and in a request place $`i`$ the MAC from $`i`$ |
| hello | $`j`$, $`d`$, the keys $`\mathsf{ek}_{j,i}`$ for $`i \ne j`$ in increasing $`i`$ (1568 bytes each), the signature |
| item | $`j`$, $`\mathit{hk}`$, $`\mathit{ct}`$ (1568 bytes), $`\mathsf{str}_4`$ of at most 256 masked bytes |
| header | $`i`$, $`d`$, $`T_{i,l}`$ for $`l \ne i`$, a count below 4, that many hashes of items, the signature |
| list | a count of at most 4, then headers |
| forward | the holder, $`\Lambda`$, an item, the signature |
| complaint | the complainer, the accused, 0 and a header or 1 and the signature of a forward, the item, the seed of 64 bytes |
| certificate | signatures (accepts), the coordinator's key (1952 bytes), its signature |
| windows | $`[n]`$ with $`n \le 64`$, then for each the round (a byte, 0 or 1 where it is used), $`[\mathit{lo}] \Vert [\mathit{hi}]`$ with $`\mathit{lo} \lt \mathit{hi}`$, and three distinct parties in any order; a window takes the products $`\mathit{lo}`$ to $`\mathit{hi} - 1`$ of its round, numbered from 0 |
| points | a count of at most 64, then values for each window that holds the sender, in order |
| proof | $`\nu`$, a count of at most 50, that many elements |
| given | $`g`$, $`P`$, $`W`$, the kind (1 a set, 0 a hash), $`\mathsf{str}_4`$ of at most $`2^{17}`$ bytes: the masked bytes with their MAC |

The body of a deal from $`i`$ to $`j`$ is $`b_{i,l}`$ for $`l \notin \lbrace i, j \rbrace`$ in increasing $`l`$, then $`p_{i,j}`$ (96 bytes). The body of a forward from $`h`$ to $`j`$ is, for each $`l \notin \lbrace h, j \rbrace`$ in increasing $`l`$, and each listed dealer $`i \ne l`$ in order, $`b_{i,l}`$. A party *needs* $`b_{i,l}`$ for each listed $`i`$ in order and each $`l \notin \lbrace i, \text{itself} \rbrace`$ in increasing $`l`$.

A hello is *valid* if $`d \lt D`$, each key passes the check of FIPS 203 (section 7.2) and is not [blank](definitions.md#blank-keys), that is, no aligned block of 32 coefficients of its $`\hat{\mathbf{t}}`$ is zero, and the signature holds. A header is valid if $`d \lt D`$ and the signature holds. A list is valid if it has 2 to 4 valid headers in increasing order of dealer. A certificate *holds* on $`\Lambda`$ if its accepts name distinct parties, three of them hold, the hash of its key is a name that the callers gave, and the signature holds under that key. Windows of a round *fit* if each is of that round, ends within the 5635 values and starts no lower than the one before it ends. Wherever $`n`$ signatures are asked for, they name distinct parties and at least $`n`$ hold.

**Table 16. Requests** (the first byte is the kind; a decoder refuses (Malformed) unless it reads every byte)

| Kind | Request | Fields |
|-|-|-|
| 0 | Start | none |
| 1 | Hellos | a count of at most 4, hellos |
| 2 | List | list; a count of at most 6, each a header and an item; a count of at most 4, forwards; windows |
| 3 | Forward | list, hello |
| 4 | Commit | a flag and, if 1, a certificate; values $`o_1`$; windows |
| 5 | Prove | values $`o_2`$; windows |
| 6 | Ends | a count of at most 4, each a prover, a proof, a MAC, a flag and, if 1, a signature; the MAC beside the receiver's own proof is not read |
| 7 | SignProof | none |
| 8 | Cubes | signatures (commits); a count of at most 4, each a party, values and a MAC |
| 9, 10 | Key, Final | a party, values, MACs |
| 11 | Tags | $`P`$, $`W`$ |
| 12 | Repair | the fields of List, with $`n = 0`$ in its windows; the count 4 and four vectors of values; signatures (finals); signatures (commits) |
| 13 | PairWith | header, item |
| 14 | Marks | none |
| 15 | At | a view (64 bytes), then a request of a kind below 15 |
| 16 | Whole | a count $`n`$ from 2 to 7, then $`n`$ requests as $`\mathsf{str}_4`$ of at most $`2^{18}`$ bytes, of the kinds 2, 4, 5, 6, 8, 9, 10 in this order; the last may be of kind 3 if $`n = 2`$, and of kind 7 if $`n = 4`$ |

**Table 17. Replies** (the digest of party and request, then the kind)

| Kind | Reply | Fields |
|-|-|-|
| 0, 1 | Hello; Deal | a hello; a header, a count below 4, items |
| 2 | Accept | signature, points |
| 3, 4, 5 | Complaint; Missing; Forward | a complaint; a count of at most 12, pairs $`(i, l)`$ in the order of needed bytes; a forward |
| 6 | Commit | a flag and, if 1, a signature; points |
| 7 | Proof | proof, MACs |
| 8, 9 | Complain; ProofSig | a count of at most 4, provers; a signature |
| 10, 11 | Ends; Vector | values, MACs |
| 12, 13 | Final; Given | a signature, a count of at most 12, given sets or hashes; one given set |
| 14 | Marks | three flags, each followed if 1 by its fields: list and certificate; list and commits; list, the count 4, four vectors of values and final signatures |

The last *delivery* is final signatures, a count of at most 12 with given sets or hashes, and a flag *last*. It has no kind, so the caller's transport tells it from a request. The transport also carries its outcome, with the digest of party and delivery (`Party::finish_named`), and each refusal as a reason of Table 1.

A request or a delivery may stand behind the byte 17 and a *stamp* of 32 bytes. A party takes off one such front, if it is there, and reads the rest by Table 16 or as a delivery. It reads nothing in the stamp, but the digest that it names covers all bytes.

### 14.4 Part A at a party

**Items.** To *encrypt* a body from $`i`$ to $`j`$ under $`\mathsf{ek} = \mathsf{ek}_{j,i}`$, party $`i`$ encapsulates to $`\mathsf{ek}`$ with its coins for $`(j, \mathit{hk})`$ and XORs the body with the pad of its kind under the shared key. Party $`j`$ *opens* an item from $`i`$ only if $`i \ne j`$, the item names $`j`$ and the hash of its present key $`\mathsf{ek}_{j,i}`$, and $`i`$ signed it: a valid header of $`i`$ names its hash, or the forward names the list at hand and its signature holds. It ignores any other item. To open an item, $`j`$ decapsulates and XORs the same pad.

**Algorithm 24 (gather)** (`seeds::gather`), at party $`j`$ on a valid list, with items, forwards and earlier bytes.

~~~text
 1. If j is listed, hold each own b_{j,l} whose entry equals the listed T_{j,l}.
 2. Hold each earlier byte that j needs and whose entry equals its listed one.
 3. For each deal that opens: if its header has the listed table of its dealer, the body must have
    96 bytes and each contribution must meet its entry; then hold them and note the part, else the
    item is false. Under another table, note the part if the body has 96 bytes.
 4. For each forward that opens: the body must have its length and each contribution must meet its
    listed entry; then hold them, else the item is false.
 5. Give what is held, the parts noted (of each peer the first of the highest draw), a complaint
    on the first false item (deals before forwards) with the seed of ek_{j,i}, and what is lacking.
~~~

To *keep* this result, the party writes each noted part of a peer of whom it holds none, or one of a lower draw, and forms all its pair keys and names again. It then replies Complaint if an item was false, or Missing if it lacks a byte. A pair key exists only if the peer's part is held. Under a key that it lacks a party makes no MAC and counts none.

A complaint *proves* the accused $`i`$ false on a valid list, beside a valid hello of the complainer $`j \ne i`$, if the seed gives $`\mathsf{ek}_{j,i}`$ of that hello, the item names $`j`$ and this key's hash, $`i`$ signed it as a deal under the listed table or as a forward on $`\Lambda`$, and its body fails step 3 or 4 (`seeds::judge`). Otherwise it proves nothing, about either party.

A party is *bound* to the list of its commits on disk. It is *banned* if it noted a loss or $`d \gt 0`$, and it has no final state. It *serves* a hello if it served one of that peer with the same body before, or fewer than $`D`$ hellos of that peer since it started.

**Algorithm 25 (part A)** (`Party::deal`, `accept`, `forward`, `marks`).

~~~text
Start:    reply the hello of (j, d).
Hellos:   refuse (Order) if two hellos have one sender. For each valid hello of a peer that the
          party serves, in increasing order of peer, encrypt the body of a deal. Reply the header
          and the items.
List:     refuse unless the list is valid (Order) and the windows of round 0 fit (Malformed). If
          bound to another list: reply Marks. Gather, with the bytes of the mark and of the
          commits. If nothing is false or lacking and the party is banned: refuse (Order). Keep.
          Unless its view is on Lambda, drop the view and start one: kd_0, the seeds k0_l, U_0
          and the shares of round 0. Reply Sig("accept", Lambda) and the points of its windows.
Forward:  refuse (Order) unless list and hello are valid. If bound to another list: reply Marks.
          Gather with no item, from the mark, the commits and the view. Refuse (Order) if a byte
          is lacking, the hello is its own, or it does not serve the hello. Encrypt the body of a
          forward, and reply it with its signature.
Marks:    reply the mark and the commits, without their bytes (Table 17), and the final state's
          list, replies and final signatures.
~~~

### 14.5 The engine

$`\mathbb{K} = \mathbb{F}_q[Z]/(Z^{16} - 10)`$. Put $`\phi_l(x) = (x_l - x)/x_l`$. Party $`j`$'s share of $`n`$ values of $`\mathsf{Rand}(\mathit{label})`$ is $`\sum_{l \ne j} \phi_l(x_j)\,S_l`$, where $`S_l`$ is $`n`$ values of the stream of $`k^0_l`$ under the label. Sixteen values in a row give an element of $`\mathbb{K}`$. A round of products has shares $`x`$, $`y`$, a mask $`m`$ and a zero $`z`$ of 5635 values each, and party $`h`$'s *point* of product $`s`$ is $`x_s y_s - m_s + x_h z_s`$. The value at 0 through the points of a window's three parties is the reply $`o_s`$. Windows *cover* if they take each product of round 0 and then of round 1 once, in order. The *provers* are the parties in some window, in increasing order.

**Algorithm 26 (the check)** (`engine::prove`, `ends`, `check`). Products are numbered $`s = 1, 2, \dots`$ along the windows, and $`L_{h,W}`$ is the Lagrange weight at 0 of $`x_h`$ among the points of $`W`$.

~~~text
Claims of prover h at party j: for each product s in a window W that holds h, in order, append
  gamma^s L x_s to X and y_s to Y, and add gamma^s L (x_h z_s - m_s) to lin, all on j's shares.
  c is the least number >= 1 with 2^c >= len(X); pad X and Y with zeros to 2^c.
  M_0 to M_{2c+3} are j's shares of Rand("proof", ctx, h). Fold(r): X_i <- X_i + r (X_{i+n} - X_i)
  for i below n = len(X) / 2, and so for Y. Quad(g0, g1, g2; r) is the value at r of the
  polynomial of degree 2 with these values at 0, 1 and 2.
Prove (j = h): nu <- lin + sum X_i Y_i. For k = 0 to c - 1: put A = sum_{i<n} X_i Y_i and
  B = sum_{i<n} (2 X_{i+n} - X_i)(2 Y_{i+n} - Y_i); publish P_2k = A - M_2k and
  P_{2k+1} = B - M_{2k+1}; take the next link and its challenge r_k; Fold(r_k). With
  a = M_{2c+2} and b = M_{2c+3}, publish P_2c = a b - M_2c and
  P_{2c+1} = (2 X_0 - a)(2 Y_0 - b) - M_{2c+1}. The next link, on these two, gives r_c.
Ends of h at j: refuse (Proof) unless the proof has 2c + 2 elements and r_c is not 1.
  S <- nu - lin. For k = 0 to c - 1: g <- M_2k + P_2k;
  S <- Quad(g, S - g, M_{2k+1} + P_{2k+1}; r_k); Fold(r_k).
  F <- a + r_c (X_0 - a); G <- b + r_c (Y_0 - b); S <- Quad(M_2c + P_2c, S, M_{2c+1} + P_{2c+1}; r_c).
  Add to (F, G, S) the 48 values phi_h(x_j) times the stream of k0_h under the label
  ("vanish", G'("proof", ...), h), or nothing if j = h.
Check at j: the windows cover, there is one proof for each prover, one line meets at least three
  of the vectors of ends that j holds, its own among them, on that line F G = S at x_h for each
  prover h, and the sum of all nu_h is the sum of gamma^s o_s. Else refuse (Proof).
~~~

**A robust opening** at $`j`$ takes the line through its own vector and that of one other party of the same length (else Malformed), and gives its value at 0 if the MACs "open" of two other parties hold on the line's values at their points (else Tag).

### 14.6 Part B at a party

Round 0 has $`x = y = a = \mathsf{Rand}(\text{"trit"}, U_0, 0)`$, $`m = \mathsf{Rand}(\text{"square-mask"}, U_0, 0)`$ and $`z = \mathsf{Rand}(\text{"square-zero"}, U_0, 0)`$. Round 1 has $`x = m + o_1`$ with the $`m`$ of round 0, $`y = a`$, the mask $`m' = \mathsf{Rand}(\text{"cube-mask"}, U_1, 0)`$ and $`z = \mathsf{Rand}(\text{"cube-zero"}, U_1, 0)`$. Each step of Algorithm 27 but Whole, whose steps of this part test this, refuses (Order) if the party has no view, or is bound to another list than that of its view. To *forget* is to drop the proof, the proofs, the ends, the two vectors that the party gave (Cubes and Key), and $`o_3`$ with its factors.

**Algorithm 27 (part B)** (`Party::commit`, `prove`, `ends`, `cubes`, `open_key`, `finals`).

~~~text
Commit:    refuse (Order) if banned, or if a certificate is shown that does not hold on Lambda;
           refuse (Malformed) unless o1 has 5635 values and the windows of round 1 fit. If a
           certificate is shown and no mark is on disk, write the mark: list, bytes, certificate.
           On a first or other o1: form U_1 and round 1, and forget. Reply the points, with
           Sig("commit", Lambda) if and only if the mark is on Lambda.
Prove:     refuse (Order) unless o2 has 5635 values, the windows cover and round 1 is formed. On
           another o2, forget. Form U_2, ctx, gamma and the proof, and drop earlier proofs and
           ends. Reply the proof with its MACs.
Ends:      refuse (Order) unless the party has proved, the provers are those of the windows, and
           the proof under its name is its own. If neither the MAC nor a signature of some other
           prover holds, reply Complain with these provers. Else reply its ends for all provers in
           order (48 values each) with MACs.
SignProof: refuse (Order) with no proof; else reply Sig("proof", ...).
Cubes:     refuse (Order) unless Q commits of Lambda hold and the party has given ends. Run the
           check on its own ends and those whose MAC holds (of one party the last). Write the
           commits with list and bytes, unless commits are on disk. Reply m' + o2, then 20 values
           of Rand("rho", U_0, 0), with MACs of step 3.
Key:       refuse (Order) unless it gave that vector. Open o3 robustly. Take the factors and rho
           (below). Form U_3, and reply its share of t = A s1 + s2 with MACs of step 4.
Final:     refuse (Order) unless it gave that share. Open t robustly, and end on (o1, o2, o3, t).
At:        refuse (Order) unless the view named is the party's U_0 (Commit), U_1 (Prove), ctx
           (Ends, SignProof, Cubes), U_2 (Key) or U_3 (Final), and (Malformed) for another kind.
           Then take the request.
Whole:     take the requests in order, as if each had come alone. Stop at a refusal, or at a reply
           other than Accept, Commit, Proof, Ends or Vector, and give it; else give the last reply.
~~~

**Factors.** The first 5635 values of $`o_3`$ are the cubes and the last 20 are $`v_0, \dots, v_{19}`$, with $`\rho = \sum_i v_i q^i \bmod 2^{256}`$ in 32 bytes, least byte first. The first 5632 nonzero cubes $`c`$ give the trits, in order; the party refuses (Claim) if there are fewer, or if one has $`c^{(q-1)/3} \ne 1`$. With $`u = c^{1862315}`$, the trit at place $`s`$ is $`\alpha a_s + \beta a_s^2`$ for $`\alpha = 1/(1898495\,u)`$ and $`\beta = -1/(1898495\,u^2)`$, and value $`n \lt 2816`$ of $`\mathbf{s}`$ is 3 times trit $`n`$ plus trit $`2816 + n`$. A share of $`\mathbf{s}`$ takes the shares of $`a`$ and of $`m + o_1`$ for $`a`$ and $`a^2`$. Piece $`l`$ takes the streams of $`k^0_l`$ under the labels of $`a`$ and of $`m`$, with $`o_1`$ added to the second for $`l = 0`$. Key refuses (Key) if ExpandA fails on $`\rho`$. No other step makes this test, since the first honest final signer has passed it; on a $`\rho`$ that fails it, `Party::stored` gives no keys, even once the end is noted.

**To end** on four replies, a party derives $`\mathsf{kd}`$, $`\mathit{hp}`$, $`(\mathsf{pk}, \mathbf{t}_0)`$ by Power2Round and pkEncode, its pieces, $`k_l`$, $`K_{i,j}`$, names and $`C_i`$. It refuses (Order) if it holds a final state with another $`\mathsf{kd}`$. If it holds none, it writes one with the replies and its own $`\mathsf{Sig}(\text{"final"}, \mathsf{kd} \Vert \mathit{hp})`$. It replies Final with this signature and, for each peer $`P`$ whose pair key it holds and each $`W`$ outside the two, in increasing $`P`$ and $`W`$, the set of key tags for $`(P, W)`$ or its hash. It gives the set if it is the lower giver and $`P \lt W`$, or the higher giver and $`P \gt W`$. A set is the 2816 tags of section 4.1, in 11 blocks $`p = 0, \dots, 10`$ of 6912 bytes, one for each polynomial, with a pad each; a hash is one block of 64 bytes, with $`p = 0`$. The MAC follows the masked bytes.

**Algorithm 28 (the end, repair and pairing)** (`Party::finish`, `repair`, `pair_with`, `tags_in_full`).

~~~text
Delivery: refuse (Order) with no final state. Write each final signature of a new signer that
          holds. Pass over sets and hashes whose P is another party. For each W and giver g with
          no set: write a set from g whose length and MAC hold and whose values lie below q.
          After all sets, for each W and g that still has no set:
          for a hash from g whose MAC holds and that equals the hash of the other giver's set,
          write that set for g too. Refuse (Order) unless three
          final signatures are written, its own among them. Refuse (Tag) if a set is absent and
          last is 0. Note the end: from then on the party has stored keys (Table 7, R_k = R).
Repair:   refuse unless the list is valid (Order) and the replies have 5635, 5635, 5655 and 1536
          values (Malformed). If bound to another list: reply Marks. Refuse (Order) unless Q
          commits hold on Lambda and two final signatures on the kd and hp of these replies.
          Gather, with the bytes of the mark and of the commits, and keep. Take the factors, which
          refuse (Claim) before any commit is written. Write the commits unless commits are on
          disk, end on the replies, and write each shown final signature of a new signer that holds.
PairWith: refuse (Order) with no final state, or unless the item opens to 96 bytes. Write its part
          as keep does. Reply Final with the sets for the dealer as P, for both W.
Tags:     refuse (Order) with no final state or unless P, W and the party are distinct, and (Key)
          with no pair key for P. Reply the set for (P, W).
~~~

### 14.7 The disk and a restart

**Table 18. The disk of party** $`i`$ (`Disk::encode`; bytes of a list are the needed contributions in order, 32 bytes each)

| Part | Fields |
|-|-|
| head (199 bytes) | $`[R]`$, $`\pi`$, $`i`$, $`d`$, the note of a loss (a flag), $`\sigma_i`$, then G'("disk-head") of these 135 bytes |
| names | a count of at most 64, names of coordinators in the order named, each once |
| parts | for each $`j \ne i`$ a flag and, if 1, the draw number and $`p_{j,i}`$ |
| mark | a flag and, if 1, list (as in the request that started the view), bytes, certificate |
| commits | a flag and, if 1, list (likewise, or as in Repair), bytes, signatures as shown |
| final state | a flag and, if 1: four vectors of values, with no count; final signatures, its own first and the others as they came; for each $`W \ne i`$ and each giver, lower first, 0, or 1 with the set and its hash, or for the higher giver 2 if both hashes are equal; a flag for the end |
| digest | G'("disk") of all bytes before |

**Algorithm 29 (restore)** (`Party::restore`). Each failure refuses (Key).

~~~text
 1. Both digests hold under the stored version, the bytes have the form of Table 18, d < D, and
    the values of key tags lie below q.
 2. The stored version is R and the purpose's, pi and i are the caller's, and the identity secret
    fits id_i.
 3. Each part has a draw number below D. The lists of mark and commits are valid, and each needed
    byte meets its entry. The mark's certificate holds, and Q commits hold.
 4. A final state stands beside commits. Derive all values from their list and bytes and the
    stored replies. The final signatures name distinct parties, each holds on the derived kd and
    hp, the party's own is among them, there are three if the end is noted, and each set of key
    tags has its stored hash.
~~~

A value that changed at rest is therefore never forwarded, signed or stored anew. The purpose seed, the draw number, the note of a loss, names that no mark reads, parts and sets of key tags rest on the digests alone. The orders of Table 18, and that a name or an equal set stands once, are kept in writing and not tested in reading. `Party::after_loss` reads the head alone, makes the tests of steps 1 and 2 on it, and sets the note of a loss. `Party::redraw` refuses $`d = 0`$ and $`d \ge D`$, and sets the note too.

### 14.8 The published key

$`\mathsf{kd}`$, $`\rho`$, $`\mathbf{t}`$ as values and final signatures, in this order, show the key to a reader who holds the purpose (`Published`, from a party or a coordinator). Its decoder refuses (Malformed) more than 1536 values. The reader tests the purpose as a party does (14.1) and that $`\mathbf{t}`$ has 1536 values below $`q`$, and forms $`\mathit{hp}`$ and $`\mathsf{pk}`$ itself. Two signatures show that the key is true (`proved`), and three that each seed has an honest holder on disk (`ready`).

### 14.9 The coordinator

The coordinator ([keygen/coordinator.rs](../code/nunatak-stateless/src/keygen/coordinator.rs)) works in rounds, by the rules below. Key generation is safe under any coordinator, so these rules bear on progress alone. They differ from the design's rules, for which Theorems 2 and 3 are proved ([proof](../proofs/stateless-progress.md#progress-of-key-generation)). Progress under the rules below is proved, with the crate's choices where the rules leave one open (Theorem T5 and its Table T3, [proof](../proofs/stateless-progress.md#premises-on-key-generation)). The proof covers three honest parties that keep the duties of 14.1 at draw 0 with no loss, one named coordinator that restarts finitely often and resumes after each other Failed, and timely answers from some round on. It excludes four zero cubes and the other events that the theorem names. The end of the run is proved with digests, stamps and counters of unbounded length and with no bound on rounds, so a caller that answers each Failed with a restart is not covered. A takeover after another coordinator's certificate is tested and not proved.

1. *One request.* In each round it sends each party that is not named at most one request. It numbers its requests and deliveries from 0 at each start, by increasing party within a call, and puts each behind the stamp of its number (Table 14). So an old answer names another message, also where the bytes behind the stamp come again, as those of Start and Marks do, and nobody can ask a party ahead under a later stamp. A start refuses (Key) fresh bytes of zeros. Marks (after a takeover or a restart), Start (again after a restart) and a first Hellos come first, and a party for which one of these is due is *held up*. Then, among the party's next step and the services that others wait for, it sends the one that failed least often. On a tie the order is: the step, but for a List while round 0 has no windows; SignProof if a party that is not named complained of it and it has not signed; Hellos while it has not served a kept hello; Forward to each party that has not accepted and lacks bytes, from a holder that has not forwarded to this hello and did not pass it over in its deal; List if it was put off above, or if the party accepted and new items or forwards came for it; Ends, Cubes and Key that are asked again (rule 6), up to the step that it has taken, unless it waits for a signature (for the last two, waits and gets whole requests); Marks. Failures are counted for each kind, Forward by receiver, and only a new list or a restart resets the counts. A party that replies Missing gets its step again when items or forwards come for it. Short of two final signatures, a party's step is the first case that fits. List if the party has not accepted or its points of round 0 are due. None unless $`o_1`$ stands and round 1 has windows. Commit if it has only accepted or its points of round 1 are due. None unless $`o_2`$ stands, or if it gave ends, gets whole requests and waits for a signature. Then, in turn: Prove; Ends, once all proofs are in and it waits for none; Cubes, once the check on the present windows passed and $`Q`$ commits hold; Key; and Final, once three vectors of the opening before fit a line. An opened value *stands* until its round loses its windows, and for good after a passed check. Missing, also in answer to Whole, sets a party back to List. Another $`o_1`$ sets each party back to Commit at most, and new windows or a failed proof set it back to Prove at most. If the items and forwards at hand when a party replies Missing hold all its bytes but those of its own table, it is asked for its hello again, since it may have drawn anew. The run *stands still* if the last round brought nothing new, or nobody could be asked. These count as new: a step above the party's highest one since the last cut of windows, failed proof, other $`o_1`$ or new list; first points; a Complain that is taken; a signature on a proof; ends or a vector that were asked for again (rule 6); the first accept after new items, new forwards or a complaint that proved, or in its place a reply to Whole that is neither Complaint nor Missing and is not weighed last; Missing from a party that was not known to lack bytes; a kept hello, dealing or forward; and a name, a list and a final signature. If nobody can be asked, the windows are first mended as when the run stands still. Replies to Start, Hellos, Forward and SignProof, and Marks, are weighed last. While the run stands still, a party that replied Missing gets its step again, and short of two final signatures a party with no step due is asked for Marks again, and so is, one round in four, a party whose step keeps failing, since it may have written commits or a final state unseen. Short of two final signatures, Marks is also due for all parties in each 16th round, since windows can swing between two parties that fail. The coordinator takes a reply only if it names this party and request, is of a kind asked for (or Marks, except to Tags, PairWith and a Repair after the run), and passes the tests of [the design's Table 1](../proofs/stateless-keygen.md#2-key-generation), but it skips an item of a Deal and a set or hash of a Final that fails and takes the rest, a mark whose certificate fails counts as none, and the final signatures of Marks count, also beside commits that fail, if they are on the present list and a party, or the disk at a restart, has shown $`Q`$ commits of it. A refusal weighs as silence. A party is named only on a complaint that proves it false, a sum that differs from its points, a proof whose ends miss $`FG = S`$ at its prover's point on a line that three vectors of ends fit, or a vector off a line that three vectors fit. Ends that fit no such line name nobody. **It compares replies only on one view.** On one set of windows the first points of a party and the first proof of a prover stand, and another proof weighs as silence. New windows or another $`o_1`$ drop the points, proofs and ends that rest on the old ones, but for an $`o_1`$ that two final signatures show, after which no proof is asked. A move to another list drops all of part B, and is made after the other replies of the round are weighed, but for a move on Marks. A sum is compared only with points that were asked for on the present windows.
2. *Views.* Commit, Prove, Ends, SignProof, Cubes, Key and Final go under At. Once a party has failed one of these or a Forward, each later one goes to it as Whole, with all items and forwards for it, for the rest of the run. A holder that replied Missing gets Forward alone, since it may still hold its bytes in memory. The coordinator keeps the first valid hello of the highest draw of each party. Under this hello it keeps the first forward of each holder on the present list, and at most two items of each dealer: one under the listed table, which no later item replaces, and one of the highest draw under another table. So they fit the counts of Table 16. In each request it leaves out the items of a named dealer that are not under the listed table.
3. *The list* has two dealers that are not named, such that three parties that are not named have an item under the listed table from each listed dealer but themselves. On a complaint that proves the accused false, the coordinator drops the forward of the complaint, or its deal under any table, since a party that is handed a false item replies Complaint in place of its step. It drops nothing else, since a true item of the accused may be the last source of a byte for honest parties. This holds also for an item of the other kind with the same bytes, which the accused can sign where both kinds have 96 bytes. The list falls only after a complaint has proved one of its dealers false, while the coordinator holds fewer than three accepts, no certificate and no $`Q`$ commits that a party showed.
4. *The certificate.* When $`o_1`$ first opens, the coordinator signs a certificate unless it holds one or was shown $`Q`$ commits. If this signature fails its tests, $`o_1`$ stays closed, and the next round tries again. If it keeps failing, as under a secret that changed in memory, the run ends as Failed with no refusal, and only a restart mends it. The certificate holds the accepts of the three lowest parties that accepted. It goes with Commit until the coordinator holds $`Q`$ commits, and Cubes and Repair show the commits of the three lowest signers. The coordinator moves to a list on which a reply shows $`Q`$ commits. After it took over or restarted, and while the present list lacks $`Q`$ commits, it also moves to a list with more marks than the present one (at least two once the present certificate was shown), counting only the first mark of each party that is not named, and takes the certificate of such a mark as its own. So it signs at most once.
5. *Windows* hold all four parties if none missed a List, Commit, Prove, Ends or SignProof, or else the three that missed least, among those that are not named or held up, do not lack bytes, have not left open their next step of the products or the check or a signature for which another waits, and have items for each other. Round 1 is cut alone once $`o_1`$ is open, among parties that also accepted the list and were handed these items, and if no three pass, round 0 is cut anew. With $`k`$ such parties $`a_0 \lt \dots \lt a_{k-1}`$, a round has $`k`$ windows: window $`c`$ has $`\mathit{lo} = \lfloor 5635c/k \rfloor`$, $`\mathit{hi} = \lfloor 5635(c + 1)/k \rfloor`$ and the parties $`a_c`$, $`a_{c+1}`$, $`a_{c+2}`$ in this order, with indices modulo $`k`$. Short of two final signatures, they are cut anew when the run waits for the points or the proof of a member that fails these tests or fell back to an earlier step, or for its signature while the run stands still. It waits for points of round 1 once $`o_1`$ stands. It waits for a proof once both rounds stand, or if the prover is named. Round 0 is cut if it has no windows or such a member, or, after a passed check, if round 1 has one. Else, if $`o_1`$ stands and round 1 has no windows or such a member, round 1 is cut alone. It is cut over parties that accepted the list and were handed each other's items, and if no three pass, round 0 is cut. A cut of round 0 keeps round 1 if all parties of round 1 enter. After a passed check both rounds are cut together, over the parties of round 0, and no points are asked for again. A failed List, Commit, Prove, Ends or SignProof stays open until it passes, until the party enters a cut, until a round opens to other values than before, or until the list changes ([proof](../proofs/stateless-progress.md#the-run-of-key-generation)).
6. *New parts.* A party that was handed a new item gives its ends and vectors again. A vector on a line that three vectors fit is true, so a party that then gives other values is named, and its first vector stays.
7. *The end.* With two final signatures, each other party gets Repair, or Final if three things hold: that is its next step, it gets single steps, and three vectors of $`\mathbf{t}`$ fit a line. With three it delivers. It takes the first outcome that names the last delivery to this party, and no other, and its caller reports a timeout as a refusal (Link) under this name. On a refusal (Tag) it asks once for each set for that party that it does not hold in full, from the givers that signed, are not named and hold the party's part, and marks the next delivery as last. At this refusal it notes anew each giver whose item for the party is still to be asked for or handed on, and each giver of a set not at hand that has not signed or lacks the party's part; a set that is asked for and does not come notes its giver too. A delivery that the party takes and that is not marked as last ends its notes, and a reply to PairWith ends the note on its sender. Sets of a giver are kept or asked for only if the giver was handed the party's item under its kept hello. A newly kept hello drops the key tags given by or to its party, its items under unlisted tables and the record of hellos that it served. `Coordinator::owes_repair` names a party that has not taken its delivery, that has given no final signature since its last repair began, or whose hello is due, and a party for which a peer that signed and is not named is noted or has a part still due in either direction. On any other refusal of a delivery, a refusal (Tag) of one that is marked as last included, it delivers again, three times in all. Final states in Marks count too: two signatures on one $`\mathsf{kd}`$ give the replies, and three end the run with no delivery. The caller then repairs each party that `Coordinator::owes_repair` names, as often as it likes: Start, Hellos, Repair, up to two rounds of forwards if bytes are lacking, PairWith, delivery. A repair begins by dropping all key tags that the party gave. PairWith goes to each other party that signed, is not named and has an item of the repaired party under the table of its last dealing since its hello was kept. The request carries this item. If no party has such an item, the repair ends with no delivery. After PairWith a delivery is due to the repaired party and, if it gave tags, to each party that was asked and was handed its item. A repair that a step cuts short leaves the party owed. Under the premises B1 to B4 of Theorem T5, and outside its event Bad, keys are complete whenever the status is Done and `owes_repair` names no honest party. This stays true with draws and losses after a first Done, once a restart of the coordinator, or `repair` of that party at Done, has followed each. A timely repair with no draw or loss in it completes a party if both other honest parties have final states, with their signatures and no older hello at the coordinator (Theorem T5 (b) to (d), [proof](../proofs/stateless-progress.md#repairs-and-the-notes-on-givers)).
8. *The disk* holds $`[R]`$, $`\pi`$, the kept hellos (a flag each), a flag and, if it holds a certificate or was shown $`Q`$ commits, the list, the certificate (with its flag), all commits that it holds (by increasing signer) and, for each party, a count and the forwards to it. Whatever the flag, for each dealer $`i`$ and then each party $`j`$, $`i = j`$ included, a count follows with that many pairs of header and item, and the digest ends the disk. `Coordinator::restart` tests each value as it was tested when it came, keeps a stored list, asks for marks as `take_over` does, and then asks each party for its hello again, since it may have drawn anew. If it refuses the disk, the callers name another coordinator. The digest reads the coordinator's key, so a restart on another's disk by a slip, after which it could sign a second certificate, is refused. Anyone can form the digest anew, so this guards against no writer of the disk.

After 200 rounds of a run, a delivery or a repair, or if nobody can be asked, the status is Failed. The caller may then `resume`, or restart the coordinator from its disk, which asks for all anew. `resume` keeps the counts of failures, so the rounds still needed grow with an outage. If a cheater makes a party's step fail, a request that failed in $`k`$ rounds waits until the step has failed as often, which takes about $`4k/3`$ rounds, since one round in four goes to Marks (rule 1) ([proof](../proofs/stateless-progress.md#limits-of-progress-under-the-specified-coordinators)).

### 14.10 Differences from the design

1. *Progress needs a timer.* One request is open for each party, one set of windows stands at a time, and a reply to an earlier request is dropped, by stamps from fresh secret bytes (14.9, rule 1); the design stamps its requests too but takes a late reply while its request is open. A repeat or a leak of the code's fresh bytes costs progress alone. The code therefore ends only if, from some time on, honest answers arrive within the caller's round. Under that timer, runs with restarts of parties, repeated and late answers and requests of other senders end ([measured](../code/nunatak-stateless/tests/keygen_progress.rs)). The end is proved under the premises that 14.9 names ([Theorem T5](../proofs/stateless-progress.md#premises-on-key-generation)), within the scope stated there. After a restart the coordinator leaves the list of its own certificate for a list with more marks (rule 4), where the design keeps it until $`Q`$ commits show.

2. A party sends nothing unasked: no report of a restart, and no commits. A failed request makes the coordinator send whole requests, and it asks for marks again while the run stands still. At names the context of the check and not the proofs, so a party that holds other proofs refuses, and then gets the whole request.
3. The index is always 0: four zero cubes (chance $`2^{-46.7}`$) end the run with Claim, and the purpose is lost.
4. A party that lacks both the MAC and the signature of a prover gives no ends and passes no check until the prover signs or the windows change. A party that finds a false item replies Complaint alone and goes on once the coordinator has dropped the item (rule 3), where the design's party goes on with its other items at once. A banned party takes no step of part B. The ban ends with its final state, and it then signs accepts and commits on its bound list again: a repair needs $`Q`$ commits, so this list already has them, and no other one can get them (Lemma G5, [proof](../proofs/stateless-engine.md#from-hidden-keys-to-the-signers)). Finished parties store the replies, so a repair needs no second run.
5. A hello signs its three keys, and each party is shown all three. Draw numbers run from 0 to $`D - 1`$. A certificate carries its signer's key, whose name is $`H(\mathit{key}, 64)`$. So a second preimage of $`H`$, which [Theorem 1 of the design](../proofs/stateless-keygen.md#4-theorems) does not count, would let a member certify another list, which bears on progress alone.
6. The code takes the design's option of derived keys: the signer's seeds and pair keys come from those of key generation under $`\mathsf{kd}`$ (Table 14), and key tags travel under the derived pair keys.
7. The purpose seed is expanded under a key of 32 bytes, $`\kappa_i`$. The code holds one version of the rules, and refuses purposes and disks of another. Identity signatures are those of FIPS 204's deterministic form, whose unforgeability Theorem G1 assumes ([proof](../proofs/stateless-engine.md#the-setting-of-key-generation)), and the seed of a key also enters $`\mathsf{G}'`$ for purpose seeds. Against quantum calls this step takes two terms $`\mathrm{Adv}_\xi`$ for each key and premise (I') (Lemma R2, [proof](../proofs/stateless-four-adaptive-quantum.md#hidden-keys-under-quantum-queries)).
8. All writes lie in one file with two digests. The final state holds the party's own final signature in the place of $`\mathsf{kd}`$, $`\rho`$ and $`\mathbf{t}`$, and a restart tests the values that it rebuilds against it. A party ends only on $`2f + 1`$ final signatures.
9. The coordinator of signing (section 11) neither fetches a set of key tags nor pairs parties. A prover that lacks the dealer's set fails its triple until the coordinator of key generation repairs it, which names it for repair until then (Theorem T5 (b) to (d), [proof](../proofs/stateless-progress.md#repairs-and-the-notes-on-givers)). The signer and the party of key generation are two values, so the drop of a cached session on a new part is the caller's duty 5.

10. The code has no resharing.
11. When nobody cheats, the busiest party sends 306 kB and receives 387 kB in 10 rounds, and stores 597 kB, since the key tags lie both on the disk and in the stored keys.<sup>[measured](../benchmarks/designs/stateless-four.md#bytes-keygen-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated)</sup> The last round is the delivery, which counts as a round since the coordinator reads its outcome (65 bytes with the digest).
