# Nunatak: specification

Nunatak is a threshold signer for ML-DSA-65 shared by three parties. The key is held as three pieces that sum to it modulo $`q`$, and each piece is in the hands of two parties. A batch of preprocessing assigns one party the role of dealer and the other two the roles of first and second signer. All three take part in preparing the batch, and after the message the two signers named by the batch produce signatures that an unmodified FIPS 204 verifier accepts. The sections that follow specify the data, the steps and the checks. The security argument is in [proofs/nunatak.md](../proofs/nunatak.md) and the code in [code/nunatak](../code/nunatak).

Three properties of the scheme affect how it is deployed:

- Its signatures pass verification, but they are distributed differently from signatures made by FIPS 204 signing and can be distinguished from them ([The test](#the-test)).
- Signers hold their records only in memory. Should a signer's seed and clock repeat together, as can happen with a restored snapshot or a cloned machine, a batch's name and its nonces can come up again after the records of their use have been lost, and in that case the key is exposed without any [release](../terms.md#approval), the final message toward a signature ([Rules of use](#rules-of-use) and [Limits](#limits)).
- An imported key is split by whoever owns it, and the import trusts that owner and its links ([Import](#import)).

## 1. Setting

The three parties are numbered 0, 1 and 2. Each *batch* of preprocessing assigns *roles*: a dealer $`D`$, a first signer $`E_1`$ and a second signer $`E_2`$, a permutation of the three. A value is shared as three *pieces* whose sum modulo $`q`$ is that value. The two parties other than $`i`$ hold piece $`i`$, and with it the 32-byte *pair key* $`K_i`$. Under roles $`(D, E_1, E_2)`$, piece $`A`$ is the one that $`E_2`$ lacks (held by $`D`$ and $`E_1`$), piece $`B`$ the one that $`E_1`$ lacks, and piece $`C`$ the one that $`D`$ lacks.

As party numbers, $`A`$ is $`E_2`$, $`B`$ is $`E_1`$ and $`C`$ is $`D`$, so $`K_A`$ is $`K_i`$ for $`i`$ the number of $`E_2`$. Piece $`J`$ of the key is $`\mathbf{s}_J = (\mathbf{s}_{1,J}, \mathbf{s}_{2,J})`$. Each key generation assigns roles of its own (section 7).

An adversary may corrupt one party from the start and may run the network, apart from the links that section 7 requires of the caller. The *coordinator* relays messages between parties: it is $`E_1`$ in a batch and in signing, and any relay in key generation. An *attempt* is one pass of the signing loop on a prepared nonce (section 6). A *copy* is a cloned or reset party, and a *host* is a party together with its caller. $`[P]`$ is 1 if $`P`$ holds and 0 if not.

ML-DSA-65's symbols follow FIPS 204: $`q = 8380417`$, $`(k, \ell) = (6, 5)`$, $`\eta = 4`$, $`\tau = 49`$, $`\beta = 196`$, $`\gamma_1 = 2^{19}`$, $`\gamma_2 = (q-1)/32`$, $`d = 13`$ and $`\omega = 55`$. This file adds $`G = 2\gamma_2 = 523776`$. A vector of $`\ell`$ polynomials has 1280 coefficients and one of $`k`$ polynomials 1536, coefficient $`j`$ of polynomial $`p`$ at place $`256p + j`$.

| Symbol | Value | Meaning |
|-|-|-|
| $`b`$, $`\kappa`$ | 16, 128 | precision of the nonce's rounding, and $`\lceil q/2^b \rceil`$ |
| $`b'`$, $`\kappa'`$ | 14, 512 | the same for the commitment |
| lanes, levels | 16, 5 | of the check (section 5) |

A party that refuses an input *aborts* with one of eight reasons, and each check below names its own. The tests of a share that a party loads or starts on, those of a generation's number and roles, and those among the caller's duties (sections 6 and 7) name none. The reasons are:

| Abort | The input |
|-|-|
| Malformed | has the wrong length or form, a value out of its range or parts that do not agree; is a request to deal under another key's $`\mathsf{tr}`$; or asks a party other than $`E_2`$ for an approval (section 6) |
| Order | belongs to another batch, attempt, key, run, set of roles or step, names what the party does not hold or has forgotten, comes out of turn, or is a call to sign with $`w = 0`$ (section 6) |
| Mac | fails a MAC on a link or between the signers, a signer's tag on a request or an echo (section 7), or is a second end of an exchange (section 4) |
| Tag | fails a tag of the dealer |
| Proof | fails a distributed proof |
| Used | names a batch that has run, a used attempt or a spent nonce; is a plan or a start that names a busy nonce, or a start on a nonce of the batch in work; or leaves $`E_1`$ fewer than $`w`$ attempts to start (section 6) |
| Verify | is a release that fails $`E_1`$'s own test or the division by 8, or gives a signature that does not verify |
| Key | has two different values or piece hashes of one piece from its two holders, or gives an import another pk or $`\mathbf{t}_0`$ than the owner's |

## 2. Primitives

All hashes are from FIPS 202 and SP 800-185. cSHAKE256 takes the empty function name, and labels and customizations are their ASCII bytes. $`\Vert`$ joins byte strings, lengths are in bytes, and $`\mathsf{left\_encode}`$ is that of SP 800-185. $`\mathsf{le}_{32}(n)`$ and $`\mathsf{le}_{64}(n)`$ encode $`n`$ in four and in eight bytes, least significant byte first.

- $`F(K; \mathsf{sid}, \mathsf{label}, t)`$ = KMACXOF256 with key $`K`$ and customization "nunatak/prf" on $`\mathsf{sid} \Vert \mathsf{left\_encode}(\lvert\mathsf{label}\rvert) \Vert \mathsf{label} \Vert \mathsf{le}_{32}(t)`$: the *stream* of a key for one purpose.
- $`\mathsf{Own}(K, \mathsf{label}, t) = F(K; 0^{64}, \mathsf{label}, t)`$: a stream for use before any batch or key generation exists.
- $`\mathsf{sid}`$, 64 bytes, is SHA3-512 of a request: the name of a batch or of a key generation (sections 4 and 7).
- $`\mathsf{Chain}(\mathsf{sid}, h)`$ = cSHAKE256 with customization "nunatak/coin" on $`\mathsf{sid} \Vert h`$: the stream of the coin that follows a chain $`h`$. A chain starts as the first digest $`\mathsf{dg}_0`$, whose stream gives the weights. It then takes the first 32 bytes of that stream, and for each level $`i \ge 1`$ the digest $`\mathsf{dg}_i`$, after which $`\mathsf{pt}_i`$ is Coin (as defined in [section 5](#fields): Draw repeated on the stream until the element is no node) on $`\mathsf{Chain}(\mathsf{sid}, h)`$ and its bytes (32 in $`\mathbb{E}_2`$, 33 in $`\mathbb{E}_q`$; both are fields of [section 5](#fields)) join the chain. So the input of each coin includes the coins before it.
- $`\mathsf{Digest}(s, x)`$ = the first 64 bytes of KMACXOF256 with key $`s`$ and customization "nunatak/digest" on $`x`$.
- $`\mathsf{Weights}(\mathsf{sd})`$ = cSHAKE256 with customization "nunatak/weights" on a 32-byte seed $`\mathsf{sd}`$: the stream of the weights of a proof with hidden coins (section 5).
- $`\mathsf{MAC}(k, \mathsf{label}, x)`$ = the first 32 bytes of KMACXOF256 with key $`k`$ and customization "nunatak/mac" on $`\mathsf{left\_encode}(\lvert\mathsf{label}\rvert) \Vert \mathsf{label} \Vert x`$.
- $`\mathsf{Hedge}(s, \mathit{clock}, K)`$ = the first 32 bytes of cSHAKE256 with customization "nunatak/hedge" on the concatenation of $`s`$, $`\mathsf{le}_{64}(\mathit{clock})`$ and the first 32 bytes of $`\mathsf{Own}(K, \texttt{nunatak/nonce-hedge}, 0)`$. In a batch, $`s`$ is 32 uniform, secret bytes of the caller, new for each call; in key generation it is the party's own seed of section 7. $`\mathit{clock}`$ is the caller's clock. The output is a fresh string that does not repeat when only $`s`$ repeats.

Samplers read a stream in order. *BelowQ* takes three bytes $`b_0, b_1, b_2`$, forms $`b_0 + 2^8 b_1 + 2^{16}(b_2 \bmod 128)`$ and repeats until the value is below $`q`$ (as RejNTTPoly). *Below*$`(m, w)`$ takes two bytes as $`b_0 + 2^8 b_1`$, keeps the low $`w`$ bits and repeats until the value is below $`m`$. *Small*$`(w)`$ takes one byte and keeps its low $`w`$ bits. *Words* takes eight bytes as a 64-bit word, least significant byte first. A refused candidate shows in the timing and reveals nothing of the values kept. Last, $`\mathsf{pack}(\mathbf{v}, w)`$ writes each entry of $`\mathbf{v}`$ in $`w`$ bits, the first entry in the lowest bits, and pads the last byte with zeros.

## 3. Pieces

An *item* is a fresh nonce or an attempt of a batch (section 4). Its number $`t`$ is its place in the batch's list of fresh nonces or of attempts, counting from 0. For a batch $`\mathsf{sid}`$, an item $`t`$ and a piece $`J`$ with pair key $`K_J`$:

**Algorithm 1 (pieces of a nonce).** From $`F(K_J; \mathsf{sid}, \texttt{nunatak/nonce}, t)`$: $`\mathbf{Y}_J`$ by 1280 calls of BelowQ, then $`\mathbf{u}_J`$ by 1280 calls of Small(3). The *dither* $`\mathbf{u}_J`$ fills the low three bits of $`X_J = 8\mathbf{Y}_J + \mathbf{u}_J`$, so $`X_J`$ is uniform on $`[0, 8q)`$, and $`\xi_J = X_J \bmod q`$.

**Algorithm 2 (pieces of an attempt).** From $`F(K_J; \mathsf{sid}, \texttt{nunatak/attempt}, t)`$: the *masks* $`\mathbf{m}_J = -171 +`$ Below(342, 9), 1280 times, and $`\mathbf{m}'_J = -9 +`$ Below(18, 5), 1536 times, then the dither $`\mathbf{u}'_J`$ by 1536 calls of Small(4). Only pieces $`A`$ and $`B`$ have $`\nu_J`$, which hides $`\mathbf{w}_1`$ until signing: 1536 calls of Small(4) from $`F(K_J; \mathsf{sid}, \texttt{nunatak/eta}, t)`$ (the labels spell $`\nu`$ as eta).

An attempt on an old nonce $`(\mathsf{sid}', t')`$ of an earlier batch takes $`\mathbf{Y}_J`$ and $`\mathbf{u}_J`$ from $`F(K_J; \mathsf{sid}', \texttt{nunatak/nonce}, t')`$, and everything else from its own batch.

**Algorithm 3 (commitment).** Let $`\mathbf{A}`$ be the FIPS 204 matrix ExpandA($`\rho`$), with $`\rho`$ from the public key, and $`\mathbf{g}`$ the nonce's rounding (section 4). Only piece $`C`$ subtracts $`\mathbf{P} = 2G\mathbf{g} + G`$:

1. $`\mathbf{W}_J = \mathbf{A}(\mathbf{Y}_J - \mathbf{m}_J - [J = C]\mathbf{P}) + \mathbf{m}'_J \bmod q`$.
2. $`X'_J = 16\mathbf{W}_J + \mathbf{u}'_J + [J = C] \cdot 8G \bmod 16q`$, and $`\xi'_J = X'_J \bmod q`$.

**Indices.** On the nonce side a value $`X`$ lies in $`[0, 8q)`$ and the precision is $`b = 16`$; on the commitment side $`X`$ lies in $`[0, 16q)`$ and the precision is $`b' = 14`$. Below, $`b`$ stands for the precision of the side in question. The index $`\mathsf{Ix}_b(X) = \lfloor 2^bX/q \rfloor`$ has $`n_b`$ bits: 19 on the nonce side and 18 on the commitment side. $`X`$ is secret, so this quotient is computed with no division instruction and no branch on it. No other step of a batch, nor of this section where signing runs it again, puts a secret through a division instruction, branches on a secret or indexes memory by one; this includes the reductions mod $`q`$ and the choice of $`\mathsf{co}_j`$ by $`\bar{r}`$ (Algorithm 5). Only refused candidates, the flags and count of a body, and verdicts show in the timing.

A piece's index $`I_J`$ is $`\mathsf{Ix}_{16}(X_J)`$ on the nonce side. On the commitment side it is $`\mathsf{Ix}_{14}(X'_J) + 2^{14}\nu_J \bmod 2^{18}`$ for $`A`$ and $`B`$, and $`\mathsf{Ix}_{14}(X'_C)`$ for $`C`$. The rounding of a coordinate is $`\lfloor ((I_A + I_B + I_C + 1) \bmod 2^{n_b}) / 2^b \rfloor`$. On the nonce side it is $`\mathbf{g}`$. On the commitment side it is $`\hat{\mathbf{w}}_1 = \mathbf{w}_1 + \nu_A + \nu_B \bmod 16`$, where $`\mathbf{w}_1`$, the same rounding without $`\nu`$, stands for the high part of the commitment $`\sum_J \mathbf{W}_J`$. The two can differ near a value at which HighBits changes, and an attempt in which they differ fails (T1) of section 6.

## 4. A batch

**Plan.** A plan holds the roles, a number of fresh nonces, a list of *old* nonces, and a list of attempts. An old nonce is an unspent nonce of an earlier batch under the same roles, named $`(\mathsf{sid}', t')`$ by that batch and its number there. Each attempt names its nonce by its place in the list of fresh nonces followed by old ones.

The plan is encoded as one byte $`3D + E_1`$ (so 1, 2, 3, 5, 6 or 7); one byte for the number of fresh nonces; one byte for the number of old nonces; each old nonce as $`\mathsf{sid}' \Vert \mathsf{le}_{32}(t')`$; one byte for the number of attempts; and one byte for each attempt, its nonce's place. A party refuses (Malformed) a plan whose first byte is none of the six, with more than 64 fresh nonces, old nonces or attempts, with no attempt, with an old nonce whose number is 64 or more, with one old nonce named at two places, with a place out of range, or with a nonce that no attempt names. $`E_1`$ refuses such a plan from its own caller too, and refuses (Order) a plan in whose roles it is not $`E_1`$, before it sends anything.

**Request.** $`\mathsf{rq}`$ = "nunatak/request" $`\Vert \mathsf{tr} \Vert`$ plan $`\Vert n_{E_1} \Vert n_{E_2}`$, where $`\mathsf{tr} = H(\mathsf{pk}, 64)`$ as in FIPS 204 and $`n_{E_1}, n_{E_2}`$ are the *fresh strings* of $`E_1`$ and $`E_2`$: $`n_{E_1} = \mathsf{Hedge}(s, \mathit{clock}, K_A)`$ and $`n_{E_2} = \mathsf{Hedge}(s, \mathit{clock}, K_B)`$, each signer with its caller's own $`s`$ and clock. The batch's name is $`\mathsf{sid} =`$ SHA3-512(rq), and every stream below is keyed by it. The *request tag* of $`E_1`$ is the first 32 bytes of $`F(K_A; \mathsf{sid}, \texttt{nunatak/request-first}, 0)`$, and that of $`E_2`$ the first 32 bytes of $`F(K_B; \mathsf{sid}, \texttt{nunatak/request-second}, 0)`$.

**Rounds.** Each party takes the roles of a batch from its own caller.

1. $`E_1`$ sends $`E_2`$ the plan $`\Vert n_{E_1}`$. $`E_2`$ refuses (Malformed) a plan as above or another length, and (Order) unless the plan has the caller's roles and it is $`E_2`$ in them. It then takes the old nonces in order, and refuses (Order) one that is not its own, made for this key under the same roles, and (Used) one that is spent or busy (section 6). An old nonce counts only if the batch that made it has finished at this signer (Algorithm 7); the nonce of a batch that is still running, stalled or failed counts as dropped, and is refused (Order if the signer does not keep it, Used if it is spent). It answers $`n_{E_2}`$ $`\Vert`$ its request tag, and $`E_1`$ refuses (Malformed) an answer of another length than 64 bytes.
2. $`E_1`$ sends $`D`$ the request $`\Vert`$ its own request tag $`\Vert`$ that of $`E_2`$. $`D`$ answers with its one message (Algorithm 6).
3. $`E_1`$ and $`E_2`$ alternate messages, $`E_1`$ first (Algorithm 7), until both have ended.

Each signer checks its old nonces as in round 1 at three points: when the batch begins, when the dealer's part arrives and when it keeps the batch. In between, an attempt can take one of these nonces only at $`E_2`$, before its first body; the other checks are guards. A signer sends bodies under a given $`\mathsf{sid}`$ in one run only (Algorithm 7, Begin).

A batch is *in work* at $`E_1`$ from round 1 on, and at $`E_2`$ from its first body on (Algorithm 7). While one is in work, a signer refuses (Order) to begin or answer another, before any other check; it still deals. Anyone can send a plan, so a refused plan changes nothing, and before its first body $`E_2`$ lets a new batch take the place of the one that it has answered. The messages of a batch name no round, so the caller says which step takes each one. An answer, a dealer's message or a body that comes out of turn ends the batch (Order).

A batch that does not finish, by an abort or because a signer gives it up, stores nothing but its $`\mathsf{sid}`$, which a signer keeps from its first body on (Algorithm 7, Begin), and its fresh nonces never exist. A signer that has sent a body then drops (section 6) the old nonces that the plan names under its roles. So does $`E_1`$ when the batch ends with no answer to round 1, or with an answer of another length, since $`E_2`$ may have refused a nonce that it holds as spent, and the next plan must not name it again. In the other cases, such as a plan or a dealer's part that the signer refuses, or a timeout between the answer and the signer's first body, nothing that reads these nonces has left the signer, and they stay. A retry is a new request with new fresh strings.

The *nonce side* covers the fresh nonces, 1280 coordinates each, and the *commitment side* all attempts, 1536 coordinates each. A side's coordinates lie item after item and are handled together as *planes*: a plane holds one bit of each coordinate of the side, coordinate $`\mathsf{i}`$ at bit $`\mathsf{i} \bmod 64`$ of 64-bit word $`\lfloor \mathsf{i}/64 \rfloor`$, so that item $`t`$ has the words from $`20t`$ on in a nonce side and from $`24t`$ on in a commitment side. A batch with no fresh nonce has no nonce side.

The *adder* computes a side's rounding on shared bits. A bit $`x`$ is shared as *halves*, $`x = x^{(1)} \oplus x^{(2)}`$, with $`x^{(\epsilon)}`$ at $`E_\epsilon`$ for $`\epsilon \in \lbrace 1, 2 \rbrace`$. In an *opening* each signer sends its half of one plane, and both learn the bits.

**Algorithm 4 (the dealer's part of the adder).** For item $`t`$ of a side, with the label "nunatak/adder-nonce" or "nunatak/adder-commit":

1. From $`F(K_A; \mathsf{sid}, \mathsf{label}, t)`$, as the item's words of each plane (20 Words on the nonce side, 24 on the commitment side), plane after plane: $`E_1`$'s halves $`k^{(1)}_i`$ of the carries for places 1 to $`n_b - 1`$, of the four products, of the masks $`m^{(1)}_i`$ and of the masked products $`x^{(1)}_i`$ for places 3 to $`b - 1`$, in this order. From $`F(K_B; \mathsf{sid}, \mathsf{label}, t)`$: $`E_2`$'s halves $`m^{(2)}_i`$ of the masks for places 3 to $`b - 1`$.
2. $`a = I_A + I_B \bmod 2^{n_b}`$, with carries $`k_0 = k^{(1)}_0 = k^{(2)}_0 = 0`$ and $`k_{i+1} = \mathrm{maj}(A_i, B_i, k_i)`$ on the bits $`A_i, B_i`$ of $`I_A, I_B`$.
3. The products $`p_0 = a_0a_1`$, $`p_1 = a_0a_2`$, $`p_2 = a_1a_2`$ and $`p_3 = a_0a_1a_2`$; the masks $`m_i = m^{(1)}_i \oplus m^{(2)}_i`$ and the masked products $`x_i = m_ia_i`$ for $`3 \le i \lt b`$.
4. $`E_2`$'s half of each carry, product and masked product is the value XOR $`E_1`$'s half. That is $`n_b + b`$ dealt bits per coordinate: 35 on the nonce side and 32 on the commitment side.

$`E_1`$'s half of $`a_i`$ is $`A_i \oplus k^{(1)}_i`$ and $`E_2`$'s is $`B_i \oplus k^{(2)}_i`$. A public constant always goes to $`E_1`$'s half.

**Algorithm 5 (the signers' part of the adder).** Both signers know $`r = I_C + 1 \bmod 2^{n_b}`$, and $`\bar{r} = r \bmod 8`$.

1. *First digit.* The carry into place 3 is $`c_3 = [(a \bmod 8) + \bar{r} \ge 8]`$. Over $`\mathbb{F}_2`$ it is $`\sum_{j=1}^{7} \mathsf{co}_j a^{[j]}`$, where the monomial $`a^{[j]}`$ is the product of the $`a_i`$ for which bit $`i`$ of $`j`$ is set; the halves of $`a^{[3]}, a^{[5]}, a^{[6]}, a^{[7]}`$ are those of $`p_0`$ to $`p_3`$. The coefficient $`\mathsf{co}_j`$ is bit $`j`$ of the byte 0x00, 0x80, 0x40, 0xE0, 0x10, 0x98, 0x54 or 0xFE for $`\bar{r} = 0`$ to 7. Each signer forms its half of $`c_3`$.
2. *A step* at place $`i`$, for $`3 \le i \lt b`$: each signer sends its half of $`c_i \oplus m_i`$, and both learn $`e_i = c_i \oplus m_i`$. Then $`c^{(\epsilon)}_{i+1} = (r_i \oplus e_i)a^{(\epsilon)}_i \oplus r_im^{(\epsilon)}_i \oplus x^{(\epsilon)}_i`$, plus $`r_ie_i`$ for $`\epsilon = 1`$.
3. *A top bit* at place $`i`$, for $`b \le i \lt n_b`$: each sends its half of $`s_i = a_i \oplus r_i \oplus c_i`$ (with $`r_i`$ in $`E_1`$'s half). With $`o_i = s_i \oplus r_i`$, $`c^{(1)}_{i+1} = o_ir_i \oplus (1 \oplus o_i)c^{(1)}_i`$ and $`c^{(2)}_{i+1} = (1 \oplus o_i)c^{(2)}_i`$.
4. The output is $`s_b, \dots, s_{n_b - 1}`$, low bit first: $`\mathbf{g}`$ after the 16 openings of the nonce side, and $`\hat{\mathbf{w}}_1`$ after the 15 of the commitment side. The commitment side starts once $`\mathbf{g}`$ is known, since $`\mathbf{W}_C`$ reads it; an old nonce's $`\mathbf{g}`$ is kept from its batch.

**Relations.** Each bit that a party sends satisfies $`\sum_t \mathsf{u}_t\mathsf{v}_t \oplus \mathsf{l}_1 \oplus \mathsf{l}_2 = 0`$, where the first verifier $`\mathsf{V}_1`$ knows the $`\mathsf{u}_t`$ and $`\mathsf{l}_1`$, and the second verifier $`\mathsf{V}_2`$ knows the $`\mathsf{v}_t`$ and $`\mathsf{l}_2`$ (section 5). For one coordinate, in order:

| Proof ($`\mathsf{V}_1`$, $`\mathsf{V}_2`$) | Relation | $`\mathsf{u}`$ | $`\mathsf{v}`$ | $`\mathsf{l}_1`$; $`\mathsf{l}_2`$ |
|-|-|-|-|-|
| $`D`$'s ($`E_1`$, $`E_2`$) | carry $`k_{i+1}`$, $`0 \le i \lt n_b - 1`$ | $`A_i`$, $`k^{(1)}_i`$ | $`B_i \oplus k^{(2)}_i`$, $`B_i`$ | $`k^{(1)}_{i+1} \oplus A_ik^{(1)}_i`$; $`k^{(2)}_{i+1} \oplus B_ik^{(2)}_i`$ |
| | product $`x = yz`$: $`(y, z)`$ is $`(a_0, a_1)`$, $`(a_0, a_2)`$, $`(a_1, a_2)`$, $`(p_0, a_2)`$, then $`(m_i, a_i)`$ | $`y^{(1)}`$, $`z^{(1)}`$ | $`z^{(2)}`$, $`y^{(2)}`$ | $`x^{(1)} \oplus y^{(1)}z^{(1)}`$; $`x^{(2)} \oplus y^{(2)}z^{(2)}`$ |
| $`E_\epsilon`$'s ($`D`$, the other signer) | first step | $`E_\epsilon`$'s halves of $`a^{[1]}, \dots, a^{[7]}`$ | $`\mathsf{co}_1, \dots, \mathsf{co}_7`$ | $`m^{(\epsilon)}_3`$; the bit sent |
| | step $`i + 1`$, $`3 \le i \lt b - 1`$ | $`a^{(\epsilon)}_i`$, $`m^{(\epsilon)}_i`$ | $`r_i \oplus e_i`$, $`r_i`$ | $`x^{(\epsilon)}_i \oplus m^{(\epsilon)}_{i+1}`$; the bit sent, plus $`r_ie_i`$ if $`\epsilon = 1`$ |
| | top bit $`i`$ | $`a^{(\epsilon)}_{b-1}`$, $`m^{(\epsilon)}_{b-1}`$, $`x^{(\epsilon)}_{b-1}`$ | $`\pi_i(r_{b-1} \oplus e_{b-1})`$, $`\pi_ir_{b-1}`$, $`\pi_i`$ | $`a^{(\epsilon)}_i`$; the bit sent, plus $`r_i \oplus \alpha_i \oplus \pi_ir_{b-1}e_{b-1}`$ if $`\epsilon = 1`$ |

Here $`\pi_b = 1`$, $`\alpha_b = 0`$, $`\pi_{i+1} = (1 \oplus o_i)\pi_i`$ and $`\alpha_{i+1} = o_ir_i \oplus (1 \oplus o_i)\alpha_i`$. The relations lie in 16 *lanes* of equal shape (section 5): coordinate $`\mathsf{i}`$ of a side lies in lane $`\mathsf{i} \bmod 16`$. A lane's table takes its coordinates of the nonce side and then of the commitment side, each with its relations in the order above and each relation's products in order.

**Algorithm 6 (the dealer's message).** On a request with its two tags:

1. Refuse (Malformed) unless the request has the layout above with 64 bytes after $`n_{E_2}`$, $`\mathsf{tr}`$ is the key's and the plan is well formed; (Order) unless the plan has the caller's roles and the party is $`D`$ in them; and (Mac) unless the 64 bytes are the request tags of $`E_1`$ and $`E_2`$.
2. Compute both sides' dealt bits (Algorithm 4). The *dealt bytes* are the nonce side's, if there is one, then the commitment side's. A side's are its whole planes of the carries 1 to $`n_b - 1`$, of the four products and of the masked products 3 to $`b - 1`$, in this order, each word in eight bytes, least first.
3. *Its own proof* (section 5), with $`\mathsf{u}`$ from $`E_1`$'s view and $`\mathsf{v}`$ from $`E_2`$'s, under Fiat–Shamir. With $`\mathsf{salt}`$ the first 32 bytes of $`F(K_B; \mathsf{sid}, \texttt{nunatak/salt}, 0)`$: the digest $`\mathsf{dg}_0 = \mathsf{Digest}(\mathsf{salt}, \mathsf{sid} \Vert 0 \Vert \text{dealt bytes})`$, and the weights are Draws from $`\mathsf{Chain}(\mathsf{sid}, \mathsf{dg}_0)`$. After level $`i`$, with message $`\mathsf{M}_i`$, $`\mathsf{dg}_i = \mathsf{Digest}(\mathsf{salt}, \mathsf{sid} \Vert i \Vert \mathsf{M}_i)`$, with 0 and $`i`$ in one byte each, and the point $`\mathsf{pt}_i`$ is Coin on the chain of section 2 after $`\mathsf{dg}_i`$. The prover shares $`\mathsf{ST}_1 = F(K_A; \mathsf{sid}, \texttt{nunatak/proof-dealer}, 0)`$ with $`E_1`$ and $`\mathsf{ST}_2 = F(K_B; \mathsf{sid}, \texttt{nunatak/proof-dealer}, 0)`$ with $`E_2`$.
4. *Its part as $`\mathsf{V}_1`$ of each signer's proof* (section 5), with coins that it knows ahead. For $`E_1`$'s proof the coins are $`\mathsf{sd}`$, the first 32 bytes of $`F(K_B; \mathsf{sid}, \texttt{nunatak/coins-first}, 0)`$, and then $`\mathsf{pt}_1, \dots, \mathsf{pt}_5`$ by Coin on the same stream. The prover shares $`\mathsf{ST}_1 = F(K_A; \mathsf{sid}, \texttt{nunatak/proof-first}, 0)`$ with $`D`$ and $`\mathsf{ST}_2 = F(K_C; \mathsf{sid}, \texttt{nunatak/proof-first}, 0)`$ with $`E_2`$. $`D`$ ends with $`\mathsf{V}_1`$'s pair $`(\hat{\mathsf{u}}, \hat{\mathsf{g}}_1)`$ at $`\mathsf{pt}_5`$. For $`E_2`$'s proof, the mirror: "nunatak/coins-second" under $`K_A`$, and "nunatak/proof-second" under $`K_B`$ and under $`K_C`$.
5. *The tags on coins.* $`E_2`$ will show $`E_1`$ the coins $`\mathsf{sd}, \mathsf{pt}_1, \dots, \mathsf{pt}_4`$ of $`E_1`$'s proof, each with a tag from $`D`$. With $`\Delta, \zeta_0, \dots, \zeta_4`$ six Draws in $`\mathbb{E}_2`$, in this order, from $`F(K_A; \mathsf{sid}, \texttt{nunatak/coin-keys-first}, 0)`$, the tag on $`\mathsf{sd}`$, read as an element, is $`\Delta\mathsf{sd} + \zeta_0`$, and the tag on $`\mathsf{pt}_i`$ is $`\Delta\mathsf{pt}_i + \zeta_i`$. The tags on the coins of $`E_2`$'s proof, which $`E_1`$ shows, come likewise from "nunatak/coin-keys-second" under $`K_B`$.
6. The signing tags of each signer (section 6).
7. The part for $`E_1`$: $`\mathsf{dg}_0, \dots, \mathsf{dg}_5`$ (384 bytes), $`\mathsf{V}_1`$'s pair of $`E_2`$'s proof (64), the five tags on the coins of $`E_2`$'s proof (160), and $`E_1`$'s signing tags. The part for $`E_2`$: the dealt bytes, $`\mathsf{M}_1, \dots, \mathsf{M}_5`$, $`\mathsf{V}_1`$'s pair of $`E_1`$'s proof (64), the five tags on the coins of $`E_1`$'s proof (160), and $`E_2`$'s signing tags. The part for $`E_\epsilon`$ is XORed with $`F(K_J; \mathsf{sid}, \texttt{nunatak/dealer}, 0)`$ and followed by $`\mathsf{MAC}(\mathsf{lk}, \texttt{nunatak/dealer}, \cdot)`$ on the result, with $`J = A`$ for $`E_1`$ and $`B`$ for $`E_2`$, and $`\mathsf{lk}`$ the first 32 bytes of $`F(K_J; \mathsf{sid}, \texttt{nunatak/link-mac}, 0)`$.
8. Send $`\mathsf{le}_{32}`$(length of $`E_1`$'s part) $`\Vert`$ $`E_1`$'s part $`\Vert`$ $`E_2`$'s part.

The dealer keeps nothing, and equal requests get equal replies. A recorded request is answered for the life of the pair keys, under the same halves, masks and pads, and no label names a version. So a change of sections 3 to 6 takes [new keys](definitions.md#builds-and-counts), and a fault at the dealer shows as the difference of two replies to one request. Such a fault counts as a corruption of the dealer.

**Algorithm 7 (the signers' exchange).** The signers send each other *bodies*, each XORed with a pad. The *transcript* $`\mathsf{T}`$ is $`\mathsf{dg}_0 \Vert \dots \Vert \mathsf{dg}_5`$ followed by every plain body of the exchange in the order sent. Body $`j`$ of a signer, counting its bodies from 0, takes the pad $`F(K_C; \mathsf{sid}_j, \mathsf{label}, j)`$, with the label "nunatak/pad-first" for $`E_1`$ and "nunatak/pad-second" for $`E_2`$, and $`\mathsf{sid}_j`$ = SHA3-512(sid‖T) for $`\mathsf{T}`$ before that body. A body is, in order, with each flag and count one byte and each flag 0 or 1:

1. a flag, 1 in the sender's first body and 0 later; after a 1, the dealer's proof's last point $`\mathsf{pt}_5`$ (32 bytes) and the sender's final pair of that proof (64), $`\mathsf{V}_1`$'s for $`E_1`$ and $`\mathsf{V}_2`$'s for $`E_2`$;
2. a count, then that many halves of the sender's next openings, each one plane, its words in eight bytes, least first;
3. a flag, then a coin of the other signer's proof and its tag (64 bytes);
4. a flag, then a level message of the sender's own proof;
5. a flag, then the sender's *end*: $`\mathsf{MAC}(\mathsf{xk}, \mathsf{label}, \mathsf{T} \Vert x)`$, where $`x`$ is the body from its first byte up to and including this flag, with the label "nunatak/end-first" or "nunatak/end-second" and $`\mathsf{xk}`$ the first 32 bytes of $`F(K_C; \mathsf{sid}, \texttt{nunatak/exchange-mac}, 0)`$;
6. the body's own MAC: $`\mathsf{MAC}(\mathsf{xk}, \mathsf{label}, \mathsf{T} \Vert y)`$ with the label "nunatak/body-first" or "nunatak/body-second", where $`y`$ is the body up to this MAC and $`\mathsf{T}`$ the transcript before it. The MAC lies under the pad and stays out of $`\mathsf{T}`$.

The openings of a batch form one list: the nonce side's 16, if there is a nonce side, then the commitment side's 15. A half has 160 bytes per fresh nonce, or 192 per attempt. A body whose flags and count are all 0 is *empty*: its sender does not send it, and counts it neither in $`j`$ nor in $`\mathsf{T}`$, and a receiver refuses it. $`E_1`$'s first message is $`\mathsf{le}_{32}`$(length of the dealer's part for $`E_2`$) $`\Vert`$ that part $`\Vert`$ $`E_1`$'s first body.

```text
Begin, E1 on the dealer's message and E2 on E1's first message:
 1. Refuse (Used) if it has recorded sid.
 2. Refuse (Malformed) unless the message holds le32(n) and n more bytes, its part of the
    dealer's message.  At E1 the rest is the dealer's part for E2, which E1 passes on
    unread; at E2 it is E1's first body.  E2 checks its old nonces (round 1) before this
    step, and E1 at this point.  Refuse (Malformed) if the part is shorter than 32 bytes, and
    (Mac) unless its MAC holds; then remove the pad.
 3. Refuse (Malformed) unless the part has the layout of Algorithm 6, step 7, with each value
    of a vector tag (section 6) below q.
 4. E2 computes dg_0, ..., dg_5 from sid, the dealt bytes and M_1, ..., M_5 (Algorithm 6,
    step 3), and checks the MAC of E1's first body (Take, step 1) before it goes on.
 5. E1 plays V1 of the dealer's proof on the digests that it received, and E2 plays V2 on
    those that it computed: the weights from Chain(sid, dg_0) and pt_i from the chain after
    dg_i (section 2).  Each ends with its pair at pt_5.
 6. E1 forms its first message.  E2 takes E1's first body (Take) and forms its reply.
 7. Record sid before the first body leaves, and keep the record whether or not the batch
    finishes.

Take, a signer on a body of the other:
 1. Refuse (Order) if it has taken 1,024 bodies of the other in this batch, a bound that
    keeps the counters in range.  Refuse (Malformed) a message of fewer than 32 bytes.
    Remove the pad.  Refuse (Mac) unless the body's own MAC holds, and take it off.
    Read the fields in order, each with its check below.  Refuse (Malformed)
    a field that runs past the end, a flag above 1, a first flag that is not 1 in the other's
    first body or not 0 in a later one, and, last, bytes left over or an empty body.
 2. On a first flag of 1: refuse (Proof) unless the other's pt_5 equals its own, and unless the
    test of Algorithm C6 holds with E1's pair as V1's and E2's as V2's.
 3. For each half: refuse (Malformed) if every opening is done.  If its own half of that
    opening is not yet formed, form it; it goes out in the reply.  Open the value.
 4. Once every opening is done, form its prover and, as V2, the verifier of the other's proof.
 5. On coin i of its own proof, where i counts the coins that it has taken before
    (sd for i = 0, then pt_i): refuse (Order) if i = 5, if it has
    not formed its last half, or if it has sent fewer than i levels; refuse (Tag) unless the tag
    holds under the keys of Algorithm 6, step 5.
 6. On level i of the other's proof, where i - 1 counts the levels that it has taken
    before: refuse (Order) if i = 6 or unless it has shown the coin
    that level i takes; run the level as V2 (section 5).  After level 5, refuse (Proof) unless the test of
    Algorithm C6 holds at pt_5 with D's pair of that proof.
 7. On the end: refuse (Mac) if the other has ended already or the MAC fails.
 8. Append the body to T, and send the next body (Send) unless it is empty.  If the next
    body is empty, refuse (Order) unless the batch is finished.

Send, a signer's next body:
 1. If an opening remains and its own half of it is not yet formed, form it.  The halves
    formed since the last body go out, in order.
 2. In its first body, pt_5 of the dealer's proof and its final pair.
 3. The next coin of the other's proof: sd once every opening is done, and pt_i once it holds
    the other's level i, for i from 1 to 4.
 4. Its next level once every opening is done and that level's coin has come.
 5. Its end, if not yet sent, once its level 5 has gone out, in this body or an earlier one,
    and the other's proof and the dealer's have passed.
 6. Form the body's own MAC and its pad on T as it stands before this body, append the
    body without the MAC to T, and send body and MAC under the pad.
```

A signer has *finished* the batch once it has formed its own end and checked the other's; the last body of the exchange gets no reply. An abort ends the batch, and the signer refuses (Order) any later body. On finishing, and before its reply leaves, the signer checks its old nonces once more (round 1), and sends nothing if one fails. It then keeps the batch: $`\mathbf{g}`$ of each fresh nonce, $`\hat{\mathbf{w}}_1`$ of each attempt, and its signing tags. It signs with nothing of the batch before that; within the exchange the commitment side reads $`\mathbf{g}`$.

## 5. The check

*This section gives the distributed proof that checks many relations of degree two at once: its fields, the layout of the relations, the levels and their sizes, the coins, the draws, the messages and the final test.*

The proof checks the dealt bits and the signers' halves of the openings in a batch (section 4), and the values $`\mathbf{o}^{(2)}`$, $`\mathbf{d}_1`$ and $`\mathbf{d}_2`$ in key generation (section 7). In one proof the sender of the checked values is the *prover*. Of the other two parties, $`\mathsf{V}_1`$ knows the first factor of each product and $`\mathsf{V}_2`$ the second. Sections 4 and 7 name the three roles of each proof. A proof runs in five *levels*, and level $`i`$ ends with one message $`\mathsf{M}_i`$ from the prover to $`\mathsf{V}_2`$. The caller gives two streams: $`\mathsf{ST}_1`$, which the prover and $`\mathsf{V}_1`$ share, and $`\mathsf{ST}_2`$, which the prover and $`\mathsf{V}_2`$ share. Each verifier lacks the other's stream, and a stream serves only one proof, on one set of tables and one list of coins.

### Fields

**Table C1. The fields of the check**

| Field | Elements | Small field | Bytes of an element | Used by |
|-|-|-|-|-|
| $`\mathbb{E}_2`$ | $`\mathrm{GF}(2)[x]/(x^{256} + x^{10} + x^5 + x^2 + 1)`$ | $`\mathrm{GF}(2)`$ | 32 | a batch, and the tags of section 6 |
| $`\mathbb{E}_q`$ | $`\mathbb{Z}_q[x]/(x^{11} - 2)`$ | $`\mathbb{Z}_q`$ | 33 | key generation |

Both moduli are irreducible. For $`\mathbb{E}_q`$ this holds because 11 divides $`q - 1`$ and $`2^{(q-1)/11} \bmod q = 4{,}690{,}951 \ne 1`$, so 2 is not an 11th power.

- *Encoding.* In $`\mathbb{E}_2`$ the coefficient of $`x^i`$ is bit $`i \bmod 8`$ of byte $`\lfloor i/8 \rfloor`$, and every string of 32 bytes is canonical. In $`\mathbb{E}_q`$ coefficient $`i`$ is bytes $`3i`$ to $`3i + 2`$, least first.
- *Nodes.* For an integer $`0 \le \mathsf{n} \lt 2^{16}`$, the *node* $`\mathsf{nd}(\mathsf{n})`$ is the element of $`\mathbb{E}_2`$ whose coefficients are the bits of $`\mathsf{n}`$, or the constant $`\mathsf{n}`$ of $`\mathbb{E}_q`$.
- *Draws.* $`\mathsf{Draw}`$ decodes the next 32 bytes of a stream in $`\mathbb{E}_2`$, and in $`\mathbb{E}_q`$ takes 11 coefficients by BelowQ, lowest first. $`\mathsf{Coin}`$ repeats $`\mathsf{Draw}`$ until the element is no node.
- *Interpolation.* For nodes $`\mathsf{lo}`$ to $`\mathsf{hi}`$ and an element $`\mathsf{z}`$, $`\mathsf{Lag}_{\mathsf{lo},\mathsf{hi}}(\mathsf{z})`$ is the list of Lagrange basis values at $`\mathsf{z}`$: entry $`\mathsf{n}`$ is the product over the other nodes $`\mathsf{n}'`$ of $`(\mathsf{z} - \mathsf{nd}(\mathsf{n}'))/(\mathsf{nd}(\mathsf{n}) - \mathsf{nd}(\mathsf{n}'))`$. Values $`\mathsf{g}_{\mathsf{lo}}, \dots, \mathsf{g}_{\mathsf{hi}}`$ at those nodes *take the value* $`\sum_{\mathsf{n}} \mathsf{Lag}_{\mathsf{lo},\mathsf{hi}}(\mathsf{z})_{\mathsf{n}} \mathsf{g}_{\mathsf{n}}`$ at $`\mathsf{z}`$.

### Relations and tables

A proof checks, for each lane $`\mathsf{x} \lt 16`$ and relation $`j \lt \mathsf{nr}`$, over the small field,

```math
\sum_{t \lt \mathsf{pr}_j} \mathsf{u}_{\mathsf{x},j,t} \mathsf{v}_{\mathsf{x},j,t} + \mathsf{l}_{1,\mathsf{x},j} + \mathsf{l}_{2,\mathsf{x},j} = 0 .
```

$`\mathsf{V}_1`$ knows $`\mathsf{u}`$ and $`\mathsf{l}_1`$, $`\mathsf{V}_2`$ knows $`\mathsf{v}`$ and $`\mathsf{l}_2`$, and the prover knows all four. All 16 lanes have one *shape*, the list $`(\mathsf{pr}_0, \dots, \mathsf{pr}_{\mathsf{nr}-1})`$ of the numbers of products, and a lane has $`\mathsf{ns} = \sum_j \mathsf{pr}_j`$ *slots*. Slot $`s`$ is product $`t`$ of relation $`j`$ for $`s = \sum_{j' \lt j} \mathsf{pr}_{j'} + t`$. The tables are lane-major: $`\mathsf{u}`$ and $`\mathsf{v}`$ hold slot $`s`$ of lane $`\mathsf{x}`$ at place $`\mathsf{x} \cdot \mathsf{ns} + s`$, and $`\mathsf{l}_1`$ and $`\mathsf{l}_2`$ hold relation $`j`$ of lane $`\mathsf{x}`$ at place $`\mathsf{x} \cdot \mathsf{nr} + j`$.

### Sizes

**Algorithm C1 (sizes, on $`\mathsf{ns}`$).**

1. Put $`\mathsf{m} = \max(\mathsf{ns}, 1)`$.
2. For $`i = 2, 3, 4, 5`$: let $`\mathsf{L}_i`$ be the least integer at least 1 with $`\mathsf{L}_i^{6-i} \ge \mathsf{m}`$, and put $`\mathsf{m} = \lceil \mathsf{m}/\mathsf{L}_i \rceil`$.

At the end $`\mathsf{m} = 1`$. The prover sends 15 values at level 1, $`2\mathsf{L}_i - 2`$ at level $`i \in \lbrace 2, 3, 4 \rbrace`$ and $`2\mathsf{L}_5`$ at level 5.

**Table C2. Sizes for some lanes**

| Slots of a lane | $`\mathsf{L}_2, \dots, \mathsf{L}_5`$ | Values by level | All values | Bytes in $`\mathbb{E}_2`$; in $`\mathbb{E}_q`$ |
|-|-|-|-|-|
| 0 or 1 | 1, 1, 1, 1 | 15, 0, 0, 0, 2 | 17 | 544; 561 |
| 704 | 6, 5, 5, 5 | 15, 10, 8, 8, 10 | 51 | 1,632; 1,683 |
| 2,112 | 7, 7, 7, 7 | 15, 12, 12, 12, 14 | 65 | 2,080; 2,145 |
| 120,000 | 19, 19, 19, 18 | 15, 36, 36, 36, 36 | 159 | 5,088; 5,247 |
| 444,416 | 26, 26, 26, 26 | 15, 50, 50, 50, 52 | 217 | 6,944; 7,161 |
| 751,616 | 30, 30, 29, 29 | 15, 58, 58, 56, 58 | 245 | 7,840; 8,085 |

The last two rows are a signer's proof and the dealer's in the largest batch, with 64 fresh nonces and 64 attempts. Each verifier's final pair adds two elements.

### Coins

The *coins* of a proof are the source of its weights before level 1 and a *point* $`\mathsf{pt}_i`$ of the field after each level $`i`$. Point $`\mathsf{pt}_i`$ folds level $`i`$, and $`\mathsf{pt}_5`$ is the *last point*. A point comes from $`\mathsf{Coin}`$ on a stream. The caller fixes the streams in one of two ways.

- *Hidden coins*, in the signers' proofs of a batch. The two verifiers' pair key gives all coins in order from one stream: a *seed* $`\mathsf{sd}`$, its first 32 bytes, then $`\mathsf{pt}_1`$ to $`\mathsf{pt}_5`$. $`\mathsf{V}_2`$ shows the prover five of these coins, $`\mathsf{sd}`$ and $`\mathsf{pt}_1`$ to $`\mathsf{pt}_4`$, each under a tag from $`\mathsf{V}_1`$ and only once the prover's previous message is fixed. It never shows $`\mathsf{pt}_5`$, and the prover refuses a sixth coin (Order). The weights are Draws from $`\mathsf{Weights}(\mathsf{sd})`$.
- *Fiat–Shamir*, in the dealer's proof of a batch and in key generation. Each coin has its own stream, $`\mathsf{Chain}`$ on the digests of the checked values and of the levels before it, and on the coins before it (section 2). The weights are Draws from the first of these streams, and there is no seed. $`\mathsf{V}_2`$ computes the digests from the bytes that it received, and $`\mathsf{V}_1`$ takes them from the prover.

The weights $`\mathsf{wt}_0, \dots, \mathsf{wt}_{\mathsf{nr}-1}`$ are these $`\mathsf{Draw}`$s in order, and all 16 lanes take the same weights.

### The levels

Each value $`\mathsf{g}`$ that the prover shares splits as $`\mathsf{g} = \mathsf{g}^{(1)} + \mathsf{g}^{(2)}`$. The share $`\mathsf{g}^{(1)}`$ of $`\mathsf{V}_1`$ is the next $`\mathsf{Draw}`$ from $`\mathsf{ST}_1`$, which both draw, and the prover sends $`\mathsf{g}^{(2)} = \mathsf{g} - \mathsf{g}^{(1)}`$ to $`\mathsf{V}_2`$. Each level $`i`$ defines a polynomial $`\mathsf{G}_i`$, and each verifier $`\mathsf{V}_a`$ ends the level with a share of $`\mathsf{G}_i`$ at each node of the level.

**Algorithm C2 (level 1, on the weights).**

1. Each party draws the weights.
2. For each slot $`s`$, let $`\mathsf{u}_s(Z)`$ be the polynomial of degree at most 15 with $`\mathsf{u}_s(\mathsf{nd}(\mathsf{x}+1)) = \mathsf{u}_{\mathsf{x},s}`$ for each lane $`\mathsf{x}`$, and $`\mathsf{v}_s(Z)`$ likewise. Put $`\mathsf{G}_1(Z) = \sum_s \mathsf{wt}_{j(s)} \mathsf{u}_s(Z) \mathsf{v}_s(Z)`$, of degree at most 30, where $`j(s)`$ is the relation of slot $`s`$.
3. $`\mathsf{V}_a`$ takes $`-\sum_j \mathsf{wt}_j \mathsf{l}_{a,\mathsf{x},j}`$ as its share at node $`\mathsf{x} + 1`$, for each lane $`\mathsf{x}`$. On true relations the two shares sum to $`\mathsf{G}_1(\mathsf{nd}(\mathsf{x}+1))`$.
4. The prover shares $`\mathsf{G}_1`$ at nodes 17 to 31, in order: 15 values.

**Algorithm C3 (fold before level $`i \ge 2`$, on the point $`\mathsf{z} = \mathsf{pt}_{i-1}`$).** It gives vectors $`\bar{\mathsf{u}}`$ and $`\bar{\mathsf{v}}`$ and a *claim* $`\mathsf{cl}`$ with shares $`\mathsf{cl}^{(a)}`$. $`\mathsf{V}_1`$ computes $`\bar{\mathsf{u}}`$, $`\mathsf{V}_2`$ computes $`\bar{\mathsf{v}}`$, and the prover both.

1. $`\mathsf{cl}^{(a)}`$ is the value at $`\mathsf{z}`$ of the shares of $`\mathsf{V}_a`$ at the nodes of level $`i - 1`$: nodes 1 to 31 after level 1, and 1 to $`2\mathsf{L}_{i-1} - 1`$ after a later level.
2. After level 1: $`\bar{\mathsf{u}}_s = \mathsf{wt}_{j(s)} \sum_{\mathsf{x}} \mathsf{Lag}_{1,16}(\mathsf{z})_{\mathsf{x}+1} \mathsf{u}_{\mathsf{x},s}`$ and $`\bar{\mathsf{v}}_s = \sum_{\mathsf{x}} \mathsf{Lag}_{1,16}(\mathsf{z})_{\mathsf{x}+1} \mathsf{v}_{\mathsf{x},s}`$ for $`s \lt \mathsf{ns}`$.
3. After level $`i - 1 \ge 2`$, whose blocks have length $`\mathsf{b}`$: $`\bar{\mathsf{u}}'_{\mathsf{e}} = \sum_{\mathsf{n}=1}^{\mathsf{L}_{i-1}} \mathsf{Lag}_{1,\mathsf{L}_{i-1}}(\mathsf{z})_{\mathsf{n}} \bar{\mathsf{u}}_{(\mathsf{n}-1) \cdot \mathsf{b}+\mathsf{e}}`$ for $`\mathsf{e} \lt \mathsf{b}`$, and $`\bar{\mathsf{v}}'`$ likewise. Then $`\bar{\mathsf{u}}'`$ and $`\bar{\mathsf{v}}'`$ replace $`\bar{\mathsf{u}}`$ and $`\bar{\mathsf{v}}`$.

**Algorithm C4 (level $`i \in \lbrace 2, 3, 4 \rbrace`$).** Put $`L = \mathsf{L}_i`$.

1. Fold at $`\mathsf{pt}_{i-1}`$. Put $`\mathsf{b} = \lceil \max(\lvert \bar{\mathsf{u}} \rvert, 1)/L \rceil`$ and pad $`\bar{\mathsf{u}}`$ and $`\bar{\mathsf{v}}`$ with zeros to length $`L \cdot \mathsf{b}`$. Block $`\mathsf{n}`$, for $`1 \le \mathsf{n} \le L`$, is entries $`(\mathsf{n}-1) \cdot \mathsf{b}`$ to $`\mathsf{n} \cdot \mathsf{b} - 1`$, at node $`\mathsf{n}`$.
2. For $`\mathsf{e} \lt \mathsf{b}`$, let $`\bar{\mathsf{u}}_{\mathsf{e}}(Z)`$ be the polynomial of degree at most $`L - 1`$ through entry $`\mathsf{e}`$ of each block at the block's node, and $`\bar{\mathsf{v}}_{\mathsf{e}}(Z)`$ likewise. Put $`\mathsf{G}_i(Z) = \sum_{\mathsf{e} \lt \mathsf{b}} \bar{\mathsf{u}}_{\mathsf{e}}(Z) \bar{\mathsf{v}}_{\mathsf{e}}(Z)`$, of degree at most $`2L - 2`$. On an honest run the values of $`\mathsf{G}_i`$ at nodes 1 to $`L`$ sum to $`\mathsf{cl}`$.
3. The prover shares $`\mathsf{G}_i`$ at nodes 1 to $`L - 1`$ and then $`L + 1`$ to $`2L - 1`$: $`2L - 2`$ values.
4. $`\mathsf{V}_a`$ takes $`\mathsf{cl}^{(a)}`$ less its shares at nodes 1 to $`L - 1`$ as its share at node $`L`$.

**Algorithm C5 (level 5).** Put $`L = \mathsf{L}_5`$.

1. Fold at $`\mathsf{pt}_4`$, and pad $`\bar{\mathsf{u}}`$ and $`\bar{\mathsf{v}}`$ with zeros to length $`L`$.
2. The prover and $`\mathsf{V}_1`$ draw $`\mathsf{pu}`$ from $`\mathsf{ST}_1`$, and the prover and $`\mathsf{V}_2`$ draw $`\mathsf{pv}`$ from $`\mathsf{ST}_2`$, before any share of the level.
3. Let $`\bar{\mathsf{u}}(Z)`$ be the polynomial of degree at most $`L`$ with $`\bar{\mathsf{u}}(\mathsf{nd}(0)) = \mathsf{pu}`$ and $`\bar{\mathsf{u}}(\mathsf{nd}(\mathsf{n})) = \bar{\mathsf{u}}_{\mathsf{n}-1}`$ for $`1 \le \mathsf{n} \le L`$, and $`\bar{\mathsf{v}}(Z)`$ likewise with $`\mathsf{pv}`$. Put $`\mathsf{G}_5(Z) = \bar{\mathsf{u}}(Z) \bar{\mathsf{v}}(Z)`$, of degree at most $`2L`$.
4. The prover shares $`\mathsf{G}_5`$ at nodes 0 to $`L - 1`$ and then $`L + 1`$ to $`2L`$: $`2L`$ values.
5. $`\mathsf{V}_a`$ takes $`\mathsf{cl}^{(a)}`$ less its shares at nodes 1 to $`L - 1`$ as its share at node $`L`$. Node 0 stays out of the sum.

**Table C3. The draws of a proof, in order**

| Stream | Draws |
|-|-|
| $`\mathsf{Weights}(\mathsf{sd})`$ with hidden coins, the first $`\mathsf{Chain}`$ under Fiat–Shamir | $`\mathsf{wt}_0, \dots, \mathsf{wt}_{\mathsf{nr}-1}`$ |
| $`\mathsf{ST}_1`$ | level 1: shares at nodes 17 to 31; level $`i \in \lbrace 2, 3, 4 \rbrace`$: at nodes 1 to $`\mathsf{L}_i - 1`$, then $`\mathsf{L}_i + 1`$ to $`2\mathsf{L}_i - 1`$; level 5: $`\mathsf{pu}`$, then shares at nodes 0 to $`\mathsf{L}_5 - 1`$, then $`\mathsf{L}_5 + 1`$ to $`2\mathsf{L}_5`$ |
| $`\mathsf{ST}_2`$ | level 5: $`\mathsf{pv}`$ |

The message $`\mathsf{M}_i`$ is the encodings of the values $`\mathsf{g}^{(2)}`$ of level $`i`$, in the order of the shares on $`\mathsf{ST}_1`$, with no header.

### The final test

**Algorithm C6 (finish, on the last point $`\mathsf{z} = \mathsf{pt}_5`$).**

1. $`\mathsf{V}_1`$ forms its *final pair* $`(\hat{\mathsf{u}}, \hat{\mathsf{g}}_1)`$: the value at $`\mathsf{z}`$ of $`\mathsf{pu}`$ and $`\bar{\mathsf{u}}`$ at nodes 0 to $`\mathsf{L}_5`$, and that of its shares at nodes 0 to $`2\mathsf{L}_5`$.
2. $`\mathsf{V}_2`$ forms $`(\hat{\mathsf{v}}, \hat{\mathsf{g}}_2)`$ likewise.
3. With hidden coins, $`\mathsf{V}_1`$ sends its pair to $`\mathsf{V}_2`$, which tests.
4. Under Fiat–Shamir, each verifier sends the other its pair and its last point. Each aborts (Proof) unless the two last points are equal, and then tests.
5. *Test:* abort (Proof) unless $`\hat{\mathsf{u}} \hat{\mathsf{v}} = \hat{\mathsf{g}}_1 + \hat{\mathsf{g}}_2`$.

Soundness requires the verifiers to compare their coins. A prover that gives $`\mathsf{V}_1`$ false digests leaves the two verifiers with different coins, and can then pass the test on false relations. With the comparison of step 4 and the MACs on the digests both removed, in a batch whose proof has an even block count, this needs only a name under which 16 parities are zero: $`2^{16}`$ answered plans on average (8,113 to 176,651 in three runs), with no search over the field.<sup>[measured](../code/experiments/attacks-nunatak/variants/chains-and-last-points.out)</sup> With the last points compared, the same dealing is refused ([run](../code/experiments/attacks-nunatak/variants/chains.out)). For other plans and in key generation no attack below a search near $`2^{127}`$ is known. The bounds need more than the comparison of last points, since a collision search finds two chains with one last point ([the proofs](../proofs/nunatak.md#3-key-generation)). The caller therefore also has the two verifiers compare their chains in full, out of the prover's reach: section 4 puts all six digests under the MACs of Algorithm 7, and section 7 under the tags of finals. A verifier opens its pair at a single point. Since no point is a node, $`\mathsf{pu}`$ and $`\mathsf{pv}`$ enter the pairs with nonzero weight, so each pair is uniform on its own.

**Table C4. The checks of a proof**

| Check | Made by | Abort |
|-|-|-|
| Each table has 16 times the lane's slots or relations | each role, at the start | Malformed |
| The first coin comes before level 1, and a point before each later level and at the finish; nothing comes after | each role | Order |
| The role has refused no earlier call | each role | Order |
| No point is a node | each role, for each point | Malformed |
| $`\mathsf{M}_i`$ has its count of values times the bytes of an element | $`\mathsf{V}_2`$ | Malformed |
| Each coefficient of a received element of $`\mathbb{E}_q`$ is below $`q`$ | $`\mathsf{V}_2`$ on each $`\mathsf{M}_i`$, and each verifier on the other's pair and last point | Malformed |
| Under Fiat–Shamir, the two last points are equal | $`\mathsf{V}_1`$ and $`\mathsf{V}_2`$ | Proof |
| The test of Algorithm C6 | $`\mathsf{V}_2`$, and under Fiat–Shamir $`\mathsf{V}_1`$ too | Proof |

## 6. Signing

After the message, the first signer $`E_1`$ and the second signer $`E_2`$ run *attempts*: they open linear values, test them in public, and check each other's values against tags that the dealer $`D`$ made before the message. The dealer takes no part. An attempt that passes the test is one pass of FIPS 204's signing loop on a nonce that the protocol chose, so its output verifies under any stock verifier. The distribution of the signatures differs from that of FIPS 204, as described after the test below.

### Names and constants

A signer's *own* piece is $`A`$ for $`E_1`$ and $`B`$ for $`E_2`$, and $`t`$ is the attempt's number in its batch $`\mathsf{sid}`$. $`H`$ and SampleInBall are those of FIPS 204, and $`\mu = H(\mathsf{tr} \Vert M', 64)`$ for the formatted message $`M'`$ of FIPS 204's Algorithm 2 (line 10), as its Algorithm 7 (line 6) computes it. Each signer forms $`M'`$ itself, in the pure form, from the context and the message that its caller approved, and takes no formatted string from outside. It refuses (Malformed) a context of more than 255 bytes, as lines 1 to 3 of that algorithm do, since the length takes one byte. $`X^j\mathbf{s}`$ multiplies each polynomial of $`\mathbf{s}`$ by $`X^j`$ in $`R_q`$. Products with the challenge $`c`$ are in $`R_q`$, also $`c\mathbf{t}_0`$, whose entries are then read as integers in $`(-q/2, q/2)`$ (each has size at most $`49 \cdot 2^{12}`$). The field $`\mathbb{E}_2`$ and its $`\mathsf{Draw}`$ are those of section 5. The opened values $`\psi_J`$ and $`\psi'_J`$, the response tag $`\varphi_J`$ and the tests (T1) to (T3) are defined below.

| Name | Value |
|-|-|
| window of (T1) | $`[3648, q - 3648)`$, that is $`[\kappa' + 16\beta, q - \kappa' - 16\beta)`$ |
| window of (T3) | $`[1696, q - 1696)`$, that is $`[\kappa + 8\beta, q - \kappa - 8\beta)`$ |
| rows of a vector tag | 9 |
| bits of each entry of $`\psi'_B`$ in message 2, and in message 4 | the top 16, and the low 7 |

### The dealer's tags

A signer sends tags with its values, and the other signer, the *checker* $`V`$, tests them. The checker and the dealer share the pair key $`K = K_A`$ if $`V = E_1`$ and $`K = K_B`$ if $`V = E_2`$. Both draw the checker's keys from it:

1. $`\chi_V`$: $`9 \times 2816`$ values, row after row, each by BelowQ from $`F(K; \mathsf{sid}, \texttt{nunatak/chi}, 0)`$.
2. $`\mathbf{K}_{V,j}`$ for $`j = 0, \dots, 255`$ in turn: 9 values each, by BelowQ from $`F(K; \mathsf{sid}, \texttt{nunatak/key-masks}, 0)`$.
3. For attempt $`t`$: $`\Delta`$ and then $`\zeta`$, two $`\mathsf{Draw}`$s in $`\mathbb{E}_2`$ from $`F(K; \mathsf{sid}, \texttt{nunatak/eta-key}, t)`$; and $`\mathbf{K}_t`$ and then $`\mathbf{K}'_t`$, 9 values each, by BelowQ from $`F(K; \mathsf{sid}, \texttt{nunatak/tag-masks}, t)`$.

For $`\mathbf{x} \in \mathbb{Z}_q^{1280}`$ and $`\mathbf{x}' \in \mathbb{Z}_q^{1536}`$, $`\chi_V(\mathbf{x}, \mathbf{x}')`$ is the product mod $`q`$ of $`\chi_V`$ with $`\mathbf{x}`$ stacked on $`\mathbf{x}'`$. A *vector tag* is such a product plus a mask: nine values, each in three bytes, least first (27 bytes). The dealer gives a signer with own piece $`J`$ its *signing tags*, under the other signer's keys as checker, as bytes in this order:

1. the *key tags* $`\mathbf{U}_j = \chi_V(8X^j\mathbf{s}_{1,J}, -16X^j\mathbf{s}_{2,J}) + \mathbf{K}_{V,j}`$ for $`j = 0, \dots, 255`$, once per batch (6,912 bytes);
2. for each attempt $`t`$ in turn (86 bytes): the *tag on* $`\nu_J`$, $`\zeta + \sum_{i=1}^{24} x_i\Delta^i`$ in $`\mathbb{E}_2`$, where $`x_i`$ is bytes $`32(i-1)`$ to $`32i - 1`$ of $`\mathsf{pack}(\nu_J, 4)`$ read as an element; the *nonce tag* $`\chi_V(\xi_J, \mathbf{0}) + \mathbf{K}_t`$; and the *commitment tag* $`\chi_V(\mathbf{0}, \xi'_J) + \mathbf{K}'_t`$.

A signer checks the length and range of its signing tags when the dealer's part arrives (section 4). The key tags add up to a tag on $`c\mathbf{s}`$: $`\sum_j c_j\mathbf{U}_j = \chi_V(8c\mathbf{s}_{1,J}, -16c\mathbf{s}_{2,J}) + \sum_j c_j\mathbf{K}_{V,j}`$, where $`c_j \in \lbrace 0, 1, -1 \rbrace`$ is coefficient $`j`$ of $`c`$. Both signers take the *MAC key* $`\mathsf{mk}`$, the first 32 bytes of $`F(K_C; \mathsf{sid}, \texttt{nunatak/online-mac}, 0)`$.

### What a signer holds

| For | Values |
|-|-|
| the key | $`\mathbf{s}_{1,J}, \mathbf{s}_{2,J}`$ mod $`q`$ for $`J`$ its own piece and $`C`$; $`\mathbf{t}_0`$ mod $`q`$; the public key and $`\mathsf{tr}`$ |
| the batch | $`\mathsf{sid}`$; its key tags $`\mathbf{U}_j`$; its keys $`\chi_V`$ and $`\mathbf{K}_{V,j}`$ as checker; $`\mathsf{mk}`$ |
| attempt $`t`$, for $`J`$ its own piece and $`C`$ | $`\xi_J`$ and $`\mathbf{u}_J`$ of the attempt's nonce; $`\mathbf{m}_J`$; $`\xi'_J`$ |
| attempt $`t`$ | the nonce's rounding $`\mathbf{g}`$; $`\nu_J`$ of its own piece; $`\hat{\mathbf{w}}_1`$; its three tags from $`D`$; its keys $`\Delta, \zeta, \mathbf{K}_t, \mathbf{K}'_t`$ as checker |

A party does not start on a share with a vector of another length, or with a value of a piece or of $`\mathbf{t}_0`$ that is $`q`$ or more. This is the caller's error, and no abort.

### Messages

The *top value* of an entry $`x`$ of $`\psi'_B`$ is $`\lfloor x/128 \rfloor \le 65472`$. It leaves 128 candidates for $`x`$, except that 65472 names only $`q - 1`$.

| Message | From | Body | Bytes with the MAC |
|-|-|-|-|
| 1 | $`E_1`$ | $`\mathsf{pack}(\nu_A, 4)`$ (768), its tag (32) | 832 |
| 2 | $`E_2`$ | $`\mathsf{pack}(\nu_B, 4)`$ (768), its tag (32), the top values of $`\psi'_B`$ by $`\mathsf{pack}(\cdot, 16)`$ (3072) | 3904 |
| 3 | $`E_1`$ | $`\mathsf{pack}(\psi'_A, 23)`$ (4416), $`\mathsf{pack}(\psi_A, 23)`$ (3680), $`\varphi_A`$ (27) | 8155 |
| 4, release | $`E_2`$ | the byte 1, $`\mathsf{pack}(\psi'_B \bmod 128, 7)`$ (1344), $`\mathsf{pack}(\psi_B, 23)`$ (3680), $`\varphi_B`$ (27), $`\mathsf{pack}(\mathbf{u}_B, 3)`$ (480), $`\mathsf{pack}(\mathbf{m}_B + 171, 9)`$ (1440) | 7004 |
| 4, reject | $`E_2`$ | the byte 0 | 33 |
| close, in place of 3 | $`E_1`$ | none | 32 |
| skip, in place of 4 | $`E_2`$ | none | 32 |

The transcript of attempt $`t`$ starts as $`\mathsf{T}_0 = \mathsf{sid} \Vert \mathsf{le}_{32}(t) \Vert \mathsf{le}_{64}(\lvert M' \rvert) \Vert M'`$. Message $`i`$ is its body followed by the MAC under $`\mathsf{mk}`$, with the label "nunatak/sign-" and the digit $`i`$, on $`\mathsf{T}_{i-1}`$ and the body, and $`\mathsf{T}_i`$ is $`\mathsf{T}_{i-1}`$ followed by message $`i`$. The close is $`\mathsf{MAC}(\mathsf{mk}, \texttt{nunatak/sign-close}, \mathsf{T}_2)`$, and the skip is $`\mathsf{MAC}(\mathsf{mk}, \texttt{nunatak/sign-skip}, \mathsf{T}_3)`$.

### The test

Window checks every $`\psi'`$ between two ends at once:

```text
Window(lo, hi, w1, ct0):                          # lo, hi: integer vectors with lo <= hi
  if any i with lo[i] < 3648 or hi[i] >= q - 3648: return false
  hints = number of i with
            (hi[i] + w1[i] - 8G + 432) // 16 + ct0[i] > gamma2
         or -((429 - (lo[i] + w1[i] - 8G)) // 16) + ct0[i] <= -gamma2
  return hints <= 55

Test(psi, psi', w1, ct0) = Window(psi', psi', w1, ct0) and all(1696 <= psi[i] < q - 1696)

Early(psi'_A, psi'_C, top, w1, ct0):              # E1's test on what message 2 shows
  lo[i] = (psi'_A[i] + psi'_C[i] + 128 top[i]) mod q
  hi[i] = lo[i] + (0 if top[i] = 65472 else 127)  # no reduction mod q
  return Window(lo, hi, w1, ct0)
```

// is the floor of the quotient. The first part of Window is (T1), the count is (T2), and the range of $`\psi`$ is (T3). The terms $`432 = 16 \cdot 27`$ and $`429 = 16 \cdot 24 + 45`$ cover the sums of the three masks $`\mathbf{m}'_J`$ and the three dithers $`\mathbf{u}'_J`$.

The test keeps each coefficient of $`\mathbf{z}`$ between −524,076 and 524,077, where FIPS 204 allows a size up to 524,091. So 29 values per coefficient are never output, and about 3.5% of stock signatures have such a coefficient. At each end 1,026 more values are thinned out, mostly by the masks, so Nunatak's signatures can be told from stock ones: the largest coefficient exceeds 523,564 in size in 72% of stock signatures and in 16% of Nunatak's,<sup>[computed](../code/calc/variants/nunatak_ends.py)</sup> and runs of 1,000 signatures each gave 71% and 15%.<sup>[measured](../code/experiments/attacks-nunatak/tests/told.rs)</sup>

### The steps of an attempt

Each signer's caller *approves* $`M'`$, under one key and one set of roles, before the signer sends anything on it. A *session* is a run of attempts on one $`M'`$ under one set of roles. An approval at $`E_2`$ names the key by $`\mathsf{tr}`$, the roles and $`M'`$, and keeps a copy of the party's two pair keys. Only $`E_2`$ of the roles makes one (Malformed). It outlives an abort and can serve one session after another, until its first release. The marks spent and busy, kept for a nonce, and released, kept for an approval and for a session, are defined by the rules of use below.

Both signers compute the challenge the same way: $`\mathbf{w}_1 = \hat{\mathbf{w}}_1 - \nu_A - \nu_B \bmod 16`$, $`\tilde{c} = H(\mu \Vert \mathrm{w1Encode}(\mathbf{w}_1), 48)`$ and $`c = \mathrm{SampleInBall}(\tilde{c})`$. SampleInBall reads at most 256 bytes here. If they run out, which has chance $`2^{-425}`$ for a random hash, the signers go on with the entries placed so far. This is safe: both hold the same $`c`$, the theorems hold for every hash, and $`E_1`$ outputs nothing on such a challenge. If ExpandA passes its bound of 336 candidates for an entry ($`2^{-542}`$ a key), key generation ends on the matrix as far as it is filled, and no party starts on the share. For $`J`$ its own piece and $`C`$ a signer computes $`\psi_J = \xi_J + 8c\mathbf{s}_{1,J} \bmod q`$ and $`\psi'_J = \xi'_J - 16c\mathbf{s}_{2,J} \bmod q`$. The *response tag* $`\varphi_J`$ of the signer with own piece $`J`$ is the sum mod $`q`$ of its nonce tag, its commitment tag and $`\sum_j c_j\mathbf{U}_j`$. The checker accepts it if $`\varphi_J = \chi_V(\psi_J, \psi'_J) + \mathbf{K}_t + \mathbf{K}'_t + \sum_j c_j\mathbf{K}_{V,j} \bmod q`$.

```text
E1.Start(M'):
 1. Mark the attempt used and its nonce busy.
    If a held vector has the wrong length: drop the nonce, and abort Malformed.
 2. mu = H(tr || M', 64). Send message 1 on body pack(nu_A, 4) || tag on nu_A.

E2.Answer(M', m1):
 1. If the attempt is used, or its nonce is spent, busy or named by the batch in work: abort Used.
 2. If len(m1) != 832: abort Malformed.  If the MAC fails: abort Mac.
 3. Mark the attempt used and the nonce busy.
 4. If a held vector has the wrong length: drop the nonce, and abort Malformed.
    nu_A = the 1536 values of bytes 0..767.  If the tag at bytes 768..799 is not
    zeta + sum x_i Delta^i on nu_A: drop the nonce, and abort Tag.
 5. mu = H(tr || M', 64); compute w1, c, and psi_J, psi'_J for J in {B, C}.
 6. Send message 2 on body pack(nu_B, 4) || tag on nu_B || pack(psi'_B // 128, 16).

E1.Open(m2):
 1. If the nonce is spent: abort Used.  If the batch or key is not that of Start: abort Order.
 2. If len(m2) != 3904: abort Malformed.  If the MAC fails: abort Mac.
 3. If a top value exceeds 65472: abort Malformed.  If the tag on nu_B fails: abort Tag.
 4. Compute w1, c~, c, psi_J and psi'_J for J in {A, C}, and c t0.
 5. If not Early(psi'_A, psi'_C, top, w1, c t0): send the close, which ends the attempt,
    and clear the nonce's mark busy.
 6. Mark the nonce spent.  Send message 3 on body
    pack(psi'_A, 23) || pack(psi_A, 23) || phi_A.

E2.Close(close):
 1. If the batch or key is not that of Answer: abort Order.
 2. If len(close) != 32: abort Malformed.  If it is not the close of T_2: abort Mac.
 3. End the attempt, and clear the nonce's mark busy.

E2.Test(m3):
 1. If the nonce is spent: abort Used.  Mark it spent.
    If the batch or key is not that of Answer: abort Order.
 2. If len(m3) != 8155: abort Malformed.  If the MAC fails: abort Mac.
 3. If an entry of psi'_A or psi_A or of phi_A is q or more: abort Malformed.
 4. If phi_A fails: abort Tag.
 5. psi = psi_A + psi_B + psi_C mod q, psi' = psi'_A + psi'_B + psi'_C mod q.
 6. If Test(psi, psi', w1, c t0): mark the approval and the session released, and send the
    release on body 1 || pack(psi'_B mod 128, 7) || pack(psi_B, 23) || phi_B
    || pack(u_B, 3) || pack(m_B + 171, 9).
    Else send the reject on body 0.

E2.Skip(m3):                   # in place of Test once the approval or the session is released
 1. As E2.Test, steps 1 and 2.
 2. Send the skip.

E1.Finish(m4):
 1. If the batch or key is not that of Start: abort Order.
 2. Unless len(m4) = 7004 and m4[0] = 1, or len(m4) = 33 and m4[0] = 0: abort Malformed.
 3. If the MAC fails: abort Mac.  On the reject, end the attempt with no signature.
 4. psi'_B = 128 top + low, with low the 7-bit values of m4.  If an entry of psi'_B, psi_B or phi_B is q or more, or an
    entry of m_B + 171 is 342 or more: abort Malformed.
 5. If phi_B fails: abort Tag.
 6. Form psi and psi' as in E2.Test, step 5.  If not Test(psi, psi', w1, c t0): abort Verify.
 7. For each i: v = psi[i] + g[i] - u_A[i] - u_B[i] - u_C[i].  If v mod 8 != 0 for some i:
    abort Verify.  z[i] = v / 8 - G - m_A[i] - m_B[i] - m_C[i].
 8. h[i] = 1 where HighBits((A z - c t1 2^d)[i]) != w1[i].  Unless UseHint(h, A z - c t1 2^d)
    = w1, max |z[i]| < gamma1 - beta and h has at most 55 ones: abort Verify.
 9. sig = sigEncode(c~, z, h).  Unless Verify_internal(pk, M', sig): abort Verify.
10. Output sig.

E1.Skipped(skip):
 1. If the batch or key is not that of Start: abort Order.
 2. If len(skip) != 32: abort Malformed.  If it is not the skip of T_3: abort Mac.
 3. End the attempt with no signature.
```

An abort in signing ends the session: the signer sends nothing more in it, and every attempt in flight drops its nonce. Only a refusal to make an approval, and a refusal of a call to sign for its roles or its $`w`$ (below), leave the session as it is. A closed attempt never goes on. Verify_internal reads $`M'`$ only through $`\mu`$, so step 9 may start from $`\mu`$. $`\mathbf{w}_1`$ is public once a signer unmasks it. The division by 8, the tests and the comparisons of MACs, tags and pair keys have no branch on a secret; only their verdicts are public.

| Attempt | Bytes from $`E_1`$ | Bytes from $`E_2`$ |
|-|-|-|
| released | 8,987 | 10,908 |
| rejected | 8,987 | 3,937 |
| skipped | 8,987 | 3,936 |
| closed | 864 | 3,904 |

The counts leave out the frames below.

### Rules of use

Each signer keeps records. For each nonce they hold the batch that made it, its number there, its roles and $`\mathbf{g}`$, and two marks: *spent* (no attempt may use it again) and *busy* (an attempt on it is in flight). For each attempt they hold its batch, number and nonce, $`\hat{\mathbf{w}}_1`$, the dealer's tags, and a mark *used*. A signer also keeps the $`\mathsf{sid}`$ of each batch in which it has sent a body (section 4). At $`E_2`$ each approval and the session in work carry a mark *released* (an attempt was released under them). These records live only in memory and are never copied or restored.

- An attempt serves one $`M'`$, once. Before its first message on an attempt, a signer records the attempt as used and its nonce as busy, and it refuses a used attempt (Used). A message 1 may come from anyone until its MAC holds. So $`E_2`$ tests its length and MAC, which need only $`\mathsf{mk}`$, before it expands anything else of the batch or the attempt. For a message that fails them (Malformed, Mac) it marks nothing but the nonces that the end of the session drops (below), and computes at most two hashes, $`\mathsf{mk}`$ and the MAC. A false tag under a MAC that holds uses the attempt and drops its nonce.
- A nonce has one live attempt at a time, across all sessions and approvals, since two responses on one nonce under two challenges give $`\mathbf{s}_1`$.<sup>[measured](../code/experiments/attacks-nunatak/tests/spent.rs)</sup> $`E_1`$ starts attempts only on nonces that are neither busy nor spent. $`E_2`$ refuses (Used) a start on a spent or busy nonce. Were $`E_2`$ to answer a start on a busy nonce, with that start ending the attempt in flight, 16 processes of $`E_1`$ would open one nonce under several challenges with nobody corrupt. On a variant of the crate, 383 differences for each piece, beside 439 signatures in all, gave the key,<sup>[measured](../code/experiments/attacks-nunatak/variants/busy-nonce.out)</sup> and on a model at the design's sizes 312 signatures did.<sup>[measured](../code/calc/security/resets-nunatak-signing.py)</sup> As built $`E_2`$ refuses the start (Used), and no nonce is opened twice.<sup>measured: [attack](../code/experiments/attacks-nunatak/tests/busy.rs), [crate](../code/nunatak/tests/twins.rs); [argument](../proofs/nunatak-resets.md#4-what-loses-the-key)</sup> So only a close under $`E_1`$'s MAC frees a nonce for a further attempt, and beside an honest $`E_2`$ two processes of $`E_1`$ open no nonce under two challenges.
- A signer has one session in work, in either role, and a session that begins ends the one in work. So every attempt in flight belongs to that one session, and the checks of the rule above reach it. A signer never keeps two sessions side by side, one for each approval.
- A nonce serves an attempt or a batch, never both at once. A signer refuses (Used) a plan that names a busy nonce. On a nonce that its batch in work names, $`E_1`$ starts nothing and $`E_2`$ refuses a start (Used).
- A signer accepts a nonce, as an old nonce of a plan or in a start, only if the batch that made it has finished at that signer (section 4). Until then, and after that batch fails, the nonce counts as dropped.
- $`E_1`$ records the nonce as spent before it sends message 3, and $`E_2`$ before it tests or skips message 3. A close never clears a nonce's record as spent.
- An attempt is *in flight* at a signer from the step in which that signer marks it used until it ends there. A session that ends, also by an abort or a timeout, *drops* the nonce of each attempt in flight: the signer marks it as spent. An attempt whose nonce was dropped goes no further (Open and Test, step 1).
- While it has no session and no batch in work, a signer may forget used attempts, spent nonces with their attempts, and batches with no attempt left to start, apart from their $`\mathsf{sid}`$. It refuses a name that it has forgotten as one that it never kept (Order, in place of Used). A batch that $`E_2`$ has only answered is not yet in work (section 4), so a plan from anyone does not hold up forgetting. Each choice left to a build (the order of tests, the calls at which it forgets, the attempts that $`E_1`$ picks for a set, what a refused call ends) follows from marks, calls and verdicts alone ([rule (O4)](../proofs/nunatak-aborts.md#1-the-claim)).
- A caller may *discard* all that its signer holds under given roles, for when the two signers no longer agree on what is ready (Limits, below). The signer gives up its session and its batch under the given roles, as on a timeout, while work under other roles goes on. It then drops every nonce under the given roles. It forgets at once if no work is left, and otherwise at a later time with none (the rule above), so that only the $`\mathsf{sid}`$ of each of their batches stays. The mark released of an approval stays. Both callers discard, and start again from a new batch.

Section 4 gives the rules on a batch that names a nonce again, repeats a name or does not finish.

### Sessions and sets of parallel attempts

In a session $`E_1`$ starts sets of $`w`$ attempts at once, each on its own nonce, and with $`w = 1`$ this is one attempt at a time. The signers exchange *frames*. A frame is one byte (1 if it begins a session, else 0), $`\mathsf{le}_{32}`$ of the number of items, and the items. An item is its kind byte, then the name below, then $`\mathsf{le}_{32}`$ of the length of its message, and the message. A start names its batch in full, since a signer may hold several. The other items name an attempt by its *position*, $`\mathsf{le}_{32}`$ of the number of starts before its own in the session.

| Kind byte | Item | From | Name | Message |
|-|-|-|-|-|
| 0 | start | $`E_1`$ | $`\mathsf{sid} \Vert \mathsf{le}_{32}(t)`$ | 1 |
| 1 | open | $`E_1`$ | position | 3 |
| 2 | close | $`E_1`$ | position | close |
| 3 | answer | $`E_2`$ | position | 2 |
| 4 | release | $`E_2`$ | position | 4, release |
| 5 | reject | $`E_2`$ | position | 4, reject |
| 6 | skip | $`E_2`$ | position | skip |

A signer refuses (Malformed) a first byte above 1 from $`E_1`$ or above 0 from $`E_2`$, more than 64 items, a frame of $`E_1`$ with first byte 0 and no item (it has no MAC, and $`E_1`$ sends none), a kind that the other signer does not send, a kind that its message does not match, and a frame that its count and lengths do not fill exactly. It refuses (Order) a start that names no attempt of its own under the session's roles, and another item whose attempt does not wait for it. Before all these tests, $`E_1`$ refuses (Order) a frame that comes with no session in work. Before it takes any item, $`E_1`$ refuses (Order) unless the frame has one item for each attempt in flight and no other.

$`E_2`$ takes each frame under an approval, and first refuses (Order) an approval for another key or with other pair keys. A frame whose first byte is 1 ends the session in work and begins one on the approval's $`M'`$ and roles; $`E_2`$ refuses it (Order) unless its first item is a start under these roles. Then $`E_2`$ runs step 2 of Answer on that start before it begins the session, and so ahead of the start's other checks. A frame whose first byte is 0 goes on with the session in work; $`E_2`$ refuses it (Order) if none is in work, or if the approval's $`M'`$ or roles are not the session's.

$`E_1`$ refuses (Malformed) roles that are not a permutation of the three parties, and a $`w`$ above 32, since one frame can hold a close and a start for each attempt of a set. It then refuses (Order) a call with $`w = 0`$, or under roles whose first signer is another party. These refusals keep the session in work, and a call that passes them ends it. It starts $`w`$ attempts or none, each unused, under the session's roles and on its own nonce that is not busy, spent or named by the batch in work; it aborts (Used) when it can start none and has nothing else to send.

1. $`E_1`$ sends $`w`$ starts.
2. $`E_2`$ answers each start.
3. $`E_1`$ takes each answer: an attempt whose early test can fail is closed, the others open. If none opens, the same frame starts the next $`w`$, after its closes.
4. $`E_2`$ takes closes and opens in order, tests the opened attempts in order, releases the first that passes, rejects those that fail before it, and skips those after it. It answers each frame that it does not refuse with one frame, which has no item if it took only closes.
5. $`E_1`$ takes a release and finishes the signature, which ends its session, or starts the next $`w`$ after rejects, skips or a frame with no item.

$`E_2`$ skips every open, and refuses every start (Order), that comes under a released approval or in a released session. The approval keeps its mark when a session ends, so one approval gives at most one signature, whatever sessions $`E_1`$ begins under it.<sup>[proof](../proofs/nunatak-hosts.md#6-one-consent-one-signature)</sup> A released session ends once none of its attempts is in flight.

### Limits

- Aborts are not identifiable. When a tag, MAC or proof fails, all an honest party learns is that one of the other two cheated, that the network tampered with a message or injected one, or that the callers disagree on an input such as $`M'`$ or the share.
- A signer holds its records in memory and never persists them. When its seed and clock repeat together (a restored snapshot, a cloned machine), its fresh string $`n_{E_1}`$ or $`n_{E_2}`$ repeats as well (section 4). $`\mathsf{sid}`$ and its nonces may then recur while the records are gone, and the key is revealed with no release. From two messages 2 of one attempt under two challenges one learns $`16(c - c')\mathbf{s}_2`$ up to 127 at each place. On the crate, five or six attempts like this recovered five polynomials of $`\mathbf{s}_2`$ and, using $`\mathbf{t}`$ too, the key.<sup>[measured](../code/experiments/attacks-nunatak/tests/repeats.rs)</sup> Two messages 3 leak $`8(c - c')\mathbf{s}_1`$. The caller must make sure the pair never repeats, for instance by supplying as the clock a counter that never returns a value twice, across restarts, restores and clones. A counter in the caller's own store survives restarts only. Against a restored store and a second party on a share, it counts on the duties of section 7. No choice of clock protects against a copy of a running signer, cloned or resumed from a snapshot, which has the same nonces under old records, so the caller never clones or restores a running signer (rules of use, above).
- When they arrive, the dealer's signing tags are checked for length and range only, so a corrupt dealer can drive attempts into Tag aborts that appear to be the honest signer's fault.<sup>[measured](../code/experiments/attacks-nunatak/tests/stalls.rs)</sup> Those aborts leak nothing about the key. Checking a tag is a linear test, so its verdict is a function of $`c`$ and the dealer's own errors only, and in [the proof of Theorem 1](../proofs/nunatak.md#14-the-theorem) the attacker is given $`c`$ (step G1 handles these aborts).
- Denial of service by the network is cheap.<sup>[measured](../code/experiments/attacks-nunatak/tests/stalls.rs)</sup> Changing, adding or withholding one message is enough to end the session in work, dropping the nonce of every attempt in flight, or to end the batch in work, possibly dropping the old nonces that the batch names. It can also leave a nonce free at $`E_1`$ but spent at $`E_2`$: the next plan or set naming this nonce fails, and $`E_1`$ drops the other nonces it contains.
- If a message is lost, the two signers may hold different state until both callers discard.<sup>[measured](../code/experiments/attacks-nunatak/tests/stalls.rs)</sup> When a start is lost, $`E_1`$ drops the nonce at its timeout while $`E_2`$ still has the nonce, its attempts and the key tags of their batches. The last body of a batch belongs to $`E_1`$. If that body is lost or changed, $`E_1`$ keeps a batch that $`E_2`$ never kept, and each set starting one of its attempts fails.
- The dealer is stateless, so it repeats its work on each replay of a tagged request.<sup>[measured](../code/experiments/attacks-nunatak/variants/batch-limits.out)</sup> Admitting and rate-limiting the requests is its caller's job. Setting aside this and the two limits above, an outsider holding no key uses up no prepared attempt or nonce. It also cannot get the dealer to work on a request it crafted itself.
- The network can use up an approval at $`E_2`$ without a signature being produced.<sup>[measured](../code/experiments/attacks-nunatak/tests/stalls.rs)</sup> Adding one item to a frame behind an open that passes causes $`E_2`$ to mark the approval as released and abort before sending the release, and a release that is dropped leaves $`E_1`$ with nothing to finish. $`E_2`$'s caller cannot distinguish a dropped release from one that $`E_1`$ took, so approving $`M'`$ again may produce a second signature.
- A signer remembers for good the $`\mathsf{sid}`$ of every batch it has run, at 64 bytes each. A corrupt $`E_1`$ can get $`E_2`$ to keep batches that no session uses,<sup>[measured](../code/experiments/attacks-nunatak/variants/batch-limits.out)</sup> and can hold a session open, and for as long as it is open $`E_2`$ forgets nothing. The protocol places no bound on this. The caller of $`E_2`$ sets one, through the rate at which it lets $`E_2`$ answer plans, through its timeouts and through discarding. A plan is sent without a MAC, and $`E_2`$ accepts it from anyone and keeps the session in work. A replayed request to deal and a refused message of a batch also keep the session, and a refused frame keeps the batch. For that reason only a frame or a body that $`E_2`$ does not refuse may restart the timeout of its session or batch.
- An approval is usable only by a party holding its maker's key and pair keys.<sup>[Lean, for two shares of one party number whose pair keys differ](../lean/ties/Refine/Nunatak/Main.lean)</sup> The Lean result is on one call of `cosign`, with 64-bit words, a message under 2^29 bytes and a party that holds at most 2^20 batches. No game plays two shares. If the pair keys were not tested, an approval on a false share would produce a signature under the true key.<sup>[measured](../code/experiments/attacks-nunatak/variants/approval-share.toml)</sup> When a new run has a new seed or clock, its pair key toward an honest peer is a different one, so the pair differs: its fresh string differs, so sid differs barring a collision of SHA3-512, and the KMAC output from which that pair key is derived then differs except with probability $`2^{-256}`$ (section 7, [Generation](#generation)). This takes the seeds and ML-KEM secrets of both ends of the link to stay secret, and the bound has terms for ML-KEM besides.<sup>[proof (Lemma F)](../proofs/nunatak-import.md#5-approvals-and-new-runs)</sup> An approval does not say who holds the numbers, and the approval of $`E_1`$ is the call to sign. An import needs only pk, so section 7 assigns the caller a duty regarding consents and second shares.
- A corrupt $`E_2`$ can release two attempts in one frame. Finish then runs on both at $`E_1`$, which outputs one signature, the one from the release that is last in the frame.

Section 7 gives the limits of key generation.

## 7. Key generation and import

This section specifies key generation among the three parties with no trusted party, and the import of a stock ML-DSA-65 key that its owner splits. Both end in the same share, which signing takes. The code is [nunatak/src/keygen.rs](../code/nunatak/src/keygen.rs), and ML-KEM runs through [nunatak/src/ext.rs](../code/nunatak/src/ext.rs).

### Building blocks

Parties, roles, pieces and pair keys are those of section 1, so the pair key of parties $`i \ne j`$ is $`K_{3 - i - j}`$. The hashes, samplers and pack are those of section 2, and a reader of pack(·, 23) refuses (Malformed) a value of $`q`$ or more. The proofs are those of section 5 over $`\mathbb{E}_q`$. This section adds three names.

| Name | Definition |
|-|-|
| One(J, label, j) | the first 32 bytes of F($`K_J`$; sid, label, j): a key of one use |
| KEM | ML-KEM-1024 ([FIPS 203](https://doi.org/10.6028/NIST.FIPS.203)). An encapsulation key ek has 1,568 bytes, a ciphertext ct 1,568 and a shared secret 32 |
| Pub($`\rho`$, $`\mathbf{t}`$) | pk = pkEncode($`\rho`$, $`\mathbf{t}_1`$) and $`\mathbf{t}_0 \bmod q`$, for $`(\mathbf{t}_1, \mathbf{t}_0)`$ = Power2Round($`\mathbf{t}`$), as in FIPS 204's key generation |

A piece is 2,816 values mod $`q`$, the 1,280 of $`\mathbf{s}_1`$ and then the 1,536 of $`\mathbf{s}_2`$. Value $`c`$ of the key is $`3x + x' - 4`$ for two *digits* in $`\mathbb{Z}_3`$, $`x`$ numbered $`2c`$ and $`x'`$ numbered $`2c + 1`$, and digit $`e`$ is $`x_A[e] + x_B[e] + x_C[e] \bmod 3`$. The dealt value for digit $`e`$ and $`v \in \lbrace 1, 2 \rbrace`$ has place $`2e + v - 1`$.

### Messages

A party's reply in a round holds its messages to the other two in increasing order of party; in rounds 0 and 1 it is one message to both. The coordinator only relays them: a party's input for the next round is that round's number in one byte, then the messages sent to it in increasing order of party. Round 2 is the exception: its input is the two other parties' messages of round 1, which the caller has checked, and it has no number.

The input of round 0 is empty. The messages of the last round reach each party in the *last delivery*, which has the number 9 (4 in an import) and gets no reply. A party refuses (Order) an input that names another round, a round after its last, and a last delivery before it. It then refuses (Malformed) an input whose messages do not have the lengths of the table below. In an import each message of round 2 is an opening of $`\mathbf{t}`$, as in the row of round 7 but from each party, and those of round 3 are as in round 8. Proofs 0 to 2 and their digests are defined under "The three proofs", and keyed hashes, echoes and piece hashes under "Openings, piece hashes and echo".

From round 2 on, a message whose body is not empty goes as (body ⊕ pad) ‖ tag. For a message from $`i`$ to $`j`$ in round $`\mathsf{r}`$, with $`J = 3 - i - j`$ and the place $`\mathsf{pl} = 3\mathsf{r} + i`$:

- tag = MAC(One($`J`$, "nunatak/keygen-link", $`\mathsf{pl}`$), "nunatak/keygen-link", heads ‖ body), where the heads are, in this order: from a signer $`E_\epsilon`$ of a generation, its $`\delta_\epsilon`$; and in a message that carries a final of proof $`\mathsf{p}`$, the digests $`\mathsf{dg}_0 \Vert \dots \Vert \mathsf{dg}_5`$ of that proof (384 bytes, below). A message with neither has no heads;
- pad is the first len(body) bytes of F($`K_J`$; SHA3-512(sid ‖ tag), "nunatak/keygen-pad", $`\mathsf{pl}`$).

Here $`\delta_\epsilon`$ is the signer's *digest of the dealing*, the 64 bytes Digest(One($`J`$, "nunatak/keygen-held", 0), "nunatak/keygen-held" ‖ pack($`\mathbf{o}^{(\epsilon)}`$, 23)) for the pair key $`K_J`$ of $`D`$ and $`E_\epsilon`$ ($`J = A`$ for $`E_1`$, $`B`$ for $`E_2`$). $`D`$ makes both, and each signer puts its own at the head of its first body to the other signer, which lacks $`K_J`$ and so can test no guess of $`\mathbf{o}^{(\epsilon)}`$ against it.

The receiver reads the tag, takes off the pad that it names, takes $`\delta_\epsilon`$ from the head of that first body, and refuses (Mac) unless the tag holds. So a third party that runs the network can neither read nor change a message between the other two.<sup>[measured](../code/nunatak/tests/keygen.rs)</sup> A party copied in the middle of a run sends two different bodies under different pads, and a copy of $`E_2`$ to which $`D`$ sends another $`\mathbf{o}^{(2)}`$ sends even an unchanged body under another pad.

The *levels* of a proof are its messages $`\mathsf{M}_1 \Vert \dots \Vert \mathsf{M}_5`$. A *final* is a verifier's pair of Algorithm C6 followed by its last point $`\mathsf{pt}_5`$, three elements of $`\mathbb{E}_q`$. A message that carries a final goes between the two verifiers of its proof, and its tag reads their digests of that proof, so it holds only if both hold the same digests: the tag compares all six, where the test of the proof compares only the last points. An *opening* of piece $`j`$ goes to party $`j`$: from party $`j + 1 \bmod 3`$ it is the value, and from party $`j + 2 \bmod 3`$ its keyed hash. The table gives bodies, and each message from round 2 on adds its tag of 32 bytes.

| Round | From, to | Body | Bytes |
|-|-|-|-|
| 0 | $`i`$ to both others | the fresh string $`n_i`$ ‖ ek for each $`j \gt i`$, in increasing order | 32 + 1,568 for each |
| 1 | $`i`$ to both others | a head with the run digest ‖ ct for each $`j \lt i`$, in increasing order | 85 + 1,568 for each |
| 2 | $`D`$ to $`E_2`$ | pack($`\mathbf{o}^{(2)}`$, 23) ‖ levels of proof 0 | 32,384 + 2,145 |
| 2 | $`D`$ to $`E_1`$; $`E_1`$ to $`D`$ | digests of proof 0; of proof 1 | 384 each |
| 2 | $`E_1`$ to $`E_2`$ | $`\delta_1`$ ‖ pack($`\mathbf{d}_1`$, 23) ‖ levels of proof 1 | 64 + 8,096 + 1,683 |
| 3 | $`D`$ to $`E_2`$; $`E_1`$ to $`E_2`$ | $`D`$'s final of proof 1; $`E_1`$'s final of proof 0 | 99 each |
| 3 | $`E_2`$ to $`D`$ | digests of proof 2 ‖ $`E_2`$'s final of proof 1 | 384 + 99 |
| 3 | $`E_2`$ to $`E_1`$ | $`\delta_2`$ ‖ pack($`\mathbf{d}_2`$, 23) ‖ levels of proof 2 ‖ $`E_2`$'s final of proof 0 | 64 + 8,096 + 1,683 + 99 |
| 4 | $`D`$ to $`E_1`$; $`E_1`$ to $`D`$ | finals of proof 2 | 99 each |
| 5 | $`E_1`$, $`E_2`$ to each other party | opening of $`\rho`$ | 32 |
| 6 | $`D`$ to $`E_1`$, $`E_2`$ | opening of $`\rho`$ ‖ opening of $`\mathbf{t}`$ | 32 + 4,416 or 32 + 32 |
| 7 | $`E_1`$, $`E_2`$ to each other party | opening of $`\mathbf{t}`$ | 4,416 or 32 |
| 8 | each to each | echo ‖ piece hash of the receiver's missing piece | 64 + 64 |

### Generation

Each party $`i`$ holds a fresh seed $`\mathsf{fresh}_i`$ and a lasting secret $`\mathsf{id}_i`$ of its identity, 32 bytes each, the caller's clock and the roles, whose byte rb is $`3D + E_1`$ as in a plan (section 4). At the start the caller also gives the three parties' public *identity keys* $`\mathsf{ik}_0, \mathsf{ik}_1, \mathsf{ik}_2`$, byte strings of any length under which its links authenticate them (duties of the caller, below). The party keeps them, and round 1 takes these. Its *own seed* $`\mathsf{seed}_i`$ is the first 32 bytes of Digest($`\mathsf{id}_i`$, "nunatak/keygen-identity" ‖ $`\mathsf{fresh}_i`$ ‖ rb ‖ $`i`$ ‖ $`\mathsf{le}_{64}`$(len($`\mathsf{ik}_0`$)) ‖ $`\mathsf{ik}_0`$ ‖ $`\mathsf{le}_{64}`$(len($`\mathsf{ik}_1`$)) ‖ $`\mathsf{ik}_1`$ ‖ $`\mathsf{le}_{64}`$(len($`\mathsf{ik}_2`$)) ‖ $`\mathsf{ik}_2`$), with rb and $`i`$ in one byte each and rb = 0 in an import. So a party that knows or chose $`\mathsf{fresh}_i`$, but not $`\mathsf{id}_i`$, cannot tell what party $`i`$ draws, and a fresh seed that repeats under other roles, another number or another list gives other draws. Two imports on one list are kept apart by seed and clock alone. A party does not start with a number above 2, or, in a generation, with roles that are not a permutation of the three parties; in a generation this is the caller's error and no abort, and an import refuses as Malformed.

```text
Round 0, party i:
 1. n_i ← Hedge(seed_i, clock, first 32 bytes of Own(seed_i, "nunatak/keygen-hedge", 0))
 2. for each j > i: (d ‖ z) ← 64 bytes of Own(seed_i, "nunatak/keygen-kem", j); (ek, dk) ← KEM.KeyGen_internal(d, z)
 3. B0_i ← n_i ‖ the ek for each j > i, in increasing order; send B0_i to both others

Round 1, party i, with the ik_0, ik_1 and ik_2 that its seed read:
 1. before the input is read, refuse (Malformed) if an identity key is empty or two are equal
 2. for each j < i: ek ← the ek for i in B0_j; refuse (Malformed) if ek fails FIPS 203, 7.2; coins ← first 32 bytes of cSHAKE256 with customization "nunatak/kem-coins" on
    32 bytes of Own(seed_i, "nunatak/keygen-coins", j) ‖ ek
    (ss_{3-i-j}, ct) ← KEM.Encaps_internal(ek, coins)
 3. B1_i ← the ct for each j < i, in increasing order
 4. rd ← SHA3-512("nunatak/keygen-run" ‖ rb ‖ le64(len(ik_0)) ‖ ik_0 ‖ le64(len(ik_1)) ‖ ik_1 ‖ le64(len(ik_2)) ‖ ik_2
    ‖ B0_0 ‖ B0_1 ‖ B0_2), on the B0_i that party i kept from round 0 and the two that it took
 5. Bd_i ← "nunatak/keygen-bound" ‖ i (one byte) ‖ rd ‖ B1_i; send Bd_i to both others, under the caller's authentication

Round 2, first part, party i, on the two Bd_j that its caller has checked:
 1. for each j ≠ i, in increasing order: refuse (Malformed) unless len(Bd_j) = 85 + 1,568 j;
    refuse (Order) unless Bd_j starts with "nunatak/keygen-bound" ‖ j ‖ rd, for the party's own rd; B1_j ← the rest
 2. for each j > i: ss_{3-i-j} ← KEM.Decaps(dk for j, ct for i in B1_j)
 3. sid ← SHA3-512("nunatak/keygen" ‖ rb ‖ B0_0 ‖ B0_1 ‖ B0_2 ‖ B1_0 ‖ B1_1 ‖ B1_2)
 4. for each j ≠ i: K_{3-i-j} ← first 32 bytes of F(ss_{3-i-j}; sid, "nunatak/keygen-pair", 0)
```

The *run digest* rd binds rounds 0 and 1 to one run. A party goes on only if both others authenticated the digest that it formed itself. So an honest peer took the same three broadcasts of round 0, under the same roles and identity keys, and a message of an earlier run fails, since rd reads the receiver's new $`n_i`$. Round 0 needs no authentication of its own: a party that took another broadcast than an honest peer sent in this run may encapsulate to it, and then stops in round 2. A message that comes back to its sender fails even under a MAC key that both ends hold: lengths differ by sender, and the number in the head keeps this true apart from them. The digest has 64 bytes because it must resist collisions: a corrupt party picks its own fresh string in the views of both others. With the digest cut to four bytes, 52,656 calls gave the key.<sup>[measured](../code/experiments/attacks-nunatak/variants/short-run-digest.out)</sup>

Rounds 0 and 1 are broadcasts, so every party holds every encapsulation key and ciphertext, and sid binds all three shared secrets $`\mathsf{ss}`$. A party copied after round 0 and given another key or ciphertext on any link names another session. Each pair key reads sid, so the copy then holds another pair key on every link, even one whose shared secret is unchanged: it draws other values from both of its pair keys, and keeps other pair keys.

The name sid also reads each fresh string $`n_i`$, and so each party's clock. Two parties that use their seeds again reach the shared secret of the earlier run, but at a later clock they hold another pair key. So a second import of one key, under seeds used before, gives other pair keys than the first, and no tag key, mask or pad of a batch serves both.

The pair keys give these values, each from its own stream:

- $`x_J[e]`$ for the 5,632 digits, by Below(3, 2) from F($`K_J`$; sid, "nunatak/keygen-digit", 0);
- $`\mathbf{o}^{(1)}`$ for the 11,264 dealt places, by BelowQ from F($`K_A`$; sid, "nunatak/keygen-dealt", 0);
- $`s_J[c]`$ for $`J \in \lbrace A, B \rbrace`$ and the 2,816 values, by BelowQ from F($`K_J`$; sid, "nunatak/keygen-piece", 0);
- $`\rho_J`$ = One($`J`$, "nunatak/keygen-rho", 0).

For $`x_C = 0, 1, 2`$ put $`(\mathsf{k}_0, \mathsf{k}_1, \mathsf{k}_2) = (0, 1, 2)`$, $`(1, 1, -1)`$ and $`(2, -2, -1)`$, so that $`(a + x_C) \bmod 3 = \mathsf{k}_0 + \mathsf{k}_1[a = 1] + \mathsf{k}_2[a = 2]`$. For signer $`E_\epsilon`$, with its part $`\mathbf{o}^{(\epsilon)}`$ of the dealt values, and for value $`c`$ and $`t = 0, 1, 2, 3`$:

- $`\mathsf{u}^{(\epsilon)}[4c + t]`$ is $`3o^{(\epsilon)}[4c + t]`$ for $`t \lt 2`$ and $`o^{(\epsilon)}[4c + t]`$ after;
- $`\mathsf{v}[4c + t]`$ is $`\mathsf{k}_1, \mathsf{k}_2`$ of $`x_C[2c]`$, then $`\mathsf{k}_1, \mathsf{k}_2`$ of $`x_C[2c + 1]`$;
- $`d_\epsilon[c] = \sum_t \mathsf{u}^{(\epsilon)}[4c + t] \mathsf{v}[4c + t] - s_J[c]`$, with $`J = A`$ for $`E_1`$ and $`J = B`$ for $`E_2`$.

```text
Round 2, second part:
 D:  1. a ← x_A[e] + x_B[e] mod 3; o^(2)[2e + v - 1] ← [a = v] - o^(1)[2e + v - 1] mod q, for each digit e and v in {1, 2}
     2. delta_1, delta_2 ← the digests of o^(1) and o^(2)
     3. keep s_A, s_B; run proof 0; send its digests to E1, and pack(o^(2), 23) ‖ its levels to E2
 E1: 1. keep s_A; delta_1 ← the digest of o^(1); d_1 ← as above from o^(1) and x_C
     2. run proof 1; send its digests to D, and delta_1 ‖ pack(d_1, 23) ‖ its levels to E2
 E2: send nothing

Round 3:
 D:  1. as first verifier of proof 1, from E1's digests; send its final to E2
 E1: 1. as first verifier of proof 0, from D's digests; send its final to E2
 E2: 1. read o^(2), and delta_1 and d_1; delta_2 ← the digest of o^(2)
     2. as second verifier of proofs 0 and 1, from their messages
     3. keep s_B; d_2 ← as above from o^(2) and x_C; s_C[c] ← d_1[c] + d_2[c] + 3 x_C[2c] + x_C[2c + 1] - 4
     4. run proof 2; send its digests ‖ E2's final of proof 1 to D, and delta_2 ‖ pack(d_2, 23) ‖ its levels ‖ E2's final of proof 0 to E1

Round 4:
 D:  1. test proof 1 on E2's final
     2. as first verifier of proof 2, from E2's digests; send its final to E1
 E1: 1. test proof 0 on E2's final
     2. read delta_2 and d_2; as second verifier of proof 2; send its final to D
     3. s_C as E2 does
 E2: 1. test proof 0 on E1's final, then proof 1 on D's final

Round 5:
 D:  1. test proof 2 on E1's final; send nothing
 E1: 1. test proof 2 on D's final
 E1, E2: 2. send the openings of rho of the pieces they hold

Round 6:
 D:  1. take rho from E1's and E2's openings (below); expand A; t^(J) ← A s_{1,J} + s_{2,J} for J in {A, B}
     2. send each signer D's openings of rho and of t
 E1, E2: keep the other signer's opening of rho; send nothing

Round 7, E1 and E2:
 1. take rho from D's opening and the other signer's; keep D's opening of t for round 8; expand A; t^(J) for the two pieces held
 2. send the openings of t
 D sends nothing

Round 8, each party:
 1. take t from the openings of its missing piece (below); (pk, t0) ← Pub(rho, t)
 2. send each party j the echo and the piece hash of piece j

Last delivery, each party i:
 1. refuse (Mac) unless both echoes hold
 2. refuse (Key) unless the piece hashes of piece i from its two holders are equal
 3. keep the share: party number, its two pair keys, its two pieces with the salt of each, pk, t0 and the piece hash of piece i
```

A signer sends its openings of $`\rho`$ only after all its tests pass, and these openings are its word to $`D`$ that the check passed. $`D`$ sends nothing of $`\rho`$ or $`\mathbf{t}`$ before it holds both signers' openings.

### The three proofs

The proofs check $`\mathbf{o}^{(2)}`$, $`\mathbf{d}_1`$ and $`\mathbf{d}_2`$: each value satisfies one relation of section 5 over $`\mathbb{Z}_q`$ between the two parties that did not send it. The relations fill the 16 lanes in their natural order, lane after lane.

| Proof | Prover | $`\mathsf{V}_1`$: $`\mathsf{u}`$; $`\mathsf{l}_1`$ | $`\mathsf{V}_2`$: $`\mathsf{v}`$; $`\mathsf{l}_2`$ | Relations per lane, products of each |
|-|-|-|-|-|
| 0 | $`D`$ | $`E_1`$: $`[x_A[e] = i]`$ at entry $`3(2e + v - 1) + i`$; $`-\mathbf{o}^{(1)}`$ | $`E_2`$: $`[x_B[e] = v - i \bmod 3]`$; $`-\mathbf{o}^{(2)}`$ | 704, 3 |
| 1 | $`E_1`$ | $`D`$: $`\mathsf{u}^{(1)}`$; $`-s_A`$ | $`E_2`$: $`\mathsf{v}`$; $`-\mathbf{d}_1`$ | 176, 4 |
| 2 | $`E_2`$ | $`D`$: $`\mathsf{u}^{(2)}`$; $`-s_B`$ | $`E_1`$: $`\mathsf{v}`$; $`-\mathbf{d}_2`$ | 176, 4 |

In proof $`\mathsf{p}`$, the stream that the prover shares with a verifier ($`\mathsf{ST}_1`$ or $`\mathsf{ST}_2`$) is F($`K_J`$; sid, "nunatak/keygen-proof", $`\mathsf{p}`$) for their pair key $`K_J`$. The proof's salt is One($`J`$, "nunatak/keygen-salt", $`\mathsf{p}`$) for the pair key $`K_J`$ of the prover and $`\mathsf{V}_2`$, which $`\mathsf{V}_1`$ lacks. In proofs 1 and 2 this key of one use is not the salt itself: the salt is the first 32 bytes of Digest(One($`J`$, "nunatak/keygen-salt", $`\mathsf{p}`$), $`\delta_\epsilon`$) on the prover's $`\delta_\epsilon`$, so that a copy of a signer on another dealing hashes even an unchanged statement under a new salt, and $`D`$, which reads the digests, cannot tell that the statement is unchanged. The salt of proof 2, and hence its levels, depend on nothing that $`E_1`$ sends after round 1. Otherwise copies of $`E_2`$ that a corrupt $`E_1`$ fed other messages would send it other levels of proof 2 under one stream of $`K_B`$.<sup>[computed on a toy](../code/calc/variants/nunatak_copies_inputs.py)</sup> The *statement* st is the prover's bytes to $`\mathsf{V}_2`$ before the levels, without $`\delta_\epsilon`$: pack(·, 23) of $`\mathbf{o}^{(2)}`$, $`\mathbf{d}_1`$ or $`\mathbf{d}_2`$. The coins come by Fiat–Shamir, from the chain of section 2 on the digests below. Each digest reads sid first and then the proof's number p and its place i, one byte each, so that one call of the oracle tests a salt for one session and one place only:

```text
 1. dg_0 ← Digest(salt, sid ‖ p ‖ 0 ‖ st); the weights are Draws from Chain(sid, dg_0)
 2. for level i from 1 to 5:
      M_i ← the prover's message of level i, on the weights at i = 1 and on pt_(i-1) after
      dg_i ← Digest(salt, sid ‖ p ‖ i ‖ M_i); pt_i ← Coin on the chain after dg_i, whose encoding (33 bytes) then joins the chain

Prover: runs all five levels in one go; sends V2 st ‖ M_1 ‖ ... ‖ M_5, and V1 its digests dg_0 ‖ ... ‖ dg_5
V1:     takes the digests from the prover, runs its levels on those coins, and sends its final to V2
V2:     makes the digests from the st and M_i that it received, runs its levels, and sends its final to V1
Test:   each verifier, on the other's final: refuse (Malformed) an element that does not decode;
        refuse (Proof) unless the two last points are equal and the test of Algorithm C6 holds
```

If a digest that the prover gives $`\mathsf{V}_1`$ is not that of the level or statement as sent, the two verifiers hold different digests, and each refuses the other's final at its tag (Mac). A false level, or a statement that breaks a relation, that the prover hashed as sent fails the test of Algorithm C6 (Proof), except with small probability.

### Openings, piece hashes and echo

The opened bytes of piece $`j`$ are $`\rho_j`$ (32 bytes) or pack($`\mathbf{t}^{(j)}`$, 23) (4,416 bytes), where $`\mathbf{t}^{(j)} = \mathbf{A}\mathbf{s}_{1,j} + \mathbf{s}_{2,j}`$ is piece $`j`$ of $`\mathbf{t}`$. Their keyed hash is the MAC on them under One($`j + 1 \bmod 3`$, "nunatak/keygen-open", $`2j`$) for $`\rho`$, or with $`2j + 1`$ for $`\mathbf{t}`$, and the label "nunatak/keygen-open". The party that sends the value lacks that key.

```text
Take, party j, with the value from party j + 1 and the keyed hash from party j + 2:
 1. refuse (Key) unless the keyed hash of the value equals the one received, compared in constant time
 2. for rho: rho ← value ⊕ rho_{j+1} ⊕ rho_{j+2}
    for t: read t^(j) from the value; t ← t^(j) + the two pieces held

Echo from i to j: Digest(One(3 - i - j, "nunatak/keygen-echo", i),
                         "nunatak/keygen-echo" ‖ sid ‖ rho ‖ pack(t, 23) ‖ pack(piece 3 - i - j, 23))
The salt of piece J: One(J, "nunatak/keygen-seal", 0), which both holders keep beside the piece
The piece hash of piece J: Digest(its salt, "nunatak/keygen-seal" ‖ pack(piece J, 23))
```

The echo's key of one use names its sender, its receiver and its stage: the sender's number $`i`$ enters the key, only $`i`$ and $`j`$ hold the pair key, and the label "nunatak/keygen-echo" together with sid fixes the stage, since a run has one echo from each party to each other. An echo therefore fails if the network returns it to its sender or moves it to another receiver or run. It covers sid, $`\rho`$, $`\mathbf{t}`$ and the piece that both of its ends hold.

The party that lacks a piece lacks its salt, so it can compare piece hashes but not make one. A piece hash has 64 bytes, so that a holder of the salt cannot find two pieces with one hash, and it is taken only of a whole piece, 2,816 values below $`q`$, whose packing no other piece shares.

### Import

The owner of a stock secret key splits it with a fresh seed. Each party's bytes are pk (1,952) ‖ pack($`\mathbf{t}_0`$, 23) (4,416) ‖ pack(·, 23) of its two pieces in increasing order (8,096 each) ‖ SHA3-512("nunatak/keygen-handing" ‖ $`i`$ ‖ these 22,560 bytes) (64), with the party's number $`i`$ in one byte: 22,624 bytes in all. The digest has no key, so it catches slips and faults but not a writer who recomputes it. The echoes and piece hashes check that both copies of each piece agree, and the openings of $`\mathbf{t}`$ check that the pieces give the owner's $`\mathbf{t}`$. Neither check shows that the pieces sum to the key. A piece moved by $`(\mathbf{x}, -\mathbf{A}\mathbf{x})`$ at both its holders, for any $`\mathbf{x} \in R_q^\ell`$, passes every check once the digests of both holders' bytes are recomputed, which a false owner can do, as can anyone who reads these bytes; if a digest is left unchanged, the import refuses (Malformed).<sup>[measured](../code/experiments/attacks-nunatak/tests/moved.rs)</sup> Signers on such pieces release attempts that the test would refuse on the true pieces (52 of 62 releases), and all 62 still gave valid signatures once $`E_1`$ took $`\mathbf{x}`$ off.<sup>[measured](../code/experiments/attacks-nunatak/tests/moved.rs)</sup> A corrupt $`E_1`$ that knows $`\mathbf{x}`$ reads bounds on $`c\mathbf{s}_1`$ and $`c\mathbf{s}_2`$ from these releases, each of which takes one approval. In an import under new digests, 62 releases gave 21 true bounds, and 38,165 releases, out of 1,024,000 attempts on ideal batches with the pieces moved in memory, gave the key.<sup>[measured](../code/experiments/attacks-nunatak/results/moved.txt)</sup> The import therefore relies on the owner and on its links (duties of the caller, below).

```text
Split(sk, seed, ik_0, ik_1, ik_2), with a fresh, secret seed of 32 bytes for each split and the identity keys of the three holders:
 1. refuse (Malformed) unless len(sk) = 4,032, no ik_i is empty and no two are equal; seed' ← the first 32 bytes of
    Digest(seed, "nunatak/keygen-owner" ‖ sk ‖ for each i: le64(len(ik_i)) ‖ ik_i)
 2. (rho, K, tr, s_1, s_2, t_0) ← skDecode(sk)
 3. refuse (Malformed) unless each coefficient of s_1 and s_2 lies in [-4, 4]
 4. (pk, t_0') ← Pub(rho, A s_1 + s_2); refuse (Malformed) unless tr = H(pk, 64) and t_0' = t_0
 5. for i in {0, 1}: piece i ← 2,816 values by BelowQ from Own(seed', "nunatak/keygen-split", i)
 6. piece 2 ← (s_1, s_2) - piece 0 - piece 1 mod q
 7. erase seed', which gives pieces 0 and 1; give each party its bytes, closed by their digest

Import, party i, with its bytes, ik_0, ik_1, ik_2, fresh_i, id_i and the caller's clock:
 1. refuse (Malformed) unless the length is 22,624, the last 64 bytes are the digest for i and the bytes before them, each value is below q, and each value of t_0 lies in (-2^12, 2^12] mod q
 2. rho, t_1 ← pkDecode(pk); refuse (Malformed) unless Pub(rho, 2^13 t_1 + t_0) gives pk and t_0 back
 3. rounds 0 and 1 as in generation, with rb = 0
 4. round 2: test the two Bd_j, decapsulate, name the session and take the pair keys as in generation; expand A; send the openings of t of the two pieces held
 5. round 3: take t from the openings of the missing piece; refuse (Key) unless Pub(rho, t) gives the owner's pk and t_0;
    send the echo and the piece hash
 6. last delivery: as in generation
```

### The stored share

A party stores its share as one string of 23,682 bytes: the version byte 1, its number in one byte, pk, $`\mathbf{t}_0`$, the hash of the piece that it lacks, then for each held piece in increasing order the pair key, the salt, $`\mathbf{s}_1`$ and $`\mathbf{s}_2`$, and last the first 32 bytes of cSHAKE256 with customization "nunatak/stored-share" on all bytes before them. Each value takes three bytes, low byte first. A load refuses another length, a digest that differs (compared in constant time), another version, a number above 2 and a value of $`q`$ or more. The digest ties each piece to its place, pair key, number and pk. It stops slips of a host and faults at rest, and not a writer who puts a whole false string there.<sup>[measured](../code/nunatak/tests/store.rs)</sup>

### Duties of the caller

The steps of callers, owners and outsiders, with their inputs and tests, are listed in [Tables E to G of the proofs](../proofs/nunatak.md#6-hosts-owners-and-reports) and are binding. [The file on hosts](../proofs/nunatak-hosts.md#1-the-model) names eleven of these rules, X1 to X11, and proves what the tables give.

#### Runs of generation and import

1. The caller fixes the three identity keys before round 0, from its own knowledge and never from the network, and starts its party on them; the party keeps them for its own seed and for round 1. The key $`\mathsf{ik}_j`$ is the public key under which its links authenticate party $`j`$ (with MACs, the public name of the holder), and it is separate from $`\mathsf{id}_j`$. Where the links sign with ML-DSA, none of the keys is [blank](definitions.md#blank-keys). The three keys have three distinct holders, since a holder of two numbers would hold all three pieces.<sup>[measured](../code/experiments/attacks-nunatak/tests/keygen_peers.rs)</sup> The party itself tests only that the three strings differ and that none is empty. Where the links sign with ML-DSA, the caller also refuses a [blank key](definitions.md#blank-keys), under which anyone can sign for that number. The owner of an import refuses a blank key of a link too.
2. The caller of party $`i`$ authenticates the whole of $`\mathsf{Bd}_i`$ in one authentication under $`\mathsf{ik}_i`$, its own key (with MACs, one for each receiver), and under that key it authenticates no other bytes that start with "nunatak/keygen-bound". Before round 2 it checks each whole $`\mathsf{Bd}_j`$ under the $`\mathsf{ik}_j`$ on which it started the party, and gives round 2 the bytes that it checked. The party cannot see this check. If the authentication leaves out the head, or covers the head and the ciphertexts separately, the network can join old ciphertexts to a new head.<sup>[measured](../code/experiments/attacks-nunatak/tests/keygen_links.rs)</sup> If it leaves out the ciphertexts, the network can put its own behind a true head, with no leaked seed needed, and the corrupt party then holds the pair key of an honest party's other link.<sup>[measured](../code/experiments/attacks-nunatak/tests/keygen_links.rs)</sup> An untrusted coordinator may carry every round.
3. Each party's $`\mathsf{fresh}_i`$ is uniform, secret and new for each run, and the clock increases from one start to the next, across restarts too, so that a seed used again names a new session and gives new pair keys. A party whose run stops keeps nothing of it (in an import the owner keeps the bytes for a retry, below). The caller stops a run that waits past a timeout, and does not copy or restore a party's state in the middle of a run. The own seed reads no tenant, so a clone on the same draw and clock can store the share under another tenant. A caller with several tenants can close this in a generation: it takes as $`\mathsf{fresh}_i`$ the first 32 bytes of Digest under $`\mathsf{id}_i`$ on a label of its own, its draw and the tenant, and the run keeps this tenant. Then, on a list with at most one corrupt party, all processes at one honest number under one name hold one tenant.<sup>[proof](../proofs/nunatak-resets.md#5-key-generation)</sup>
4. When its run ends or stops, party $`i`$ erases $`\mathsf{seed}_i`$ and its ML-KEM secrets (d ‖ z, dk, coins and $`\mathsf{ss}`$), and the caller erases $`\mathsf{fresh}_i`$; none of these is stored or logged. With the messages of the run, $`\mathsf{seed}_i`$ gives both pair keys of party $`i`$, and in a generation its whole share.<sup>[measured](../code/experiments/attacks-nunatak/tests/keygen_seeds.rs)</sup>
5. Each party's $`\mathsf{id}_i`$ is 32 uniform bytes that last as long as the party's identity, across runs and restarts, and that no other party and no relay learns.

#### The owner of an import and its split

1. In an import the owner holds the whole key and is trusted to split it. It runs separately from all three parties, since a corrupt party on its machine would hold its link and could order both honest shares erased.<sup>[computed](../code/calc/variants/nunatak_hosts_limits.py)</sup>
2. The caller carries each party's bytes on a link that is private and authenticated. A corrupt party knows the plain bytes of each piece that it holds, so on a link that only hides bytes it could move the other copy too, except for the digest, which reads a piece that it lacks ([measured](../code/experiments/attacks-nunatak/tests/moved.rs): refused on such a link, and passed under new digests); no claim rests on this.
3. The seed of the split is uniform and secret, and serves one split. The caller forms it from fresh bytes and the value of the owner's counter, by Digest under a uniform secret of 32 bytes that the owner draws with the key of its links ([rule X10](../proofs/nunatak-hosts.md#7-writes-words-and-handings)). The pieces are derived from it together with the secret key and the list, so a seed that is guessed, or that repeats on another key or list, gives nothing through the pieces while Digest acts as a random oracle: seed' is the oracle's value at an input that holds sk, so it is uniform unless a call names sk, which is key recovery, or guesses seed', with probability $`2^{-256}`$ per call. This holds for classical calls, since a call of Digest that holds sk already gives a stock forgery.<sup>[proof](../proofs/nunatak-import.md#3-a-stored-share-is-matched)</sup> Against quantum queries, a known seed beside an owner that still signs costs the bound a factor for the depth of the queries, and the bound is void at $`2^{128}`$ queries from a depth of $`2^{60}`$, or of $`2^{30}`$ with the hybrid over the keys of $`2^{64}`$ batches<sup>[computed](../code/calc/terms/nilas_progress.py)</sup> ([Theorem G (c)](../proofs/nunatak-import.md#6-quantum-queries)). With the key left out of that input, a known seed gave the key to holders 0 and 1, and so did a repeat on a known key; with the list left out, a repeat on another list gave it.<sup>measured: [key](../code/experiments/attacks-nunatak/variants/split-reads-key.out), [list](../code/experiments/attacks-nunatak/variants/split-reads-list.out)</sup>
4. A seed used again on the same key and list gives the same bytes, and no step tests for such a repeat (under X10 none comes among splits that are handed, also on a stuck source), so a holder that receives them under two numbers has the key.<sup>[measured](../code/experiments/attacks-nunatak/tests/splits.rs)</sup> The dealt bytes name no list, and name the number only in their digest, so owner and parties fix the order of the list before the handing, the handing names the list, and a refusal is no reason to hand out other numbers.

#### Handing the bytes

The owner:

1. With each handing of the bytes, sends a number above all earlier ones and, to each party, a fresh secret key of 32 bytes. It stores each number before it sends it. A handing names its addressee by identity key and number, and the list of the split in order, all of which the party tests against the job that its caller gave for this owner and key ([rule X11](../proofs/nunatak-hosts.md#1-the-model)). The keys and coins under which handings and reports to the owner are sealed, and the 32-byte keys, are hashed from fresh bytes under stored secrets, one at the owner and one at each holder for each owner, each 32 bytes that are uniform and secret when drawn ([rule X10](../proofs/nunatak-hosts.md#7-writes-words-and-handings)). Otherwise known bytes at the owner open all three strings to a listener, and known bytes at one honest holder give the key beside a corrupt one. The owner's secret goes with the key of its links. A holder's secret lies in its store, is drawn anew with each key of the link and is replaced by its hash at each order, and whoever holds it counts as that holder, also after the owner's end. Each kind of handing, order and report starts with a label of its own.
2. Gives each party the same bytes under the same party number on a retry, since the bytes of a second number would give it all three pieces.<sup>[measured](../code/experiments/attacks-nunatak/tests/splits.rs)</sup> A slip of the owner's machine and a retry would do this unseen. Before a handing leaves, the owner therefore opens its sealed bytes again under the keys of this link, and sends nothing unless they equal the bytes that its record, read anew, holds for the key that authenticated this link. (The value of Digest is formed anew at each handing, so one slip can move it with the bytes.) Bytes of another number that still reach a cheater give it the key, at once or at the next handing, and no report shows it.<sup>[computed on a toy, 3 of 3](../code/calc/variants/nunatak_hosts_limits.py)</sup>
3. Ends the bytes with a digest, which an import tests first, since a hole of zeros in them would show a part of a piece in the opening of $`\mathbf{t}`$: with the test dropped, 4,096 zero bytes inside the piece that a corrupt party lacks show 1,424 of its 2,816 values, at 23 bits a value; the torn opening of $`\mathbf{t}`$ then has 1,536 equations in 1,392 unknowns, the true opening fixes the rest, and the corrupt party has the key. As built the import refuses them.<sup>[measured](../code/experiments/attacks-nunatak/variants/stores-handing.out)</sup> That digest has no key, though, and a slip on the owner's machine before a handing can form it anew over the hole: 4,416 zero bytes under a new digest pass the import and give the key in the same way.<sup>[measured](../code/nunatak/tests/handing.rs)</sup> So the owner tests the digest of its whole record at each read (The owner's keys and record, item 4), and item 2 compares what leaves with this record.

A party:

4. Refuses a number that is not above the last one that it saw, makes one run on a handing, under the job that names its owner and key and has the list of the handing, and stops its runs on earlier ones. It stores each number, under the authentication of its share, before it acts on it, and keeps the last one across restarts and after an erasure.
5. Guards its shares itself, because an import shows no knowledge of the key: anyone with pk passes, with $`\mathbf{t}_0 = 0`$ and the pieces $`0`$, $`0`$ and $`(0, 2^{13}\mathbf{t}_1)`$, also for a generated key.<sup>[measured](../code/nunatak/tests/second.rs)</sup> A party therefore keeps the last number for each owner and key, takes an order on a share only from the owner that handed it, and so none on a generated share, and refuses a handing for a pk that it holds from a generation or from another owner, or for which its caller has not named this owner.
6. Ends the bytes that it stores before its run, with their owner, $`\mathsf{tr}`$, the list, the number of their handing and the value of Digest for the owner, with one digest, which it tests at each read; after a failure it starts no run. Once the number is stored, one write replaces earlier waiting bytes by the new ones, and the bytes leave the disk before the first message of their run, since a power cut would otherwise leave two handings waiting, or one waiting beside its run ([rule X4](../proofs/nunatak-hosts.md#1-the-model)).

#### Reports and erasure after an import

1. Apart from a void, which erases seed and bytes, and a retirement (below), the owner erases the seed of the split, the bytes and the key only once all three parties report, over authenticated links, a share from one run, since a stopped run could otherwise lose the key.
2. A party reports only once its share is stored, since a crash of an honest party between report and store, beside a corrupt party that withholds, loses the key.<sup>[computed on a toy, 3 of 3](../code/calc/variants/nunatak_hosts_inputs.py)</sup>
3. A report carries the number, Digest of the bytes that the party was given under the fresh 32-byte secret key sent with that handing (Handing the bytes, item 1), the run's sid and the list.
4. The owner counts only a report with the number of its latest handing, its own list and the value of Digest on the bytes that it then gave that party, and it erases only when three such reports name the same sid and this handing is not void, in one act with this test. Old reports, of an earlier import among the same three or of an earlier run of one split, therefore cannot make the owner erase a key that nobody holds.

#### Orders to erase and a new split

1. Another holder at a party's number, another order of the list or another key of a link requires a new split, and the old shares must be gone first, since the former holder may keep its two pieces, and one later corruption would give it the third.<sup>[measured](../code/experiments/attacks-nunatak/tests/splits.rs)</sup>
2. An order to erase a share carries a number as a handing does, which the owner stores before it sends the order and the party tests and stores by item 4 of Handing the bytes. It travels on the owner's authenticated link as a handing does, and names the key by $`\mathsf{tr}`$, its addressee by the identity key, and the highest handing that it voids. A party takes only an order addressed to it, since on links that sign and do not name their ends a leaving holder could pass each repeated order on, raise the last numbers of the new holders and end their open handings, so that the import never ends.<sup>[computed on a toy, 3 of 3](../code/calc/variants/nunatak_hosts_inputs.py)</sup>
3. Before a void and before each order, the owner tests that its copy of the key passes steps 1 to 4 of Split with the $`\mathsf{tr}`$ of its record; otherwise it neither voids nor sends anything.
4. The owner voids all numbers up to the value of its counter (below), stores the void in a write that also erases seed, bytes and list, and counts no report on such a number, before it orders any share erased. After a restart too, it counts a report only on the highest number that it has issued to that party.
5. A party that takes such an order stops its runs on this owner's handings of the key up to the highest that the order voids. It erases the bytes that it was given in them and each share from handings up to that number, with stored copies, processes, batches, approvals and consents, and drops the keys of its open handings with this owner and stored bytes that fail their digest. Only then does it report the erasure, also if it held nothing, marked as such, with $`\mathsf{tr}`$, the owner and the order's number, since on a link that does not name its ends a second owner could otherwise draw a report that the first counts.<sup>[computed on a toy, 3 of 3](../code/calc/variants/nunatak_hosts_inputs.py)</sup>
6. The owner hands out the new split only once each holder on its list, and two holders of each earlier split with a handing, have reported with the number of the latest order to them, each on the link that its operator named last. A report counts for the handings that its order voids, a new key of a link drops the reports on the old one, and an operator's word that a machine is destroyed counts as its report on the present void alone. Such a machine comes back under new keys only. The newest keys of links differ over all holders in the record.
7. The owner repeats, under a new number, an order that brings no report. It orders the leaving holder to erase too, and a leaving holder that does not report counts for good as the one corrupt party of the old split.

#### The owner's keys and record

1. The owner keeps seed and bytes secret until it erases them, and sends no order once it has erased the key.
2. The key that authenticates its links serves this secret key alone and goes with it, and so do all copies of both and of its record, older ones too. A stored seed from which FIPS 204's key generation forms either key counts as a copy of it, so it goes with the keys and not at a void.
3. No secret that stays at the owner forms the key or the key of its links, and no secret at a holder authenticates the owner to it. The keys of the links between owner and holders are apart from the identity keys. The owner's copy of the key and its key of links each end with a digest, which it tests before each use, a signature included, and at a failure nothing leaves ([rules X7, X5 and X6](../proofs/nunatak-hosts.md#1-the-model)). Only the act that begins the owner's record forms these digests. It first tests the key by steps 1 to 4 of Split against the $`\mathsf{tr}`$ of the public key, which the operator gives, runs only while the counter has its first value, and replaces each copy that has no digest, backups too. No load, restart or mend forms one, and a string with none is a failed read, since a process that forms the digest on what it loads shows a verdict on a bit of $`\mathbf{s}_2`$ at each faulty load. That copies with no digest are read truly up to this act is [premise P7](../proofs/nunatak-hosts.md#1-the-model). The link follows [the rule on a dealer's links](definitions.md#dealt-and-imported-keys), so it keeps past traffic secret.
4. The whole record of the owner ($`\mathsf{tr}`$, seed, bytes, lists, keys of links, numbers and reports) ends with one digest, which it tests at each read; after a failure the owner counts its record as old (below). Its writes are whole, as at a party, and its two keys lie apart from it ([rule X8](../proofs/nunatak-hosts.md#7-writes-words-and-handings)). The owner's record of numbers and voids is never restored.
5. The owner takes all its numbers from a counter that serves this record alone and that no restore sets back, and never from a party's word, and each word of its operator that it stores raises this counter too. A word names the value of the counter at which the operator read the state on which it rests, and the owner takes it only at this value. A retirement raises the counter before it erases ([rule X9](../proofs/nunatak-hosts.md#1-the-model)). At each start and before each step it counts its record as old unless the record ends at the value of this counter.
6. A snapshot that is resumed inside a step has passed this test, and so has a paused machine that wakes after a backup took its place. Either can hand out a voided split under a new number or erase the only copy of the key.<sup>[computed, for the paused machine too](../code/calc/variants/nunatak_hosts_limits.py)</sup> The operator therefore never resumes a snapshot of the running owner, and ends the owner's process for good before a backup starts.

#### An owner with an old record

1. An owner whose record may be old takes $`\mathsf{tr}`$ from its operator and tests its copy of the key with it as before a void; if this test fails, it neither voids nor sends anything.
2. After a pass it takes from its operator the list, the newest key of each link and each list that it may have stored, which counts as an earlier split with a handing. It stores these, $`\mathsf{tr}`$ and a void of all handings in one write that keeps no handing, value of Digest, order or report of the old record ([rule X3](../proofs/nunatak-hosts.md#1-the-model)), waits for the reports of erasure as for a new holder, and deals a new split on a fresh seed.
3. Until this write it takes no other word, sends no handing or order, counts no report and erases nothing. The exception is a retirement by its operator, once the shares of a handing that it issued after the last act that took a word to void or to mend an old record are known to be cleared (Reports on a key, item 4) at all three holders, under one $`\mathsf{sid}`$ and on the list that its operator gave last, or once the key is retired.

#### Reports on a key

1. Each caller, and each outsider that takes a key from the parties, uses it only after all three parties have reported it, each under its identity key.
2. A report starts with a label of its own, with which nothing else starts that this key authenticates. It names the reporter's number, the three identity keys in order, each with its length, the job (generated, or imported and from which owner), the name of a tenant (empty if there is none), pk and the run's $`\mathsf{sid}`$. These fields stand in this order, the job after a byte for its kind, and the owner and the name of a tenant after their lengths. A report ends with a fresh string of 32 bytes from its reader.
3. The reader checks report $`i`$ under $`\mathsf{ik}_i`$ and refuses it unless it names the number $`i`$, since the network can return a report under a MAC to its maker.<sup>[computed on a toy](../code/calc/variants/nunatak_hosts_inputs.py)</sup> It tests its fresh string, since otherwise the reports of a voided split would pass for ever. A report therefore serves one reader, who drops the string at a timeout.
4. A caller stores with the share that it has found all three reports, and asks for none again before it signs. The share is then *cleared*. A caller that gives the key out, or relies on it for others, also asks the other two as an outsider does.
5. A report that a party makes before its caller has stored this has another label, which no outsider takes, since a cheater could otherwise ask as a peer on an outsider's string. A party reports to an outsider, or to the owner of an import, only once its own caller has stored this, since a cheater could otherwise report to these alone and leave two honest callers with a key that they may not use.
6. The reader compares list, job and name of a tenant, and for an import $`\mathsf{tr}`$, with its own record, and requires the same pk and $`\mathsf{sid}`$ in all three reports. Without the list, two honest parties that each ran beside a stranger and the corrupt party can report one key truthfully, and a consent for another list then signs under it. Without the test of $`\mathsf{sid}`$ as well, they can report the adversary's own key. Without the job, a false import that ends first makes a party drop its generated share unseen. Without the test of $`\mathsf{sid}`$, parties that keep shares of one imported key from different runs report truthfully, and cannot sign together.<sup>[measured](../code/experiments/attacks-nunatak/tests/reports.rs)</sup>
7. A caller that serves several tenants waits for these reports under one name. A run whose reports do not all come counts as a stopped run, in the caller's cap and in the bound, and in nothing else.
8. A party never erases or overwrites a share that it has reported, on a timeout or on any word from the network other than an order of the owner that handed it, since a reader may hold all three reports. It treats each stored share as reported, since a crash can hide a report. Its operator alone may also remove a share, once it knows from outside the protocol that the share is false or the key retired.
9. After a retry a party keeps both shares. It reports on the one whose sid the reader names, and signs on the one whose sid the call names, if its caller has found all three reports on it. Apart from the report of an erasure, a party makes any report on a key, generated or imported, only once its share is stored, and only while it holds this share.

#### Records, consents, approvals and stores

1. A share holds neither the list, the job, the owner, the tenant nor $`\mathsf{sid}`$, which these rules read. The caller stores them, with the last numbers and, for each share, the number of its handing and the value of Digest for the owner, under the one authentication of the share, which it tests at each read, since after a restart a lookup by pk alone opens the roads of a false share again.<sup>[measured](../code/experiments/attacks-nunatak/tests/consents.rs)</sup> It never restores this store, and keeps the stored share secret. The store, waiting bytes included, lies in two places under a pointer: each write is whole or absent, is durable, with the old version overwritten, before the message that it guards leaves, and a failed tag is never answered by a read of the old version ([rule X8](../proofs/nunatak-hosts.md#7-writes-words-and-handings)). The store is written at each strike of a consent, so without this one power cut can end a host. A clock that is a counter in the store is raised by such a write before a string that reads it leaves.
2. One party runs on a share at a time, and one consent of an operator gives one approval or, at $`E_1`$, calls to sign, one after another, until the first signature. A consent, as each word of an operator, names the host by its identity key and carries a number. The host takes it only above the last number that it stored for this operator, stores the number in the write that files or carries out the word, before it acts on it otherwise, or alone if it refuses the word, and keeps last numbers across strikes and erasures ([rule X9](../proofs/nunatak-hosts.md#1-the-model)). A retry sends the same number, since under a new one it is a second consent and gives a second signature. The caller strikes the consent on disk before the release or the signature leaves, since the mark of a release lives in memory alone, in the approval and in its session, and a second party or a restart would give one more signature each.<sup>[proof, Lemma 5 and Theorem D](../proofs/nunatak-hosts.md#6-one-consent-one-signature)</sup> Under these rules a consent gives one signature; with a second party, with no strike and a restart, or with the strike after the release and a power cut, it gives two, at $`E_1`$ and at $`E_2`$.<sup>[measured](../code/experiments/attacks-nunatak/tests/consents.rs)</sup>
3. An approval holds both pair keys of its maker, so it is as secret as the share: its bytes and one signature give a corrupt $`E_1`$ or dealer the key.<sup>[measured](../code/experiments/attacks-nunatak/tests/approval_bytes.rs)</sup> The caller keeps it in memory alone, never stores, logs or sends it, and drops it after its release and with the share.
4. An approval that $`E_2`$ made on a false share of a key is refused at the true share, whose pair keys come from another run (section 6, Limits). No step reads the consent behind an approval or behind a call to sign, however, so a consent that was given for a false share and is taken to the true one has the message signed under the true key, beside one corrupt signer.<sup>[measured](../code/experiments/attacks-nunatak/tests/consents.rs)</sup> A false share comes from an import, which needs pk alone, or from a generation on a list with two corrupt peers, who can end it under any pk.<sup>[measured](../code/experiments/attacks-nunatak/tests/keygen_peers.rs)</sup> A caller hands an approval only to the party that made it ([rule (O5)](../proofs/nunatak-aborts.md#1-the-claim)), picks the party that approves or signs by the list, job, $`\mathsf{sid}`$ and party number for which the consent was given, drops the consent and each approval with the party's share, and keeps no second share under a $`\mathsf{tr}`$ that it holds from a generation or from another owner (a refresh, which this file does not specify, would need an exception). A false share that is stored first then bars the true one at that party,<sup>[measured](../code/experiments/attacks-nunatak/tests/consents.rs)</sup> and a corrupt member knows pk before the run ends.
5. A caller that stores a share stores it under authentication, with a key kept apart from the store, since a party checks only the lengths and ranges of the share that it starts on (section 6). A tag stops a false string from loading but is no guard against a writer: a writer who sees whether a load passes reads the store byte by byte, under a tag too, with 127.5 refusals per byte on average<sup>[proof (Lemma 2.1 (c))](../proofs/nunatak-resets.md#2-stores-restarts-and-several-processes)</sup> (405,263 loads for a piece of $`\mathbf{s}_1`$, 3,338 for the pair key of a generated piece<sup>[measured](../code/experiments/attacks-nunatak/tests/stores.rs)</sup>), so nobody else writes it. One tag covers all of the store except waiting bytes, and each read tests it. If each store ends for good at its first refusal, a writer costs the bounds a factor of one more than the number of reads, for each store that it writes, where the store of a clone counts separately. A refused load stops the host for good, and no program reads its store again, since a restart is one more load, which the factor above does not count. The host comes back under new keys only, since its counts and numbers would otherwise start again.
6. The caller writes the string above right after the run that gave the share, and starts a party only on a share that comes from this run or from a load of this string, since nothing else ties a piece to its pair key, number or pk. A first signer that loads its two pieces in each other's place, with the pair keys in place, shows, in its first message 3 and with no release, the piece that a corrupt dealer lacks, and so the key,<sup>measured: [run](../code/experiments/attacks-nunatak/tests/stores.rs), [digest](../code/experiments/attacks-nunatak/variants/stores-digest.out)</sup> and a second signer shows it in its first release at the latest. With the pair keys in place the batch runs as before. The test that such a signer runs reads the sum of its two pieces, and the false tag is tested only after the message has left. Message 3, or message 2 with the release, holds $`\xi_J + 8c\mathbf{s}_{1,C}`$ and $`\xi'_J - 16c\mathbf{s}_{2,C}`$ for the signer's own piece $`J`$. The dealer knows $`\xi_J`$ and $`\xi'_J`$, so it gets $`c\mathbf{s}_{1,C}`$, $`c\mathbf{s}_{2,C}`$ and $`c\mathbf{t}^{(C)}`$, where $`\mathbf{t}^{(C)} = \mathbf{t} - \mathbf{t}^{(A)} - \mathbf{t}^{(B)}`$ is known and uniform. Except with probability $`256q^{-6} \lt 2^{-129}`$, no root of $`X^{256} + 1`$ is a zero of all six polynomials of $`\mathbf{t}^{(C)}`$, and this gives $`c`$. If $`c`$ is nonzero at all roots, a division gives piece $`C`$, and so the key.<sup>proof</sup> If the value of $`c`$ at each of the 256 roots is taken as uniform, all but a share $`256/q \approx 2^{-15}`$ of the challenges are such.<sup>estimated</sup> No tag covers piece $`C`$ in signing, so where neither a tag nor the digest of the stored share is tested, or on a piece that is changed after the load, a corrupt $`E_1`$ can move that piece of $`E_2`$ as under "Import", and read the key from the releases in the same way.<sup>[measured](../code/experiments/attacks-nunatak/variants/store-digest.toml)</sup> As built, the digest stops a writer who cannot read the store; one who reads it has the key.

### Limits

- After round 5, parties $`D`$ and $`D + 1 \bmod 3`$ can compute $`\rho`$. Party $`D + 2 \bmod 3`$ can compute both $`\rho`$ and $`\mathbf{t}`$ after round 6, one round earlier than the other two can compute $`\mathbf{t}`$. A party unhappy with what it sees can stop the run and request another,<sup>[measured](../code/experiments/attacks-nunatak/tests/keygen_ends.rs)</sup> so a bound for one key includes the number of runs as a factor (with its square on the ML-KEM terms and on repeated strings), and a caller gives up after a few stopped runs.
- The run is stopped by anyone who reaches a party first with a false broadcast of round 0. The party then refuses (Order) a message that an honest peer authenticated correctly, so nobody is blamed for such a stop.<sup>[measured](../code/nunatak/tests/binding.rs)</sup> If a party stops before its own round 5, it has revealed nothing of $`\rho`$, and a caller caps stops of that sort separately. Its peer may have shown something, so each caller counts by the round of its own party. In the bound, the number of runs covers every run that starts, stops of both kinds included, so a caller also caps, for each list, the runs that start. The caller raises each count on disk before the round from which it counts, and no restart, restore or later job resets it. Anyone who stops runs can therefore exhaust a list's caps for good.
- Runs do not provide agreement: a corrupt party can leave one honest party with a share and the other with none.<sup>[measured](../code/experiments/attacks-nunatak/tests/keygen_ends.rs)</sup>
- In an import, a corrupt party that never reports to the owner leaves the entire key in the owner's hands.<sup>[computed](../code/calc/variants/nunatak_hosts_limits.py)</sup> The two other parties sign only if it has reported to both callers. Silence identifies no one, because a cheater that reports only to the owner prevents both honest parties from reporting. A cheater that remains can hold back its erasure report after the honest parties have erased; until this party is also replaced, the key signs nothing. Acting by itself, the network can stop an order from reaching an honest holder that leaves, after which that holder and a cheater lying about its erasure retain the old split between them. A handing is good for a single run. Since a false broadcast of round 0 can be sent by anybody, each one costs the owner a fresh handing of the secret bytes. Any holder of the owner's link key can erase the shares at any time while the parties accept orders, so this key is erased with the secret key. Between the first order and the report of the new shares, the owner's copy may be the sole copy. Should a caller name a second owner for a key, a false split from that owner that arrives first blocks the true import until it is removed.
- Nothing but rd and the own seeds binds a run to its holders. None of sid, the pair keys and a generated share reads an identity key except through the draws, and no step of a party checks the pieces of an import against the list that they read. If a process restarts with the seed and clock of a run but on another list, its draws are new and it cannot obtain that run's share.<sup>[measured](../code/nunatak/tests/binding.rs)</sup> When a party's list names an honest peer, the party keeps a key only if that peer gave the same list. A run on a list that names only corrupt peers lacks this guard, and the corrupt party can pass off its messages as its own. As a result, an outsider can end with a share of a key that two parties with a true list keep, or one of these two with a second share and all three pieces.<sup>[measured](../code/experiments/attacks-nunatak/tests/keygen_peers.rs)</sup> Such a run holds nothing beyond what the corrupt party may hold. Provided each host runs one process per share and keeps each consent with its share (duties, above), it leads to no forgery. This holds for [a generated key](../proofs/second-committees.md#10-nunatak) and, under the premises of [Theorem B](../proofs/nunatak-import.md#2-the-game-and-the-theorem), for a key from an honest owner.<sup>proof</sup> The theorem treats a message as signed as soon as the honest signers consent, regardless of which lists their jobs name. Without rule X11, two holders whose jobs show strangers in place of each other can sign jointly next to a corrupt third holder. Hence [the level of an imported key](../proofs/levels.md#8-theorems-that-drop-a-rule) requires the caller's check of the job against the list that the handing names (rule X11), which no call of the crate performs.<sup>proof</sup>
- The digest does not read any name a caller uses for its run. Among waiting runs on one list and one set of roles, the network decides which are joined, so one party can store under one name the key that the others store under another.<sup>[measured](../code/experiments/attacks-nunatak/tests/keygen_peers.rs)</sup> The reports on a key (duties, above) protect against this only when the name is a tenant's, because no other name a caller uses for its run appears in them. In this case imports of two keys halt. Two parties stop at the keyed hashes of $`\mathbf{t}`$ and the third at the test of pk,<sup>measured: [run](../code/experiments/attacks-nunatak/tests/keygen_peers.rs), [variant](../code/experiments/attacks-nunatak/variants/import-test-of-pk.out)</sup> and with a corrupt third party present, the imports stop no later than the echo between the two honest parties, which reads $`\rho`$ and $`\mathbf{t}`$.<sup>[proof](../proofs/nunatak-import.md#4-batches-signing-and-the-end)</sup> The echo cannot be dropped. A corrupt third party that also owns the second key can build this key on its two pieces of the first, after which both honest parties pass the earlier tests.
- The run digest depends on new fresh strings and on secret seeds. Consider an honest party $`L`$ whose own seed leaks after its run has ended or stopped, in breach of the duty to erase it, and denote the other honest party by $`V`$. Provided the duty on fresh seeds, clocks and copies is kept, the leak does not harm any run that $`V`$ starts later. That duty is broken in the first three of the cases below, and none of the four is closed by any binding of round 1.
  - Both the fresh seed and the clock of $`V`$ repeat, or $`V`$ is restored from a copy made after round 0 or 1 of that run. In that case the old messages of $`L`$ are accepted, and in a generation the corrupt party acts as $`L`$ and holds all three pieces of the new key that $`V`$ keeps.<sup>[measured](../code/experiments/attacks-nunatak/tests/keygen_seeds.rs)</sup> In an import the old sid is accepted a second time, and the corrupt party can alter the piece hash that $`V`$ keeps.
  - $`L`$ is restored from a copy made after round 0 of that run, or both its fresh seed and its clock repeat. It ends up authenticating the new digest over its old broadcast.
  - The fresh seed of $`L`$ recurs at a later clock with the same roles, number and list. Its encapsulation keys are unchanged, and the seed supplies its coins on any key of a peer.
  - $`L`$ stopped after its round 1 while $`V`$ remains waiting in the same run.

  In every one of the four cases the seed reveals the pair key of $`V`$ and $`L`$, even to a listener, which leaves the corrupt party with all three pair keys. In a generation it obtains all three pieces from them. In an import $`V`$ keeps a share only on an echo sent by $`L`$ itself, because the echo reads the piece that the corrupt party is missing. With such a share the key is compromised at the first batch dealt by $`V`$ or $`L`$, without any approval, and at the first signature if the corrupt party only deals. In some of the cases a leaked ML-KEM secret of $`L`$ works equally well in place of the seed.<sup>[measured](../code/experiments/attacks-nunatak/tests/keygen_seeds.rs)</sup>
- A proof's chain binds the statement received by $`\mathsf{V}_2`$. The part of $`\mathsf{V}_1`$ is derived from pair keys and sid (from $`K_A`$ in proofs 0 and 1, and from $`K_A`$ and $`K_B`$ in proof 2). Each pair key is determined by the string behind sid together with an honest holder's own seed. If a corrupt prover tries a different ciphertext or encapsulation key, it names a different sid, which brings new coins. Every such try counts as an additional call of Chain in the [bound on key generation](../proofs/nunatak.md#3-key-generation), $`2^{-240}`$ per call.
- A *refresh* produces new pieces of the same key. A *repair* provides a new party with the two pieces of a lost one. Both appear as a variant, with proofs for a generated key, in [a separate file](../proofs/nunatak-refresh.md), and are not specified here. A repair checks each piece and its salt, supplied by one remaining party, against the piece hash held by the other.

### Cost

With $`(D, E_1, E_2) = (0, 1, 2)`$, generation takes 9 rounds and a last delivery. $`D`$ sends 43,388 bytes, $`E_1`$ 18,766 and $`E_2`$ 18,702, and $`E_2`$ receives the most, 56,132 bytes besides the eight round numbers. An import takes 4 rounds and a last delivery, and 24,255 bytes besides those of the owner. The caller's authentication of round 1 comes on top, 4,627 bytes from each party if it is a signature of ML-DSA-87. The test `counts` in [tests/keygen.rs](../code/nunatak/tests/keygen.rs) checks and prints the totals.

| Part of generation | Bytes |
|-|-|
| $`\mathbf{o}^{(2)}`$, $`\mathbf{d}_1`$ and $`\mathbf{d}_2`$ | 48,576 |
| the pieces of $`\mathbf{t}`$ | 13,248 |
| the three proofs: levels 5,511, digests 1,152, finals 594 | 7,257 |
| ML-KEM | 9,408 |
| heads of round 1 | 255 |
| fresh strings, openings of $`\rho`$, keyed hashes of $`\mathbf{t}`$, echoes and piece hashes | 1,152 |
| digests of the dealing | 128 |
| tags | 832 |
| all | 80,856 |

## 8. Test vectors

[vectors/nunatak.txt](../code/nunatak/vectors/nunatak.txt) holds seven values that [tests/vectors.rs](../code/nunatak/tests/vectors.rs) forms from fixed seeds. The seed (name, $`i`$, $`c`$) is the first 32 bytes of SHAKE256 on "harness/seed" ‖ $`\mathsf{le}_{64}(c)`$ ‖ "nunatak/vectors/name/<i>i</i>". A stock key from the seed (key, 0, 0) is split under (split, 0, 0) for the identity keys (link, $`i`$, 0), and party $`i`$ imports it on these keys with $`\mathsf{fresh}_i`$ = (import, $`i`$, 0) and $`\mathsf{id}_i`$ = (identity, $`i`$, 0) at clock 0.

With $`(D, E_1, E_2) = (2, 0, 1)`$, the signers prepare batches of four attempts, batch $`c`$ from 1 on with the seeds (n1, 0, $`c`$) and (n2, 1, $`c`$) at clock $`c`$. Its plan names as old each unspent nonce of these roles that is not busy and has no unused attempt, in the order of their batches and numbers, up to four, and as many fresh nonces as make four; attempt $`t`$ names the nonce at place $`t`$, fresh nonces first. They sign "message" under the context "context", one attempt at a time. Then they sign "opened 0", "opened 1" and so on under the same context, two attempts at a time, until $`E_2`$ skips an attempt after a release. Before each session a batch comes if $`E_1`$ holds fewer unused attempts on unspent nonces than a set takes. After $`E_1`$ aborts (Used), a batch comes and a new session begins under the same approval. $`E_1`$ starts the first attempts that the rules allow, in the order of their batches and numbers.

| Line | Value |
|-|-|
| pk | the public key |
| nonce 0 of piece 0 in a zero batch | the first 32 bytes of SHAKE256 on $`\xi_J`$ of Algorithm 1, each value by $`\mathsf{le}_{32}`$, for item 0, the pair key (pair, 0, 0) and a sid of 64 zero bytes; this piece is not part of the run |
| transcript | the first 32 bytes of SHAKE256 on every message of the batches and of signing, not of the import, each after its phase and direction (one byte each) and its step, party and length (by $`\mathsf{le}_{64}`$), as [the test harness](../code/common/harness/src/meter.rs) numbers them |
| signature | the signature, which two stock verifiers accept (the crates ml-dsa and fips204; aws-lc-rs 1.19, the version in the tree, takes only the empty context) |
| messages signed two attempts at a time | their number, by $`\mathsf{le}_{32}`$ |
| transcript two attempts at a time | as transcript, for the batches and the signing of these messages |
| last signature two attempts at a time | the first 32 bytes of SHAKE256 on the last of these signatures |

[vectors/keygen.txt](../code/nunatak/vectors/keygen.txt) holds nine values of section 7, from seeds formed in the same way with "nunatak/keygen-vectors" in place of "nunatak/vectors". A generation runs with $`(D, E_1, E_2) = (2, 0, 1)`$, $`\mathsf{fresh}_i`$ = (keygen, $`i`$, 0) and $`\mathsf{id}_i`$ = (identity, $`i`$, 0) at clock 0, and an import runs as above. In both runs $`\mathsf{ik}_i`$ is the seed (link, $`i`$, 0), the messages of round 1 go with no authentication, and the input of round 2 is the two messages joined in increasing order of party.

| Line | Value |
|-|-|
| generation transcript, import transcript | as transcript, on every message of the run; the owner's bytes are not among them |
| generation pk | the generated public key |
| generation share $`i`$, import share $`i`$ | the first 32 bytes of SHAKE256 on the share of party $`i`$: its number (one byte), the three pair keys, its two pieces, pk, $`\mathbf{t}_0`$, the three salts and the piece hash, with each value mod $`q`$ by $`\mathsf{le}_{32}`$, and 32 zero bytes for the pair key and the salt that it lacks |

[vectors/split.txt](../code/nunatak/vectors/split.txt) holds, for the split of this import, the digest that closes each party's bytes (their last 64).
