# Majority Moulin: bytes

This file pins down the bytes left open by the [specification](moulin-majority.md), its [packed form](moulin-packed.md) and the [signing layer](moulin-signing.md), namely encodings, labels, the order of values and the fields of each round. The steps and tests of those documents are not repeated here. Sections 1 to 10 cover the form without the sealed layer, which is the form of the Lean model; section 11 covers the layer itself. The bytes match the [reference code](../code/moulin/majority). Section 12 holds the test vectors together with the second program that checks them, and section 13 lists the parts that no vector reaches.

## 1. Encodings and functions

$`\mathsf{u8}`$, $`\mathsf{u16}`$, $`\mathsf{u32}`$ and $`\mathsf{u64}`$ encode an integer as 1, 2, 4 or 8 bytes, little-endian. A *vector* of values modulo $`P`$ (44 bits each) or $`q`$ (23 bits each) is packed least significant bit first, with no gaps, and padded with zero bits to a byte boundary. A reader refuses any value at or above the modulus and any padding bit that is not zero. An entry made of several vectors pads each of them. An element of an extension of degree $`d`$ is written as its $`d`$ coefficients, constant term first, and a list of such elements is written as one vector. $`\mathsf{enc}(x_1, \dots, x_n)`$ concatenates the SP 800-185 encodings $`\mathsf{encode\_string}(x_i)`$. A label is the ASCII string `moulin-m/1/` followed by the name that this file sets in code font, for example `rid`. Names of echoes, deals and record kinds, for instance `dealt`, `kept`, `share` and `mark`, are not labels: they enter as ASCII without the prefix.

| Function | Definition |
|-|-|
| $`\mathsf{Hash}(\ell; x_1, \dots)`$ | SHA3-512 of $`\mathsf{enc}(\text{label } \ell, x_1, \dots)`$, 64 bytes |
| $`\mathsf{XOF}(\ell; x_1, \dots)`$ | cSHAKE256 of $`\mathsf{enc}(x_1, \dots)`$, with an empty function name and the label as customization |
| $`\mathsf{PRF}(k; \ell; x_1, \dots)`$ | KMACXOF256 under the key $`k`$ of $`\mathsf{enc}(x_1, \dots)`$, with the label as customization |
| $`\mathsf{Draw}_m(\text{stream}, n)`$ | $`n`$ values modulo $`m`$: read 6 bytes for $`P`$ or 3 for $`q`$ as an integer, low byte first, keep the low 44 or 23 bits, and refuse the value if it is not below $`m`$ |

An empty part is still a part, and a vector of no values encodes to no bytes. $`\mathsf{Draw}`$ always begins on a stream from which nothing has been read. It reads at most $`\max(2^{22}, 2n) + 1024`$ candidates and sets to 0 any value still missing after that, which an honest stream meets with chance below $`2^{-1000}`$. A party's own randomness is $`\mathsf{Src}(\mathsf{seed}, u) = \mathsf{XOF}(\texttt{source}; \mathsf{seed}, \text{empty}, \mathsf{u64}(u))`$, where the seed is 64 bytes and the purpose $`u`$ is 0 for encapsulation coins, 1 for the nonce of a key generation or a resharing, 2 for the nonce and dither seeds of a batch, and 3 for the wide integers.

$`\mathsf{ExpandA}`$ reads each stream until it has 256 values, with no cut-off.

*Slot* $`k`$ of a polynomial $`a`$ modulo $`P`$ is $`\check{a}_k = a(\psi^{2k+1})`$, for $`0 \le k \lt 256`$ and $`\psi = 7^{(P-1)/512} = 11602859195429`$.

## 2. Parties, committee, task and share

A *place* numbers the parties of a run from 0, first through $`S`$ by rising index and then through the new committee. $`\mathsf{num}(p)`$ is $`\mathsf{u16}`$ of the index at place $`p`$, plus 128 for a new party. $`\mathsf{part}(p)`$ is $`\mathsf{num}(p)`$ in a resharing and its first byte in any other run. The *holders* are all of $`S`$, or, in a packed batch, its $`w`$ parties of lowest index. The *rounders* are the $`2f + 1`$ holders of lowest index. The *dealers* are the rounders, or all of $`S`$ in a resharing (section 7 has its own deal). The *partners* of a place are all other places if it is a dealer or the batch is packed, and otherwise the dealers.

- **Committee:** $`\mathsf{u8}(T)`$, $`\mathsf{u8}(N)`$, the byte 97, the $`N`$ encapsulation keys of 1,568 bytes by index, and 96 more bytes. The first 8 of these must be $`\mathsf{u64}`$ of the order number, and the application chooses the rest. The committee's hash is $`\mathsf{Hash}(\texttt{cohort}; \text{these bytes})`$.
- **Key hash:** $`\mathsf{Hash}(\texttt{key}; \rho, \mathbf{t}, \mathsf{Hash}(\texttt{image}; \mathbf{A}\mathbf{t}'))`$, where $`\mathbf{t}'`$ is the first 1,280 coefficients of $`\mathbf{t}`$, and both vectors have entries in $`[0, q)`$.
- **Task:** $`\mathsf{enc}`$ of the parts below. The first six are the string `moulin-m-1`, $`\mathsf{u8}`$ of the kind, $`\mathsf{u8}(K)`$ (0 outside batches), the committee's hash, the set, and the name of the sharing (empty in key generation).

| Kind | Number | The set | Further parts |
|-|-|-|-|
| key generation | 1 | $`\mathsf{u8}(N)`$, then $`1, \dots, N`$, a byte each | none |
| plain batch | 2 | $`\mathsf{u8}(m)`$, then the indices, a byte each | key hash |
| resharing | 3 | $`\mathsf{u8}(m)`$, then each index as $`\mathsf{u16}`$ | the new committee's hash, key hash |
| packed batch | 4 | as plain | the two bytes $`\kappa, w`$; key hash |

- **Run identifier:** $`\mathsf{rid} = \mathsf{Hash}(\texttt{rid}; \text{the task's parts}, \text{the nonces by place})`$, each nonce a part of 64 bytes.
- **Stored share:** $`\mathsf{enc}`$ of the name, the committee's bytes, $`\mathsf{u8}(i)`$, $`\rho`$, $`\mathbf{t}`$, the 2,944 values modulo $`P`$ ($`\mathbf{s}_1`$, $`\mathbf{s}_2`$, $`\Gamma`$), the 1,280 values modulo $`q`$ and the $`N`$ pairwise keys by index as one part of $`64N`$ bytes (zeros at $`i`$), followed by $`\mathsf{Hash}(\texttt{record}; \text{these bytes})`$. These bytes never travel. The caller stores the name of the old sharing with them, in the same write and under a check of both, and forms no report if that name is missing.

- **Tagged store** (the code's module `host`). The *host* is the machine or program, with its store and all processes on that store, that runs a party. It holds a 64-byte *store key*, which serves nothing else and is kept apart from what it guards. It forms $`\mathsf{enc}`$ of the stored share and the old name, and its tag, 64 bytes of $`\mathsf{PRF}(\text{store key}; \texttt{store tag}; \mathsf{u8}(1), \texttt{share}, \text{these bytes})`$. It writes these bytes XORed with $`\mathsf{PRF}(\text{store key}; \texttt{store stream}; \text{tag})`$, and then the tag. Its mark is 64 bytes of $`\mathsf{PRF}(\text{store key}; \texttt{store tag}; \mathsf{u8}(1), \texttt{mark}, \text{name})`$, formed only while the tagged share reads back. The keys of a committee take the same form, with $`\mathsf{u8}(1)`$ and the kind `keys`, on $`\mathsf{enc}`$ of the ML-KEM seed, the hedge, $`\mathsf{u64}`$ of the order number and the binding. The binding is empty, the committee's hash, or this hash followed by $`\mathit{tr}`$, the hash of the public key in FIPS 204, or, for keys in place of lost ones, by a zero byte. Seed and hedge are 64 bytes each of $`\mathsf{PRF}(\text{fresh bytes}; \cdot; \mathsf{u64}(\text{order number}))`$, under the labels `host kem` and `host hedge`, keyed by fresh bytes from the system's random source. Records of the host's own take $`\mathsf{u8}(0)`$ and a kind of its choice, and those of a crate above take $`\mathsf{u8}(2)`$. The stream is needed because, without it, a writer who sees whether loads pass reads a record in the clear byte by byte: it writes a guess over one byte, and the load passes exactly if the guess is the stored byte<sup>proof</sup> ([definitions](definitions.md)). [An attack](../code/experiments/attacks-general/tests/stores_moulin_majority.rs) on a store without the stream reads two pair keys in 16,589 loads and then forges<sup>[measured](../code/experiments/attacks-general/variants/stores-majority-stream.out)</sup>. One key serves all records and the tag reads the clear bytes, so this form does not meet the rule on sealed bytes in [definitions](definitions.md). Where others can keep the sealed bytes, a share counts as erased only once this key is destroyed. While nobody else reads or writes the records, and an older store comes back only with the key of its time, this form adds [classical calls and one collision term](../proofs/adaptive-quantum-kem-draws.md#3-majority-moulin-with-the-draws-of-its-specification) to the bounds<sup>proof</sup>. No vector holds these bytes.

- **Report:** $`\mathsf{enc}`$ of the committee's hash, the name, $`\rho`$, $`\mathbf{t}`$, the string `moulin-m-1` and the old name (empty after key generation), as in the Lean model. A **key file** is $`\mathsf{enc}`$ of the committee's bytes, the report and a signature on $`M'`$ = the byte 255 followed by $`\mathsf{Hash}(\texttt{holds}; \text{report})`$. The signature is verified under the public key that $`\rho`$ and $`\mathbf{t}`$ of the report give, so anyone can make a valid file for a key of their own. Files, records and shares belong to one key only if their public keys are equal, and never by $`\rho`$ or the free bytes alone.

A reader refuses a string that is not $`\mathsf{enc}`$ of the parts that it reads, another count of parts, a count byte that differs from its list, and a committee of another length or with another third byte. A party compares a task byte for byte with the one that it forms itself. A variant of the specification changes the first part of its tasks (section 13), and each option appends to that part a plus sign and a number of its own in decimal ASCII digits, with no leading zero, several options in rising order. The code runs no option. A report holds the string of the run that stored the share, without what options append. So a form, option or rule that binds a key for life, such as [the lopsided key](../proofs/moulin-majority-lopsided.md#1-the-form) or [a rule of the proof of strong unforgeability](../proofs/moulin-strong.md#8-inputs-of-the-rules-that-have-no-code), takes another third byte of the committee, which no other form, option or rule uses.

## 3. Rounds

A round is a list of *fields*. A field has a route, senders, a form for each sender's entry and, where it is tagged or handed on, receivers. A party is never its own receiver, and the receivers of a Hand and the form of an Echo's entry may differ by sender. A message is the concatenation, over the fields that the party sends, of its entry and then its tags, 32 bytes for each receiver by rising place. A party that sends no field sends the empty message. The reply to place $`j`$ is $`\mathsf{u32}`$ of the common part's length, the common part, and $`j`$'s private part. Both parts follow the order of fields, and within a field the order of senders. A party reads the length as far as the reply goes: missing bytes of the four count as zeros, and a length past the end takes all that follows. It then tests the forms of both parts, which fix them.

| Route | Common part | Private part of $`j`$ |
|-|-|-|
| List | the entries | |
| Echo | the entries | each sender's tag for $`j`$ |
| Sum | the sum of the entries, vector by vector | |
| Hand | | the piece of each sender that names $`j`$; an entry is one piece for each receiver, by rising place |
| Spread | | for each sender, its symbols for $`j`$ and its tag |
| Tell | | |
| Word | the coordinator's own entry | |
| Give | | a piece that the coordinator computes from the entries |

- **Transcript hash:** after round 1, $`\mathsf{th} = \mathsf{Hash}(\texttt{view}; \mathsf{rid}, \text{common})`$, and after each later round $`\mathsf{th} \leftarrow \mathsf{Hash}(\texttt{view}; \mathsf{th}, \text{common})`$. The length of four bytes does not enter.
- **Tag** from place $`i`$ to $`j`$: 32 bytes of $`\mathsf{PRF}(k_{ij}; \texttt{echo}; \text{name}, \mathsf{part}(i), \mathsf{part}(j), \mathsf{th}, x)`$, on the $`\mathsf{th}`$ at which the message is sent. $`x`$ is the entry of an Echo, or, in a Spread, the sender's packed symbols for $`j`$.
- **Symbols:** pad the vector with zeros to groups of $`f + 1`$ consecutive values. Symbol $`g`$ for $`j`$ is $`\sum_r x_{(f+1)g + r}\, j^r`$ at $`j`$'s index.
- **Run key:** 64 bytes of $`\mathsf{PRF}(k_{ij}; \texttt{run}; \mathsf{rid}, \mathsf{part}(\mathsf{lo}), \mathsf{part}(\mathsf{hi}))`$ for each partner, with $`\mathsf{lo}`$ and $`\mathsf{hi}`$ the lower and the higher place. Its hash is 192 bytes of $`\mathsf{XOF}(\texttt{key}; \mathsf{rk}, \mathsf{rid}, \mathsf{num}(\mathsf{lo}), \mathsf{num}(\mathsf{hi}))`$.
- **Stream of a deal** from dealer $`i`$ to $`j`$: $`\mathsf{XOF}(\ell; \mathsf{rk}, \mathsf{num}(i), \mathsf{num}(j), \text{name}, \mathsf{u64}(\text{modulus}))`$.
- **Pad** under label $`\ell`$ and number $`r`$ over a set of places: for each other place of the set, $`\mathsf{Draw}`$ from $`\mathsf{XOF}(\ell; \mathsf{rk}, \mathsf{num}(\mathsf{lo}), \mathsf{num}(\mathsf{hi}), \mathsf{u16}(r))`$ as many values as the vector has. The lower place adds them and the higher subtracts them.
- **Late pad,** after the commit point: the same from $`\mathsf{PRF}(k_{ij}; \texttt{pad}; \mathsf{rid}, \mathsf{part}(\mathsf{lo}), \mathsf{part}(\mathsf{hi}), \mathsf{u64}(\text{modulus}))`$.

## 4. The engine

This section fixes the bytes of sections 3 to 5 of the specification for one value in each polynomial. A run's program gives five sizes: $`n_{\rm src}`$ sources, $`n_{\rm mask}`$ working masks, $`n_P`$ and $`n_q`$ output values, and $`M`$ products. $`M_1`$ and $`M_2`$ follow from $`M`$ as in section 4 there, with $`M_1 \le 2^{16}`$.

### 4.1 Deal

A batch and a key generation each make two deals, the working deal first; each deal is one Hand field from the dealers. Section 9 gives the receivers and sizes for a resharing. A deal's name enters its streams. Its values in each modulus are numbered from 0.

| Deal | Name | Receivers | Values modulo $`P`$ | Values modulo $`q`$ |
|-|-|-|-|-|
| working | `plain` | the dealers | $`n_{\rm src} + n_{\rm mask} + 8(4 + 2M_1 + 2M_2)`$ | 16 |
| output | `kept` | $`S`$ | $`n_P + 8`$ | $`n_q + 16`$ |

With $`\mathsf{wd}`$ the number of dealers less $`f`$, a count $`n`$ takes $`\mathsf{nd} = \lceil n/\mathsf{wd} \rceil`$ dealings. Each step runs once for each modulus.

1. The *seeded* places of the dealer at position $`d`$ among the dealers (from 0) are those at positions $`d + 1, \dots, d + f + 1`$ of the list of dealers, read in a circle. For a deal to new parties they are those at positions $`d + 1, \dots, d + f' + 1`$ of the list of new places, read in a circle.
2. For a seeded place $`j`$, $`p_{i,0}(j), \dots, p_{i,\mathsf{nd}-1}(j)`$ are $`\mathsf{Draw}`$ of $`\mathsf{nd}`$ values from the stream of the deal under the label `point`.
3. The receivers of the field are all other receivers of the deal, by rising place. The piece for $`j`$ is the vector of the $`p_{i,\iota}(j)`$ modulo $`P`$ plus $`\mathsf{Draw}`$ of $`\mathsf{nd}`$ values under the label `deal`, and then the same vector modulo $`q`$. The receiver subtracts the same draws. A dealer with no such receiver sends an empty entry.
4. Value number $`\mathsf{wd}\cdot\iota + h`$ is formed as in step 3 of Algorithm 1, with $`i`$ the dealer's index. Values past the count are dropped.

The working values modulo $`P`$ are the sources, then the working masks, then the elements of $`\mathbb{E}`$ below, 8 values each. The 16 working values modulo $`q`$ are $`\gamma_q`$. The last 8 and 16 output values are the blinds. The program fixes the order of the other output values, and the number of the first output mask.

| Element | Use |
|-|-|
| 0, 1, 2 | $`\gamma_c`$, $`\gamma_c'`$, $`\gamma_c''`$ |
| $`3`$ to $`2M_1`$ | masks $`\hat{h}`$ of step 2 |
| $`2M_1 + 1`$, $`2M_1 + 2`$ | $`\mathsf{x}_0`$, $`\mathsf{y}_0`$ |
| $`2M_1 + 3`$ to $`2M_1 + 2M_2 + 2`$ | masks $`\hat{h}`$ of step 4 |
| $`2M_1 + 2M_2 + 3`$ | the blind |

### 4.2 Relations

A relation is a list of products, each with a *left* factor $`x_j`$ and a *right* factor $`y_j`$, a linear part and a mask. The check reads the two factors apart, so $`x \cdot y`$ below always names the left factor first. Reveal has the mask 0. Mul takes the next unused working mask, or the next unused output mask where the program says so. Relations are numbered from 1 across all rounds, those with no product included, and $`x_0`$ is the linear part less the mask.

All relations of round $`r`$ are one Sum field from the dealers, with one vector modulo $`P`$. The entry of dealer $`i`$ is $`L_i`$ times its values, plus the pad over the dealers under the label `show pad` and the number $`r`$.

**Sources.** Round 3 starts with two fields: the Sum of the relations $`a \cdot a`$ for all sources in order, and an Echo named `dealt` with an empty entry from $`S`$ to the holders. A sign is $`[a]/\varrho`$ for the root $`\varrho \lt P/2`$, and its bit is $`(1 + \text{sign})/2`$. A number is $`\sum_j 2^j b_j`$ over its bits, low bit first. Section 5 gives the trits.

**Digits.** For bits $`b_0, b_1, \dots`$, the *pair product* of digit $`i`$ is the Mul $`\pi_i = b_{2i+1} \cdot b_{2i}`$. A function $`\mathsf{g}`$ of the digit $`b_{2i} + 2b_{2i+1}`$ is $`\mathsf{g}_0 + (\mathsf{g}_1 - \mathsf{g}_0) b_{2i} + (\mathsf{g}_2 - \mathsf{g}_0) b_{2i+1} + (\mathsf{g}_0 - \mathsf{g}_1 - \mathsf{g}_2 + \mathsf{g}_3)\pi_i`$.

**Less.** A comparison with a bound is a list of $`n`$ segments $`(\mathsf{lt}_0, \mathsf{eq}_0), \dots`$, the top digit first, where a digit $`x`$ facing the digit $`d`$ of the bound has $`\mathsf{lt} = [x \lt d]`$ and $`\mathsf{eq} = [x = d]`$. One step takes the comparisons in the order in which they were set up, and in each $`j = 0, \dots, \lfloor n/2 \rfloor - 1`$. It makes the Mul $`\mathsf{eq}_{2j} \cdot \mathsf{lt}_{2j+1}`$, and then $`\mathsf{eq}_{2j} \cdot \mathsf{eq}_{2j+1}`$ unless $`2j + 2 = n`$. Segment $`j`$ becomes $`\mathsf{lt}_{2j}`$ plus the first product, with the second product as $`\mathsf{eq}`$. For odd $`n`$ the last segment moves up unchanged. After five steps $`\mathsf{lt}_0`$ is the result.

### 4.3 Noise, masks and cells

Each attempt takes 764 bits in this order: $`U_0, \dots, U_{11}`$ (46 bits each), $`V_0, \dots, V_3`$ (31 each), and two candidates (44 each). Its 15 comparisons are $`[U_i \lt \mathsf{th}_i]`$ for $`i = 0, \dots, 11`$, $`[U_{11} \lt \mathsf{th}_{12}]`$, and $`[r \lt P]`$ for each candidate. Candidate $`c`$ of attempt $`a`$ has the number $`2a + c`$. For a set $`B`$ of the seven top bits, written as a number whose bit $`b`$ stands for $`r_{37+b}`$, $`\mathsf{m}_B`$ is the product of these bits. The pair products give $`\mathsf{m}_6 = \pi_{19}`$, $`\mathsf{m}_{24} = \pi_{20}`$ and $`\mathsf{m}_{96} = \pi_{21}`$. $`\mathsf{Join}(A, B)`$ makes the Mul $`\mathsf{m}_X \cdot \mathsf{m}_Y = \mathsf{m}_{X \cup Y}`$ for each nonempty $`X \subseteq A`$ by rising number, and within it each nonempty $`Y \subseteq B`$ by rising number.

| Step | Relations, all under working masks | An attempt |
|-|-|-|
| 0 | by attempt: the 276 pair products of the $`U_i`$, then the 44 of the candidates | 320 |
| 1 | one step of Less on the comparisons of all attempts; then by candidate $`\mathsf{Join}(96, 24)`$ and $`\mathsf{Join}(6, 1)`$ | 352 |
| 2 | one step of Less; then by candidate $`\mathsf{Join}(120, 7)`$ | 373 |
| 3, 4, 5 | one step of Less each | 75, 30, 15 |

Then $`E`$ is as in section 5.1 of the signing layer, and $`\mathsf{cell}_j = \sum_{B \supseteq j} (-1)^{\lvert B \rvert - \lvert j \rvert}\mathsf{m}_B`$ with $`\mathsf{m}_0 = 1`$. A candidate leaves 121 values: $`E + r`$, then $`\mathsf{cell}_0, \dots, \mathsf{cell}_{119}`$.

### 4.4 The check and the commit point

Each round has one field. A Sum is formed as in section 4.2, on the 8 values of each $`\mathsf{H}(\epsilon) - \hat{h}`$, with the masks in their order and the number of the round in the pad.

| Step | Route | Senders | Entry |
|-|-|-|-|
| 1 | List | dealers | $`\gamma_c`$ (8 modulo $`P`$), $`\gamma_q`$ (16 modulo $`q`$) |
| 2 | Sum | dealers | $`2M_1 - 2`$ elements, at $`\zeta^2, \zeta^4, \dots, \zeta^{2M_1 - 2}`$ and then $`\zeta, \zeta^3, \dots, \zeta^{2M_1 - 3}`$ |
| 3 | List | dealers | $`\gamma_c'`$ |
| 4 | Sum | dealers | $`2M_2`$ elements, at $`0, 2, 3, \dots, 2M_2`$ |
| 5 | List | dealers | $`\gamma_c''`$ |
| 6 | Echo `gate` | $`S`$, to the holders | $`\mathsf{Comb}`$ of the output values modulo $`P`$ (8) and modulo $`q`$ (16); a dealer adds $`\mathsf{x}, \mathsf{y}, \mathsf{z}`$ as one vector (24) and $`\mathsf{Comb}`$ of the working values modulo $`P`$ (8) |
| commit point | Echo `locked` | $`S`$, to the holders | empty |

The products of all relations stand in one row, by relation. The left factor of a product in relation $`\iota`$ is weighed by $`\gamma_c^{\iota}`$, and piece $`j`$ holds the entries $`jM_2`$ to $`(j+1)M_2 - 1`$. Entry $`j`$ of the folded vectors, counted from 1, stands at the point $`j`$. $`\mathsf{Comb}`$ runs over all values of a deal but its blind, which is the deal's last element. It takes them as they were dealt, sources, masks and coins included, with the weight $`\gamma^1`$ on value 0. The working values modulo $`q`$ enter no $`\mathsf{Comb}`$.

### 4.5 Openings

OpenShort is an Echo from $`S`$ to $`S`$ whose entry is one vector of shares. OpenLong of $`n`$ values takes a Spread from $`S`$ to $`S`$ whose entry is the $`n`$ shares, and then an Echo whose entry starts with the party's $`\lceil n/(f+1) \rceil`$ symbols. The values are the coefficients of the fitted polynomials, the constant first and group after group, cut to $`n`$. After the commit point of a packed batch $`S`$ means the holders, whose places count again from 0.

## 5. Key generation

A party brings the 64-byte seed $`d \Vert z`$ of its ML-KEM-1024 key ($`\mathsf{KeyGen\_internal}`$ of FIPS 203) and three seeds $`\mathsf{seed}_0, \mathsf{seed}_1, \mathsf{seed}_2`$ of 64 bytes. Only round 24 reads $`\mathsf{seed}_2`$. A party draws it once it has passed the commit point, or draws it with the other two and keeps it in memory through the erasure of Algorithm 3. It erases $`\mathsf{seed}_2`$, $`\mathsf{wk}`$ and their streams with the integers of round 24. The coordinator's first message is the task. All echoes go from $`S`$ to $`S`$.

**Pairwise keys.** The nonce is the first 64 bytes of $`\mathsf{Src}(\mathsf{seed}_1, 1)`$. Party $`i`$ encapsulates to each other place by rising place, with $`\mathsf{Encaps\_internal}`$ on the next 32 bytes of $`\mathsf{Src}(\mathsf{seed}_0, 0)`$. Let $`K_{ij}`$ be the secret in the ciphertext from $`i`$ to $`j`$, and let $`\mathsf{ct}_{\mathsf{lo}}`$ and $`\mathsf{ct}_{\mathsf{hi}}`$ be the ciphertexts of the pair that the lower and the higher place sent. Then $`k_{ij}`$ is the XOR of 64 bytes of $`\mathsf{PRF}(K_{ij}; \texttt{pair}; \mathsf{part}(i), \mathsf{part}(j), \mathsf{cx}, \mathsf{ct}_{\mathsf{lo}}, \mathsf{ct}_{\mathsf{hi}})`$ and the same with $`i`$ and $`j`$ swapped in the first three places. Here $`\mathsf{cx}`$ is the committee's hash. A sender first makes the check of FIPS 203 on the encapsulation key, and refuses a [blank key](definitions.md#blank-keys), one with $`\hat{\mathbf{t}} = 0`$ among them (section 2 of the specification). No vector holds such a key. The crate and the second program of section 12 make this test. Without the sealed layer, $`\mathsf{Encaps}`$ with its own coins gives messages of the same form, but these coins pass no hedge (section 12 of the specification), so their generator must be trusted in its place.

**Deals.** With $`M = 44305`$ the check has $`M_1 = 256`$ and $`M_2 = 174`$.

| Deal | Modulus | Values in order |
|-|-|-|
| working | $`P`$ | 30,984 sources of signs, 6,151 masks, 6,912 for the check |
| working | $`q`$ | 16 for the check |
| output | $`P`$ | 21 $`\hat{\mathbf{b}}`$, 12 $`\mathsf{sd}`$, 5,632 sources $`a_j`$ of trits, 4,482 masks, 8 for the blind |
| output | $`q`$ | 1,280 $`\hat{\mathbf{s}}_q`$, 21 $`\hat{\mathbf{b}}_q`$, 16 for the blind |

Each relation under a mask takes the next unused mask of its deal. Signs give bits $`\beta_0, \dots, \beta_{30983}`$. The quotient mask is $`\kappa_i = \sum_{t \lt 20} 2^t \beta_{20i + t}`$, and candidate $`c \lt 6`$ is $`r_c = \sum_{t \lt 44} 2^t \beta_{30720 + 44c + t}`$.

**Rounds 4 to 16** have one field each, a Reveal. It lists the relations of the key and then those of the test. A product $`x \cdot y`$ puts $`x`$ into $`\vec{\mathsf{x}}`$ and $`y`$ into $`\vec{\mathsf{y}}`$ of the check. W marks a working mask, O an output mask, and a dash no mask.

| Round | Relations of the key | Relations of the test |
|-|-|-|
| 4 | $`a_j \cdot a_j`$ for $`j \lt 5632`$ (W) | $`\beta_{30720 + 2i + 1} \cdot \beta_{30720 + 2i}`$ for $`i \lt 132`$ (W), 22 digit products for each candidate |
| 5 | $`a_j \cdot [a_j^2]`$ (-) | Less on $`[r_c \lt P]`$ for $`c = 0, \dots, 5`$, first step: 126 (W) |
| 6 | $`s_i`$ for $`i \lt 2816`$ (O); $`\kappa_i`$ for $`i \lt 1536`$ (O); $`\sum_{b \lt 11} (g_b^2 \check{s}_{b,k}) \cdot \check{s}_{b,255-k}`$ for $`k \lt 128`$ (O) | second step: 60 (W) |
| 7 | $`\sum_{j=1}^{127} \Gamma'_j \cdot \Gamma'_j`$, called $`x_1`$ (W) | 30 (W) |
| 8 | | 12 (W) |
| 9 | | 6 (W) |
| 10 | | the six bits $`[r_c \lt P]`$ (-) |
| 11 | | $`x_0 + r_{c_0}`$, $`x_1 + r_{c_1}`$ (-), called $`o_0, o_1`$ |
| 12 | | Less on $`[r_{c_0} \lt o_0 + 1]`$, $`[r_{c_0} \lt o'_0]`$, $`[r_{c_1} \lt o_1 + 1]`$, $`[r_{c_1} \lt o'_1]`$, first step: 84 (W) |
| 13 to 15 | | 40, 20 and 8 (W) |
| 16 | | for $`n = 0, 1`$: $`\mathsf{eq} \cdot \mathsf{lt}' + (-\overline{\mathsf{eq}}) \cdot \overline{\mathsf{lt}}' + \mathsf{lt} - \overline{\mathsf{lt}} + [o_n \lt \mathsf{cap}_n]`$ (O) |

- In round 6 a dealer forms its working share of $`s_i = 3 j_{2i} + j_{2i+1}`$ from its shares of $`a_j`$ and $`[a_j^2]`$ by Trit, and $`g_b`$ is 5 for $`b \lt 5`$ and 20 above. A party stops if an opened cube is 0.
- The 128 outputs are slots 0 to 127 of $`\Gamma`$, and slot $`255 - k`$ equals slot $`k`$. A share of $`\Gamma`$ is coefficients 0 to 127 of the polynomial with these slots. $`\Gamma' = \Gamma/25`$ and $`x_0 = \Gamma'_0`$.
- $`c_0 \lt c_1`$ are the first two candidates whose bit is 1. $`o_n`$ is read in $`[0, P)`$, and $`o'_n = [o_n - \mathsf{cap}_n]_P`$. Round 12 takes the digit products of round 4 again.
- In round 16 each comparison has two segments left. $`(\mathsf{lt}, \mathsf{eq})`$ and $`\mathsf{lt}'`$ are the higher and the lower one of the comparison with $`o_n + 1`$, and a bar marks those of the comparison with $`o'_n`$.

**The other rounds.**

| Round | Route, name | Senders | Entry |
|-|-|-|-|
| 1 | List | all | the nonce |
| | Hand | all, to all | a ciphertext of 1,568 bytes for each receiver |
| 2 | Hand, Hand | dealers | the working deal, then the output deal |
| 3 | Sum | dealers | Reveal of the 30,984 squares |
| | Echo `dealt` | all | empty |
| 17 to 22 | | | the check |
| 23 | Echo `locked` | all | empty; this is the echo *committed* |
| 24 | Sum | all | 1,301 values modulo $`P`$, then 1,301 modulo $`q`$ |
| 25 | Echo `omega` | all | the 12 shares of $`\mathsf{sd}`$ |
| 26 | Spread `Tz` | all | the 1,536 shares of $`\tilde{\mathbf{t}}`$ modulo $`P`$ |
| 27 | Echo `T` | all | $`\lceil 1536/(f+1) \rceil`$ symbols, the 2 bits, and 21 values, all modulo $`P`$ as three vectors; then 21 values modulo $`q`$ |
| 28 | Echo `stored` | all | empty |

- *Round 24.* Let $`\mathsf{wk}`$ be the first 64 bytes of $`\mathsf{Src}(\mathsf{seed}_2, 3)`$. Stream $`u \lt 4`$ is $`\mathsf{XOF}(\texttt{draw}; \mathsf{wk}, \texttt{wide}, \mathsf{u16}(u))`$, with `wide` as four ASCII bytes. Integer $`i \lt 1301`$ is $`\mathsf{Chain}(13)`$ on the next 13 blocks of 16 bytes of stream $`i \bmod 4`$, with the weights in rising order. The first 1,280 are $`\mathsf{wm}`$ and the last 21 $`\mathsf{wb}`$. $`L_i`$ is taken over the dealers and is 0 at other places. Each vector takes the late pad over $`S`$ for its modulus.
- *Round 26.* Row $`l \lt 21`$ of $`\mathbf{V}`$ is the first 1,280 bytes of $`\mathsf{XOF}(\texttt{tie}; \mathsf{rid}, \mathsf{sd}, \mathsf{u16}(l))`$, each less 128, with the opened $`\mathsf{sd}`$ as a vector of 66 bytes. A coefficient of $`\mathbf{A}`$ above $`(q-1)/2`$ is read less $`q`$.
- *Round 27.* The bits stand in the order of round 16. The two vectors of 21 are the shares of $`\mathbf{V}\mathbf{s}_1 + \hat{\mathbf{b}}`$ and of $`\mathbf{V}\hat{\mathbf{s}}_q + \hat{\mathbf{b}}_q`$.
- *Round 28.* The name of the sharing is $`\mathsf{th}`$ after the reply to round 27. The reply to round 28 is only tested.

A run that fails Key, or has fewer than two good candidates, gets no reply to that round, and starts again on the same task with three new seeds. Without the layer the wide integers do not read $`\mathsf{rid}`$, so a $`\mathsf{seed}_2`$ that all honest parties keep across retries reveals differences of their keys in round 24, and known seeds reveal $`\mathbf{s}_1`$ there.

## 6. A plain batch

$`K`$ is the number of attempts and $`K_a = K`$. Attempts are numbered $`a = 0, \dots, K - 1`$, rounding pairs $`c = 0, \dots, 2K - 1`$ and mask candidates $`e = 2a, 2a + 1`$. The parameter set is *small* at every size.

### 6.1 Fields

| Round | Fields in order: route, name, senders, form |
|-|-|
| 1 | List, all, 64 bytes (nonce). Tell, rounders, $`192 \cdot 2K`$ bytes (hashes of seeds, by $`c`$) |
| 2 | Hand (working deal). Hand (output deal). Tell, all, 192 bytes for each partner by rising place (hashes of run keys). Word, 64 bytes (first salt) |
| 3 | Sum, $`62716K`$ modulo $`P`$. Echo `dealt`, empty. Tell, rounders, $`5632K`$ modulo $`q`$ (rounding). Word, 64 bytes (second salt) |
| 4 | Sum, $`(2816 + 320)K`$. Tell, rounders, $`64K_a`$ bytes (audited seeds). Tell, holders, 40 modulo $`P`$ and 40 modulo $`q`$. Word, $`1536K`$ modulo $`q`$ |
| 5 to 10 | Sum, of $`(2816 + 352)K`$, $`(256 + 373)K`$, $`75K`$, $`30K`$, $`15K`$ and $`244K`$ values |
| 11 to 16 | the check, with $`M = 72329K`$ ($`M_1, M_2 = 512, 566`$ at $`K = 4`$ and $`2048, 1131`$ at $`K = 32`$) |
| 17 | Echo `locked`, empty: the commit point |
| 18 | Spread `load` of $`[\mathbf{s}] - [\hat{\mathbf{s}}]`$, 2,816 modulo $`P`$ |
| 19 | Echo `loaded`, $`\lceil 2816/(f+1) \rceil`$ symbols modulo $`P`$ |

Each Sum is a Reveal of the dealers, and each Echo goes from all of $`S`$ to the holders. Nothing answers the reply to round 19 but a complaint, and $`\mathsf{th}`$ after it enters the hash at which each online phase starts (section 8). A party reads its nonce as the first 64 bytes of $`\mathsf{Src}(\mathsf{seed}, 2)`$, and a rounder its $`2K`$ seeds $`\mathsf{sd}_c`$ of 64 bytes from the bytes that follow. The hash of a seed is 192 bytes of $`\mathsf{XOF}(\texttt{seed}; \mathsf{sd}_c, \text{nonce}, \mathsf{num}(i), \mathsf{u16}(c))`$. Run keys are formed on the reply to round 1.

### 6.2 Dealt values

| Deal | Places, from 0 | Use |
|-|-|-|
| working, $`P`$ | $`62716K`$ | sources, whose squares open in this order in round 3 |
| | $`3981K`$ | working masks, spent in the order of the relations that take one |
| | $`8(4 + 2M_1 + 2M_2)`$ | the check |
| working, $`q`$ | 16 | the check's coin |
| output, $`P`$ | $`2816 \cdot 2K`$ | $`\hat{\mathbf{x}}_c`$, by $`c`$ |
| | 2,816 | $`\hat{\mathbf{s}}`$ |
| | $`256K`$, then $`121 \cdot 2K`$ | output masks of round 6, then of round 10, spent in order |
| | 8 | blind |
| output, $`q`$ | $`2816 \cdot 2K`$, then 16 | $`\hat{\mathbf{y}}_c`$, by $`c`$; blind |

Source number $`n`$ gives the sign $`\mathsf{sn}_n`$ and the bit $`(1 + \mathsf{sn}_n)/2`$. For block $`b \lt K/4`$, coordinate $`j \lt 11264`$ and run $`r \lt 22`$, the sign $`\mathsf{sn}_{11264(22b + r) + j}`$ is entry $`r`$ of $`\mathsf{sg}_j`$ for $`r \lt 14`$, gives one of the 7 bits of $`\mathsf{nb}_j`$ for $`14 \le r \le 20`$, and is the outer sign of step 4 of Block for $`r = 21`$. Attempt $`a`$ takes the 764 bits from source $`61952K + 764a`$ on, in the order of section 4.3.

### 6.3 Relations

A product is written (left factor, right factor), the order in which the check lists it. A *times* is one product under the next working mask. Within a round the groups below follow each other, and each group runs over all blocks, attempts or candidates before the next begins.

1. *Round 4.* (i) For each $`b`$, $`j`$: times $`(\frac12\langle \mathsf{wt}', \mathsf{sg}_j\rangle, \mathsf{nb}_j)`$. (ii) Step 0 of section 4.3.
2. *Round 5.* (i) Put $`\mathsf{en}_j = \frac12\langle \mathsf{wt}, \mathsf{sg}_j\rangle`$ plus the product of round 4, and mix each block. For each $`b`$, $`j`$: the product (outer sign, $`x'_j`$) less value $`j \bmod 2816`$ of $`\hat{\mathbf{x}}_c`$, for the pair $`c`$ of attempt $`4b + \lfloor j/2816 \rfloor`$. No further mask enters, and $`[\mathbf{x}]`$ is the share of $`\hat{\mathbf{x}}_c`$ plus the opened value. (ii) Step 1.
3. *Round 6.* (i) For each $`a`$ and slot $`k \lt 256`$, one relation of the 11 products $`(g_i \check{x}_{i,k}, \check{s}_{i,255-k})`$ of slots of polynomial $`i = 0, \dots, 10`$ of $`[\mathbf{x}]`$ and $`[\hat{\mathbf{s}}]`$, under the next output mask. So $`[u']`$ is held by slots. (ii) Step 2.
4. *Rounds 7 to 9.* Steps 3 to 5.
5. *Round 10.* (i) For each $`e`$, the bit $`[r \lt P]`$ with no product and no mask. (ii) For each $`e`$, the 121 values $`E + r`$, $`\mathsf{cell}_0, \dots, \mathsf{cell}_{119}`$, each with no product under the next output mask.

On the reply to round 10 each party tests that the first $`2K`$ values are bits. Attempt $`a`$ takes the lower of $`e = 2a, 2a + 1`$ whose bit is 1, and is void if there is none. A void attempt keeps its number. Each output is its mask plus the value that opened under it.

### 6.4 Dither, rounding and audit

**Dither.** For pair $`c`$ and part $`p \in \lbrace 0, 1 \rbrace`$ (1,280 and 1,536 coefficients), rounder $`i`$ opens the four streams $`\mathsf{XOF}(\texttt{dither}; \mathsf{sd}_c, \mathsf{rid}, \text{first salt}, \mathsf{num}(i), \mathsf{u16}(c), \mathsf{u16}(4p + l))`$, $`l \lt 4`$. Coefficient $`n`$ of the part reads stream $`n \bmod 4`$. It takes the next $`n_0 + 1`$ strings of 16 bytes through Gauss, with the weights $`\mathsf{a}_1, \dots, \mathsf{a}_{n_0}, \mathsf{a}`$ in this order. The table of Gauss runs from $`\mathsf{tail}_1 = 164999023481687556270983098898619259518`$ to $`\mathsf{tail}_{155} = 11774187`$, with $`13.2^2 = 174.24`$ exactly.

| $`f`$ | 1 | 2 | 3 | 8 | 33 | 63 |
|-|-|-|-|-|-|-|
| first part: $`n_0`$; $`\mathsf{a}`$ | 20; $`854 \cdot 2^{43}`$ | 20; $`539 \cdot 2^{43}`$ | 20; $`533 \cdot 2^{42}`$ | 19; $`530 \cdot 2^{43}`$ | 19; $`1020 \cdot 2^{41}`$ | 19; $`677 \cdot 2^{41}`$ |
| second part | 19; $`573 \cdot 2^{41}`$ | 19; $`780 \cdot 2^{40}`$ | 19; $`1012 \cdot 2^{39}`$ | 18; $`673 \cdot 2^{40}`$ | 18; $`655 \cdot 2^{39}`$ | 18; $`885 \cdot 2^{38}`$ |

**Rounding** (round 3). All pairs form one vector of $`5632K`$ values, by $`c`$. The rounder multiplies its shares of $`\hat{\mathbf{x}}`$ by $`L_i`$ modulo $`P`$, adds the pad under `round pad` and number 0, applies Round to each value, subtracts $`L_i \hat{\mathbf{y}}^{(i)}`$ with $`L_i`$ taken modulo $`q`$, and adds the pad modulo $`q`$ under `field pad` and number 0. Weights and pads run over the rounders.

**Draw of the audit,** from one stream $`\mathsf{XOF}(\texttt{audit}; \mathsf{rid}, \text{second salt})`$.

1. Start with the list $`0, \dots, K + K_a - 1`$. Repeat $`K_a`$ times: with $`n`$ the length of the list, read one byte, keep its low $`\mathrm{bitlength}(n)`$ bits, read again while the value is $`n`$ or more, and strike the entry at that place. A party drops the batch after 1,026 refusals in one strike.
2. The struck pairs, rising, are audited. Attempt $`a`$ takes entry $`a`$ of what is left.
3. Read $`40 \cdot 352 K_a`$ bytes. Row $`j`$ takes $`352 K_a`$ of them in turn. Its bit $`n`$ is bit $`n \bmod 8`$ of byte $`\lfloor n/8 \rfloor`$, and meets value $`n \bmod 2816`$ of audited pair number $`\lfloor n/2816 \rfloor`$.

In round 4 the seeds stand in the order of the audited pairs, and the sums in the order $`\phi_1, \dots, \phi_{40}`$, then $`\phi'_1, \dots, \phi'_{40}`$. The coordinator refuses a row whose centred value $`x`$ has $`500x^2 \gt 8027 \cdot 2816 K_a (2f + 1) P^2`$. The test is on exact integers, and its left side can pass $`2^{140}`$, so 128 bits do not hold it. Its Word in round 4 lists $`\bar{\mathbf{A}}\bar{\mathbf{y}}^{\rm rnd}`$ for the pair of each attempt, by $`a`$, as coefficients in $`[0, q)`$. Void attempts are not known yet and stand in it too.

## 7. The packed batch

This section gives the batch of the [packed form](moulin-packed.md). The task's second byte $`w`$ is $`m_W`$, the holders are $`W`$, and dealers and rounders are $`\mathcal{D}`$, which send only the fields marked so. All of $`S`$ deal. Round 1, the seeds, dithers, rounding, audit, program of noise and masks (*coin program*), the products of $`u'`$ and rounds 19 and 20 are those of section 6, on the values named below. A *position* counts the places of a *side* from 0: the side is $`S`$ for working values and $`W`$ for output values. For a side of $`m'`$ places, $`\mathsf{rank}(j, \iota) = (j - \iota) \bmod m'`$, where $`j`$ stands for the position of the place. "Slot $`h`$" is the value at $`\mathsf{sl}_h`$, and $`i^h`$ is a power of the index of dealer $`i`$.

### 7.1 Sizes and places

| Symbol | Value | At $`m = 5`$, $`f = 1`$, $`\kappa = 2`$, $`K = 4`$ |
|-|-|-|
| $`\mathsf{c}`$, $`\mathsf{G}`$, $`\mathsf{wd}`$ | $`\lceil 256/\kappa \rceil`$, $`\lceil K/\kappa \rceil`$, $`m - f`$ | 128, 2, 4 |
| $`\mathsf{b}`$, polynomials of one vector over all nonces | $`11\mathsf{c}K`$ | 5,632 |
| $`\mathsf{R}`$, sources | $`22\mathsf{b} + 764\mathsf{G}`$ | 125,432 |
| $`K_c`$, rounding pairs | $`K + K_a`$, with $`K_a = \max(4, \lfloor K/4 \rfloor)`$ | 8 |
| $`n_{\rm mx}`$, mixing dealings | $`\mathsf{c}\lceil 11K/\mathsf{wd} \rceil`$ | 1,408 |
| $`n_{\rm un}`$, unpacking dealings | $`\lceil (11\mathsf{c}K_c + 242\mathsf{G})/\mathsf{wd} \rceil`$ | 2,937 |
| $`\mathsf{zr}_3, \dots, \mathsf{zr}_{11}`$, openings under zero masks | $`\mathsf{R}`$, $`3\mathsf{b} + 764\mathsf{G}`$, then $`320, 352, 373, 75, 30, 15, 2`$ times $`\mathsf{G}`$ | |
| $`\mathsf{st}_n`$ | $`\mathsf{zr}_3 + \dots + \mathsf{zr}_{n-1}`$ | |
| $`n_{\rm zr}`$, zero dealings | $`\lceil \mathsf{st}_{12}/\mathsf{wd} \rceil`$ | 36,548 |
| $`M`$; $`M_1`$, $`M_2`$ | $`\max(82\mathsf{b} + 3457\mathsf{G} + \mathsf{c} + 1,\ 2816K)`$; as in section 4 | 468,867; 512, 916 |

The three deals hold these values, in this order.

| Deal | Side, degree, name | Values | Count in the example |
|-|-|-|-|
| 0, modulo $`P`$ | $`S`$, $`\bar{f}`$, `plain` | $`\mathsf{wd} \cdot n_{\rm mx}`$ mixing masks $`\hat{z}`$; $`\mathsf{R}`$ sources $`a_0, a_1, \dots`$; $`3\mathsf{b} + 1929\mathsf{G}`$ masks of products, taken in the order of relations; $`\mathsf{x}_0`$, $`\mathsf{y}_0`$ and the blind (8 values each) | 151,842 |
| 1, modulo $`P`$ | $`W`$, $`f`$, `kept` | $`\mathsf{wd} \cdot \kappa \cdot n_{\rm un}`$ values under unpacking masks; $`\hat{\mathbf{s}}`$ (2,816); $`256K`$ masks of $`u'`$, by attempt; $`\gamma_c`$, $`\varsigma`$, $`\gamma_c'`$, $`\gamma_c''`$; $`2M_1 - 2`$ masks $`\hat{h}`$; $`\mathsf{x}'_0`$, $`\mathsf{y}'_0`$; $`2M_2`$ masks $`\hat{h}`$; the blind (8 values for each element from $`\gamma_c`$ on) | 50,224 |
| 2, modulo $`q`$ | $`W`$, $`f`$, `kept` | $`\hat{\mathbf{y}}`$ of the $`K_c`$ pairs (2,816 each); the blind; $`\gamma_q`$ (16 values each) | 22,560 |

Full-degree masks are numbered $`\mathsf{wd} \cdot \iota + h'`$, for output $`h'`$ of dealing $`\iota`$ among $`n_{\rm mx} + n_{\rm un} + n_{\rm zr}`$ dealings. Four maps fix all places.

- $`\mathsf{crd}(v, g)`$: coordinate $`g \lt 2816`$ of vector $`v`$ (an attempt or a rounding pair) lies in slot $`\lfloor (g \bmod 256)/\mathsf{c} \rfloor`$ of polynomial $`\mathsf{c}(11v + \lfloor g/256 \rfloor) + ((g \bmod 256) \bmod \mathsf{c})`$.
- $`\mathsf{mx}(p) = \mathsf{wd}(\mathsf{c}\lfloor u/\mathsf{wd} \rfloor + (p \bmod \mathsf{c})) + (u \bmod \mathsf{wd})`$ with $`u = \lfloor p/\mathsf{c} \rfloor`$. It is the place in deal 0 of the mixing mask of polynomial $`p \lt \mathsf{b}`$, and the number of its full-degree mask.
- $`\mathsf{un}(n, h) = \mathsf{wd}(\kappa\lfloor n/\mathsf{wd} \rfloor + h) + (n \bmod \mathsf{wd})`$ is the place in deal 1 of the value that unpacking mask $`n`$ hides in slot $`h`$. That mask has the number $`\mathsf{wd} \cdot n_{\rm mx} + n`$. Coordinate $`g`$ of $`\hat{\mathbf{x}}`$ of pair $`v`$ is at $`\mathsf{un}(p, h)`$ for $`(p, h) = \mathsf{crd}(v, g)`$.
- $`\mathsf{blk}(n, e, p) = 44\mathsf{c}(n\lfloor p/44\mathsf{c} \rfloor + e) + (p \bmod 44\mathsf{c})`$ is vector $`e`$ of $`n`$ in the block of four attempts that holds polynomial $`p`$.

### 7.2 The deal (round 2)

**Corrections.** Let a deal have a side of $`m'`$ places, degree $`\mathsf{dg}`$, $`\mathsf{op} = m' - \mathsf{dg} - 1`$ and $`n = \lceil \text{count}/\mathsf{wd} \rceil`$ dealings.

1. Dealer $`i`$ draws $`n`$ values $`\mathsf{v}_{ij,\iota}`$ for each place $`j \ne i`$ of the side, from the stream of a deal under `point`, the deal's name and modulus.
2. It *corrects* $`j`$ in dealing $`\iota`$ if $`\mathsf{rank}(j, \iota) \lt \mathsf{op}`$ and $`j \ne i`$, unless $`i`$ lies in the side with $`\mathsf{rank}(i, \iota) \ge \mathsf{op}`$ and $`\mathsf{rank}(j, \iota) = 0`$. The $`\mathsf{dg} + 1`$ other places but $`i`$ fix $`p_{i,\iota}`$.
3. Its vector lists $`p_{i,\iota}(j) - \mathsf{v}_{ij,\iota}`$ by rising $`j`$, and for one $`j`$ by rising $`\iota`$.
4. The coordinator gives $`j`$, for each $`\iota`$ with $`\mathsf{rank}(j, \iota) \lt \mathsf{op}`$ in rising order and each $`h \lt \mathsf{wd}`$ with $`\mathsf{wd} \cdot \iota + h \lt \text{count}`$, the sum of $`i^h`$ times the correction over the dealers that correct $`j`$.
5. The share of $`j`$ at place $`\mathsf{wd} \cdot \iota + h`$ is $`j^h p_{j,\iota}(j) + \sum_{i \in S \setminus \lbrace j \rbrace} i^h \mathsf{v}_{ij,\iota}`$, plus that sum if it gets one.

**Full-degree masks.** Dealer $`i`$ draws one value $`Z_{i,\iota}(j)`$ for each dealing and each other $`j \in S`$, from the stream under `deal`, the name `plain` and $`P`$. It sets $`Z_{i,\iota}(i)`$ so that the polynomial through all $`m`$ points has $`\mathsf{tg}_{\iota,0}`$ at 0. Its vector lists $`Z_{i,\iota}(\mathsf{sl}_h) - \mathsf{tg}_{\iota,h}`$ by rising $`\iota`$, and for one $`\iota`$ by $`h = 1, \dots, \kappa - 1`$. The targets are these.

- Mixing dealing $`\mathsf{c}u + r`$, with $`r \lt \mathsf{c}`$: let entry $`\mathsf{c}h + r`$ of a vector $`\mathbf{a}`$ of $`\mathsf{c}\kappa`$ entries be slot $`h`$ of $`p_{i,\mathsf{c}u + r}`$ in deal 0. Replace its first 256 entries by $`\mathbf{H}^{-1}`$ of them. Then $`\mathsf{tg}_{\mathsf{c}u + r, h}`$ is entry $`\mathsf{c}h + r`$.
- Unpacking dealing $`n_{\rm mx} + \iota`$: slot $`h`$ takes $`p_{i,\kappa\iota + h}(0)`$ of deal 1. Helpers form these too.
- Zero dealings: 0.

Party $`j`$ holds $`Z(j) = \sum_{i \in S} i^{h'} Z_{i,\iota}(j)`$ for mask number $`\mathsf{wd} \cdot \iota + h'`$. The coordinator keeps $`\mathsf{off}_h`$, the sum of $`i^{h'}`$ times entry $`(\iota, h)`$.

### 7.3 Opening and returning

In each of rounds 3 to 11 one field of route Give, from all of $`S`$, holds the round's values $`z^{(i)} - Z(i)`$ as one vector. Value $`j`$ of round $`n`$ takes this mask.

| Values | Mask number |
|-|-|
| the first $`\mathsf{b}`$ of round 5 | $`\mathsf{mx}(j)`$ |
| the first $`\mathsf{b}`$ of round 6 | unpacking mask $`11\mathsf{c} \cdot \mathsf{live}(\lfloor j/11\mathsf{c} \rfloor) + (j \bmod 11\mathsf{c})`$, where $`\mathsf{live}(i)`$ is the pair of attempt $`i`$ |
| those from $`2\mathsf{G}`$ on in round 11 | unpacking mask $`11\mathsf{c}K_c + j - 2\mathsf{G}`$ |
| all others | $`\mathsf{wd}(n_{\rm mx} + n_{\rm un}) + \mathsf{st}_n + j'`$, where $`j'`$ is $`j - \mathsf{b}`$ in rounds 5 and 6 and $`j`$ elsewhere |

The coordinator interpolates each value over all $`m`$ points, adds $`\mathsf{off}_h`$ in slot $`h \ge 1`$, and gets $`o_{j,h}`$. **Return** numbers the polynomials of each returned vector from 0, and each cell of the table below is one vector. Polynomial $`\iota`$ is the one of least degree with its $`\kappa`$ values in the slots (to $`S`$) or its one value at 0 (to $`W`$) and 0 at the $`f`$ places of rank below $`f`$. The place $`j`$ gets the points of the polynomials with $`\mathsf{rank}(j, \iota) \ge f`$, by rising $`\iota`$, and takes 0 for the others. The private part of a Give is the vector for side $`S`$, then the vector modulo $`P`$ for $`W`$, then the one modulo $`q`$, each packed alone and empty where nothing is due.

| Reply to round | Returned to $`S`$ | Returned to $`W`$ |
|-|-|-|
| 3 | $`\mathsf{R}`$ polynomials of roots $`\varrho \lt P/2`$ of $`o_{j,h}`$, then $`\mathsf{R}`$ of $`\bar{\varrho} = 1/\varrho`$ | |
| 4, 7 to 10 | $`o_j`$ for each $`j`$ | |
| 5 | for $`j \lt \mathsf{b}`$ the mixed values: on each unit $`u \lt 11K`$ put $`o_{\mathsf{c}u + r, h}`$ at entry $`\mathsf{c}h + r`$, apply $`\mathbf{H}`$ to the first 256 entries, and put them back; then $`o_j`$ for $`j \ge \mathsf{b}`$ | |
| 6 | $`o_j`$ for $`j \ge \mathsf{b}`$ | $`o_{p,h}`$ as polynomial $`\kappa p + h`$, for $`p \lt \mathsf{b}`$ |
| 11 | nothing | nothing |

### 7.4 Relations

$`\mathsf{sg}(\omega, n)`$ is the product with first factor $`\omega a_n`$ and second factor $`\bar{\varrho}_n`$. A *masked* relation subtracts the next mask of products, and its result is that mask plus the returned share. The other relations subtract nothing. The list gives the order of relations, and of products within them, for the check as well.

0. *Logged on the reply to round 3, never sent.* For $`n = 0, \dots, \mathsf{R} - 1`$: the product $`(a_n - \varrho_n)(a_n + \varrho_n)`$, then the product $`\bar{\varrho}_n \cdot \varrho_n`$ with linear term $`-1`$. The squares $`a_n^2`$ that round 3 sends are not logged.
1. *Round 4,* masked, $`j \lt 3\mathsf{b}`$. Put $`t = \lfloor j/44\mathsf{c} \rfloor \bmod 3`$ and $`p = 44\mathsf{c}\lfloor j/132\mathsf{c} \rfloor + (j \bmod 44\mathsf{c})`$, so that $`j = \mathsf{blk}(3, t, p)`$. For $`t = 0`$: $`\sum_{e \lt 14} \mathsf{sg}(\mathsf{wt}'_e/2, \mathsf{blk}(22, e, p))`$. For $`t = 1`$: $`\sum_{e = 14}^{20} \mathsf{sg}(1/2, \mathsf{blk}(22, e, p)) + 7/2`$. For $`t = 2`$: $`\mathsf{sg}(1, \mathsf{blk}(22, 21, p))`$. Call the result $`\mathsf{sm}_j`$.
2. *Round 4,* masked, $`j = 3\mathsf{b} + n`$ with $`n \lt 764\mathsf{G}`$: $`\mathsf{sg}(1/2, 22\mathsf{b} + n) + 1/2`$. The results are the bits of the coin program, run on $`\mathsf{G}`$ coins of 764 bits.
3. *Round 5.* For $`p \lt \mathsf{b}`$: $`\sum_{e \lt 14} \mathsf{sg}(\mathsf{wt}_e/2, \mathsf{blk}(22, e, p)) + \mathsf{sm}_{\mathsf{blk}(3,0,p)} \cdot \mathsf{sm}_{\mathsf{blk}(3,1,p)}`$. Put $`\mathsf{mixed}_p`$ to the mixing mask at $`\mathsf{mx}(p)`$ plus the returned share. Then the $`320\mathsf{G}`$ digit products, masked.
4. *Round 6.* For $`p \lt \mathsf{b}`$, with $`u = \lfloor p/\mathsf{c} \rfloor`$ and $`u_0 = u \bmod 44`$: the product $`\mathsf{sm}_{\mathsf{blk}(3,2,p)} \cdot \sum_{x \lt 44} \mathbf{H}_{44}[u_0, x]\, \mathsf{mixed}_{\mathsf{c}(u - u_0 + x) + (p \bmod \mathsf{c})}`$. A holder's share $`\mathsf{nc}_{p,h}`$ of slot $`h`$ is the value at $`\mathsf{un}(n, h)`$, for the unpacking mask $`n`$ of value $`p`$, plus returned share $`\kappa p + h`$. The nonce of attempt $`i`$ is $`\mathsf{nc}`$ at $`\mathsf{crd}(i, g)`$. Then the next $`352\mathsf{G}`$ products of the coin program, masked.
5. *Rounds 7 to 10.* Its further $`373\mathsf{G}`$, $`75\mathsf{G}`$, $`30\mathsf{G}`$ and $`15\mathsf{G}`$ products, masked.
6. *Round 11,* with no product. The bits $`[r \lt P]`$ of candidates $`0, \dots, 2\mathsf{G} - 1`$ (group $`\iota`$ has $`2\iota`$ and $`2\iota + 1`$), and then for each candidate $`E + r`$ and its 120 cell bits. A holder's share $`\mathsf{td}_{j,h}`$ is $`o_{j,h}`$ for $`j \lt 2\mathsf{G}`$, and else $`o_{j,h}`$ plus the value at $`\mathsf{un}(11\mathsf{c}K_c + j - 2\mathsf{G}, h)`$.

The *second list* holds the $`256K`$ relations of $`u'`$, by attempt and then by slot of the transform, on the holders' nonces, $`\hat{\mathbf{s}}`$ and the masks of $`u'`$. All holders log them, and $`\mathcal{D}`$ reveals them in round 7. Attempt $`i`$ takes slot $`h = i \bmod \kappa`$ of group $`\iota = \lfloor i/\kappa \rfloor`$ and the first candidate $`t \in \lbrace 2\iota, 2\iota + 1 \rbrace`$ with $`o_{t,h} = 1`$, so its 121 values are $`\mathsf{td}_{2\mathsf{G} + 121t, h}`$ and the next 120. It is void if there is none. Each party tests that all $`2\mathsf{G}\kappa`$ bits, spare slots too, are 0 or 1.

### 7.5 The check

Let $`n_1`$ be the count of relations in the list of section 7.4, and $`n_4 = 2\mathsf{R} + \mathsf{zr}_4`$. Relation $`\iota = 1, 2, \dots`$ weighs $`\gamma_c^{\iota}`$, and relation $`t = 1, 2, \dots`$ of the second list weighs $`\gamma_c^{n_1 + t}`$.

- **First part.** All products in order, with the weight on the first factor. Then the pair $`(\sum_\iota \gamma_c^\iota \mathsf{lin}_\iota, 1)`$, where $`\mathsf{lin}_\iota`$ is the linear term, less the result if the relation is masked. Then, for $`r \lt \mathsf{c}`$, the pair $`(-\gamma_c^{n_4 + 1} \sum_{u \lt 11K} \gamma_c^{\mathsf{c}u}\, \mathsf{mixed}_{\mathsf{c}u + r}, \Upsilon_r(i))`$ at the party's index $`i`$. For $`\Upsilon`$ put $`\gamma_c^{r}\varsigma^{h+1}`$ at entry $`\mathsf{c}h + r`$, replace the first 256 entries by $`\mathbf{H}^{-1}`$ of them, and divide entry $`\mathsf{c}h + r`$ by $`\varsigma^{h+1}`$. $`\Upsilon_r`$ has degree below $`\kappa`$ and this entry in slot $`h`$. These $`\mathsf{c}`$ second factors lie in $`\mathbb{E}`$.
- **Second part and target,** at holders. The products of the second list, and $`\mathsf{z} = \sum_t \gamma_c^{n_1 + t} u'_t + \sum_h \varsigma^{h+1}\big(\gamma_c^{n_4 + \mathsf{b} + 320\mathsf{G}} \sum_{p \lt \mathsf{b}} \gamma_c^{p+1}\mathsf{nc}_{p,h} + \gamma_c^{n_1 - 244\mathsf{G}} \sum_{j \lt 244\mathsf{G}} \gamma_c^{j+1}\mathsf{td}_{j,h}\big)`$, where $`u'_t`$ is mask plus revealed sum.
- **Folds.** Both parts are padded to $`M_1 M_2`$ entries and folded as in section 4, the first with $`(\mathsf{x}_0, \mathsf{y}_0)`$ and the second with $`(\mathsf{x}'_0, \mathsf{y}'_0)`$. At each point, in the order of section 4, party $`i`$ sends $`L^{\varsigma}_i \mathsf{H}_1^{(i)}`$, and a party of $`\mathcal{D}`$ adds $`L_i(\mathsf{H}_2^{(i)} - \hat{h}^{(i)})`$ with $`L_i`$ over $`\mathcal{D}`$. The pad is under `show pad` and the round's number, over $`S`$. A holder's share of $`\mathsf{H}`$ is its mask plus the sum.
- **Comb** runs with consecutive powers from $`\gamma^1`$ on. On $`S`$: deal 0 without its blind, then all shares returned to $`S`$ in rounds 3 to 10 in order, zeros included. On $`W`$ modulo $`P`$: deal 1 without its blind, then the $`\kappa\mathsf{b}`$ shares returned to $`W`$. Modulo $`q`$: deal 2 without blind and $`\gamma_q`$.

### 7.6 Fields

Counts are values modulo $`P`$ unless marked. Each Echo goes from all of $`S`$ to the holders.

| Round | Fields in order |
|-|-|
| 1 | as in section 6, with $`192K_c`$ bytes of seed hashes from each rounder |
| 2 | Give: corrections of deals 0, 1 and 2 and the vector of masks, four vectors with $`n(\mathsf{op} - 1)`$ values for a dealer in the side, $`n \cdot \mathsf{op}`$ for one outside, and $`(\kappa - 1)(n_{\rm mx} + n_{\rm un} + n_{\rm zr})`$; Tell: $`m - 1`$ hashes of run keys from each party; Word: first salt |
| 3 | Give: $`\mathsf{R}`$; Echo `dealt`, empty; Tell from $`\mathcal{D}`$: $`2816K_c`$ modulo $`q`$; Word: second salt |
| 4 | Give: $`\mathsf{zr}_4`$; Tell from $`\mathcal{D}`$: $`64K_a`$ bytes of seeds; Tell from $`W`$: 40, and 40 modulo $`q`$ |
| 5, 6 | Give: $`\mathsf{b} + 320\mathsf{G}`$, $`\mathsf{b} + 352\mathsf{G}`$ |
| 7 | Sum from $`\mathcal{D}`$: $`256K`$, as Reveal; Give: $`373\mathsf{G}`$; Word: $`1536K`$ modulo $`q`$ |
| 8, 9, 10 | Give: $`75\mathsf{G}`$, $`30\mathsf{G}`$, $`15\mathsf{G}`$ |
| 11 | Give: $`244\mathsf{G}`$; Word: $`244\mathsf{G}\kappa`$, with $`o_{j,h}`$ at $`\kappa j + h`$; Echo `held`, empty |
| 12 | List from $`\mathcal{D}`$: $`\gamma_c`$ (8), $`\varsigma`$ (8), $`\gamma_q`$ (16 modulo $`q`$), three vectors |
| 13 | Sum from $`S`$: $`8(2M_1 - 2)`$ |
| 14 | List from $`\mathcal{D}`$: $`\gamma_c'`$ (8) |
| 15 | Sum from $`S`$: $`16M_2`$ |
| 16 | List from $`\mathcal{D}`$: $`\gamma_c''`$ (8) |
| 17 | Echo `gate`: $`\mathsf{x}, \mathsf{y}`$ (16), Comb on $`S`$ (8); a holder adds $`\mathsf{x}', \mathsf{y}', \mathsf{z}`$ (24), Comb (8) and Comb modulo $`q`$ (16), five vectors in all |
| 18 | Echo `locked`, empty |
| 19, 20 | as rounds 18 and 19 of section 6, among $`W`$ |

The Word of round 7 is $`\mathbf{w}^{\rm pub}`$ whole, by attempt: $`\bar{\mathbf{A}}`$ applied to $`\bar{\mathbf{y}}^{\rm rnd}`$ of the attempt's pair plus $`\mathsf{Round}(\cdot, 0)`$ of the values $`o`$ of round 6 at $`\mathsf{crd}(i, g)`$. Parties add nothing to it. A helper ends with its message of round 18. Holders test that reply on the tags of all of $`S`$ and chain it into $`\mathsf{th}`$. From round 19 on, and in online phases, $`S`$ means $`W`$, whose places count again from 0, as in section 4.5, so that they keep their numbers where the holders are the least parties.

## 8. The online phase

The attempts of a batch have the numbers $`0, \dots, K - 1`$, and void ones keep theirs. Let $`I^+`$ be $`\mathsf{u8}(\lvert I \rvert)`$ followed by the numbers. The request is $`\mathsf{enc}(\mathsf{rid}, I^+, M')`$ with the batch's $`\mathsf{rid}`$, and a party refuses an $`M'`$ whose first byte is 255, but for the string of the key file that it forms from its own stored values under rule 2 of section 11 of the specification. The phase starts at $`\mathsf{th} = \mathsf{Hash}(\texttt{sign}; \mathsf{th}_{\rm b}, I^+, M')`$, where $`\mathsf{th}_{\rm b}`$ is the batch's transcript hash after its last reply, the same for all phases of the batch. The reply to round 1 chains on this $`\mathsf{th}`$, and not on $`\mathsf{rid}`$. Each round has one field from all holders, and each vector runs over the attempts that are left, by rising number.

| Round | Route, name | Entry |
|-|-|-|
| 1 | Echo `sign` | empty |
| 2 | Spread `w` | $`\bar{\mathbf{A}}\hat{\mathbf{y}}^{(i)}`$, 1,536 values modulo $`q`$ an attempt, by coefficient |
| 3 | Echo `w listed` | the symbols, $`\lceil 1536\lvert I \rvert/(f+1) \rceil`$ values modulo $`q`$ |
| 4 | Echo, named as below | $`v^{(i)}`$, one value modulo $`P`$ for each attempt with a pick |
| 5 | Echo `acc` | $`b^{(i)}`$, one value modulo $`P`$ for each of these |
| 6 | Tell | $`\hat{\mathbf{y}}^{(i)} + c\mathbf{s}_1^{(i)}`$ on the first part, 1,280 values modulo $`q`$ for each attempt with $`b = 1`$ |

The name in round 4 is the string `gv` followed, for each attempt with a pick, by 256 bytes $`c_k \bmod 3`$, so that $`-1`$ is written as 2. $`v^{(i)}`$ is the formula of section 7.1 of the signing layer on the party's shares, with $`u`$ from Algorithm 6, the stored $`\Gamma`$ and no public term. $`\mathsf{SampleInBall}`$ reads the first 256 bytes of its stream alone, and positions that it has not filled by then stay 0.

The numbers in $`I^+`$ take a byte each, and the code takes an empty $`M'`$. If no attempt is left after the reply to round 3 or 5, the party ends with no message. Round 6 has no reply. The coordinator interpolates at 0 and runs Assemble with the first part of $`\bar{\mathbf{y}}^{\rm pub}`$ (step 7 of Algorithm 5 of the specification, or in a packed batch the vector to which section 7.6 applies $`\bar{\mathbf{A}}`$), and outputs the signatures that verify, by rising number.

## 9. Resharing

Each party, old or new, brings the seed of its ML-KEM key and two seeds, used as $`\mathsf{seed}_0`$ and $`\mathsf{seed}_1`$ in section 5. An old party encapsulates to each new place, and a new party to each other place, by rising place. In the pairwise keys $`\mathsf{cx} = \mathsf{Hash}(\texttt{task}; \text{the task's parts})`$. Two old parties keep their stored key. The fields are $`\mathbb{E}' = \mathbb{F}_P[Z]/(Z^{16} - 7)`$ and $`\mathbb{E}'_q = \mathbb{F}_q[Z]/(Z^{32} - 5)`$.

The deal named `plain` goes to $`S`$ and holds $`\gamma`$ and then $`\hat{b}`$: 32 values modulo $`P`$ and 64 modulo $`q`$. The deal named `kept` goes to the new parties and holds $`\hat{\mathbf{k}}`$ and then $`\hat{b}'`$: $`2944 + 16`$ values modulo $`P`$ and $`1280 + 32`$ modulo $`q`$. In it the dealer at place $`d`$ takes its points from the new parties at positions $`d + 1, \dots, d + f' + 1`$ modulo $`N'`$, counted from 0. Its part of value $`n`$ is $`i^{\,n \bmod \mathsf{wd}}\, p_{i, \lfloor n/\mathsf{wd} \rfloor}(0)`$.

| Round | Route, name | Senders, receivers | Entry |
|-|-|-|-|
| 1 | List | all | the nonce |
| | Hand | $`S`$, to the new parties | a ciphertext for each receiver |
| | Hand | new parties, to all | a ciphertext for each receiver |
| 2 | Hand, Hand | $`S`$ | the deal `plain`, then the deal `kept` |
| 3 | Echo `dealt` | all, to all | empty |
| 4 | Sum | $`S`$ | 2,960 values modulo $`P`$, then 1,312 modulo $`q`$, each vector under the late pad over $`S`$ |
| 5 | Echo `coin` | $`S`$, to all | 16 values modulo $`P`$, then 32 modulo $`q`$ |
| 6 | Echo `rows` | all, to the new parties | $`\mathsf{Comb}`$: 16 values modulo $`P`$, then 32 modulo $`q`$ |
| 7 | Echo `stored` | new parties, to the new parties | empty |

$`\mathbf{k}`$ has the order of the stored share, and $`\mathsf{Comb}`$ weighs its first value by $`\gamma^1`$. Old parties end with their message of round 6 and get no further reply. The new name is $`\mathsf{th}`$ after the reply to round 6. A new party stores its keys to the other new parties by index, and takes $`\rho`$ and $`\mathbf{t}`$ from the old sharing.

## 10. Complaints and disclosure

In a batch or an online phase, a party whose Form and Own pass and whose Auth fails sends one byte in place of its next message: the index of the least place whose tag is false in any field of the reply. It does so after a last reply too. The coordinator reads a message of one byte that names another party of the task's set as a complaint. After any other failed test, and in key generation and resharing, a party sends nothing.

The form of $`\mathsf{End}`$ belongs to the caller's channel, which binds it to the batch. The vectors send the empty string in place of a reply. In a batch that it has not dropped, a party discloses once it has taken the reply to round 1 and until it sends `locked`. A disclosure is its seeds $`\mathsf{sd}_0, \dots, \mathsf{sd}_{K + K_a - 1}`$, if it is a rounder, and then its run keys of 64 bytes by rising partner. One of another length that is no complaint has a false form. The coordinator forms each hash again from the disclosed secret, the sender's nonce and $`\mathsf{rid}`$, compares the two ends of each pair of partners, and replays. A replay compares the entries of all fields of a message, without tags, from round 2 up to the round that failed. How the coordinator stores them is its own affair. Section 11 wraps a disclosure. A complaint stays one byte in the clear, and $`\mathsf{End}`$ does not change.

## 11. The sealed layer

The layer changes the bytes of key generation, batches and resharing as follows. The *inner* message and reply are those of the sections above. Online phases do not change, but they start from the batch's last $`\mathsf{th}`$ of item 3.

1. **Task.** It gets one more part, the string `sealed`, in last place. $`\mathsf{rid}`$ and the hash of a resharing's task cover it.
2. **Draw.** A party brings one 64-byte seed, its 64-byte hedge and the period number $`\mathsf{per}`$. Let $`\mathsf{ek}`$ be its encapsulation key (in a batch, the one at its index in the committee), and $`\mathsf{nw}`$ be 1 for a new party of a resharing and else 0. All outputs have 64 bytes unless stated.

| Value | Definition |
|-|-|
| $`\mathsf{dr}`$ | $`\mathsf{PRF}(\text{hedge}; \texttt{sealed draw}; \mathsf{u8}(\text{kind}) \Vert \mathsf{u8}(\mathsf{nw}), \mathsf{u64}(\mathsf{per}), \text{seed})`$ |
| nonce | $`\mathsf{PRF}(\mathsf{dr}; \texttt{sealed nonce}; \mathsf{ek}, \mathsf{u64}(\mathsf{per}))`$ |
| $`\mathsf{sv}`$ | $`\mathsf{PRF}(\mathsf{dr}; \texttt{sealed secret}; \mathsf{ek}, \mathsf{u64}(\mathsf{per}))`$ |
| coins from $`i`$ to $`j`$ | 32 bytes of $`\mathsf{PRF}(\mathsf{sv}; \texttt{sealed coins}; \text{the task's bytes}, \mathsf{num}(i), \mathsf{num}(j), \mathsf{ek}_j)`$ |
| dither seeds of a rounder | $`64(K + K_a)`$ bytes of $`\mathsf{PRF}(\mathsf{sv}; \texttt{sealed seed}; \mathsf{th}, \mathsf{num}(i))`$, on $`\mathsf{th}`$ after round 1 |
| $`\mathsf{seed}_2`$ of key generation | $`\mathsf{PRF}(\mathsf{sv}; \texttt{sealed seed}; \mathsf{th}, \mathsf{num}(i))`$, on $`\mathsf{th}`$ after round 23 |

In a batch round 1 holds the nonces alone. The field with the hashes of the dither seeds moves, unchanged, to round 2, where it stands just before the hashes of the run keys.

3. **Reply.** Each reply from round 1 on is the inner reply, then $`\mathsf{sum}_j`$, then a list. $`\mathsf{sum}_j`$ is the XOR of the view tags for place $`j`$, of 48 bytes. It is empty in rounds 1 and 2 and for a place that sent no view tags in this round, and it is formed also for a place that has sent its last message. The list holds, for each place of the run by rising place (only the holders, after round 18 of a packed batch), 64 bytes of $`\mathsf{XOF}(\texttt{private}; \text{inner private part} \Vert \mathsf{sum}_j)`$. The length of four bytes counts the inner common part alone. A party cuts list and sum from the end, and reads the length on the inner reply. The list enters the transcript hash as a further part: $`\mathsf{th} \leftarrow \mathsf{Hash}(\texttt{view}; \mathsf{th}, \text{common}, \text{list})`$, with $`\mathsf{rid}`$ for $`\mathsf{th}`$ in round 1. A party tests its own hash, then the sum, and then the inner reply.
4. **Message.** From round 3 on, let $`G`$ be all places of the round. These are the holders alone after round 18 of a packed batch, and the new parties alone in round 7 of a resharing. Each place of $`G`$ sends, also with an empty inner message. With $`\mathsf{th}`$ as in the inner tags, the view tag $`a_{ij}`$ is 48 bytes of $`\mathsf{PRF}(k_{ij}; \texttt{view tag}; \mathsf{num}(i), \mathsf{num}(j), \mathsf{th})`$. The message of $`i`$ is, in this order:
   1. $`a_{ij}`$ for each other $`j \in G`$ by rising place;
   2. only in a last message, 64 bytes of $`\mathsf{XOF}(\texttt{sealed tag hash}; \mathsf{th}, \mathsf{num}(j), \mathsf{num}(i), a_{ji})`$ for each other $`j \in G`$ by rising place;
   3. 48 zero bytes and the inner message, XORed with $`\mathsf{XOF}(\texttt{view stream}; \mathsf{sum}_i, \mathsf{th}, \mathsf{num}(i))`$.
5. **Last messages** are the echo `locked` of a party that is no holder, round 6 at an old party of a resharing, and a disclosure. The echoes `stored` and the last round of a batch get a reply and are not last messages. The coordinator reads the hashes of item 4.2 only if the zero bytes fail, and each tag that misses its hash is a dispute pair. A message that is no complaint has a false form if it is shorter than items 4.1 to 4.3 with an empty inner message.
6. **Handed tags.** If the zero bytes of a message that is not last fail in a batch, and those of each last message of the round come out, the coordinator sends its sender the tags $`a_{ji}`$ by rising $`j`$, $`48(\lvert G\rvert - 1)`$ bytes with no frame, and sends the others nothing. The caller's channel tells this delivery from a reply. The coordinator then judges only the answers, and no message of that round. The answer is one byte in the clear, the index of the first $`j`$ whose tag is false, or nothing. Key generation and resharing end with no such step. A party whose test of its hash or of the sum fails sends nothing more.
7. **Disclosure.** It is a last message among all places of the batch's task, with the disclosure of section 10 as inner message, $`\mathsf{rid}`$ for $`\mathsf{th}`$, and the labels `failed tag` and `failed stream` for `view tag` and `view stream`. A party whose last step failed discloses nothing.

## 12. Test vectors

The files lie in [the crate's folder of vectors](../code/moulin/majority/vectors). [A second program](../code/moulin/majority/reference), in Go, implements the text of the specifications, and follows the reference code for the key file. It agrees with all files of vectors in this section ([its check](../code/moulin/majority/reference/check.py)): each message, signature and finding, with and without the layer, all 223 pinned answers to changed messages, and the key file. All runs start from fixed seeds. For a world $`\mathsf{wl}`$ (`vectors`, `wide`, `extra`, `even` or `key file`), a purpose, a machine $`\mu`$ and a counter $`n`$, the seed is 64 bytes of SHAKE256 of the plain concatenation of `harness/seed`, $`\mathsf{u64}(n)`$ and the ASCII string $`\mathsf{wl}`$/purpose/μ, with $`\mu`$ in decimal. The runs of a world are numbered $`c = 1, 2, \dots`$, online phases included. A run that starts again takes the next number, and a phase that does not run takes none.

| Purpose | Counter | Use |
|-|-|-|
| `kem`, `hedge` | 0 | the machine's ML-KEM seed and hedge |
| `keygen` | $`3c`$, $`3c + 1`$, $`3c + 2`$ | $`\mathsf{seed}_0`$, $`\mathsf{seed}_1`$, $`\mathsf{seed}_2`$ |
| `reshare` | $`2c`$, $`2c + 1`$ | $`\mathsf{seed}_0`$, $`\mathsf{seed}_1`$ |
| `prepare` | $`c`$ | the seed of a batch |
| `strings`, machine 0 | $`2c`$, $`2c + 1`$ | the first and the second salt |

A sealed run takes the first of a party's seeds, and the period 0. Party $`i`$ of a committee whose machines start at $`\mu_0`$ is machine $`\mu_0 + i - 1`$, and the 96 bytes of the application all hold $`\mu_0`$. An online phase takes all attempts that are not void, on $`M'`$ for the context `context` and the message `message`.

| World | Runs in order |
|-|-|
| `vectors` | a key at 3 of 5 on machines 0 to 4; a plain batch of 4 on the indices 1, 3, 4 and its online phase; a packed batch of 4 on all five with $`\kappa = 2`$, $`w = 3`$ and its online phase; a resharing from 2, 4, 5 to 3 of 3 on machines 5 to 7; the plain and the packed task again, where the middle byte (at half the length, rounded down) of machine 2's message in round 5 has its low bit turned on the way; without the layer, the plain batch once more with $`c = 2`$ (not pinned again) and a phase on the message $`\mathsf{u64}(22014705)`$, where attempt 3 has no pick (lines `no pick`) |
| `wide` | a key at 5 of 7 on machines 0 to 6; a plain batch of 4 on 1, 2, 4, 5, 6, 7 and its phase; a packed batch of 4 on all seven with $`\kappa = 2`$, $`w = 6`$ and its phase; a resharing from 1, 3, 4, 5, 6, 7 to 7 of 8 on machines 7 to 14 |
| `extra` | a key at 3 of 8 on machines 0 to 7, from $`c = 37`$ (22 with the layer), whose first run is refused; then from $`c = 43`$ (24) a plain batch of 8 on 2, 3, 5, 8 with a void attempt, and its phase; a packed batch of 8 on 1, 2, 4, 5, 6, 7, 8 with $`\kappa = 3`$, $`w = 4`$, and its phase; three plain batches of 4 on 2, 3, 5, 8, where machine 2's last byte in round 17 is changed, then its first byte in round 3, and then its first byte in round 4 of the online phase (lines `last byte`, `first byte` and `last`; each time the low bit is turned on the way) |
| `even` | a key at 6 of 7 on machines 0 to 6; a plain batch of 4 on 1, 2, 3, 5, 6, 7 and its phase; a resharing from 1, 2, 4, 5, 6, 7 to 4 of 5 on machines 7 to 11; a plain batch of 4 on 1, 2, 4, 5 of the new committee and its phase |

- `messages.txt` and `messages-sealed.txt` pin each message by machine, length and the first 8 bytes of its SHAKE256. Step $`s`$ *up* holds the messages of round $`s + 1`$. Step $`s`$ *down* holds the task or request for $`s = 0`$, and else the replies to round $`s`$, for the parties that have not ended. A changed message is pinned as it arrives. After a round that fails, the next step holds $`\mathsf{End}`$ *down* and the disclosures *up* where Algorithm 10 runs, or handed tags and their answers. After a refused key, a complaint or a misfit nothing follows. A run that starts again has the next number after `run`. A complaint in place of a message is not pinned. A line `signature` holds 32 bytes of SHAKE256 of a signature, and a line `findings` lists cheaters, dispute pairs (the complainer first) and silent parties by index, and says `misfit` for a list that is left to Algorithm 11. It starts from no earlier finding, and no set comes from Choose.
- `runs.txt` and `sealed.txt` give the first committee's hash, the tasks of both batches (without the part `sealed`), the public key, both names, and the count and the first of the signatures of each online phase, for the first six runs of `vectors`, and 32 bytes of SHAKE256 of two stored shares and of each whole run. `sealed.txt` also gives nonce and secret of the draws at machine 0 in the plain batch and at machine 5 in the resharing for the period 0x0807060504030201. The hash of a run takes its messages in the order of the files above, each after $`\mathsf{u8}`$ of the phase (0 key generation, 1 batch, 2 online, 3 resharing), $`\mathsf{u8}`$ of the way (1 for *up*) and $`\mathsf{u64}`$ of step, machine and length.
- `refusals.txt` pins the answer of one machine to one changed message of the coordinator, in the runs of `vectors`, and in the resharings of `wide` and `even` without the layer (the resharing takes $`c = 6`$ and $`c = 4`$), where a list takes the other committee's degree. The cases `agree negated` turn the sign of old less new. A line names run and case, and gives the step, the machine, the change, the answer and, where it is not the usual one, the approved $`M'`$. A change is a list of *offset*`^`*bytes* (XOR), `-`<i>n</i> (cut), `+`<i>n</i> (append zeros), `=`*bytes* (the whole message) or `none`. An answer is `nothing`, `complaint:`<i>j</i>, `ends` (the party takes a last reply), or length and digest as above. The case `again` hands the true request a second time.
- `ends.txt` pins the answers of machines 0 and 6 to $`\mathsf{End}`$, and under the layer to handed tags that are zeros of the due length, at each step of both batches of `wide`, after a message that lacks its last byte, and to the true message after a disclosure or a complaint. An entry gives first step, last step and answer.
- `key-file.txt` gives the string $`M'`$ of a key file, and 32 bytes of SHAKE256 of its report and of the file. The world `key file` runs without the layer: a key at 3 of 3 on machines 0 to 2, a resharing from all three to 3 of 3 on machines 3 to 5, a plain batch of 8 there, and a phase on the new report, whose first signature makes the file.
- The [vectors of the signing layer](../code/moulin/core/vectors) pin fields, hashes, samplers and the pick. That crate's [test of vectors](../code/moulin/core/tests/vectors.rs) and [the script beside them](../code/moulin/core/vectors/make.py) give the inputs.

## 13. What this file leaves out

- **The caller's part.** Below the module for hosts, the code does not read the order number, and takes the old name from its caller. A caller that takes this name from the network, or retires shares by it and not by key and order number, can lose the key. A message names no run, phase or round, so only the channel keeps a late copy or a retry from counting against an honest party. Approvals, the mark (but for section 2), the role of a party that sits in both committees, the clock, the kind of a delivery ($`\mathsf{End}`$ among them) and transport have no bytes here. Without the sealed layer the caller hedges its seeds.
- **Paths that no vector takes.** Among them are a run at a period above 0, refusals at $`T \gt 3`$ outside the two resharings above, batches above 8 attempts, a second phase of a batch, a failed audit, a failed last message, a false form and a silent party. The files of messages hold no task, request or reply that the coordinator made false. A changed message fails a party's test there only as a false tag or, with the layer, a false sum (lines `last byte`, and the handed tags of `first byte` with the layer), so only `refusals.txt` and `ends.txt` show that a program makes the other tests of a party. `refusals.txt` leaves out tests on the caller's own data (its key, its index, the form of a committee, malformed encapsulation keys), the order of calls and the coordinator's tests, and has no case at a helper or at another party of a key generation or batch that is no dealer. The answers to $`\mathsf{End}`$ and to handed tags stand in [`ends.txt`](../code/moulin/majority/vectors/ends.txt), for two machines at each step of the `wide` batches. So a program that both discloses and sends `locked` in one batch, in either order and against rule R (section 5 of the specification), fails this file. The [second program](../code/moulin/majority/reference/ends.go) meets its 36 lines.
- **The coordinator's choices.** Salts, sets, $`\kappa`$, $`w`$ and the findings of identification put no bytes of their own on the wire beyond the task and the two Words that carry the salts.
- **Other forms.** They build on sections 1 to 4, change some of their rules (among them the holders of a packed batch in helped Moulin, and run identifier, run keys and tags in the form for changing committees), and add values, fields and labels that this file does not fix. Each writes a first part of its tasks that no other form uses: [signs on lines](signs-on-lines.md) fixes one for plain and one for packed batches, and a batch that serves [three rounds](moulin-majority-three-rounds.md) takes one of its own. Helped Moulin writes `moulin-h-1` as the first part of its tasks, and has [bytes of its own](moulin-helped-bytes.md) and vectors that the second program meets.

## 14. The approval layer of the larger library

[code/moulin/majority-full](../code/moulin/majority-full) and the Lean game on bytes hold approvals in a layer of their own, which [code/moulin/majority](../code/moulin/majority) leaves to its caller. That crate's module for hosts checks and spends the approval of a resharing that the caller hands it, and compares the name in an approval of a message with the batch's sharing. The library uses six more labels of $`\mathsf{Hash}`$, which the game does not hold. Five serve approvals and operators, and one the salts, which the game draws fresh. Of these values only the salts travel in a run. The vectors of section 12 skip that hash, and the [second program](../code/moulin/majority/reference) checks none of the six. The library tests that old and new description share no key at both approvals and when the coordinator opens a resharing, and not at a start or join.

| Label | Parts | Use |
|-|-|-|
| `fingerprint` | an encapsulation key | operators compare keys |
| `title` | 1 to 255 bytes that name the key's group, purpose and number | the last 64 bytes of a description (any 64 bytes serve) |
| `word` | the old committee's title and hash, new committee's hash, $`\mathit{tr}`$ | operators compare before a resharing |
| `certified key file` | the committee's bytes, the report | fingerprint of a key file |
| `approval` | name of the sharing, $`M'`$ | index of a party's approvals of messages, with no signer set; approvals of runs lie in a table of their own |
| `salt` | 64 bytes of the coordinator's source | the first or the second salt of a batch; it reads no hedge, $`\mathsf{rid}`$ or number, against the advice in section 9 of the specification |
