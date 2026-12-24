# Gyre on an untrusted log: bytes and plan

This document defines the bytes that [the rules](gyre-async.md) and their proofs, [proofs/gyre-async.md](../proofs/gyre-async.md) and [proofs/gyre-async-links.md](../proofs/gyre-async-links.md), read. It sets out the formats, the hash calls, and where every shared value is placed in the plans for signing, resharing and key generation. In any conflict over behaviour between this document and the rules, the rules are authoritative. The rules define the symbols used here.

## A1. Conventions

- Integers come in four unsigned little-endian types: u8, u16, u32 and u64. $`\lg(x)`$ means $`\lceil \log_2 x \rceil`$; in particular $`\lg(1) = 0`$. A position is a u8 in the range 1 to $`N`$. Keys and signatures are the byte strings that FIPS 204 defines. Keys, digests and tasks are ordered by their bytes, compared starting with the first byte.
- A *packed vector* encodes each value of $`\mathbb{F}_q`$ in 23 bits. Value $`i`$ goes into bits $`23i`$ to $`23i + 22`$, starting with its least significant bit. Bit $`k`$ of the vector is bit $`k \bmod 8`$ of byte $`\lfloor k/8 \rfloor`$, and any unused bits of the last byte are zero. A value of $`\mathbb{K}`$ is written as its $`e`$ coefficients, with the coefficient of $`X^0`$ first. A polynomial over $`\mathbb{K}`$ is written as its coefficients, lowest power of $`Z`$ first. A vector of ring elements packs each element on its own, one after another. Its *flat order* lists coefficients 0 to 255 of the first element, then coefficients 0 to 255 of the next, and so on to the last.
- A *bit vector* takes one bit for each of its bits, with bits placed in bytes as in a packed vector. A *position set* is a string of $`\lceil N/8 \rceil`$ bytes, with bits placed in the same way, in which bit $`l - 1`$ is set for each position $`l`$ in the set.
- Digests, sid and storage seeds are 64 bytes long. Lives, nonces and salts are 32 bytes long. An *option* is a u8 flag, 0 or 1; if the flag is 1, the value follows. A *list* is a u8 count and, after it, the items. A *string* is a u32 length and, after it, that many bytes. A u8 described as a flag is always 0 or 1.
- The *product of* $`\alpha_1, \ldots, \alpha_\pi`$ *over* an integer below $`2^\pi`$ has one factor $`\alpha_k`$ for each bit $`k`$ of the integer that is 1. Bit 1 is the most significant.
- "Each member" means the members on the OPEN's list, in order of position. Ranks and places are counted from 0.
- In a body, each named list of values is a separate packed vector, unless a row says "one vector". An OPEN or CERT nested in a message of A11 or A12 is encoded as an entry of A6, with its type byte.

## A2. What ns binds

ns is $`H_e`$ called with the use ns, no digest and these fields: the string gyre-async, attempts, $`w`$, depth, $`W`$, the largest message, the log and the name. The string gyre-async refers to the present text of the rules and of this file, of the tables that these two name as binding and of A.1 to A.3 and A.5 to A.7 of [specs/gyre.md](gyre.md). Changing any rule or byte means using a different string here, in the use com, in customizations and in contexts.

- The fields attempts (1 to 32), $`w`$ (1 to 4) and depth (1 or 2) are u8 values. $`W`$ is a positive u64. The largest message is a u64, the greatest length in bytes of a message without its context; it is at most $`2^{31}`$, and on a chain it is 128 or more.
- The name is a string. For each launch, operators end it with 64 fresh bytes, written as 128 hexadecimal characters. Names are encoded in UTF-8 (RFC 3629). All roles refuse the name gyre-async-known-answers outside a case of A13.
- For a sequencer, the log is the byte 1, a list of 1 to 16 distinct ML-DSA-87 keys, and the span, a positive u64. Span $`k`$ starts at tick $`k`$ times the span. A tick is a millisecond since the Unix epoch.
- For a chain, the log is the byte 2, the chain's name (a string), the spacing of due blocks, $`L`$ and the height of key generation (each a positive u64), the digest of the first committee, which operators give their nodes, and a list of triples $`(N, f, T)`$ of u8 with $`N`$ rising. Each triple is within the ranges of the model, with $`N \le T + f`$.

A process refuses any record of ns that breaks a range given in this section, and computes no ns from such a record. An implementation that reads these fields as bytes refuses any fault in their form according to A12.

## A3. Hash calls

$`H_e(\text{use}; g_1, \ldots, g_d; x_1, \ldots, x_k)`$ is cSHAKE256 with an empty function name and with the customization gyre-async/ followed by the use. The input is $`d`$ (u8), then the digests $`g_1`$ to $`g_d`$, and then, for each $`x_i`$, encode_string from SP 800-185. Each $`x_i`$ is encoded in bytes as in A1, and a string comes with its u32 length. A named list of values makes up one field, encoded as one packed vector, and an empty vector is a field of no bytes. Each hash that the rules name is one call. $`i`$, $`j`$, $`k`$, $`l`$ and $`h`$ are positions; $`b`$ is a u8; $`s`$, a step of A8 or A9, is encoded as a u16.

A *draw* of $`\mathbb{F}_q`$ reads 3 bytes as an integer, clears bit 23, and is kept if the result is below $`q`$. A draw of $`\mathbb{K}`$ is $`e`$ kept draws. In a chain, call 0 is the call in the row of Table A1 for the use. For a call $`k \gt 0`$, the digest is the 64 bytes of output from call $`k - 1`$, and the fields are $`k`$ (u8) and the call's values as one packed vector.

**Table A1. Uses of the hash.** The output has 64 bytes unless the last column says otherwise. $`D_b`$ is the digest of DEAL $`b`$.

| Use | Digests | Other fields | Gives |
|-|-|-|-|
| sid | ns | the OPEN entry | |
| stream | ns, sid | $`b`$, $`i`$, $`l`$, $`k_l(0)`$, use (u8: 0 point, 2 part), $`s`$ (0 except for parts), block (u32) | 1,024 draws of $`\mathbb{F}_q`$ |
| slice-leaf | sid, the slice's digest | $`b`$, $`i`$, $`l`$, $`h`$, $`k_l(h)`$ | |
| slice | sid | $`b`$, $`i`$, $`l`$, $`h`$, the slice | |
| key | sid | $`b`$, $`i`$, $`l`$, $`k_l(0)`$ | |
| total | sid | $`b`$, $`i`$, $`l`$, the total | |
| node | left, right | none | |
| deal | sid, $`D_1`$ to $`D_{b-1}`$, the roots | $`b`$, $`i`$, $`\mathcal{Z}`$, $`\pi`$ (u8) | a chain |
| header | sid, $`D_1`$ to $`D_{b-1}`$ | $`b`$, $`i`$, the header | |
| kings | sid, $`D_1`$ | $`s`$, the sums in list order | the digest, then draws of $`\mathbb{K}`$ |
| check | sid, $`D_1`$, the digest | $`s`$, $`j`$, $`U_j`$ | a chain |
| vector | sid | $`s`$, $`j`$, $`k`$, the packed vector, the salt | |
| prove | sid, $`D_1`$, $`D_2`$, $`D_3`$ if X3 asks for dealing 3, the $`M`$ vector digests | $`s`$, $`j`$, the count of DEALs (u8) | a chain |
| proof | sid | type (u8: 16 or 53), $`s`$, $`j`$, the frame's body | |
| entry, output, committee, party, state, ping | none | the bytes of that object; for a party, its key | |
| share-pad | ns, sid, the digests of the session's committee and of the target | storage seed, position, nonce | the length of a share |
| share-nonce | sid | storage seed, position, the share's bytes | 32 bytes |
| hedge | sid, $`D_1`$ to $`D_{b-1}`$ | storage seed, $`x`$, $`b`$, $`i`$, $`l`$, $`\mathcal{Z}`$ | $`f + 1`$ draws of $`\mathbb{K}`$ |
| salt | sid | storage seed, $`s`$, $`j`$, $`k`$, $`j`$'s point of $`\iota`$, the packed vector | 32 bytes |
| link-pad | ns | the link's exported secret, the frame's name | the length of the body; the carrier of links calls it and XORs the output into the body |
| disk | ns | the identity seed, the storage seed | |
| rho | none | $`\varpi`$ as a packed vector | 32 bytes |
| com | none | the string gyre-async | draws of $`\mathbb{F}_q`$ |
| context | ns | none | |
| known | none | group, role and log (u8), then the answers as strings; or 0 (u8) and a seed as a string | 64 bytes; or the bytes that a field reads |

- **Streams.** In a stream, value $`u`$ is draw $`u \bmod 1024`$ of block $`\lfloor u/1024 \rfloor`$.
- **Trees.** A tree has a place for each member and is filled with all-zero digests up to $`2^{\lg(M)}`$ places. Places $`2j`$ and $`2j + 1`$ are the left and right child of node $`j`$. A path is the list of $`\lg(M)`$ siblings, starting at the leaf and going up. $`\mathsf{root}_l`$ is the node of the root of $`l`$'s leaves and the key hash, so the path of a leaf ends with that hash. In the totals' tree, the digests at $`i`$ and at empty items are all zero.
- **Proofs.** Masks 0 to $`2\pi + 3`$ serve $`g_1(0), g_1(2), \ldots, g_\pi(0), g_\pi(2)`$, then $`g(0)`$, $`g(2)`$, $`\bar{F}`$ and $`\bar{G}`$. Round $`k`$ folds the half with bit $`k = 0`$ against the half with bit $`k = 1`$, and $`r_k`$ is the first draw of the call for that round. In check, call $`k`$ is round $`k`$, and $`\zeta`$ comes from call $`\pi + 1`$. In deal and prove, call 1 hashes the totals' root, as a field of 64 bytes, or $`U_0`$ to $`U_f`$; call $`k + 1`$ is round $`k`$, and $`\zeta`$ comes from call $`\pi + 2`$. Call 0 of deal gives $`\alpha_1`$ to $`\alpha_\pi`$ and then $`\lg(U)`$ draws, whose product over $`u`$ is the weight of column $`u`$ of the $`U`$ columns. Call 1 of deal gives $`\lg(f + 1)`$ draws, whose product over $`g`$ is the weight of coefficient $`g`$. If $`\pi = 0`$, the chain of deal ends there.
- **Commitment key.** Its elements are filled from com, 256 draws to an element, as plain coefficients: $`b_2`$ to $`b_{14}`$, then $`\mathbf{B}'`$, 5 by 8, row by row.
- **Fresh bytes.** A process draws three things: its lives; when it joins a session, 64 bytes $`x`$ for that session, which enter hedge alone and are wiped at erasure; and the randomness of an identity signature, which is zero only in the cases of A13 and for the one signature of section 8.1, item 2. A signer verifies each signature before it leaves, and stops after a cap of 814 to $`2^{13}`$ passes. Each $`k_l`$ is taken from hedge ($`Z^0`$ first), the salt of each vector from salt, and each nonce of S1 from share-nonce. (Why: if the storage seed is secret, a weak source exposes no key, salt or nonce, and two processes in one state, $`x`$ included, send the same bytes, identity signatures apart. Lives are raw draws; they must not repeat.)

## A4. Objects

- **Committee:** $`f`$ and $`T`$ (u8), then a list of $`N`$ keys in order of position.
- **Share:** its $`V`$ values as a packed vector, then its openings as one bit vector, chunk by chunk, element 1 to 14. $`V`$ is 1,280 ($`\mathbf{s}_1`$ in flat order, one chunk, 4,128 bytes) or, if blank, 2,828 ($`\mathbf{s}_1`$, $`\mathbf{s}_2`$ and $`\varpi`$, three chunks, 9,475 bytes). Chunk $`u`$, counted from 0, holds the values from $`1280u`$ on, and 0 after the last value. The encrypted bytes are the share XOR the output of share-pad, read on the output's ns, sid, signing committee and committee.
- **Output:** ns, sid, the digest of its signing committee, the committee, an option of $`\rho`$ (32 bytes) and $`\mathbf{t}`$, then, for each position, its commitments and a u8: 0, the nonce and the encrypted bytes, or 1 and the share.
- **Task:** kind (u8: 1 sign, 2 reshare, 3 keygen), options of the output's and the target's digests, and the tag (u64).
- **Request:** the output's digest, the context (u8 length, bytes) and the message (a string).
- **Ping:** the sequencer's place (u8, counted from 1), the span's number (u64), a task, and an option of a request, written whole. The option is empty except in sign and on the task's output.
- **Disk:** the identity key as the 32-byte seed of FIPS 204, the storage seed, ns, then the check value from the use disk.
- **Signed object:** its fields, then an ML-DSA-87 signature on ns and the fields, in the pure form, with the context gyre-async/ followed by the kind.

| Kind | Fields |
|-|-|
| statement | sid, $`b`$, position, life, count (u16, from 1), then for each member an option of both a header digest and a u8: 0, 1 for good, 2 for good and done |
| ack | sid, position, nonce, encrypted bytes |
| endorsement | sid, position, output digest |
| report | sid, position |
| note | party digest, life, height (u64), block digest |
| answer | party digest, ping digest, life |

## A5. Frames

A frame is its name, a u32 length and a body. The name is 136 bytes long: sid, type (u8), step (u16), index (u16), owner (u8), the sender's position and life, and the receiver's position and life. The index is 0, except that it is a statement's count, $`b`$ on the echo of a DEAL, $`j`$ on the echo of a MSG and on a signature, and the number of the attempt set, counted from 0, at steps 12 to 14. In give and ack frames the target party's life is 32 zero bytes, and the member's life is tested. Endorsement frames carry the listed lives untested, and two such frames that differ only in their lives have the same name.

**Table A2. Frames.** The type tells the run of a Multiply step: types 50 to 55 belong to box K, and types 13 and 15 to 18 to box M. Put $`s^\ast = 8 + 2s`$. Bodies of points are packed vectors.

| Type | Frame | Step | Owner | Body |
|-|-|-|-|-|
| 1 | hello | 0 | 0 | empty |
| 2 | deal, $`i`$ to $`l`$ | $`b`$ | $`i`$ | header, $`k_l`$, item, the total's path |
| 4 | forward, $`h`$ to $`l`$ | $`b`$ | $`i`$ | header, leaf $`h`$ of $`l`$ |
| 5 | statement | $`b`$ | 0 | the object |
| 6 | complaint, from $`l`$ | $`b`$ | $`i`$ | header digest; a list of $`f + 1`$ positions, rising, each followed by $`k_l(h)`$, the slice's hash and $`\lg(M)`$ siblings; then the key hash, the total and its path |
| 7 | help, $`h`$ to $`r`$ | $`b`$ | $`i`$ | header digest, $`k_h(0)`$, leaf $`r`$ of $`h`$ |
| 43 | relay, $`r`$ to $`l`$ | $`b`$ | $`i`$ | header digest, a slice of all $`U`$ columns |
| 40 | ask, $`h`$ to $`i`$ | $`b`$ | $`i`$ | header digest, a position set |
| 41 | answer, $`i`$ to $`h`$ | $`b`$ | $`i`$ | for each position of the ask, 0 and a statement, or 1, the count of values in the leaf's slice (u32) and the leaf |
| 8 | echo | 1 DEAL, 2 MSG, 3 FIX | 0 | entry digest |
| 9 | give | 4 | 0 | the $`V'`$ values (A9), then the openings' bits as values |
| 10, 11, 42 | ack, endorsement, report | 0 | 0 | the object |
| 14 | signature | 0 | 0 | its 3,309 bytes |
| 12; 19 | up, in Open; points, in Show | $`s^\ast`$ | 0 | one point for each column; for each value |
| 13 | down, in Open or box M | $`s^\ast + 1`$ | 0 | one value for each column |
| 50; 51 | parts; sums | $`s^\ast`$ | 0 | one value for each value of the king |
| 52 | digest echo | $`s^\ast`$ | 0 | the digest |
| 53 | check | $`s^\ast`$ | $`j`$ | the digest, then $`U_j`$ and, if proved, $`2\pi + 2`$ masked values |
| 15 | vector | $`s^\ast`$ | 0 | one point for each column and a value of $`\mathbb{K}`$, as one vector, then the salt |
| 16 | proof | $`s^\ast`$ | $`j`$ | $`M`$ vector digests, then $`U_0`$ to $`U_f`$ and $`2\pi + 2`$ masked values |
| 54; 17 | echo of 53; of 16 | $`s^\ast`$ | $`j`$ | the hash of the use proof |
| 55; 18 | ends of 53; of 16 | $`s^\ast`$ | $`j`$ | points of $`F'`$, $`G'`$ and $`S'`$, as one vector |

- **Header:** $`\pi`$ (u8), $`\mathcal{Z}`$ (a position set), the $`M - 1`$ roots of the members other than $`i`$, the totals' root, $`\Sigma`$ and, if $`\pi \gt 0`$, two vectors: the $`2\pi + 2`$ masked values, then the polynomials of $`F'`$, $`G'`$ and $`S'`$.
- **Leaf:** $`k_l(h)`$, the slice, its path of $`\lg(M) + 1`$ digests, the total and its path. $`\Sigma`$ and each total are $`f + 1`$ values of $`\mathbb{K}`$. A slice is one vector by rising column, with a value of $`\mathbb{K}`$ for column 0. An empty item's slice is an empty vector, and its total and path are left out everywhere.
- The object in a statement frame names its sender and $`b`$.
- Type 13 at a Multiply step and types 15 to 18 belong to box M. Types 2, 4 to 7, 40, 41 and 43 with $`b \gt 1`$ belong to a later dealing. Such a frame counts for K9 as soon as it passes R4, whatever its body (R5).
- A member makes a vector, its salt and its digest for each member, itself included.

## A6. Entries

An entry is a type (u8) and a body. A list of signed objects holds, in rising positions, all that pass on this entry and that its maker keeps, and, of statements, each member's highest. This choice binds the maker alone. CERT and END hold $`f + 1`$ or more.

| Type | Body |
|-|-|
| 1 OPEN | sequencer (u8: its place from 1, or 0 on a chain), a task, number (u64), $`N`$ (u8), an option of a life for each position |
| 2 DEAL | sid, $`b`$, a list of statements that name $`b`$ |
| 3 MSG | sid, $`j`$ (u16, 1 to 64), context and message as in a request |
| 4 FIX | sid, a list of acks |
| 5 CERT | the output, a list of endorsements |
| 6 SIG | sid, $`j`$ (u16, 1 to 64), the signature |
| 7 END | sid, a list of reports |

The public key that $`\mu`$ reads is $`\mathsf{pkEncode}(\rho, \mathbf{t}_1)`$.

## A7. From dealings to values

- **Dealt list:** $`\chi`$, rows 0 to $`\Lambda_b - 1`$ and, if $`\pi \gt 0`$, the $`2\pi + 4`$ masks, the share's $`V`$ values and its bits. $`\chi`$ and each mask count as their $`e`$ values. Columns are numbered from 0 in that order, each number once, and the share starts a new column. A column other than column 0 holds $`f + 1`$ values of $`\mathbb{F}_q`$: the coefficients of $`Z^0`$ to $`Z^f`$, in turn. *Fills*, the zeros of D4 at the end of column 0 and of each part, count as 0 and have no number. Each dealt value takes the stream value of its number, counted from 0, and an item lists, in order, the values that are sent. A rebuild or a decoding of relays drops the coefficients at fills. O1 cuts its list into such columns.
- **Claims,** in index order, in two runs. The first run has $`x = r`$, $`y = r - 1`$ and $`z = 0`$ for each bit, in the share's order (A4). The second has $`x = y = 0`$, with $`z`$ a coordinate of $`\mathsf{Com}`$ less the commitment; chunk 0 comes first, and within a chunk the coordinates follow the flat order of $`(\mathbf{B}_1 \mathbf{r}, \mathbf{B}_2 \mathbf{r} + \mathbf{v})`$. $`\pi`$ is $`\lg`$ of the count of claims, 13 or 14, or else 0.
- **Values.** On every plan $`\lg(U)`$ is below 28. In DEAL $`b`$, with $`Y_b = M' - f`$, value $`rY_b + g`$ is row $`r`$'s sum $`\sum_k k^g a_k`$. A value of $`\mathbb{K}`$ takes $`e`$ values in turn.
- **Blocks.** Each Multiply step has blocks, in step order, that depend on $`n_s`$, the step's count of values when every attempt is live. Put $`\pi_K = \lg(n_s)`$, $`C = \lceil n_s/(f + 1) \rceil`$, $`\pi_C = \lg(C)`$ and $`\pi_M = \pi_C + \lg(f + 1)`$.
- **Values of DEAL 1:** first the circuit's own (A8, A9), then, in step order, a block for each Multiply step: $`\nu_1`$ to $`\nu_f`$ once and then, if steps are proved, $`2\pi_K + 4`$ masks for each member in turn, in A3's order. $`\mathsf{need}_1`$ counts them.
- **Later values:** those of DEAL 2 and then of DEAL 3, whose value $`k`$ is later value $`\Lambda_2 Y_2 + k`$. They hold a block for each Multiply step, in step order. The block of step $`s`$ holds its $`f^2 C`$ values $`z_i`$, with $`z_i`$ of $`v_g`$ in column $`u`$ at place $`((g - 1)f + i - 1)C + u`$ within the block, and then, member by member, that member's $`\phi_0`$ to $`\phi_f`$ and its masks 0 to $`2\pi_M + 3`$, in A3's order. After the last block comes $`\iota`$ (M1). $`\mathsf{need}_2`$ counts the blocks' values and the $`e`$ values of $`\iota`$.
- **Largest counts.** A DEAL 1 that D12 allows counts $`T`$ to $`M`$ dealers and holds statements of $`T`$ to $`M`$ members, the two counts taken apart. $`\tau^\ast`$ and each largest length are the largest over all such pairs of counts and, for dealing 3, over the count of dealers of DEAL 2 from $`T`$ to $`M`$.
- **Rows.** $`\Lambda_1`$ is set from $`\mathsf{need}_1`$ for proved steps. In sign it is the larger of $`\lceil \mathsf{need}_1(B)/(M - f) \rceil`$ and $`\lceil \mathsf{need}_1(1)/(T - f) \rceil`$, for the count $`B`$ of attempts in ns. Otherwise it is $`\lceil \mathsf{need}_1/(T - f) \rceil`$. $`\tau`$ is the largest count of attempts whose $`\mathsf{need}_1`$, in the held DEAL 1's own mode, fits within $`\Lambda_1 Y_1`$, with no cap at $`B`$, and $`\tau^\ast`$ is the largest $`\tau`$, as above. $`\Lambda_2 = \lceil \mathsf{need}_2/Y_1 \rceil`$. If $`\Lambda_2 Y_2 \lt \mathsf{need}_2`$, then $`\Lambda_3 = \lceil (\mathsf{need}_2 - \Lambda_2 Y_2)/(T - f) \rceil`$.
- **Box K.** For kings, pads and claims, $`v`$ is the place in the step's list. The claim of value $`v`$ has index $`v`$ in $`\pi_K`$ bits, and $`w_v`$ is the product of $`\alpha_1`$ to $`\alpha_{\pi_K}`$ over $`v`$. A member's point of $`S_0`$ is built from its own points of $`l`$ and $`\nu`$, with the prover's position $`j`$.
- **Box M.** Column $`u`$ holds the values of the step's list from $`(f + 1)u`$ on. Call 0 gives $`\alpha_1`$ to $`\alpha_{\pi_C}`$ and then one more draw, and the column's weight is that draw times the product over $`u`$. Call 1 gives $`\lg(f + 1)`$ draws, whose product over $`g`$ is $`\upsilon_g`$. In column $`u`$, $`v_g`$ has index $`g \cdot 2^{\pi_C} + u`$, and fillers have $`x = y = l = 0`$. A member's point of $`S_0`$ is $`\sum_g \upsilon_g (U_g - \phi_g)`$ plus the sum of the claims' weights times $`l - \sum_i j^i z_i`$, where a claim with $`g = 0`$ has no $`z_i`$ (M1).

## A8. The plan of signing

Attempts are numbered from 0, and attempt $`k`$ owns the values from $`137077k`$ on, in the order of [specs/gyre.md, A.5](gyre.md#a5-preparing-an-attempt):

| Offset | Count | Use |
|-|-|-|
| 0 | 80,453 | the value $`\dot{a}`$ of each bit |
| 80,453 | 5,635 | the value $`\ddot{a}`$ of each trit |
| 86,088 | 5,635 | the mask $`l`$ of each trit's square |
| 91,723 | 2,830 | the scale of each slot |
| 94,553 | 5,660 | the masks of slot $`u`$'s two products: the scale, as $`x`$, times $`296 + S`$ at $`2u`$, and times $`941781 + S'`$ at $`2u + 1`$ |
| 100,213 | 24 times 1,536 | groups 0 to 23 of masks, one for each coordinate of $`\mathbf{R}`$ |

Bit $`p`$ is the $`p`$-th $`\dot{a}`$ whose square is not 0, and trit $`p`$ is the $`p`$-th $`\ddot{a}`$ whose cube is not 0. Bit $`i`$ of slot $`u`$ is bit $`23u + i`$. For coordinate $`y`$, the six bits of $`\mathbf{m}`$ are bits $`65090 + 6y + i`$, the bit of $`\mathbf{m}'`$ is bit $`72770 + y`$, and the four bits of $`\mathbf{u}`$ are bits $`74306 + 4y + i`$. Coordinate $`y`$ of $`\mathbf{m}`$ reads trits $`2y`$ and $`2y + 1`$, and coordinate $`y`$ of $`\mathbf{m}'`$ reads trits $`2560 + 2y`$ and $`2561 + 2y`$. Kept slots go to the coordinates of $`\xi`$ in flat order, then to those of $`\mathbf{R}`$.

**Table A3. Steps.** Values go attempt by attempt, each group in flat order. The products of each group are those of [specs/gyre.md, A.6](gyre.md#a6-rounding), in its order. The proofs treat the factors $`x`$ and $`y`$ apart (P1), so their order binds: in a group $`x`$ is the factor written first, in a cube $`x`$ is $`\ddot{a}`$ and $`y`$ its square, and in a slot's test $`x`$ is the product at $`2u`$.

| $`s`$ | Form | Values of an attempt |
|-|-|-|
| 1 | Multiply | the square of each $`\dot{a}`$, with $`l = 0`$; then the square of each $`\ddot{a}`$, less its mask |
| 2 | Multiply | the two products of each slot; then the cube of each $`\ddot{a}`$, with $`l = 0`$ |
| 3 | Multiply | the test value of each slot, with $`l = 0`$ |
| 4 | Open | $`\mathbf{D}`$ |
| 5 | Multiply | groups 0 to 9 (round 4 of the circuit) |
| 6 | Multiply | groups 10 to 15 |
| 7; 8; 9 | Multiply | groups 16, 17; 18, 19; 20, 21 |
| 10; 11 | Multiply | group 22; group 23 |
| 12 | Show | 308 sums $`\sum_k 16^k (E_{5g + k} - 1)`$ |
| 13 | Open | $`\psi`$, then $`\psi'`$ |
| 14 | Show | 640 sums $`\sum_k 1024^k (m_{2g + k} + 288)`$ |

A function of a pair of bits is its one linear form in 1, the two bits and their product. In MSG, in SIG and in L6's test alike, a member skips a $`j`$, or the number of an attempt set plus 1, that is above $`\lceil \tau^\ast/w \rceil`$, or above the count of sets once the member knows that count. Voters (B1) and the chain's state (A10) skip none. For a skipped entry, Table 1's test may be left out; the tests of A11 and A12 stay. A skipped MSG holds up no report, and a report needs no waiting MSG.

## A9. The plan of resharing and key generation

Key generation owns 5,640 trit slots, with $`\ddot{a}`$ at value $`2p`$ and the mask of its square at $`2p + 1`$, and $`\varpi`$ at values 11,280 to 11,291. Trit $`p`$ is the $`p`$-th slot that is not skipped, and value $`y`$ of $`\mathbf{s}_1`$ and then $`\mathbf{s}_2`$ is 3 times trit $`2y`$ plus trit $`2y + 1`$. In key generation put $`H_0 = 11292`$ and $`V' = 2828`$; in resharing, $`H_0 = 0`$ and $`V' = 1280`$. $`v_k`$ of value $`y`$ is at $`H_0 + V'(k - 1) + y`$. Then come the values $`\dot{a}`$ of the openings' bits, position by position as in a share, and 8 spares. Bit $`p`$ is the $`p`$-th $`\dot{a}`$ whose square is not 0.

- **Resharing:** step 1 squares each $`\dot{a}`$. After FIX, step 2 opens $`\varpi`$ if the output is blank, each position's commitments, and then each revealed share with its bits, by rising position as in A4. Step 3 opens $`\mathbf{t}`$ if the output is blank.
- **Key generation:** step 1 squares each $`\ddot{a}`$, less its mask, and then each $`\dot{a}`$. Step 2 forms the cube of each $`\ddot{a}`$, with $`x = \ddot{a}`$, $`y`$ its square and $`l = 0`$. Step 3 is step 2 of resharing with no $`\varpi`$.

Give follows the last Multiply. ExpandA gives $`\mathbf{A}`$ in NTT form, as in FIPS 204.

## A10. What a chain carries

A block gains the digest of its parent state, a u16 count of notes by rising party digest, and an option of a record, as a string of at most $`2^{22}`$ bytes. A block digest has 48 bytes. A due block's message is its epoch and height (u64), its digest and $`r`$, 128 bytes in all, with the output of the use context as its context. A session's number is 256 times its height plus its place among that block's OPENs, counted from 0, in the order of lines. From height $`2^{56}`$ on, no session opens. The tag is the epoch in which a resharing line starts, and otherwise 0.

The *state* holds, in order:

1. the format 1 (u8), and the epoch (u64), which is its block's, 0 at genesis;
2. options of the digests of the installed output and of the output that the epoch's resharing line certified;
3. two options of a message, the epoch record's slot first;
4. a u16 count of parties with a life, by rising digest, each as digest, life and the height at which its note entered;
5. a list of lines by rising task bytes.

A line holds its task; the digest of its committee; the digest of the committee that signed its output, as an option present exactly when the task names an output; $`\kappa`$ (u16); an option of the height at which L4 named the first session's MSG that lacks its SIG (L5), present exactly while there is one; and a list of sessions by rising number. A session holds its number, its list as in OPEN, a list of its DEALs' digests, an option of its FIX's digest, its newest $`j`$ (u16, at most 64) and an option of that MSG's 128 bytes, present exactly while it lacks its SIG, as at $`j = 64`$.

- Only a signing line's first session has a $`j`$ above 0, and not in the line of the certified output, which wants no message (B7).
- B5, B6 and L3 bound the place in a session's number. It is 0 while no output is installed. After that it lies below twice the depth in a signing line, which may have come second of two when the session opened, and is at most the depth in the resharing line.
- Heights are u64. None lies above the state's own block, and neither does the height in a session's number.
- $`\kappa`$ stops at 65,535, and a clock's length and end stop at $`2^{64} - 1`$, under a sequencer too.
- Players sit by rising key. A reader that takes a state at its start refuses one in which the keys do not rise in the target of the installed output's resharing line or in the committee of an output that this line certified. A committee that ns names (B5) keeps the order of ns.
- An epoch's last block names the output that B6 installs through its state digest, and empties that field.
- A blank output fills neither field of outputs. Its resharing line's task names it, and no epoch's end closes that line.
- A party leaves the state with its last line. Genesis is block 0, and the state after it has no output, party or line.
- A reader refuses a state whose format is not 1, or whose order, counts, heights, numbers or committees do not fit these words, as when two lines give one output two signing committees. It need not test that the places which one block gave one line are next to each other.

## A11. What a sequencer sends

| Type | From, to | Body |
|-|-|-|
| 20 | sequencer, party | a list of 0 to depth open OPENs of one line with rising numbers, then a flag; if it is 1, the own OPEN of the entry's session as an entry of A6, then the entry |
| 32 | sequencer, party | a ping |
| 33 | sequencer, party | options of a CERT with its signing committee and of a target committee |
| 21, 22, 23, 27, 28 | party, sequencer | an answer, statement, report, ack or endorsement |
| 24; 25 | party, sequencer | an output; the body of a SIG |
| 26 | client, sequencer | a request |
| 30 | client, sequencer | a task, then its target committee exactly if the task names a target |
| 29; 31 | sequencer, client | a request and its signature; an OPEN, its CERT and the signing committee |

- In message 20 the entry is never an OPEN, and an own OPEN whose sid is not the entry's refuses the message. A reader does not refuse a message whose entry's OPEN names another line, and the list and the entry each count in their own line (W4).
- A number is the larger of the clock and the line's last number plus 1. If that is $`2^{64}`$ or more, the sequencer opens no further session in that line.
- A sequencer keeps a signature as long as its request. It answers each 26 with 29 once it holds a signature on that request, and each 30 of reshare or keygen with 31 once it holds an OPEN of that task that names its own place, with a CERT that passes S5 on that OPEN, however late the ask comes.
- A message is refused whole if an OPEN or ping names another sequencer than its link's, or if a part fails its test, R14 apart. A test that needs what the reader lacks has not failed: the session's committee or target, an earlier DEAL, or a SIG's MSG or key. A reader that lacks a session's target may count its committee as lacking too. While it lacks the committee, it may leave out each test of the entry but that a MSG or SIG is of a signing task. OPENs that pass their tests are read at arrival, also while the entry waits. OPENs that fail only W4's test on numbers are ignored while the entry counts.
- A waiting entry is kept alone, or with its message, which is then read whole again at use (R14). While the field of open OPENs waits for its line's committee (an empty field for that of the entry's session), a reader may keep the message whole, the entry with it. Of such fields with no entry it keeps one for each newest OPEN, and it may drop a field that comes with an entry of the kind, sid and index of a kept one, or whose entry's session (with no entry, that of its newest OPEN) closes while it waits. (Why this costs no progress: an honest sequencer's field and entry name one task, so they wait for the same committee. While the line has numbers left, each change of its field first leaves with a new entry or a new newest OPEN (L1 to L3), so a dropped field has gone out under a name of its own, and a field that closes the session of that name is no older than it.)
- A valid entry is dropped alone, and the message's field of open OPENs is still read, if its session is closed (but for a CERT that S7 reads) or has an entry of its kind and index (R5, R16). In a closed session the tests that read other entries, a DEAL's order and a SIG's signature, may be left out. A skip by A8 is no failed test, and neither is the lack of a skipped SIG's MSG. A skipped entry is dropped alone in the same way, unless a test that the reader makes on it fails.
- Opens come before the entry, and closes after it. A field that changes with no entry goes out at once, under the flag 0, to the line's committee and target.
- At a span's start a sequencer ends the last span (lists, W2), pings, sends W3's messages 33 and then takes box L on the tick.

## A12. Messages and refusals

A message is a class (u8), a u32 length and its bytes, carried whole by a link (section 8.1 of the rules). Class, length, fetches and the use of bundles are the caller's part. [Table B of the proofs](../proofs/gyre-async.md#111-links-and-messages) gives their inputs, and it binds. For an object or under R13, only Verify itself may be skipped, and only after it accepted the same signature bytes, key, message and context. Each other test of R6, R13 and R14 runs at each use.

- Class 1 is a frame.
- Class 2 is a type (u8) and a body: a message of A11, or 1 a note, 2 a record, 3 a fetch (u8: 1 entry, 2 output, 3 committee, 4 state, and a digest), 4 the object fetched, for an output its CERT and signing committee. A fetch is sent again, as B4 sends notes, until bytes of that digest come, for an output with a CERT whose signatures pass. Nothing else is served by digest.
- Class 3 is a *bundle*: sid, then the sender's and the receiver's position and life once, then for each frame its type, step, index, owner, u32 length and body, to the message's end. Each counts as a frame of its own. A sender may hold echoes and ends for one wait to bundle them, which can set off K9's fallback. A bundle with no frame, with another type than 8, 17, 18, 52, 54 and 55, or with heads or lengths that do not fill it exactly is refused whole, before any of its frames counts, and its names stay free.

These inputs are refused:

- a committee outside the ranges of the model or, on a chain, with counts that ns does not list;
- a value of $`q`$ or more, nonzero fill, bytes short or left over, a field that must be 0 and is not;
- a class, flag, type or kind outside these tables, or a MSG or SIG whose $`j`$ lies outside 1 to 64;
- a statement, in an answer too, whose $`b`$ lies outside 1 to 3, whose position lies outside 1 to $`N`$, or whose count lies outside 1 to $`4N`$;
- an owner other than the sender on types 2, 16, 41 and 53, or other than the receiver on type 40;
- a forward to the dealer, and a complaint, help or relay to or from it;
- $`\pi`$ other than the plan's;
- an answer before its ask, or with a count of values other than the one that the ask and the own header give its position;
- a relay on a dealing and dealer with no own complaint, as a fault of the name that is tested at arrival;
- parts from outside the group, and sums from no king;
- a sender's complaints, or its helps, each type apart, in one dealing, each taken by R5, beyond its first $`f`$ dealers.

An answer's items are tested one by one, and only a fault of the answer's bytes (the list above) refuses it whole. (Why the count: two processes under one life can ask apart, and each can be handed the other's answer. With no count it would read bytes of a hidden key at another place, and its refusal would show them. Where counts are equal, D11's test of the stub alone keeps a leaf from another member.) An item that parses but fails a test is dropped alone and counts for no member, and the others count. A statement at position $`l`$'s place must be $`l`$'s, for the answer's sid and $`b`$. One that names another sid, or another position or $`b`$ in range, is such an item, and does not count even as its signer's good (D8).

A fault found with no byte of the body or its length leaves the name as it was: free if no earlier frame used it, and used if one did (R5). Any other fault uses it. A deal frame with a false length field or a body above R3's cap gives no own header. In any other, a header that parses stays the own header (D6), also if its $`\mathcal{Z}`$, key, item or path fails. A body's largest length is that of A7, with all attempts live and $`a'`$ revealed shares. Once DEAL 1 is held, parts, sums, checks and proofs may take their largest length under that DEAL. A complaint or help whose lengths miss those that the counted header fixes is dropped: it does not count and draws no relay.

## A13. Known answers

A deployment makes its known answers as this section defines them: a file of cases and a file of their digests. The table below gives each group of cases and its answer, and the deployment names the file of cases by its SHA-256 digest. Whoever makes the files finds the seeds and numbers of rare cases by search, and tests that each case shows what this section asks. Where the file parts from the rules, the rules win. A case gives the fields of ns under the name gyre-async-known-answers, identity keys, storage seeds, lives, shares and all fresh bytes, with zero randomness for signatures, and it gives each delivery, end of a wait, tick and hold as an event. In a case a process takes each act as soon as the rules allow it, holds back no echo or end for a bundle (A12) and caps no input or test (R14, R17). Each case has one answer under every other choice that the rules leave open. A case sends nothing and leaves no state. A group's digest is the hash of the use known on the group, the role (1 process, 2 voter or node, 3 sequencer, 4 client), the log (A2's form byte) and the answers. A program that starts several roles may run the groups of a start once for each role and log, on the implementation and kind of machine that these roles run on.

| Group | When; who | Cases | Answer |
|-|-|-|-|
| 1 sessions | once; processes | seven sessions at $`(N, T, f) = (7, 5, 2)`$, by box K and by box M | each frame sent, but for hellos, echoes of decisions, signatures, reports and the statements that no DEAL holds |
| 2 outcomes | at each start; processes | one circuit in the clear, at both sides of each bound of Table 2 and of the public test, but for the row on ExpandA, which a seed meets with chance under $`2^{-500}`$ | the values that each step opens, and each signature or lack of one |
| 3 plan | at each start; processes | the counts of many shapes of session | rows, counts of attempts, and the places of masks and of $`\iota`$ |
| 4 objects | at each start; all | ns, its context, a sid for each log, a party, a committee, a ping, the signed bytes of each signed object, a MSG, a FIX, an encrypted share, a disk and two outputs | digests or bytes |
| 5 chain | once; processes, voters and nodes | blocks with starts, installs, cuts and ends | the state digest and fields of each block |
| 6 sequencer | once; sequencers | inputs with cuts, ends and moved requests | its messages 20, its pings and the parties that W3's last sentence names for each, but no message 29 or 31 and no byte of a message 33 |
| 7 repair | once; processes | box D alone, beside cheating dealers and members | frames, points and convictions |

Known answers refuse an implementation that parts from the file on a listed case. They do not see:

- a reading that parts only at other sizes, counts or inputs, or a fault of timing or order;
- most skipped tests and refusals, among them J3's cap $`M \le T + a`$ (in a list of $`2T - f`$ members, two sets of $`T`$ can share cheaters alone and hold two messages for one nonce, which gives the key), the test of a statement's signature, the test of $`\Sigma`$ at a member whose item is empty, the tests of an answer's counts, of the stub of each leaf in an answer or a forward, empty leaves too, and of a key hash in a help, D12's tests of validity, D13's test of the own header, the tests of an output's signing committee in S5, S7 and W5, S8's test of the nonce and the voters' tests of notes;
- false bits of an opening after a rebuild, repair beside a cheater in a dealing with a share, and a lie inside a whole session;
- the source of fresh bytes, links and bundles;
- a misreading that all implementations share, and an implementation that skips R19.

Each implementation needs tests of its own that fail when one of these checks is left out.
