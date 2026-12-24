# Helped Moulin: bytes

Where the [specification](moulin-helped.md) leaves bytes open, this file settles them. It is phrased as edits to [the bytes of majority Moulin](moulin-majority-bytes.md), cited as [B], whose encodings, labels, places, routes and pads it takes over. Sections 1–6 lay out the form without the sealed layer, and section 7 the layer. Section 8 contains the test vectors and the second program that checks them.

## 1. Fields and lists

The fields are $`\mathbb{K} = \mathbb{F}_P[Z]/(Z^4 - 7)`$ and $`\mathbb{K}_q = \mathbb{F}_q[Z]/(Z^8 - 5)`$ for the online MACs, and the check's fields $`\mathbb{E} = \mathbb{F}_P[Z]/(Z^8 - 7)`$ and $`\mathbb{E}_q = \mathbb{F}_q[Z]/(Z^{16} - 5)`$ for the tags. A list of $`n`$ elements of degree $`d`$ is written *whole*, with coefficient $`c`$ of element $`e`$ at place $`de + c`$, or *by coefficient*, at place $`nc + e`$. Lists are whole unless marked.

A **pad on a context** $`\mathsf{cx}`$ over a set of places is the late pad of section 3 of [B] with $`\mathsf{cx}`$ in place of $`\mathsf{rid}`$. Contexts other than $`\mathsf{rid}`$ and the first $`\mathsf{th}`$ of a phase are hashes under the label `mask`. $`L_i^X`$ is the Lagrange weight at 0 of $`i`$ among the indices of $`X`$, and 0 outside $`X`$. $`\tilde{\mathbf{s}}`$ is the value that the fields `load` and `loaded` open, and $`\check{\tilde{\mathbf{s}}}`$ is the vector of its 2,816 slots, polynomial by polynomial.

## 2. Committee, task and share

- **Committee:** $`\mathsf{u8}(T)`$, $`\mathsf{u8}(N)`$, the byte 72, $`\mathsf{u8}(f)`$, and then keys and 96 bytes as in [B].
- **Task and report:** the string is `moulin-h-1`. The task of a batch has one more part after the sixth: $`\mathsf{u8}(T)`$ and the indices of $`W`$, a byte each. In a packed batch the byte $`w`$ is $`\lvert S' \rvert`$, and the holders are $`W`$ and the $`w - T`$ other parties of lowest index, by rising index. Rounders and dealers are the $`2f + 1`$ holders of lowest index, as in [B].
- **Stored share:** the part modulo $`P`$ has 5,912 values: $`\mathbf{s}_1, \mathbf{s}_2, \Gamma`$ (2,944), $`x_0`$ (8), $`\Delta_{\rm st}`$ (8), and $`\mathsf{tag}_0, \dots, \mathsf{tag}_{368}`$ by coefficient (2,952). The part modulo $`q`$ has 2,608: $`\mathbf{s}_1`$ (1,280), $`x_0`$ (16), $`\Delta_{\rm st}`$ (16), and $`\mathsf{tag}_0, \dots, \mathsf{tag}_{80}`$ by coefficient (1,296). For $`j \ge 1`$, $`x_j`$ is element $`j - 1`$ of the first 2,944 or 1,280 values, read whole.

## 3. The tag test

Steps 2 to 5 of Algorithm 4 are four Echoes from the parties that store to the parties that store. An entry lists its elements in turn, each as a vector of 8 values modulo $`P`$ and then a vector of 16 modulo $`q`$. Fit takes the degree of the committee that stores.

| Step | Name | Elements |
|-|-|-|
| 2 | `coin` | $`\mathsf{r}`$ |
| 3 | `tag key` | $`o_1`$, $`o_2`$, and in a resharing the blind plus $`\sum_k \mathsf{r}^{k+1}y_k`$ over the dealt values $`y_0, y_1, \dots`$ that stand before the blind, each a value of the base field |
| 4 | `tag gap` | $`o_3`$ |
| 5 | `tag test` | $`\mathsf{a}_2\delta_{\rm st}`$ |

The two sums of step 1 are listed whole, $`\mathsf{a}_1\mathsf{b}_1 - \mathsf{m}_1`$ first.

## 4. Key generation and resharing

**Key generation** follows section 5 of [B] through the tests on round 27. The output deal holds more values before its blind: $`x_0`$, $`\Delta_{\rm st}`$, the masks of the tags by coefficient, and $`\mathsf{a}_1, \mathsf{b}_1, \mathsf{m}_1, \mathsf{a}_2, \mathsf{b}_2, \mathsf{m}_2, \mathsf{r}`$, which are 3,024 values modulo $`P`$ and 1,440 modulo $`q`$. Each vector of round 24 goes on, under the same pad, with the products $`\Delta_{\rm st}x_j`$ less their masks, by coefficient, and the two terms of step 1, each value times $`+L_i^{\mathcal{D}}`$ in both moduli: 2,968 more values modulo $`P`$ and 1,328 modulo $`q`$. Modulo $`q`$ the blocks are those of $`\hat{\mathbf{s}}_q`$. A tag is its mask plus the sum, and modulo $`q`$ also $`\Delta_{\rm st}`$ times the block of the public difference $`\mathbf{s}_1 - \hat{\mathbf{s}}_q`$ (nothing for $`j = 0`$). Rounds 28 to 31 are the Echoes of section 3, and round 32 is the Echo `stored`. The name is $`\mathsf{th}`$ after the reply to round 31.

**Resharing** takes rounds 1 and 3, the pairwise keys and the deal `kept` from section 9 of [B], and has no deal `plain`. Both descriptions have the third byte 72. The deal holds a mask for each stored value in the order of the share, then $`\mathsf{a}_1, \mathsf{b}_1, \mathsf{m}_1, \mathsf{a}_2, \mathsf{b}_2, \mathsf{m}_2`$, the blind and $`\mathsf{r}`$: $`5912 + 64`$ values modulo $`P`$ and $`2608 + 128`$ modulo $`q`$.

| Round | Route, name | Senders, receivers | Entry |
|-|-|-|-|
| 2 | Hand | $`S`$ | the deal |
| 4 | Sum | $`S`$ | $`L_i^S`$ times the share less the own part of the masks: 5,912 values modulo $`P`$, then 2,608 modulo $`q`$, under the late pad over $`S`$ |
| | Sum | new parties | the terms of step 1 at the weight among the first $`2f' + 1`$ new parties: 16 values modulo $`P`$, then 32 modulo $`q`$, under the late pad over the new parties |
| 5 to 8 | Echoes of section 3 | new parties, to the new parties | |
| 9 | Echo `stored` | new parties, to the new parties | empty |

Old parties end with their message of round 4 and get no reply to it. The name is $`\mathsf{th}`$ after the reply to round 8.

## 5. Batch and deposit

The output values of a batch gain the MAC material. In a plain batch it stands before the blind of the output deal in each modulus. In a packed batch it stands before the blind in deal 1, and between the $`\hat{\mathbf{y}}`$ and the blind in deal 2. In both tables below, the values for the batch come first, and then those of attempt 0, 1 and so on.

| Modulus | Once | For each attempt, void ones included |
|-|-|-|
| $`P`$ | $`\Delta`$ (4) | $`\phi`$ (4), $`\mathbf{a}`$ (320 elements) |
| $`q`$ | $`\Delta_w`$ (192 elements) | $`\phi_w`$ (8), $`a_j`$ by rising $`j \in W`$ (8 each) |

The *row* of an attempt has 377 values: the 256 slots of $`u`$, then $`E + r`$, then the 120 cells. Slot $`k`$ of the share of $`u`$ is slot $`k`$ of the kept $`u'`$ plus the sum over the eleven polynomials $`b`$ of the scale $`g_b`$ of section 5 of [B] times slot $`255 - k`$ of $`\tilde{s}_b`$ times slot $`k`$ of the share of the nonce. A term lists the products in this order, each times $`L_i^{\mathcal{D}}`$, with $`\bar{\mathbf{A}}\hat{\mathbf{y}}`$ read whole as 192 elements.

| Modulus | Once | For each attempt |
|-|-|-|
| $`P`$ | $`\Delta\Gamma_0, \dots, \Delta\Gamma_{127}`$ by coefficient (512) | $`\Delta`$ times each value of the row, by coefficient (1,508); $`\mathbf{a}\phi`$ by coefficient (1,280) |
| $`q`$ | | $`\langle \Delta_w, \bar{\mathbf{A}}\hat{\mathbf{y}} \rangle`$ (8); $`a_j\phi_w`$ by coefficient ($`8T`$) |

A void attempt has zeros for the products with $`\Delta`$ and $`\Delta_w`$, and forms the others. Each vector takes the pad over the holders on the context $`\mathsf{Hash}(\texttt{mask}; \mathsf{rid}, \check{\tilde{\mathbf{s}}})`$. In answer to the last reply of the batch a helper sends the vector modulo $`P`$ and then the one modulo $`q`$, and a signer sends the empty message. Nothing of this enters $`\mathsf{th}`$.

## 6. Online phases

The kind is the byte 1 for four rounds and 2 for six. It is a fourth part of the request, and a last part of the hash at which the phase starts: $`\mathsf{th} = \mathsf{Hash}(\texttt{sign}; \mathsf{th}_{\rm b}, I^+, M', \mathsf{u8}(\text{kind}))`$. Six rounds are otherwise those of section 8 of [B], among the holders. A phase on a key file has the same request, on the string of the file, which a helper too forms from its own share and stored old name. A request for four rounds goes to $`W`$ alone. A request with another kind, or for four rounds at a helper, is refused and spends nothing.

Four rounds have one Sum from $`W`$ each, with places and $`\mathsf{part}`$ as among the holders. Each vector runs over the attempts that are left, by rising number, and takes the pad over $`W`$ on the context of its round. The coordinator adds its own share to each sum. The private parts are empty.

| Round | Vector modulo $`P`$, for each attempt | Vector modulo $`q`$, for each attempt | Public values in the context |
|-|-|-|-|
| 1 | none | $`\bar{\mathbf{A}}\hat{\mathbf{y}}`$ (1,536) | the context is the first $`\mathsf{th}`$ |
| 2 | $`v`$ (1) | $`\delta_w - \phi_w`$ (8) | for each attempt with a pick: its number as a byte, 256 bytes $`c_k \bmod 3`$, the vector of $`(cc^\ast)_0, \dots, (cc^\ast)_{127}`$ modulo $`P`$ and the vector of its $`\hat{\mathbf{w}}'`$; then the vector $`\check{\tilde{\mathbf{s}}}`$ |
| 3 | $`\delta - \phi`$ (4) | the verdicts by coefficient ($`8T`$), with 0 at the own places | the vector of all $`v'`$; for each attempt 120 bytes, 1 for an admitted cell and else 0; the vector of all $`o_w'`$ |
| 4 | the covered response (1,280) | none | the vector of all $`o'`$ |

The context of a round after the first is $`\mathsf{Hash}(\texttt{mask}; \text{the context before}, \text{the public values in a row}, \text{the common part of the last reply})`$, three parts. $`(cc^\ast)_k`$ is the coefficient of $`c(X)c(X^{-1})`$ in the ring, not doubled, and each of $`v'`$, $`o_w'`$ and $`o'`$ is one vector over all attempts, with whole elements. The cover is listed by coefficient, so coefficient $`k`$ of $`\mathbf{z}`$ meets coefficient $`\lfloor k/320 \rfloor`$ of element $`k \bmod 320`$. The own places of the signer at position $`p`$ of $`W`$, from 0, are those with $`k \bmod T = p`$. If no attempt has a pick, the signers end on the reply to round 1 with no message. After a failed Verdict the message of round 4 is a vector of zeros of the full length. Round 4 has no reply.

## 7. The sealed layer

Section 11 of [B] holds with two changes. The answer to the last reply of a batch is a last message from each holder, among the holders and on $`\mathsf{th}_{\rm b}`$, whose inner message is the term of a helper and is empty at a signer. In a resharing an old party goes on after round 4: in rounds 5 and 6 its inner message is empty, the one of round 6 is its last message, and from round 7 on $`G`$ is the new parties, while the list of hashes still holds the old places. Online phases have no layer.

## 8. Test vectors

The files lie in [the crate's folder of vectors](../code/moulin/helped/vectors). The second program of [B], extended from the specification and this file, agrees with all their lines ([its check](../code/moulin/majority/reference/check.py)). Seeds, counters, machines and the hash of a run are those of section 12 of [B]. The hash of a batch also takes the answers of the holders to its last reply, empty ones included, as step 19 *up* (20 if packed), and the hash of a key generation takes all its tries. $`M'`$ has the empty context and the message `m`.

- `runs.txt` (no layer) and `sealed.txt`, world `vectors`: a key at 2 of 3 with $`f = 1`$ on machines 0 to 2; a resharing from 1, 3 to 4 of 10 with $`f = 3`$ on machines 3 to 12; on the first sharing a plain batch of 8 on 1, 2, 3 with signers 1, 3; then on the second a packed batch of 8 on all ten with signers 2, 5, 9, 10, $`\kappa = 2`$ and $`w = 7`$. Each batch is followed by four rounds on its first four attempts that are not void and six rounds on the others. A file gives the hash of each run, the public key, 32 bytes of SHAKE256 of the first stored share, and the first signature of each phase.
- `key-file.txt`, world `key file`, played from $`c = 1`$ without the layer and again with it: a key at 2 of 3 on machines 0 to 2, a resharing from 1, 3 to 2 of 3 on machines 3 to 5, and twice a plain batch of 8 on 1, 2, 3 with signers 1, 3 and a phase on all its attempts for the key file, first in six rounds and then in four. It gives the hash of each phase and 32 bytes of SHAKE256 of each file, made from the first signature.
- `wide.txt`, world `wide`, played in the same two ways: a key at 3 of 6 with $`f = 1`$ on machines 0 to 5; a resharing from 1, 2, 3, 5 to 4 of 5 with $`f = 1`$ on machines 6 to 10; on the first sharing a plain batch of 4 on 1, 2, 4, 5, 6 with signers 2, 5, 6 and a packed batch of 4 on all six with signers 3, 5, 6, $`\kappa = 2`$ and $`w = 4`$; on the second a plain batch of 4 on 1, 2, 3, 5 with no helper. Four rounds take the first two attempts and six the others. It gives the hash of each run and 32 bytes of SHAKE256 of the first signature of each phase, or of the empty string.

No vector pins a refusal, a failed Verdict, Tags or Fit, a complaint or handed tags at the deposit, a key generation that starts again, a void attempt or an attempt with no pick. [The crate's tests](../code/moulin/helped/tests/protocol.rs) play refused requests, a failed Verdict, missing or malformed terms and false tags, without fixed bytes.
