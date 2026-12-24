# Unaided Moulin: the engine over modules of degree 256

The engine of unaided Moulin is ported here from ring-LWE in degree 16,384 to module-LWE over $`\mathcal{R} = \mathbb{Z}[Z]/(Z^{256} + 1)`$, the ring of ML-DSA. The text presupposes the [engine's specification](../specs/moulin-unaided-engine.md) and [its proof](moulin-unaided-engine.md), adopts their symbols, checks, games and lemmas, and writes out only the differences.

By Theorem M the engine offers the same guarantee in this form, with fresh keys in every session, against a classical adversary whose corruptions are static. In each run the loss is $`2^{-130.3}`$ together with two module-LWE problems, one of rank 64 over $`\mathcal{R}`$ and one of rank 24, and ring-LWE does not appear. This puts the engine on rung 3 of the [ladder](../ideas/test-hidden/preprocessing-ladder.md), module-LWE at sizes that differ from the standard's, one rung nearer the standard than the ring form. Once the loss is put into Theorem 1 of the main proof, the term for one key is smaller than $`2^{-65.4}`$ at the caps if all advantages are zero and the order $`\alpha`$ of that theorem is $`2^{14}`$. The drawbacks are size and the work on products. Not counting samples and products, the fields of the engine expand from 2.14 to 60.2 MB in every session, and at 17 of 25 each party sends 66.9 MB in key generation, up from 6.1 MB on the ring (section 8).

Sections 1 to 3 set out the protocol changes together with the inputs to every step. Sections 4 to 7 prove the theorem, and section 8 is on costs. Section 9 presents a form with one long-term key, whose security is conjectured, section 10 states the scope of the proof, and section 11 shows what dropping each rule gives away. A lemma with an M in its label supersedes the lemma of the same number. The script [engine_modules.py](../code/calc/moulin/engine_modules.py) confirms the conditions and sums of sections 3 to 7 and tallies the bytes in section 8.

All the changes are consequences of one difference. Over a module, a sample is the inner product of a public vector with a secret vector of 64 ring elements, and it costs 114 bits in every slot, as on the ring. A product of two samples, on the other hand, depends on all 2,080 products of two entries of the secret, and for this reason the key that opens such products is a matrix. The joint key must then include two further secret matrices, and these hide the secret without a cycle. The escrow cannot take matrices this long, so it is given a second level that has a common matrix and no trapdoor. Because the bounds of the final check must hold entry by entry, the long lists are projected in blocks.

## 1. Rings, secrets and strings

Put $`d = 256`$ and $`\mathcal{R} = \mathbb{Z}[Z]/(Z^d + 1)`$, and call a member of $`\mathcal{R}`$ an *element*. The ring of challenges is $`\mathcal{O}_0 = \mathbb{Z}[Z^2]`$, of degree 128 as before, so an element has two parts, challenges have their coefficients at even powers, and $`\mathsf{lift}`$ reads $`Z^{2(128 - k)}`$ for $`Z^{128(128 - k)}`$. Primes, moduli, challenges, rounds, programs and $`\mathsf{n} = 16{,}384`$ stay. Slots and $`\mathsf{Unslot}`$ are those of the specification with $`d`$ for $`\mathsf{n}`$ and the root $`7^{(P-1)/2d}`$.

**Pieces.** Each ciphertext of a layout is cut into 64 *samples* of one element: slot $`\iota`$ goes to slot $`\iota \bmod d`$ of sample $`\lfloor\iota/d\rfloor`$. A pair becomes 64 pairs, piece by piece. Piece $`\iota`$ of ciphertext or pair number $`m`$ has the number $`64m + \iota`$, and from here on $`j`$ numbers samples and $`\pi`$ pairs of samples. The matrix $`\mathsf{B}`$ of L1 becomes 64 copies of the old one, so its norm stays, and L2 to L5 are untouched. The caps are 11,264 samples and 12,288 pairs.

**Secrets.** All are drawn from $`\mathsf{Small}`$ in Upload: $`\mathsf{sk}, \mathsf{ck} \in \mathcal{R}^{64}`$; $`\mathsf{tk}, \mathsf{uk}, \mathsf{e}_0 \in \mathcal{R}^{64 \times 64}`$; $`\mathsf{e}_1 \in \mathcal{R}^{64 \times 65}`$; $`\mathsf{wk} \in \mathcal{R}^{64 \times 2}`$; $`\mathsf{rk} \in \mathcal{R}^{24}`$; $`\mathsf{cn} \in \mathcal{O}_0^{78}`$; and $`\mathsf{e}_2, \dots, \mathsf{e}_6`$, each in the shape of its field in Table 1. Let $`\mathsf{X}`$ be the matrix of 65 rows with $`\mathsf{sk}^\top`$ on top of $`\mathsf{tk}`$, and $`\mathbf{u}`$ the first unit vector of length 65, so that $`\mathbf{u}^\top\mathsf{X} = \mathsf{sk}^\top`$. A *triangle* is a list of 2,080 elements $`\mathsf{y}_{ab}`$, $`a \le b`$, and $`\hat{\mathsf{y}}`$ is its symmetric matrix. For a square matrix $`\mathsf{Y}`$, $`\mathsf{Y}_\triangle`$ lists the entries with $`a \le b`$. The map $`\mathsf{pack}_3(\mathsf{X}, \mathsf{uk})`$ reads the 8,256 entries row by row, puts entries $`3m`$ to $`3m + 2`$ into the element $`\mathsf{x}_0 + \mathsf{b}_p\mathsf{x}_1 + \mathsf{b}_p^2\mathsf{x}_2`$, and fills a matrix of 1,376 rows and 2 columns, row by row.

**The reference string** has $`\mathsf{A}_j \in \mathcal{R}^{64}`$ modulo $`\mathsf{Q}_1`$ for each sample, $`\mathsf{ka}`$ (64 by 65) and $`\mathsf{V}'`$ (1,376 by 64) modulo $`\mathsf{Q}_2`$, $`\mathsf{U}`$ (24 by 24) and $`\mathsf{V}_i`$ (128 by 24) modulo $`\mathsf{Q}_3`$, and $`\mathsf{ca}`$, $`\mathsf{cb}`$, $`\mathsf{cm}`$ with 64 columns and 64, 39 and 39 rows. Each entry of a matrix, each draw and each weight reads bytes of its own. All streams take the names and numbers of [Table 7 on blocks](block-sessions.md#appendix-names-and-numbers-of-streams), with public signs in a block only, and Table B says what these are for. No name of a matrix serves the ring form, so that keys of both forms can read one oracle.

## 2. The steps that change

**Table 1. Fields.** The first nine leave in round 1 and $`\mathsf{Ko}`$ in round 2. Only $`\mathsf{Ua}`$ is listed. In $`\mathsf{Ub}`$, $`\mathsf{wk}`$ is read as a list of 128 elements.

| Field | Map | Error | Elements | Modulus; bits sent, first move |
|-|-|-|-|-|
| $`\mathsf{Ua}`$ | $`\mathsf{U}\mathsf{rk}`$ | $`\mathsf{e}_2`$ | 24 | $`\mathsf{Q}_3`$; 68, 68 |
| $`\mathsf{ct}_j`$ | $`\mathsf{A}_j^\top\mathsf{sk}`$ | $`\mathsf{ph}_j`$ | 1 each | $`\mathsf{Q}_1`$; 114 |
| $`\mathsf{Ka}`$ | $`\mathsf{ka}\cdot\mathsf{X}`$ | $`\mathsf{e}_0`$ | 4,096 | $`\mathsf{Q}_2`$; 118 |
| $`\mathsf{Kb}`$ | $`\Upsilon\,\mathsf{sk}\,\mathbf{u}^\top - \mathsf{uk}\cdot\mathsf{ka}`$ | $`\mathsf{e}_1`$ | 4,160 | $`\mathsf{Q}_2`$; 118 |
| $`\mathsf{Ub}`$ | $`\mathsf{V}_i\mathsf{rk} + \Theta\,\mathsf{wk}`$ | $`\mathsf{e}_3`$ | 128 | $`\mathsf{Q}_3`$; 68, 68 |
| $`\mathsf{Uc}`$ | $`\mathsf{V}'\mathsf{wk} + \Theta_2\,\mathsf{pack}_3(\mathsf{X}, \mathsf{uk})`$ | $`\mathsf{e}_6^+`$ | 2,752 | $`\mathsf{Q}_2`$; 104, 99 |
| $`\mathsf{Ca}`$ | $`\mathsf{ca}\cdot\mathsf{ck}`$ | $`\mathsf{e}_4`$ | 64 | $`\mathsf{Q}_3`$; 68, 68 |
| $`\mathsf{Cb}`$ | $`\mathsf{cb}\cdot\mathsf{ck} + \Theta\,\mathsf{cn}`$ | $`\mathsf{e}_5`$ | 39 | $`\mathsf{Q}_3`$; 68, 68 |
| $`\mathsf{Cm}`$ | $`\mathsf{cm}\cdot\mathsf{ck} + \mathsf{cn}`$ | $`(\mathsf{ym}, \mathsf{gm})`$ | 39 | $`\mathsf{Q}_1`$; 164 |
| $`\mathsf{Ko}`$ | $`(\mathsf{Kb}\cdot\mathsf{X} + \mathsf{uk}\cdot\mathsf{Ka})_\triangle + \Upsilon\,\mathsf{lk}`$ | $`\mathsf{fk}`$ | 2,080 | $`\mathsf{Q}_2`$; 75, 70 |

The 39 elements of $`\mathsf{Cb}`$ and $`\mathsf{Cm}`$ are read as their 78 parts, from 0: two for each of 21 masks $`\mathsf{ym}`$, and then $`\mathsf{gm}_{\mathsf{c}}`$ as part $`42 + \mathsf{c}`$.

**Cuts.** A field that is *cut at* $`\mathsf{t}`$ bits is reduced to $`[0, \mathsf{Q}_2)`$, sent as $`\lfloor\cdot/2^{\mathsf{t}}\rceil`$ and summed over the integers, and the reply is read as $`2^{\mathsf{t}}`$ times the sum, modulo $`\mathsf{Q}_2`$. $`\mathsf{Uc}`$ is cut at 14 bits and its first move at 19. $`\mathsf{Ko}`$ is cut at 43 bits, after its pad, and its first move at 48. A party's own rounding of $`\mathsf{Uc}`$ is $`\mathsf{cut}`$, within $`2^{13}`$, and $`\mathsf{e}_6^+ = \mathsf{e}_6 + \mathsf{cut}`$.

**JointKey.** Since the terms $`\mathsf{uk}\cdot\mathsf{ka}\cdot\mathsf{X}`$ cancel, honest sums satisfy

```math
\mathsf{Kb}\cdot\mathsf{X} + \mathsf{uk}\cdot\mathsf{Ka} \equiv \Upsilon\,\mathsf{sk}\,\mathsf{sk}^\top + \mathsf{e}_1\mathsf{X} + \mathsf{uk}\,\mathsf{e}_0 \pmod{\mathsf{Q}_2} . \qquad (1)
```

So a party puts $`\mathsf{os} = (\mathsf{sk}\,\mathsf{sk}^\top)_\triangle`$ and $`\mathsf{on} = (\mathsf{e}_1\mathsf{X} + \mathsf{uk}\,\mathsf{e}_0)_\triangle`$ on its own values. The triangles $`\mathsf{lk} = \mathsf{kd} - \mathsf{os}`$ and $`\mathsf{fk} = \mathsf{kd}' - \mathsf{on}`$ are as before, and the pad has one value for each coefficient of a triangle.

**Multiply.** E1 asks $`\mathsf{ms}`$ within $`\lvert S\rvert\mathsf{b}_{\mathsf{ms}}`$ and the rest $`\mathsf{mr}`$ within $`\lvert S\rvert\mathsf{b}_{\mathsf{mr}}`$. For $`\pi = (j, j')`$, a vector $`\mathsf{x}`$ and a triangle $`\mathsf{y}`$,

```math
\mathsf{dp}_\pi = \mathsf{ct}_j\mathsf{ct}_{j'} + \mathsf{A}_j^\top\hat{\mathsf{ms}}\,\mathsf{A}_{j'}, \qquad
\mathsf{ds}_\pi(\mathsf{x}, \mathsf{y}) = -(\mathsf{ct}_j\mathsf{A}_{j'} + \mathsf{ct}_{j'}\mathsf{A}_j)^\top\mathsf{x} - \mathsf{A}_j^\top\hat{\mathsf{y}}\,\mathsf{A}_{j'} .
```

**Projections.** There are 21 lists, each with a matrix $`\Pi`$ from toss 1, a mask $`\mathsf{ym}`$, a bound $`\mathsf{pb}`$ and both forms of E2. The phases (modulo $`\mathsf{Q}_1`$) and $`\mathsf{pl}_3`$, the slices $`(\mathsf{rk}, \mathsf{e}_2)`$ with $`\mathsf{e}_3`$ (modulo $`\mathsf{Q}_3`$), stay. Modulo $`\mathsf{Q}_2`$ come $`\mathsf{sk}`$, $`\mathsf{wk}`$, $`\mathsf{e}_6^+`$ and 16 *blocks*: eight lists of eight columns of $`(\mathsf{tk}, \mathsf{e}_0)`$, and eight lists of eight rows of $`(\mathsf{uk}, \mathsf{e}_1)`$. Block $`m \lt 8`$ of each kind holds the columns or rows $`8m`$ to $`8m + 7`$ of both matrices. Lists are numbered from 1 in the order phases, $`\mathsf{sk}`$, $`\mathsf{wk}`$, blocks of columns, blocks of rows, $`\mathsf{e}_6^+`$, $`\mathsf{pl}_3`$. The claims 0 to 3 link list 1, and the claims 8 to 11 link list 21. Each of the four linking claims modulo $`\mathsf{Q}_2`$ has 256 uniform weights $`\mathsf{bw}_{\mathsf{c},\iota}`$ for each of the 19 lists $`\iota`$ of this modulus, read list after list from the streams $`(\mathsf{c}, j)`$ of toss 2. Its map is the sum over $`\iota`$ of $`\mathsf{lift}(\mathsf{bw}_{\mathsf{c},\iota}, \mathsf{ym}_\iota) + \mathsf{lift}(\mathsf{bw}_{\mathsf{c},\iota}\Pi_\iota, \mathsf{pl}_\iota)`$, and E6 compares its constant term with $`\sum_\iota\langle\mathsf{bw}_{\mathsf{c},\iota}, \mathsf{pr}_\iota\rangle`$. So 36 claims stay.

**The final check.** Lanes run over samples and their pairs, with $`\mathsf{A}_j^\top\mathsf{sk}`$ for $`\mathsf{A}_j\mathsf{sk}`$. The secret side of a claim is linear in $`(\mathsf{rk}, \mathsf{wk}, \mathsf{X}, \mathsf{uk}, \mathsf{ck}, \mathsf{cn}, \mathsf{lk})`$. Commit draws masks from $`\mathsf{Chain}(3)`$ for all of these but $`\mathsf{lk}`$ and for $`\mathsf{e}_2, \dots, \mathsf{e}_6`$, and the own form of E5 tests these eleven responses against $`\mathsf{b}_z`$. E4 uses the half-widths $`\mathsf{h}_{\mathsf{lk}}, \mathsf{h}_{\mathsf{fk}}`$ with one margin for the diagonal of $`\mathsf{os}`$, one for its other entries and one for $`\mathsf{on}`$. Only $`\mathsf{an}_{\mathsf{rk}}`$ and $`\mathsf{an}_{\mathsf{ck}}`$ are sent. E5 takes the relations in the order $`\mathsf{Ua}, \mathsf{Ub}, \mathsf{Uc}, \mathsf{Ca}, \mathsf{Cb}, \mathsf{Ko}`$.
- $`\mathsf{Ub}`$ gives $`\mathsf{an}_{\mathsf{wk}}`$ under the gap $`\Theta`$, with response and error within $`\lvert S\rvert\mathsf{b}_z`$.
- In $`\mathsf{Uc}`$, round by $`\Theta_2`$, split each coefficient into two digits in $`[-\mathsf{b}_p/2, \mathsf{b}_p/2)`$ and a rest, and read these as the responses for $`\mathsf{X}`$ and $`\mathsf{uk}`$. Each must lie within $`\lvert S\rvert\mathsf{b}_z`$, and the error within $`\lvert S\rvert\mathsf{b}_c`$.
- $`\mathsf{Ko}`$ gives $`\mathsf{an}_{\mathsf{lk}}`$ within $`\lvert S\rvert\mathsf{b}_{\mathsf{lk}}`$, with the error within $`\lvert S\rvert\mathsf{b}_{\mathsf{fk}}`$.

**Inputs.** Tables A and B follow [the rule on tables of inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets). The base is [the protocol](../specs/moulin-unaided.md), whose checks are C1 to C13, with the engine's specification. A party runs each step once and in order. A failed test ends the session and erases its memory, but never a stored share, and online it ends the request only. A task that fails C1, or a request that fails C12, changes nothing. Each task that passes C1 starts a new run on fresh coins, which $`Q_{\mathrm{run}}`$ counts. [Glaze's pools](glaze-modules.md) take Table B beside two tables of their own.

**Table A.** Committee, task and store.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| joining; clearing a place | fresh seed; the application's word | trusted | section 1; hash and order number of the committee are stored at the first pass of C1 |
| each start | keys with their flag, the secret for coins, hash and order number, the told key or its hash, shares, marks, key files | as the base | the own store, by sections 1 and 9; a restart drops all sessions and batches |
| C1 | committee, consent; at an old party of a resharing also the new committee; at a new party also the old committee, the name and $`(\rho, \mathbf{t})`$ | as the base | from the application, out of band; $`2 \le T \le N \le 128`$; the stored hash |
| | form | formed | the byte of the key set in this committee, which its hash covers; its high digit names the *form*, which is the engine with its constants, caps and names; C1 refuses a byte that is not listed below or that the build does not run; no task, request or reply names a form |
| | kind | picked | key generation or resharing; a batch (kind 2) at the low digits 0 to 3; a block (kind 5) at the low digits 4 to 6; no other kind, and not [the layer for identifiable abort](../ideas/test-hidden/moulin-unaided-identify.md) |
| | first part; $`n_a`$, $`S`$, name of the share, hashes | picked; as the base | `moulin-u` or, by [row 0 on carries](engine-carries-forms.md#1-the-form-in-the-task-and-the-answer), `moulin-c`, read whole, among those that the application names out of band; C1 of sections 6, 7 and 9, but $`n_a = 238`$ in a block and in no other kind; in a resharing both committees have one byte, and so one form |
| | parameter set | formed | from the low digit and the size of $`S`$, by section 7 or Table 1 on blocks; C1 refuses an $`S`$ above the size that it serves |
| | layout, program | formed | from kind, $`n_a`$, key set and parameter set, by section 5 of the specification and within L1, then cut as in section 1 |
| | in a block: layout, program; the file at the low digit 4 | formed; as the base | [items 1 to 4](block-sessions.md#1-the-program-of-a-block) on blocks, within L1′; [section 5](block-sessions.md#5-the-signing-layer) there |
| | seed; index $`i`$; rank | formed | the CRS seed of the stored share, and none in key generation; the place of the own key in the committee; the place in $`S`$ |
| a new party of a resharing | starred fields, ciphertexts, dealt values, tags; the hash of the rest | as the base; free | section 9 and Table 4 of the protocol, where no field of Table 1 has a star; the next echo tests the hash by C4; it holds no share in the engine |
| | 64 fresh bytes | trusted | as in round 0 of Table B |
| after the pass | loading, conversion, requests, storing, key files | as the base | sections 6.3 and 7.2 to 9, which read the engine only through what a party keeps; at the low digit 4 Pick and Assemble by section 5 on blocks, on the file of the batch, by Table B there |
| a verifier | public key or key file | as the base | sections 6.3 and 9; the hash of the committee in a report covers the form |
| the coordinator | all messages | free | it holds no secret, and the game gives it to the adversary; it forms layout and widths from the committee's byte, and Decode runs on each cut pair |

The two digits are those of [item 5 on blocks](block-sessions.md#1-the-program-of-a-block). The constants of section 3 take the high digit 5, beside the low digits 0 to 3, and keep the names with the digit 3. The high digits 2 and 4 name [two other sizes](moulin-engine-sizes.md#1-sizes-and-steps), beside the low digits 0 and 4 to 6 and under the theorems there. The high digit 3 stands beside the same low digits. There all sessions read $`\mathsf{ym}_1`$, $`\mathsf{pb}_1`$, 68 bits for $`\mathsf{pr}_1`$ and $`\mathsf{m}_L`$ from Table 4 on blocks, under Theorem C′.

**Table B.** The engine's rounds at a party of $`S`$. On each reply it first makes C3, C2, C4 and C5, as in the base. A *sum* travels modulo the modulus of its field, and a *wide sum* of entries of $`\mathsf{b}`$ bits in $`\mathsf{b} + \lceil\log_2\lvert S\rvert\rceil`$ bits, which C3 tests.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| round 0 | 64 bytes; nonces | trusted; as the base | fresh; [the lift](block-sessions-lifts.md#4-copies-restarts-and-repeated-sources) that section 10 names bears a repeat or a copy only beside a good signer in each session; C2; the nonces fix $`\mathsf{sid}`$ and the coins |
| Upload | matrices | formed | expanded by the party and never taken from a message, and a held copy as in [Table A on blocks](block-sessions.md#1-the-program-of-a-block); $`\mathsf{A}_j`$ by the number of its sample, so that no two samples share a vector; $`\mathsf{V}_i`$ at the rows from $`128(i - 1)`$ on, the only matrix with the seed |
| each step that draws | draws | formed | each value under its own name and number; a matrix or triangle is one vector, read row by row; $`\mathsf{nz}`$, $`\mathsf{hw}`$ and $`\mathsf{pm}`$ by the uncut ciphertext or pair, where piece $`\iota`$ takes the places $`256\iota`$ to $`256\iota + 255`$ |
| reply 1 | commitments to tosses; ML-KEM ciphertexts | as the base | C2; C8, also on the listed keys; no toss opens before this reply has passed |
| | $`\mathsf{Ua}`$ of each party | formed; free | the own entry by C2; the others are free |
| | $`\mathsf{ct}_j`$, $`\mathsf{Ka}`$, $`\mathsf{Kb}`$, $`\mathsf{Ub}`$, $`\mathsf{Ca}`$, $`\mathsf{Cb}`$, $`\mathsf{Cm}`$; $`\mathsf{Uc}`$ | free | sums, with the counts of Table 1, where $`\mathsf{ct}_j`$ travels over $`\mathsf{p}_0`$, modulo $`\mathsf{p}_1\mathsf{p}_2\mathsf{p}_3`$; a wide sum of 104 bits |
| JointKey | none | formed | $`\mathsf{os}`$, $`\mathsf{on}`$ on own values; the pad on the digest after reply 1, with 532,480 values modulo each of $`\mathsf{p}_0, \mathsf{p}_1, \mathsf{p}_2`$ in turn |
| reply 2 | openings of toss 1, tags; dealt values | as the base | C4, C5; section 6.1 |
| | $`\mathsf{Ko}`$ | tested | a wide sum of 75 bits on 2,080 elements; E1 on $`\mathsf{ms}`$ and on $`\mathsf{mr}`$; $`\hat{\mathsf{ms}}`$ is formed |
| Multiply | none | formed | $`\Pi_1, \dots, \Pi_{21}`$ from the streams $`(k, \cdot)`$ of toss 1; each coefficient of $`\mathsf{X}`$, $`\mathsf{uk}`$, $`\mathsf{wk}`$, $`\mathsf{rk}`$, the phases, $`\mathsf{e}_0`$ to $`\mathsf{e}_3`$ and $`\mathsf{e}_6^+`$ lies in one list; the own E2 on each list, before the message; in a block the public signs, from the streams $`(64 + a, 0)`$ |
| reply 3 | 21 projections | tested | wide sums of 67, 21, 22, 23 (16 times), 27 and 23 bits; E2 on each, against $`\lvert S\rvert^2`$ times its own $`\mathsf{pb}`$; later E6 |
| | opened slots | tested | C7, and later E7 |
| | hidden slots | free | those of each uncut pair whose number is the own rank modulo $`\lvert S\rvert`$ |
| rounds 3 to $`\mathsf{last}`$ | toss 4, sums of openings, lists of receivers | as the base | C4, C5, C7, C9, and later E7 |
| toss 2 | openings, tags | as the base | the own piece opens only after the reply of round $`\mathsf{last}`$; C4, C5 |
| | none | formed | 256 weights on list 1 for each claim 0 to 3, on each of the lists 2 to 20 for each claim 4 to 7, and on list 21 for each claim 8 to 11; the lanes, with $`\mathsf{Unslot}`$ at degree $`d`$ |
| Commit | none | formed | E3 at the form's $`\mathsf{m}_L`$, over all cut pairs, before the message |
| its reply | first moves of $`\mathsf{Ua}`$ | formed; free | the own entry by C2; the others are free |
| | 36 $`\mathsf{cl}_{\mathsf{c}}`$ | tested | sums; E5 to E7 at Check |
| | other first moves | free | sums; wide sums of 99 bits for $`\mathsf{Uc}`$ and 70 for $`\mathsf{Ko}`$ |
| toss 3 | openings, tags | as the base | the own piece opens only after this reply; C4, C5; $`\mathsf{ch}`$ is formed |
| Respond | none | formed | E4 with its three margins, then the own E5 on eleven responses, before the message |
| its reply | $`\mathsf{an}_{\mathsf{rk}}`$ of each party; $`\mathsf{an}_{\mathsf{ck}}`$ | tested | 14 bits, the own entry by C2; a wide sum of 14 bits; E5 |
| Check | none | formed | $`\mathsf{V}_j`$ by the index of each $`j \in S`$; the other responses and all errors, from the six relations in order, each tested by E5 against its bound; public sides, where $`\mathsf{ym}`$, $`\mathsf{gm}`$, phases, $`\mathsf{e}_0`$ to $`\mathsf{e}_3`$ and $`\mathsf{e}_6^+`$ are fields of reply 1 less their maps; E5 on all 36 claims, E6 on 12, and both tests of E7 in each lane |
| last echo | tags | as the base | sent only after E5 to E7; C4; at the pass the party keeps what section 6.5 of the specification lists, and erases the key named early, the keys $`\mathsf{dk}`$, the coefficients and points that it dealt and all other values of the engine, the new secrets among them |

**Why two levels.** A trapdoor multiplies the error of the field that it opens, so a value under $`\mathsf{V}_i`$ needs the gap $`2^{40}`$ and a matrix for each party. For 8,256 entries one level would take 36 MB, and 431 MB of string for each party. With two levels, the trapdoors read only the 128 elements of $`\mathsf{wk}`$. The sum of the corrupt parties' $`\mathsf{wk}`$ opens $`\mathsf{Uc}`$ by subtraction, so its error is not multiplied and three entries fit in one element.

**Why a triangle.** In a session that squares 2,080 samples or more, no key is shorter if products use it exactly and linearly over $`\mathcal{R}`$.

**Lemma N.** *Let $`\mathbb{K}`$ be a finite field of odd characteristic, $`\mathsf{a}_1, \dots, \mathsf{a}_m`$ independent and uniform in $`\mathbb{K}^k`$, and $`G \subset \mathbb{K}`$ a set of three or more values. Let each $`(\mathsf{a}_j^\top x)^2`$ agree on $`G^k`$ with an affine map plus a linear combination of $`r`$ functions from $`G^k`$ to $`\mathbb{K}`$, which may depend on the $`\mathsf{a}_j`$. Then $`r \ge m' = \min(m, k(k+1)/2)`$, except with chance $`2m'/\lvert\mathbb{K}\rvert`$.*<sup>proof</sup>

*Proof.* A polynomial of degree at most 2 in each variable that vanishes on $`G^k`$ is zero, so no nonzero quadratic form agrees there with an affine map. Independent squares therefore stay independent as functions on $`G^k`$ modulo affine maps, where they lie in the span of the $`r`$ given functions. So $`r`$ is at least the rank of the squares. Let the first $`j \lt k(k+1)/2`$ squares be independent, and let $`\phi \ne 0`$ be a linear functional on quadratic forms that kills them. Squares span all forms, since $`2x_ax_b = (x_a + x_b)^2 - x_a^2 - x_b^2`$. So $`\mathsf{a} \mapsto \phi((\mathsf{a}^\top x)^2)`$ is a nonzero polynomial of degree 2, which vanishes at a uniform point with chance at most $`2/\lvert\mathbb{K}\rvert`$. Induct on $`j`$. $`\square`$

Take for $`\mathbb{K}`$ a field factor of $`\mathcal{R}/\mathsf{p}_j`$, and for $`G`$ the constants $`-1, 0, 1`$. A batch of 12 squares 752,592 sources, which fill more than 2,080 samples. Smaller sessions could open one form per pair. The lemma says nothing of keys that are read through automorphisms, or of $`\mathsf{Ka}`$, $`\mathsf{Kb}`$ and $`\mathsf{Uc}`$, which take four fifths of the fixed bytes.

## 3. Constants

**Table 2. Constants that move.**<sup>[computed](../code/calc/moulin/engine_modules.py)</sup> All others stay. Put $`\mathsf{len} = 128\sqrt{\mathsf{pb}}/5`$ for each list.

| Symbol | Ring | Modules |
|-|-|-|
| $`\mathsf{ym}`$ for $`\mathsf{sk}`$; $`\mathsf{wk}`$; a block; $`\mathsf{e}_6^+`$ | $`\mathsf{Chain}(5; 3\mathsf{a}_5)`$ | $`\mathsf{Chain}(5; \lfloor 1.5\mathsf{a}_5\rfloor)`$; $`\mathsf{Chain}(5; 2\mathsf{a}_5)`$; $`\mathsf{Chain}(6)`$; $`\mathsf{Chain}(6; \lfloor 1.5\mathsf{a}_6\rfloor)`$ |
| $`\mathsf{pb}`$, in this order | $`5 \cdot 2^{39}`$ | $`13 \cdot 2^{36}`$; $`5 \cdot 2^{38}`$; $`3 \cdot 2^{42}`$; $`7 \cdot 2^{49}`$ |
| bits of $`\mathsf{pr}`$; $`\log_2\mathsf{len}`$ below | 22; 25.34 | 21, 22, 23, 27; 24.53, 24.85, 26.48, 30.59 |
| $`\mathsf{kd}`$; $`\mathsf{kd}'`$ | $`\mathsf{Chain}(13; 3\mathsf{a}_{13})`$ | $`\mathsf{Chain}(12; \mathsf{a}_{12})`$; $`\mathsf{Chain}(13; \mathsf{a}_{13})`$ |
| $`\mathsf{dr}_{\mathsf{lk}}`$; $`\mathsf{dr}_{\mathsf{fk}}`$ | $`\mathsf{Chain}(15; 2\mathsf{a}_{15})`$ | $`\mathsf{Chain}(14)`$; $`\mathsf{Chain}(15)`$ |
| $`\mathsf{h}_{\mathsf{lk}}`$; $`\mathsf{h}_{\mathsf{fk}}`$ | $`3 \cdot 2^{47}`$ | $`3 \cdot 2^{47}`$; $`7 \cdot 2^{48}`$ |
| margins of E4: diagonal; other entries; $`\mathsf{on}`$ | $`17 \cdot 2^{15}`$ | $`5 \cdot 2^{15}`$; $`5 \cdot 2^{14}`$; $`9 \cdot 2^{15}`$ |
| $`\mathsf{b}_{\mathsf{ms}}`$; $`\mathsf{b}_{\mathsf{mr}}`$ | $`27 \cdot 2^{38}`$ | $`27 \cdot 2^{33}`$; $`11 \cdot 2^{39}`$ |
| $`\mathsf{b}_{\mathsf{lk}}`$; $`\mathsf{b}_{\mathsf{fk}}`$ | $`27 \cdot 2^{45}`$ | $`25 \cdot 2^{44}`$; $`17 \cdot 2^{47}`$ |
| $`\Upsilon`$ | $`29 \cdot 2^{54}`$ | $`23 \cdot 2^{56}`$ |
| $`\mathsf{b}_p`$; $`\Theta_2`$; $`\mathsf{b}_c`$ | none | $`7 \cdot 2^{25}`$; $`3 \cdot 2^{33}`$; $`17 \cdot 2^{15}`$ |
| $`\beta_{\mathrm{di}}`$; $`\mathsf{m}_L`$ | $`22 \cdot 11{,}586`$; $`15 \cdot 2^{134}`$ | $`22 \cdot 182`$; $`2^{132}`$ |

E3 and E4 fail at an honest party with chance $`1.89 \cdot 10^{-4}`$, against $`1.96 \cdot 10^{-4}`$ on the ring, and the own E2 on the new lists and the own E5 add about $`3 \cdot 10^{-9}`$ for normal values. The four bounds on $`\mathsf{ms}`$, $`\mathsf{mr}`$, $`\mathsf{lk}`$ and $`\mathsf{fk}`$ take nine widths of the masks, so honest sums miss them with chance under $`2 \cdot 10^{-11}`$. These tests read only replies, and no step of the proof needs honest values to pass them. The constants are one joint fit with little room. Five conditions on gaps and moduli hold by less than half a bit: both of step 6 in Lemma 12M, two of its step 5, and the bound on the error in Lemma 4M. Four conditions on the hints of Table 4 and the one on the projection of the noises hold by under 0.04 bit, and the printed sums $`\epsilon_{\mathrm{snd}}`$ and $`\iota_{\mathrm{S}} + \iota_{\mathrm{H}}`$ by under 0.01. A change of any constant needs the script again.

## 4. The theorem

We keep the setting of the engine's proof. (F1), (F2), (F4) and (F5) do not read the ring. In (F3) a matrix $`\mathsf{V}_j = \bar{\mathsf{S}}_j\mathsf{U} + \bar{\mathsf{E}}_j`$ has 128 rows. A row of the trapdoor still has $`2 \cdot 6{,}144`$ coefficients, so the cap 4,050 stays. The matrices $`\mathsf{ka}`$ and $`\mathsf{V}'`$ are uniform and have no trapdoor.

**Theorem M.** *For the engine of sections 1 to 3, each event $`W`$ has*

```math
\Pr\nolimits_4[W] \le Q_{\mathrm{run}}2^{-130.3} + e^{Q_{\mathrm{run}}2^{-75.19}}\Bigl(\Pr\nolimits_5[W] + Q_{\mathrm{run}}\bigl(263\,\mathsf{MLWE}_{64} + 256Q_c\,\mathsf{MLWE}_{24} + 2^{-300}\bigr)\Bigr)
```

*at the caps of Theorem C, for classical adversaries. $`\mathsf{MLWE}_{64}`$ is module-LWE of rank 64 over $`\mathcal{R}`$ modulo $`\mathsf{Q}_1`$ with 11,264 samples, and $`\mathsf{MLWE}_{24}`$ has rank 24, modulus $`\mathsf{Q}_3`$ and 152 samples, both with secret and errors from $`D_{3.2}`$. Reductions run the adversary once, and the simulator reads what that of Theorem C reads.*<sup>[proof](#7-the-messages-hide-the-shares)</sup>

**Table 3. Instances.** The first row implies the next four, by reduction to a divisor of $`\mathsf{Q}_1`$ and by dropping samples, and their factors add to 263.

| Secret | Rank | Modulus | Samples | Factor per run |
|-|-|-|-|-|
| $`\mathsf{sk}`$ | 64 | $`\mathsf{Q}_1`$ | 11,264 | 2 |
| $`\mathsf{ck}`$ | 64 | $`\mathsf{Q}_1`$ | 142 | 1 |
| a column of $`\mathsf{tk}`$ | 64 | $`\mathsf{Q}_2`$ | 64 | 128 |
| a row of $`\mathsf{uk}`$ | 64 | $`\mathsf{Q}_2`$ | 65 | 128 |
| a column of $`\mathsf{wk}`$ | 64 | $`\mathsf{Q}_2`$ | 1,376 | 4 |
| $`\mathsf{rk}`$ | 24 | $`\mathsf{Q}_3`$ | 152 | $`256Q_c`$ |

**The main theorem.** [Theorem 1](moulin-unaided.md#3-the-theorem) of the main proof reads the engine through Theorem C, the write of trapdoors and the caps on draws in its Lemma 1. These caps still fail with chance below $`2^{-1000}`$, since longer draws only lower this chance and the one new modulus, $`2\mathsf{h}_{\mathsf{fk}}`$, refuses a word with chance $`\frac18`$. A write is now a hybrid over $`128 \cdot 127 \lt 2^{14}`$ rows, and its cap on length fails with chance under $`4 \cdot 2^{-294}`$. So for a group whose committees all take one byte with the high digit 5, Theorem 1 holds, at the low digits 1 to 3 under the premises and with the range, key test and signing bound of [Theorem 2(g) on key sets](moulin-key-sets.md#2-the-theorems), with $`\mathsf{Trap} = 2^{14}`$ times the advantage at rank 24 with 24 samples, $`\mathsf{Eng} = 263\,\mathsf{MLWE}_{64} + 256Q_c\mathsf{MLWE}_{24} + 2^{-300}`$, $`\Sigma_1 = Q_{\mathrm{run}}2^{-130.3} + 2^{-269}`$ and the factor $`e^{Q_{\mathrm{run}}2^{-75.19}} \lt 1.0005`$. With all advantages zero and the order $`\alpha = 2^{14}`$, the term for one key is below $`2^{-65.4}`$ at the caps.<sup>proof, on [this order of bytes](moulin-engine-modules-bytes.md#4-the-theorem); [computed](../code/calc/moulin/engine_modules.py)</sup> At the high digit 3 beside the low digit 0 it holds in the same way from [Theorem C′ on blocks](block-sessions.md#3-the-engines-lemmas-for-a-block), with $`2^{-73.7}`$ and 41,472 samples.<sup>proof, as in [the bound for blocks](block-sessions.md#6-the-bound); [computed](../code/calc/variants/block_layout_rows.py)</sup> No ring-LWE term is left, so the machinery stands on rung 3.

Both instances keep the dimension, modulus and noise of those that they replace, with no more samples counted as integers. Hence estimates that ignore the ring give them the levels in the page on [margins](../security/margins.md). The factor 263 costs $`\log_2(263/5) = 5.7`$ bits more than the 5 of Theorem 1, and the trapdoors, at $`2^{14}`$ for $`2^{12}`$, cost 2 bits more. Ring-LWE in degree 16,384 with 11,264 samples implies $`\mathsf{MLWE}_{64}`$ ([Lemma 1(e)](../security/machinery.md) on machinery), and the ring form needs only 177 samples, so we know no reduction between the two premises.

**What stands.** Lemmas 1, 5, 7 and 16 stand as written, since they read layouts, lists or slots and not the ring. Lemma 16 acts at the last stage of Lemma 17M. The games of Table 1 keep their order. Game 4.6 splits four groups, and five costs change: $`Q_{\mathrm{run}}2^{-130.36}`$ in 4.1, the new $`\iota_{\mathrm{S}}`$ and $`\iota_{\mathrm{H}}`$ in 4.2 and 4.6, $`Q_{\mathrm{run}}\mathsf{MLWE}_{64}`$ in 4.5, and Lemma 17M(c) in 4.8. Lemma 11 stands with Definition 1M, since the values marked $`\dagger`$ are still functions of round 1's reply, the message of $`i_0`$, the trapdoors and the draws of the other honest runs. Lemmas 13 and 18 change only in their figures. In all of them read "groups 1 to 3 and 5" for "groups 1 to 3", and add $`\mathsf{Uc}`$ of $`i_0`$ before its cut to the samples.

## 5. Tools

**Lemma 2M (rings).** *Lemma 2(a) to (f) hold with $`\mathcal{R}`$ for $`\mathcal{O}`$ and $`\mathcal{O}_e`$, with $`\beta_{\mathrm{di}} = 4{,}004`$, and (e) covers $`\mathsf{pack}_3`$ and the maps of section 2 at fixed $`\mathsf{Ka}, \mathsf{Kb}`$. (g) $`\mathsf{dp}_\pi + \mathsf{ds}_\pi(\mathsf{x}, \mathsf{ms} - (\mathsf{x}\mathsf{x}^\top)_\triangle) \equiv (\mathsf{ct}_j - \mathsf{A}_j^\top\mathsf{x})(\mathsf{ct}_{j'} - \mathsf{A}_{j'}^\top\mathsf{x}) \pmod{\mathsf{Q}_1}`$. (h) At each complex root $`\mathsf{w}`$ of $`Z^d + 1`$, a list has $`\sum_a\lvert\mathsf{x}_a(\mathsf{w})\rvert^2 \le \frac{d}{2}\lVert\mathsf{x}\rVert^2`$, and the norm of an $`\mathcal{R}`$-linear map is the largest norm of its matrices at the roots.*<sup>proof</sup>

*Proof.* (a) to (f) are the proofs of Lemma 2 at degree 256, where each $`\mathsf{p}_j \equiv 17 \pmod{32}`$ has order 32 modulo 512, which gives eight fields of $`\mathsf{p}_j^{32}`$ elements. The ring $`\mathcal{O}_0`$ lies in $`\mathcal{R}`$, and $`\mathsf{pack}_3`$ has integer weights. (g) The terms in $`\hat{\mathsf{ms}}`$ cancel, and $`\mathsf{x}\mathsf{x}^\top`$ is symmetric, so it is the matrix of its triangle. (h) Sum the last bound of (b) over the entries, and use $`\lVert\mathsf{y}\rVert^2 = \frac1d\sum_{\mathsf{w}}\lVert\mathsf{y}(\mathsf{w})\rVert^2`$. $`\square`$

**Lemma 3M (no short kernel).** *Lemma 3 holds for the matrices $`\mathsf{U}`$ and $`\mathsf{ca}`$.*<sup>proof; ratios [computed](../code/calc/moulin/engine_modules.py)</sup>

*Proof.* The count by ideals runs at (degree, rank, bound) $`= (256, 24, \beta_{\mathrm{ker}})`$ and $`(256, 64, 128\beta_{\mathrm{ker}})`$. The ratios stay under $`2^{-21.4}`$ and $`2^{-7.4}`$, with the powers 6,144 and 16,384. $`\square`$

A *witness* now also satisfies $`\mathsf{ch}'\mathsf{Uc} \equiv \text{map}(\mathsf{an}') + \mathsf{ae}' \pmod{\mathsf{Q}_2}`$, with responses within $`2\lvert S\rvert\mathsf{b}_z`$ and error within $`2\lvert S\rvert\mathsf{b}_c`$.

**Lemma 4M (one witness).** *Lemma 4 holds, with (a) in all five kinds of relation.*<sup>proof</sup>

*Proof.* The cross-multiplied differences vanish level by level. They vanish in $`\mathsf{Ua}_i`$, $`\mathsf{Ca}`$, $`\mathsf{Cb}`$ and $`\mathsf{Ub}`$ as before, so the difference for $`\mathsf{wk}`$ is 0 in $`\mathcal{R}`$. Then $`\mathsf{Uc}`$ reads $`\Theta_2\,\mathsf{pack}_3(\mathsf{x}) + \mathsf{y} \equiv 0`$ modulo $`\mathsf{Q}_2`$, with $`\mathsf{x}`$ within $`128\beta_{\mathrm{ker}} \lt \mathsf{b}_p`$ and $`\mathsf{y}`$ within $`2^{15}\mathsf{b}_c \lt \Theta_2`$. The left side is within $`2^{117.4} \lt \mathsf{Q}_2`$, so it is 0 over the integers. Now $`\Theta_2`$ divides $`\mathsf{y}`$, which gives $`\mathsf{y} = 0`$. Then $`\mathsf{b}_p`$ divides $`\mathsf{x}_0`$, which gives $`\mathsf{x}_0 = 0`$, and in turn $`\mathsf{x}_1 = \mathsf{x}_2 = 0`$. $`\square`$

**Lemma 6M (tails).** *For $`\mathsf{sk}`$ and each block, a list of $`\mathsf{k}`$ coefficients, put $`\beta^2 = 1.3\,\mathsf{k} \cdot 4.2^2`$. (a) The event* Tail *that the phases of $`i_0`$ are longer than $`\beta_{\mathrm{ph}}`$, or that $`\mathsf{sk}`$ or a block of $`i_0`$ is longer than its $`\beta`$, has chance under $`2^{-261}`$. Off it, each $`\mathsf{od}_{l,k}`$ has size under $`2^{131.4} \lt \mathsf{m}_L`$. (b) For each fixed challenge, an entry of $`\mathsf{ch}\cdot\mathsf{os}`$ or $`\mathsf{ch}\cdot\mathsf{on}`$ passes its margin with chance under $`2^{-181} + 2^{-166} + 2^{-152}`$.*<sup>proof; figures [computed](../code/calc/moulin/engine_modules.py)</sup>

*Proof.* (a) Modulo one of the eight prime ideals over $`\mathsf{p}_0`$, $`\mathsf{sk}`$ is a vector over a field with $`64 \cdot 32 = 2{,}048`$ coefficients on disjoint draws. It is nonzero in all eight except with chance $`8 \cdot 0.096^{2048}`$, and then each $`\mathsf{A}_j^\top\mathsf{sk}`$ is uniform modulo $`\mathsf{p}_0`$, independently over $`j`$. So the bound on the phases stands. The 17 short lists have $`\mathsf{k} \ge 16{,}384`$, and each passes its $`\beta`$ with chance under $`2^{-444}`$. The bound $`\frac52\beta_{\mathrm{di}}\beta_{\mathrm{ph}}^2`$ on $`\mathsf{od}`$ uses only the norm of $`\mathsf{B}`$. (b) Put $`\mathsf{a}_{\mathsf{w}} = \lvert\mathsf{ch}(\mathsf{w})\rvert^2/1024 \le 1`$ over one root of each conjugate pair. These sum to $`d/64 = 4`$, and convexity gives $`\prod(1 - u^2\mathsf{a}_{\mathsf{w}})^{-1} \le (1 - u^2)^{-4}`$. A coefficient of $`\mathsf{ch}\cdot\mathsf{sk}_a^2`$ is a quadratic form with eigenvalues $`\pm\lvert\mathsf{ch}(\mathsf{w})\rvert`$, so Poisson's formula bounds its moment at $`u/(64 \cdot 4.2^2)`$ by $`(1 - u^2)^{-2}`$, up to a factor $`1 + 2^{-92}`$. For $`a \ne b`$, a coefficient of $`\mathsf{ch}\cdot\mathsf{sk}_a\mathsf{sk}_b`$ is linear in $`\mathsf{sk}_a`$ given $`\mathsf{sk}_b`$, and two subgaussian steps bound its moment at $`u/(32 \cdot 4.2^2)`$ by $`(1 - u^2)^{-4}`$. An entry of $`\mathsf{on}`$ is a sum of 129 such products on disjoint draws, with the bound $`(1 - u^2)^{-516}`$. Markov's inequality at $`u = 0.986`$, $`0.973`$ and $`0.418`$, summed over coefficients and signs, gives the three terms. $`\square`$

**Lemma 8M (samplers).** *Lemma 8(c) holds with $`\iota_{\mathrm{S}} = 2^{-75.34}`$.*<sup>[computed](../code/calc/moulin/engine_modules.py)</sup> A run has 5,062,144 small values and 229,281,224 table draws in chains, with 218,167,984 additions, and each last weight of Table 2 grows a chain's norm by less than $`\mathsf{gr}`$.

**Lemma 9M (hints with supports).** *Let the matrix of hint $`j`$ have nonzero columns only in a fixed set $`I_j`$ of coordinates. Draw the noisy copy $`\mathsf{y}_j`$ only on $`I_j`$, and define $`\sigma_0, \sigma_\flat, \sigma_\times`$ and $`\bar{\mathsf{y}}`$ for each coordinate, from the hints whose set holds it. Then Lemma 9 holds with the product of the coordinates' factors.*<sup>proof</sup>

*Proof.* The normal that is split off a mask has independent coordinates, and $`\mathsf{H}_j`$ reads it only on $`I_j`$. Completing the square and comparing masses go one coordinate at a time. $`\square`$

**Lemma 10M (finite draws).** *The games meet the conditions of Lemma 10, and its sum stays under $`Q_{\mathrm{run}}2^{-348}`$.*<sup>proof; counts [computed](../code/calc/moulin/engine_modules.py)</sup>

*Proof.* A centre reads at most $`368\mathsf{n} \lt 2^{24}`$ normals, and the widest mask is that of the engine on the ring. A target run has under $`2^{26.1}`$ draws, and a write of trapdoors under $`2^{27.7}`$. In the hybrids of Lemma 17M the hard parts of one column or row take the exact distribution just before their own step and the finite one just after it, and nothing else reads them between. So a hard part is exact in one step of each direction, and Game 4.8 changes the distribution of a draw at most four times, however many steps it has. Game 4.5, a chain of reductions too, changes it at most four times and Game 4.7 once, so 17 changes still bound the total. $`\square`$

## 6. A false value fails

**Definition 1M.** Definition 1 changes in three items.
- *Extracted secrets.* Take $`\mathsf{Ub}`$, less each honest $`\mathsf{Ub}_j`$ and less $`\bar{\mathsf{S}}_j\mathsf{Ua}_j`$ for each corrupt $`j \in S`$. Centre, divide by $`\Theta`$ and round. This gives $`\mathsf{wk}^C`$. Take $`\mathsf{Uc}`$, less each honest field as it was sent and less $`\mathsf{V}'\mathsf{wk}^C`$. Centre modulo $`\mathsf{Q}_2`$, round by $`\Theta_2`$, split into digits as E5 does, and add the $`(\mathsf{X}, \mathsf{uk})`$ of the honest parties other than $`i_0`$. This gives $`\mathsf{X}^\dagger`$ and $`\mathsf{uk}^\dagger`$. The phases $`\mathsf{ph}_j^\dagger`$ and $`\mathsf{e}_0^\dagger, \mathsf{e}_1^\dagger`$ are the fields less those of $`i_0`$ less their maps on these, centred.
- *Good.* The run is whole, and the phases, $`\mathsf{sk}`$ and each block marked $`\dagger`$ have length at most $`\mathsf{lr} = \mathsf{len} + \beta`$ of their list.
- *Losses.* (X3) is Tail of Lemma 6M, and (X4) tests the three margins.

**Lemma 12M (soundness).** *Lemma 12 holds with*

```math
\epsilon_{\mathrm{snd}} = \tbinom{128}{32}^{-1}2^{-32} + 21\cdot2^{-136.66} + 3\,\mathsf{p}_2^{-4} + P^{-3} \lt 2^{-130.37} .
```

<sup>proof; figures [computed](../code/calc/moulin/engine_modules.py)</sup>

*Proof.* The opening is read in two levels, and the equation of the key holds entry by entry.

*1. The opening.* Mark with $`\ddagger`$ the residues $`\mathsf{ch}_0^{-1}\mathsf{an}^0 \bmod \mathsf{Q}_1`$ for $`\mathsf{rk}_j, \mathsf{wk}, \mathsf{X}, \mathsf{uk}, \mathsf{ck}, \mathsf{cn}`$, and the fields less their maps on these, $`\mathsf{e}_6^\ddagger`$ among them. Form the 21 lists, each centred modulo its modulus.

*2. Bad outcomes.* (a) is a union over 21 lists, whose matrices are independent of round 1's reply. In (b) join all differences $`\mathsf{o} - \mathsf{pr}`$ of one modulus into one vector. If it is nonzero, it is nonzero modulo a prime of at least $`\mathsf{p}_2`$, and four uniform weight vectors all give the fixed values with chance $`\mathsf{p}_2^{-4}`$. (c) and (d) stand.

*3, 4. Two responses, short lists.* These steps run as before, with Lemma 4M. All 21 lists are shorter than their $`\mathsf{len}`$. An entry of $`\mathsf{wk}`$, $`\mathsf{X}`$ or $`\mathsf{uk}`$ lies in one of them, and its product with $`\mathsf{ch}'`$ equals its response in $`\mathcal{R}`$, since $`64\,\mathsf{len} + 256\mathsf{b}_z \lt \mathsf{Q}_2/2`$. So this short entry agrees with the residue of step 1 modulo $`\mathsf{Q}_1`$.

*5. Good.* The list $`\mathsf{pl}_3`$ and the cap 4,050 are unchanged, so the noise of the first level is within $`2^{38.46} \lt \Theta/2`$, and its value within $`2^{64.9} \lt \mathsf{Q}_3/2`$. Hence $`\mathsf{wk}^C = \mathsf{wk}^\ddagger - \sum_{\text{honest}}\mathsf{wk}_j`$ in $`\mathcal{R}`$. So the second level rounds $`\Theta_2\,\mathsf{pack}_3`$ of the $`\ddagger`$ entries less the honest ones, plus $`\mathsf{e}_6^\ddagger`$ less the honest $`\mathsf{e}_6^+`$. This noise is within $`\mathsf{len}_{\mathsf{e}_6} + 128(48 + 2^{13}) \lt 2^{30.6} \lt \Theta_2/2`$, the entries are within $`2^{26.48} \lt \mathsf{b}_p/2`$, and the value is within $`2^{116.68} \lt \mathsf{Q}_2/2`$. So all digits are read rightly, $`\mathsf{X}^\dagger = \mathsf{X}^\ddagger - \mathsf{X}^{(i_0)}`$ and $`\mathsf{uk}^\dagger = \mathsf{uk}^\ddagger - \mathsf{uk}^{(i_0)}`$. Off Tail the run is good, and the $`\ddagger`$ values are the true totals.

*6. Joint key.* By (1), step 3 reads $`\Upsilon\mathsf{x} \equiv \mathsf{y}`$ at each $`a \le b`$, for $`\mathsf{x} = \mathsf{ch}'(\mathsf{ms}_{ab} - \mathsf{sk}_a\mathsf{sk}_b) - \mathsf{an}'_{\mathsf{lk}}`$ and $`\mathsf{y} = \mathsf{ch}'((\mathsf{e}_1\mathsf{X} + \mathsf{uk}\,\mathsf{e}_0)_{ab} - \mathsf{mr}_{ab}) + \mathsf{ae}'_{\mathsf{fk}}`$. By Lemma 2(a), $`\mathsf{sk}_a\mathsf{sk}_b`$ lies within $`\mathsf{len}_{\mathsf{sk}}^2`$. Row $`a`$ of $`(\mathsf{uk}, \mathsf{e}_1)`$ lies in one block, and column $`b`$ of $`(\mathsf{X}, \mathsf{e}_0)`$ in one block and one entry of $`\mathsf{sk}`$. So the Cauchy-Schwarz inequality puts the noise within $`\mathsf{len}_{\mathrm{bl}}(\mathsf{len}_{\mathsf{sk}}^2 + \mathsf{len}_{\mathrm{bl}}^2)^{1/2}`$, for the length $`\mathsf{len}_{\mathrm{bl}}`$ of a block. One projection of all entries would give a bound too large for the gap, which is the reason for blocks. With E1 and E5, $`\mathsf{x}`$ is within $`2^{57.08}`$ and $`\mathsf{y}`$ within $`2^{60.10} \lt \Upsilon`$. So $`\Upsilon\mathsf{x} - \mathsf{y}`$ is within $`2^{117.61} \lt \mathsf{Q}_2`$ and is 0, and then $`\mathsf{x} = 0`$.

*7. Lanes.* Cancel $`\mathsf{ch}'`$ with $`\mathsf{ms} - (\mathsf{sk}\,\mathsf{sk}^\top)_\triangle`$ for $`\mathsf{lk}`$, and use Lemma 2M(g). The true term is within $`2^{153.8}`$, and with $`128\mathsf{b}_L`$ within $`2^{162.26} \lt \mathsf{Q}_1/2`$. The rest is unchanged. $`\square`$

In **Lemma 13** the tails add to under $`2^{-151.9}`$, so a run's part stays under $`2^{-130.36}`$.

*Free fields and refusals.* Before its pass a party reads $`\mathsf{sh}_i`$ and $`\mathsf{sq}_i`$ only to test the hash of the stored share, and it reads lasting keys only in this test and through $`\mathsf{PRF}`$ and ML-KEM, which Lemma 1 of the main proof prices with the refused tags of C4. So a session in which no honest party passes shows nothing that lasts. In a session that passes, step 1 fixes one opening from whatever reply 1 holds, step 3 bears all first moves, and the names of Definition 1 count a false hidden slot in the coordinator's share. A wide sum of a cut field has at most 111 bits and 2 is a unit modulo $`\mathsf{Q}_2`$, so each string has a value of its own. A refusal after C1 and before the pass ends a run that $`Q_{\mathrm{run}}`$ counts. The own tests show one bit each, which Lemma 15M draws or computes from hints, and the other tests of E1 to E7 read public values. By Table A each history runs one form, as (F2), (F3) and the writes of Lemma 17M ask.

## 7. The messages hide the shares

The secrets of $`i_0`$ form five independent groups. Groups 1 (noises) and 3 are as before. Group 2 is $`(\mathsf{sk}, \mathsf{tk}, \mathsf{uk}, \mathsf{e}_0, \mathsf{e}_1)`$, group 4 is $`(\mathsf{ck}, \mathsf{cn}, \mathsf{e}_4, \mathsf{e}_5)`$ with 52,736 values, and group 5 is $`(\mathsf{wk}, \mathsf{e}_6)`$. With unmarked values those of $`i_0`$, put

```math
\mathsf{cr}_{\mathsf{lk}} = (\mathsf{sk}\,\mathsf{sk}^{\dagger\top} + \mathsf{sk}^\dagger\mathsf{sk}^\top)_\triangle, \qquad
\mathsf{cr}_{\mathsf{fk}} = (\mathsf{e}_1\mathsf{X}^\dagger + \mathsf{e}_1^\dagger\mathsf{X} + \mathsf{uk}\,\mathsf{e}_0^\dagger + \mathsf{uk}^\dagger\mathsf{e}_0)_\triangle .
```

**Table 4. Hints that change.** Rows of groups 3 and 4 and the projection of the noises stand.

| Hint less its mask | Reads | $`\mathsf{op}^2`$ | Mask | Precision |
|-|-|-|-|-|
| $`\mathsf{cr}_\pi`$ | group 1 | $`2d\,\mathsf{lr}_1^2`$ | $`\mathsf{pm}_\pi`$ | 0.0035 |
| digits | group 1 | $`24.03(5\beta_{\mathrm{di}}\mathsf{lr}_1)^2`$ | $`\mathsf{lg}`$ | 0.0004 |
| $`\mathsf{cr}_{\mathsf{lk}}`$; $`-\mathsf{ch}\cdot\mathsf{cr}_{\mathsf{lk}}`$ | $`\mathsf{sk}`$ | $`2d\,\mathsf{lr}_{\mathsf{sk}}^2`$; 1,024 times this | $`\mathsf{kd}`$; $`\mathsf{dr}_{\mathsf{lk}}`$ | 0.0006 each |
| $`\mathsf{cr}_{\mathsf{fk}}`$; $`-\mathsf{ch}\cdot\mathsf{cr}_{\mathsf{fk}}`$ | group 2 | $`\frac{d}{2}\sum\mathsf{lr}^2`$ over $`\mathsf{sk}`$ and the blocks; 1,024 times this | $`\mathsf{kd}'`$; $`\mathsf{dr}_{\mathsf{fk}}`$ | 0.0006 each |
| projection of a list of $`\mathsf{k}`$ coefficients | $`\mathsf{sk}`$; a block; $`\mathsf{wk}`$; $`\mathsf{e}_6`$ | $`256\mathsf{k}`$ | its $`\mathsf{ym}`$ | 0.0020; 0.0022; 0.0026; 0.0026 |
| $`\mathsf{ch}\cdot(\mathsf{X}, \mathsf{uk})`$; $`\mathsf{ch}\cdot(\mathsf{wk}, \mathsf{e}_6)`$ | these values | 1,024 | their masks | 0.0035 |

**Lemma 14M (the hints fit).** *Lemma 14(a) and (b) hold for these rows. (c) Each precision meets the condition of Lemma 9. Then $`\sigma_\times`$ exceeds 1.862 on $`\mathsf{sk}`$, 1.890 on the rest of group 2 and 1.912 on group 5, groups 1, 3 and 4 keep their bounds, and all factors multiply to under $`e^{\iota_{\mathrm{H}}}`$, $`\iota_{\mathrm{H}} = 2^{-78.6}`$.*<sup>proof; (c) [computed](../code/calc/moulin/engine_modules.py)</sup>

*Proof.* Bound each map at a root $`\mathsf{w}`$ in the Frobenius norm and apply Lemma 2M(h). There $`\mathsf{cr}_{\mathsf{lk}}`$ has norm at most $`2\lVert\mathsf{sk}(\mathsf{w})\rVert\lVert\mathsf{sk}^\dagger(\mathsf{w})\rVert`$. The map $`\mathsf{cr}_{\mathsf{fk}}`$ is a sum of four products, each of one part of $`i_0`$ and one part marked $`\dagger`$, with all parts distinct. So the Cauchy-Schwarz inequality bounds it by the product of the two joint norms, and in a good run the $`\dagger`$ parts are covered by $`\mathsf{sk}`$ and the blocks. The rows of group 1 are the old ones at degree $`d`$, where the part of a digit at $`k = 0`$ adds under $`2^{-30.8}`$ of the rest. Each coordinate of group 2 or 5 lies in one projected list. So by Lemma 9M a coordinate of $`\mathsf{sk}`$ spends 0.0079, another of group 2 at most 0.0069, and one of group 5 at most 0.0061. $`\square`$

**Lemma 15M (what the steps read).** *Lemma 15 holds with these changes. In (A) Commit forms eleven responses, E4 has one bit for each coefficient of the two triangles, and the first move of $`\mathsf{Uc}`$ is computed from the response for $`\mathsf{e}_6`$ and the field before its cut, while the public side of a claim takes the field as it was sent. In (B) the constant term of a linking claim modulo $`\mathsf{Q}_2`$ is the sum over the 19 projections of $`i_0`$. In (C) put $`\mathsf{yk} = \mathsf{lk}' + (\mathsf{sk}^\dagger\mathsf{sk}^{\dagger\top})_\triangle`$. Item 1 reads*

```math
\mathsf{Ko}^{(i_0)} = \Upsilon\,\mathsf{yk} + \mathsf{fk}' + (\mathsf{e}_1^\dagger\mathsf{X}^\dagger + \mathsf{uk}^\dagger\mathsf{e}_0^\dagger - \mathsf{Kb}\cdot\mathsf{X}^\dagger - \mathsf{uk}^\dagger\mathsf{Ka})_\triangle \bmod \mathsf{Q}_2 ,
```

*and in item 3 the projection of $`\mathsf{e}_6^+`$ is its hint plus $`\Pi\cdot\mathsf{cut}`$.*<sup>proof; identities [computed](../code/calc/moulin/engine_modules.py) on small instances</sup>

*Proof.* Write the values of $`i_0`$ as totals less $`\dagger`$ values, and use (1) on the totals. There $`(\mathsf{sk}\,\mathsf{sk}^\top)_\triangle`$ of the total is $`\mathsf{os} + \mathsf{cr}_{\mathsf{lk}} + (\mathsf{sk}^\dagger\mathsf{sk}^{\dagger\top})_\triangle`$, the noise of (1) splits in the same way, and $`\mathsf{lk}, \mathsf{fk}`$ remove the own terms. So the total square plus $`\mathsf{lk}^{(i_0)}`$ is $`\mathsf{yk}`$, and Lemma 2M(g) at $`\mathsf{ms} = 0`$ gives $`\mathsf{ds}_\pi(\mathsf{sk}^{(i_0)}, \mathsf{lk}^{(i_0)}) = \mathsf{ph}_j\mathsf{ph}_{j'} + \mathsf{np}_\pi`$, from which items 2 to 5 follow as before. The cut is a function of the sample, as $`\mathsf{res}`$ is, and claims read $`\mathsf{e}_6^+`$ as the sent field less its map. $`\square`$

**Table 5. The reductions.** $`\mathsf{b}'`$ is uniform or $`\mathsf{a}'^\top\mathsf{s}' + \mathsf{e}'`$ for each sample. Each field adds its terms in soft parts and cosets.

| Stage | Reference string | Field of $`i_0`$ | Hard parts |
|-|-|-|-|
| Game 4.5 | rows of $`\mathsf{ca}`$ and $`\mathsf{cm}`$ are $`\mathsf{a}'_1, \mathsf{a}'_2`$, and $`\mathsf{cb} = \mathsf{a}'_3 + \Theta\mathsf{a}'_2`$ | $`\mathsf{Ca} = \mathsf{b}'_1`$, $`\mathsf{Cm} = \mathsf{b}'_2 + (\mathsf{ym}, \mathsf{gm})`$, $`\mathsf{Cb} = \mathsf{b}'_3 + \Theta\mathsf{b}'_2`$ | $`\mathsf{ck}`$; $`\mathsf{e}_4, \mathsf{cn}, \mathsf{e}_5`$ |
| 1 | rows of $`\mathsf{U}`$ and $`\mathsf{V}_{i_0}`$ | $`\mathsf{Ua}`$, and $`\mathsf{Ub}`$ less $`\Theta\,\mathsf{wk}`$ | $`\mathsf{rk}`$; $`\mathsf{e}_2, \mathsf{e}_3`$ |
| 2 | rows of $`\mathsf{V}'`$ | a column of $`\mathsf{Uc}`$, less its packed term | that column of $`\mathsf{wk}`$; of $`\mathsf{e}_6`$ |
| 3 | columns of $`-\mathsf{ka}`$ | row $`a`$ of $`\mathsf{Kb}`$, less $`\Upsilon\,\mathsf{sk}_a\mathbf{u}^\top`$ | row $`a`$ of $`\mathsf{uk}`$; of $`\mathsf{e}_1`$ |
| 4 | rows of $`\mathsf{ka}`$ without its first column, which the reduction draws | column $`b`$ of $`\mathsf{Ka}`$, less that first column times $`\mathsf{sk}_b`$ | column $`b`$ of $`\mathsf{tk}`$; of $`\mathsf{e}_0`$ |
| 5 | $`\mathsf{A}_j = P\mathsf{a}'_j`$ | $`\mathsf{sa}_j = P\mathsf{b}'_j`$ | $`\mathsf{sk}`$; noises |

**Lemma 17M (hops).** *Lemma 17 holds with $`\mathsf{MLWE}_{64}`$ for $`\mathsf{RLWE}`$ in (b), and with $`262\,\mathsf{MLWE}_{64} + 256Q_c\mathsf{MLWE}_{24}`$ in (c).*<sup>proof</sup>

*Proof.* (a) and (b) run as before, with Lemma 9M in Game 4.6. In (c) the stages send uniform values in the order of Table 5: stage 1 for $`\mathsf{Ua}, \mathsf{Ub}`$, stage 2 also for $`\mathsf{Uc}`$ before its cut, stage 3 for $`\mathsf{Kb}`$, stage 4 for $`\mathsf{Ka}`$ and stage 5 for all $`\mathsf{sa}_j`$. Lemma 16 makes the redraw exact at stage 5, and the primed stages lead back.

*Readers.* By Lemma 15M only samples read hard parts. The hard part of $`\mathsf{wk}`$ is read by $`\mathsf{Ub}`$ and $`\mathsf{Uc}`$, that of $`\mathsf{uk}`$ by $`\mathsf{Uc}`$ and $`\mathsf{Kb}`$, that of $`\mathsf{tk}`$ by $`\mathsf{Uc}`$ and $`\mathsf{Ka}`$, and that of $`\mathsf{sk}`$ by $`\mathsf{Uc}`$, $`\mathsf{Kb}`$, $`\mathsf{Ka}`$ and the $`\mathsf{sa}_j`$. At each hop all but the last named are uniform already. So the secrets leave in the order $`\mathsf{ck}, \mathsf{rk}, \mathsf{wk}, \mathsf{uk}, \mathsf{tk}, \mathsf{sk}`$, and no secret encrypts itself.

*Hybrids.* Stages 2, 3 and 4 go one column or row at a time under one matrix. The reduction embeds its challenge in the current one, sends the earlier ones uniform, and draws the hard parts of the later ones itself by the finite sampler. This gives 2, 64 and 64 steps, and with stage 5 there are 131 steps in each direction.

*Reading.* Definition 1M needs trapdoors only in the $`\mathsf{V}_j`$, and it uses $`\mathsf{V}'`$, $`\mathsf{ka}`$ and the $`\mathsf{A}_j`$ as public matrices. So each reduction computes all $`\dagger`$ values while one of these is its challenge. They have constant inputs and are written before any query. The guess among $`128Q_c`$ matrices in stage 1 is the old one. $`\square`$

In **Lemma 18** the trapdoors cost under $`Q_{\mathrm{run}}2^{-371}`$, and the simulator reads both levels of Definition 1M.

*Proof of Theorem M.* Chain the hops as for Theorem C. Lemmas 8M and 14M give $`\iota_{\mathrm{S}} + \iota_{\mathrm{H}} \lt 2^{-75.19}`$, the terms of Lemmas 10M and 18 stay inside $`Q_{\mathrm{run}}2^{-300}`$, and the small terms fit between $`2^{-130.36}`$ and $`2^{-130.3}`$ per run. $`\mathsf{MLWE}_{64}`$ enters once in Game 4.5 and 262 times in Game 4.8. $`\square`$

## 8. Costs

The bytes of samples and products are as on the ring, and the number of rounds has not changed. The work on products grows. Evaluated plainly, a form $`\mathsf{A}_j^\top\hat{\mathsf{y}}\,\mathsf{A}_{j'}`$ takes 4,096 products of elements for $`\hat{\mathsf{y}}\,\mathsf{A}_j`$, which pairs on one sample share, and 64 for each pair, or 2,144 for a square alone. The ring takes one or two products in degree 16,384 for all 64 pieces. A batch of 32 has 120 squares alone and 56 other uncut pairs around 21 ciphertexts, so one form on all pairs takes $`2.2 \cdot 10^7`$ products of elements. [The prototype](../code/prototypes/moulin-modules/README.md#computation) evaluates up to four forms on each pair and expands the vectors $`\mathsf{A}_j`$ four times, about 14 GB in all.<sup>[computed](../code/calc/terms/merge_trees.py)</sup> The remaining fields of the engine go from 2.14 MB to 60.2 MB in each session. Of this, $`\mathsf{Ka}`$ and $`\mathsf{Kb}`$ take 31.2, $`\mathsf{Uc}`$ 17.9 and $`\mathsf{Ko}`$ 9.7, counting their first moves.

**Table 6. MB that one party sends,** on the standard key. The row on a batch gives one run, and the others count failed runs, at the ring's rate, and failed attempts.<sup>[computed](../code/calc/moulin/engine_modules.py); the last column [computed](../code/calc/moulin/costs.py)</sup>

| | 3 of 5 | 17 of 25 | 67 of 100 | 128 of 128 | ring, 17 of 25 |
|-|-|-|-|-|-|
| batch of 32 | 119 | 120 | 121 | 121 | 61.8 |
| later signature | 6.45 | 6.65 | 7.61 | 11.0 | 3.44 |
| first signature, batch of 4 | 71.6 | 72.2 | 75.0 | 86.5 | 11.8 |
| key generation | 65.8 | 66.9 | 70.9 | 72.5 | 6.1 |
| resharing, old party | 62.5 | 63.5 | 67.0 | 68.9 | 5.2 |

The string for a batch of 32 holds 3.6 GB for the samples and 0.35 GB for $`\mathsf{ka}`$ and $`\mathsf{V}'`$. It is constant, and a party may expand it at each use. The count shares its fields with [the count for the ring](../code/calc/moulin/costs.py), which agrees with [the crate's runs on the ring](../benchmarks/designs/moulin-unaided.md#t17-n25-f16-batch32-key-standard), 61.8 MB for a batch of 32 at 17 of 25. [A prototype](../code/prototypes/moulin-modules/README.md) sends the bytes of this count. At 17 of 25 a party sent 119.93 MB in a batch of 32, 69.38 in a batch of 4, 63.91 in one try of key generation and 63.25 in a resharing. Each is 58,102,528 bytes more than on the ring, which is the difference of the fixed parts. In the batch of 32 a party held 0.47 GB between rounds and 1.28 GB at its peak, against 0.25 and 0.43 on the ring, beside 0.14 of tables there.<sup>[measured](../code/prototypes/moulin-modules/runs.txt), one run each</sup> Longer sessions spread the fixed part, as in [one block per session](block-sessions.md). Smaller ranks (52 for $`\mathsf{sk}`$ and $`\mathsf{ck}`$, 38 for the key matrices and $`\mathsf{wk}`$, 24 for $`\mathsf{rk}`$) bring the fixed part from 60.2 MB to 31.4 MB, on the constants of row 3 for blocks, and degree 1,024 at rank 16 brings it to 16.5 MB.<sup>[proof](moulin-engine-sizes.md); [computed](../code/calc/variants/engine_sizes.py)</sup>

## 9. A lasting key

If a key uses one secret $`\mathsf{sk}`$ for all of its sessions, the fixed part becomes part of key generation. Described here are the stored fields, four rules, each with the attack it counters, and the steps of an argument. This form's security is a conjecture. [Another form](../ideas/test-hidden/moulin-lasting.md), which replaces the lattice proof with tests between pairs, is an idea.

**What is stored.** Key generation runs sections 1 to 3. Each receiver then keeps Shamir shares modulo $`\mathsf{Q}_1`$ of $`\mathsf{ek} = (\mathsf{sk}, -(\mathsf{sk}\,\mathsf{sk}^\top)_\triangle, \mathsf{w})`$ for a short $`\mathsf{w} \in \mathcal{R}^{64}`$, and three public fields:

```math
\mathsf{Cw} = \mathsf{c}_w\mathsf{w} + \mathsf{e}_w, \qquad \mathsf{Cx} = \mathsf{c}_x\mathsf{w} + \mathsf{e}_x + (\mathsf{sk}, -(\mathsf{sk}\,\mathsf{sk}^\top)_\triangle), \qquad \mathsf{Cd} = \mathsf{c}_d\mathsf{w} + \Theta'\mathsf{e}_x + \mathsf{e}_d .
```

$`\mathsf{Cw}`$ has 64 elements and $`\mathsf{Cd}`$ 2,144, both modulo $`\mathsf{Q}_2`$, $`\mathsf{Cx}`$ has 2,144 modulo $`\mathsf{Q}_1`$, and $`\Theta' = 15 \cdot 2^{66}`$. They have the shape of $`\mathsf{Ca}`$, $`\mathsf{Cm}`$ and $`\mathsf{Cb}`$, so the lasting secret is the *message* of a commitment. Key generation projects three more lists, $`(\mathsf{w}, \mathsf{e}_w)`$, $`\mathsf{e}_x`$ and $`\mathsf{e}_d`$. Its final check ties $`\mathsf{Cx}`$ to $`\mathsf{sk}`$ and $`\mathsf{lk}`$ by one random combination. A second one, under a mask that is committed in $`\mathsf{Cm}`$ and dealt beside the shares, tests that the shares lie on polynomials of degree below $`T`$ with the right value at 0. Both take weights in $`\mathcal{O}_0/\mathsf{Q}_1`$ and test a whole element, so each errs with chance $`\mathsf{p}_2^{-16}`$.

In a resharing the task includes, in addition, the hash of $`\mathsf{Cw}`$, $`\mathsf{Cx}`$ and $`\mathsf{Cd}`$, in its own field next to the hash of the key, which C1 tests as before. An old party rejects a task whose hash differs from that of the fields it stores, and a new party does not store fields that miss this hash. No other step of a resharing is specified for this form. Since the steps of this section appear in neither Table A nor Table B, a party following those tables runs none of them. A table for this form would need to assign it a value of the key set's byte and to name the new tosses along with their streams, the label and input of the zero-share and of the pad on dealt shares, and which stored fields each load tests. The pad on dealt shares is drawn uniformly and added modulo each prime of $`\mathsf{Q}_1`$.

A later session drops both escrows, the joint key, E1, E4 and all lists but the phases. Each rule below answers an attack that uses linear algebra alone, and [a script](../code/calc/security/attacks-moulin-modules-lasting.py) plays the four attacks on small instances with the true moduli.<sup>measured</sup>

| Rule | What happens without it |
|-|-|
| A toss gives new vectors $`\mathsf{A}_j`$ in each session. | Two samples on one $`\mathsf{A}_j`$ differ by the difference of their phases, so two passing sessions show sources of signs. |
| A party adds a fresh zero-share, under a new label, to its weighted share of $`\mathsf{ek}`$. | With more than $`T - \lvert C\rvert`$ honest signers their shares are dependent, so public sums of samples show sums of phases, and at 17 of 25 one session gives $`\mathsf{sk}`$. |
| An *early check* of five more rounds proves the summed phases short, as the party received them, before Multiply. | The coordinator shifts the sums so that product messages show bits of $`\mathsf{sk}`$, and at 17 signers at most 37 failed batches give it whole, with an even chance (nine readings a bit). |
| No response is formed on $`\mathsf{sk}`$ or its square. | Responses on $`\mathsf{sk}`$ carry masks that fit a fresh secret, and passing sessions average them away. Beside cheaters at all other places, [786,432 sessions](../code/calc/security/attacks-moulin-lasting-narrow-masks.py) gave all 16,384 entries of $`\mathsf{sk}`$, and $`2^{19}`$ all but one.<sup>measured</sup> |

Both checks write the message as $`\mathsf{Cx} - \mathsf{c}_x\mathsf{w} - \mathsf{e}_x`$, which means they answer only on $`\mathsf{w}`$, on the errors and on one fresh $`\mathsf{ck}`$ that both checks use. The lasting values, of width 13.2, get their masks from $`\mathsf{Chain}(14)`$. Each run contributes two hints of norm 32 on them. In $`2^{64}`$ runs these spend a precision of $`2 \cdot 2^{64} \cdot 32^2/(\varsigma^2 - 6.25) \lt 0.0514`$ when the masks have width $`\varsigma \gt 2^{39.642}`$. Adding key generation's share of at most 0.0061 to this, as in group 5, leaves $`\sigma_\times \gt 1.89`$ in Lemma 9M, and doubling the number of runs breaks its condition $`\sigma_0 \gt 3.2`$. On their shares, parties send the response for $`\mathsf{w}`$. The sum modulo $`\mathsf{p}_0`$ is tested against $`5 \cdot 2^{44}`$, that is, nine widths of a sum of 128 masks. The response for $`\mathsf{e}_x`$ is read from $`\mathsf{Cd}`$ under its gap. A batch takes seven more rounds. A folded final check, with cross terms like those of [LaBRADOR](https://eprint.iacr.org/2022/1341), sends a quarter of the first moves of $`\mathsf{Cd}`$ for another four rounds. Here the rows of the triangle face one hint of norm 2,048 in each run, with masks drawn from $`\mathsf{Chain}(16)`$. Nine widths of a sum of 128 such masks reach $`2^{51.9}`$, more than the room $`\mathsf{Q}_2/2\Theta' = 2^{47.1}`$. A gap smaller than $`\Theta'`$ is therefore needed for the folded check, somewhere between about $`2^{54}`$ and $`2^{64}`$. Its value is not chosen in this section.

**The argument.**<sup>sketch</sup>
1. *Shares.* Zero-shares make the padded shares of all honest parties but $`i_0`$ uniform. The share of $`i_0`$ is then the own part $`\mathsf{ek}_0`$ of the first honest party in key generation, plus a term that the reduction knows. This follows by interpolation, and by induction over resharings.
2. *Soundness.* The final check of key generation gives one short opening of the three fields. Two responses in a later check then equal $`\mathsf{ch}'`$ times this opening, first by a lemma on short kernels of $`\mathsf{c}_w`$ and then by the gap $`\Theta'`$. So later runs need no trapdoor, and the rest's total is read from step 1.
3. *Failed sessions.* Before the early check passes, $`i_0`$ has sent samples at new vectors, a commitment under a fresh $`\mathsf{ck}`$, a projection of its noise, and claims and first moves that are functions of these, of uniform values and of hints on $`\mathsf{w}`$ and the errors. No matrix of a hint reads a value of the other parties. After it the run is good, and Lemma 15M(C) applies with the $`\mathsf{yk}`$ of key generation.
4. *Hops.* Secrets leave in the order $`\mathsf{ck}`$ (in each run), then $`\mathsf{w}, \mathsf{rk}, \mathsf{wk}, \mathsf{uk}, \mathsf{tk}`$ (once), then $`\mathsf{sk}`$. One hop makes the samples of all sessions uniform, by writing challenge vectors at each toss.

**Conjecture.** With the open points below settled, this form has a bound of the shape of section 4, in which only the lattice term for $`\mathsf{ck}`$ keeps the factor $`Q_{\mathrm{run}}`$ and the term for $`\mathsf{sk}`$ takes the samples of all sessions.

**Limits.**
- One secret hides all sessions of a key and meets up to $`11{,}264 \cdot 2^{64} \approx 2^{77.5}`$ samples. This instance is not priced.
- No resharing renews $`\mathsf{sk}`$. Any $`T`$ old shares of one committee give it, and with recorded sessions the masks of those sessions.
- In this form the engine reads a stored value before the final check, so a failed session must not be opened. The [layer for identifiable abort](../ideas/test-hidden/moulin-unaided-identify.md) replays failed sessions and does not fit.
- Theorem M and its carry into Theorem 1 do not apply as stated. The simulator must hold shares of $`\mathsf{ek}`$, which the functionality does not redraw. The new zero-share must stay secret, where the main proof hands the engine's pads to the adversary. Step 4 programs $`G`$ at tosses, and a soft part reads up to $`2^{65}`$ normals, beyond the cap of Lemma 10.

## 10. What is not claimed

Section 10 of the engine's proof is valid here as well. Theorem M is stated for rank 64 and the caps of L1, under static corruption and against classical adversaries. Its carry into Theorem 1 keeps the rule that first committees and their corrupt sets are [named before the first read](moulin-unaided.md#1-model) under $`\texttt{crs}`$. [The static bound for late naming](late-key-generation.md#2-the-theorems) is stated for the ring only. On modules late names take the second bound of [Corollary 3 on quantum queries](adaptive-quantum-moulin-unaided.md#2-the-theorems), which keeps $`\mathsf{PRF}`$ a fixed function, takes the terms beside $`\mathsf{Chan}`$ from the adaptive proof at its counts, and is lifted by the next two files. [The file on lifts for blocks](block-sessions-lifts.md) lifts the [adaptive proof](adaptive-moulin-unaided.md), the [proof under copies and restarts](resets-moulin-unaided.md) and the quantum form to modules, on the standard key. [The file on key sets](moulin-key-sets.md#2-the-theorems) does the same for the low digits 1 to 3, for a group on one byte. The fields, checks and constants are fixed in sections 1 to 3, and the order of their bytes in [a further file](moulin-engine-modules-bytes.md#4-the-theorem). There is no Lean theorem and no crate for the form in this file. A [prototype](../code/prototypes/moulin-modules/README.md) runs it, and at 2 of 3 each of eleven planted lies brings its session to an end.<sup>[measured](../code/prototypes/moulin-modules/runs.txt)</sup>

## 11. What dropped rules give away

Table 7 counts 66 rows in five groups, and each row is one play: it succeeds with its rules dropped and fails when all rules are in force. A row that joins rules fails if even one of them is kept (29 runs). [A toy](../code/calc/variants/modules_inputs.py) plays these attacks with most tests of Tables A and B in place, for this file as well as for [the file on Glaze](glaze-modules.md#1-what-changes-in-the-protocol). It uses the actual degree, primes, gaps, cuts, widths, bounds and challenges. Its ranks are 4 and 2, and it has two pieces in a ciphertext, nine lists for 21, two or three parties and rounded normal draws. A stand-in program, a chain of three bits with one mask under one key, replaces the programs of Moulin and Glaze. Signing keys play no part, and key generation of Glaze is a two-step stand-in that omits reservation. In the toy the numbers of streams wrap early, above scaled caps, and hashes, tags and signatures are ideal. A reader works as in Definition 1M, with trapdoors at the corrupt indices, and sets lengths to $`\lvert S\rvert`$ instead of 128. For a false value the reader omits the test that the run is whole. *Halves* means the value $`\frac12(1 + Z^2 + \dots + Z^{254})`$, and its product with each challenge is short.

**Table 7. What dropped rules give away.**<sup>[computed](../code/calc/variants/modules_inputs.out)</sup>

| With the rule dropped | Rows | Rules, and the move where the name does not give it |
|-|-|-|
| the adversary knows the values that the toy's program leaves on shares, or that a pool takes; MAC keys are judged only where $`\mathsf{sk}`$ shows | 15 | matrices formed; a vector for each sample; places of $`\mathsf{hw}`$; an entry of $`2^{44}`$ in $`\mathsf{e}_1`$, which makes $`\mathsf{Ko}`$ show $`\mathsf{sk}`$, without E2 and width on rows, without E6 modulo $`\mathsf{Q}_2`$, in a row that no block holds, or under a mask fitted to an early toss 1; the own entries of $`\mathsf{Ua}`$, its first move and $`\mathsf{an}_{\mathsf{rk}}`$ together, where a ghost takes the party's place in all sums; a step once; $`n_a`$ with no test of the caps of L1 behind it, where two samples share a vector (256 of 768 values in the toy, and the keys of all 252 test rows on [the true layout](../code/calc/moulin/engine_wrap.py) of a batch of 252, with 1,270 ciphertexts); Glaze's caps and formed count (all values at 21 ciphertexts on 8 vectors); the count across a restart, beside a chosen source; one record for each $`g`$ together with the end of coins at a taking (section 11 of Glaze's specification), where beside a corrupt listed dealer and a chosen source known coins serve the generated key; coins from the own session, where Pool1 takes shares that the coordinator chose |
| a false value passes | 5 | E5 on claims; the sum of E7; tosses 2 and 3 wait; C2 on a commitment and its opening together |
| a run passes that is not read as good | 17 | C2 on a commitment, by a changed second part, and on $`\mathsf{Ua}`$, by a small shift, where the run is not whole and all values stay true; $`\mathsf{V}_j`$ by index; the seed; E2 on phases, rows and columns; E2 on $`\mathsf{sk}`$, by a wave at one root that one challenge in 160 leaves short at rank 4 and two signers (at rank 64 one in 12 at two signers and one in 8 at 128); E2 on $`\mathsf{sk}`$ with E5 on the digits; halves in $`\mathsf{sk}`$, $`\mathsf{wk}`$, $`\mathsf{e}_6`$ or $`\mathsf{e}_3`$ without E2 and width; weights for each list; claims 8 to 11 on the last list; E6 modulo $`\mathsf{Q}_1`$ and $`\mathsf{Q}_3`$ |
| a hidden value shows | 5 | names of matrices; names of draws; an entry of $`2^{44}`$ in $`\mathsf{e}_0`$ without E2 and width on columns, or in a column that no block holds; the pad on all of $`\mathsf{Ko}`$ with the count, beside a second honest party and a source that repeats, where three of the four entries of $`\mathsf{sk}`$ show |
| honest parties leave the premise | 24 | the stride of $`\mathsf{V}_i`$; C4 on all echoes, and on the last echo alone; C7, on a source that the judge sets to zero; the form from the committee, at a resharing, in a listed byte and beside its kinds; the size of $`S`$; for Glaze the form in the deal's stream (under a seed that repeats, which lies outside the model), in all entries, in the tag (two rows, one of them on a centred row together with the digest of the entry) and in the description (two rows), for life, from the key and with its constants; pid and gid; no list at $`N \gt T`$; $`N \le 128`$ (rows of $`\mathsf{V}`$ wrap at 9 parties in the toy, and at 513 with 16-bit numbers); names on coins; coins once; one record for each $`g`$ alone, where the deal of a corrupt listed dealer takes the place of a generated key |

The proofs read further rules, among them the places of $`\mathsf{nz}`$ and of $`\mathsf{pm}`$. Two pieces on one $`\mathsf{nz}`$ still differ by their residues, and Lemma 16 needs a coset for each slot. The rounding of $`\mathsf{pf}`$ hides the mask $`\mathsf{pm}`$, and Table 4 needs one for each piece. If C2 is dropped on the first move of $`\mathsf{Ua}`$ alone, a shift of that move by 1 [passes](../code/calc/variants/modules_inputs.py), and the run is good with all values true; under the test it is refused. If it is dropped on the nonce alone, two runs [pass on one sid](../code/calc/variants/modules_inputs.py), taken from the nonces of an earlier session, and their $`\mathsf{sk}`$ and the pad of $`\mathsf{Ko}`$ differ. If Glaze drops the formed count alone, the caps refuse a long count, and a count inside them gives a session of another length than the caller approved ([512 for 256 and 256 for 512 both pass](../code/calc/variants/modules_inputs.py)). Lemmas 4M, 6M, 12M and 15M read all of E1 to E7. The static proof hands the pad to the adversary.

## Earlier work

The relinearization of [Brakerski and Vaikuntanathan, 2011](https://eprint.iacr.org/2011/344) (section 1.1) uses one key for each product of two entries, and [Brakerski, Gentry and Vaikuntanathan, 2011](https://eprint.iacr.org/2011/277) (section 3.4) applied it to modules. Module keys with one ciphertext for each of the $`k(k+1)/2`$ products appear in [Chillotti et al., 2021](https://eprint.iacr.org/2021/729) (Theorem 1) and [ModHE](https://eprint.iacr.org/2023/895) (section 3), and the triangle is theirs. [Mukherjee and Sinha Roy, 2025](https://eprint.iacr.org/2025/1218) put forward a far shorter key, $`2k`$ seeded elements, under circular security (section 3). Because its products are noisy, Lemma N does not apply to it, and its use here is an open question. JointKey's two rounds have the structure of the relinearization key of [Mouchet et al., 2021](https://eprint.iacr.org/2020/304), who improve on [Asharov et al., 2012](../references.md#ajltvw12) (section 4.1). These generate keys for each product of two entries of a summed LWE secret, in two rounds and under the next key of a chain. In the second round each party multiplies in its own entry and adds a public encryption of zero. Here the rows of $`\mathsf{uk}`$ play the next key and the columns of $`\mathsf{tk}`$ are the coins of these encryptions, but their first halves $`\mathsf{Ka}`$ leave in round 1, and round 2 also opens the products under a mask. Threshold Raccoon ([del Pino et al., 2024](https://eprint.iacr.org/2024/184)) supplies the zero-shares on weighted Shamir shares.
