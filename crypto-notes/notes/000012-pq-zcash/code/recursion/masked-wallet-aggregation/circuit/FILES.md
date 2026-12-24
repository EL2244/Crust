# The files of the seal

All numbers are little-endian. A *word* has 16 bytes, and NONE is $2^{32}-1$. Lean reads the same files ([Im.opn and Im.chkSeal](../../../../lean/shared/recursive-ledger/TowerBytes/MaskedSealImage.lean)).

## Programs

Lane $l$ of site $m$ has the number $50m+2l$ for In and $50m+2l+1$ for Out. Hint $h$ lies in lanes $2(h \bmod 12)$ and $2(h \bmod 12)+1$ of site $c+\lfloor h/12\rfloor$, where $c$ is the number of calls.

A program starts with six 4-byte numbers: calls, hints, public words, bytes of a record, *info* and *emap*. In the slot program, info / 256 is the number of table constants. Nine arrays follow, each after its 8-byte count.

| Array | Bytes | Entry |
|-|-:|-|
| ops | 24 | type, $d$, $a$, $b$ (4 bytes each), $c$ (8) |
| wires | 56 | type (byte 0), hint kind (byte 2), then 4 bytes each: map, $k$, source, four lanes, and (start, count) in X, L and P |
| X | 4 | a wire |
| zero | 4 | a wire that must be 0 |
| L | 8 | a wire, and the number of its coefficient |
| P | 8 | two wires |
| constants | 16 | |
| maps | 16 | 128 entries a map: the images of the bits. Map 0 is the identity |
| lane constraints | 48 | six lanes $l_0,\ldots,l_5$, 8 unused bytes, a word: the low half is $l_0+l_1+l_4$ and the high half $l_2+l_3+l_5$ |

Wires of type 0 and 3 are views: the map applied to (lane 0 + lane 1) in the low half and (lane 2 + lane 3) in the high half, with NONE read as 0. Type 1 is a sum: constant $k$, plus its wires in X, its multiples in L and its products in P. Type 2 is public word $k$. Type 3 is a hint: the validator first writes to lanes 0 and 2 the map $k$ of the source wire (kind 0), of its inverse (kind 1), or of its coordinates (kind 2) in the basis whose element $j$ is entry $j \bmod 16$ of map emap times wire X[start + $\lfloor j/16\rfloor$].

| Op | Effect |
|-|-|
| 0 | lane $d$ := the $c \bmod 16$ bytes of the record at $a$, plus lane $b$ |
| 1 | lane $d$ := $c$ + lane $a$ + lane $b$ |
| 2 | call $d$ |
| 3 | if bit $c$ of lane $a$ is 1, swap lanes $d, d+2, d+4, d+6$ with $b, \ldots, b+6$ |
| 4 | refuse unless lane $a$ equals the 8 bytes at $b$ |
| 5 | lane $d$ := $c$ + the $\lfloor b/256\rfloor$ bits of lane $a$ from bit $b \bmod 64$ |

The slot program has no ops. It holds the wires, calls, hints and constraints of $P_V$, then those of $P_S$, then its own. The anchor is In lanes 8 to 11 of call 0, and the index is the last hint. Public words 0 to 8 are $\mathsf{d}$, item and the bound. The last $2^{14}$ constants are zero in the file: number $2j+l$ of them stands for $T_l(j)$.

## The schedule

Three 4-byte numbers: the number of the last stage (5), lg of the number of sites less 6 (5), and lg of the room for constraints (14). Then arrays of 4-byte numbers, each after its 4-byte count: the weighted wires in rising order, and five arrays for each stage $l=0,\ldots,5$: the sums to expand, in order; the factors $u$; where the products of each factor start in the next two arrays (one more entry than factors); the other factors $w$; the sums that the products belong to.

## The image

A head of 128 numbers of 8 bytes, and then 19 sections, each filled with zeros to a multiple of 64 bytes. The circuit digest covers the whole file.

| Number in the head | Value |
|-|-|
| 0 | the bytes "pq-image" |
| 3, 7, 10, 15, 44, 56, 108, 120 | 19, 1, 1, 2, 15, 2, 15, 1 |
| 8, 9 | network and branch |
| 12, 14 | formats; bits of an index (13) |
| 16 to 23, 50, 55; 80 to 87, 114, 119 | the shapes of V and of S |
| 24 to 42 | the lengths of the sections |

| Section | Contents |
|-|-|
| 0 | formats, 240 bytes each |
| 4, 5 | the slot program and its schedule |
| 6, 7; 17, 18 | the circuits that V and S prove, as written and expanded |
| 8, 10 | text; the verifier's source |
| 9 | advice, 240 bytes a format: five 8-byte numbers a level, $a, j, D, L, u$ or $A, 0, 0, 0, 0$ |
| 15, 16 | $P_S$ and $P_V$ |

A format is 60 numbers of 4 bytes: "seal", 1, the margin 4, slots, bits of $p'$ less 5, levels, 130, positions, network and branch (8 bytes each), and eight numbers a level, as in [formats.py](../formats.py): $R$ (less 7 at level 0), $N/2^{\nu-4}$, $t$, $\mathsf{g}'$, $\mathsf{g}$, samples, $r_0+1$ at the last level, and 15 at level 0. Here $\nu$ is that of the level.

## Lists, records and seals

A list file holds $n_c$ and the number of tail entries (4 bytes each), and then entries of 32 bytes: $\mathsf{d}_0$, item$_0$, $\mathsf{d}_1$, and so on, and the tail. The tree of kind 6 covers the entries only, filled with zeros to a multiple of 96 bytes. A records file holds for each group the record of V ($\mathsf{d}$, anchor, proof) and the record of S (item, proof). A seal file holds the salt and the proof.
