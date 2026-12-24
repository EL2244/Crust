# Freshet: bytes

Formats, hash calls and sizes for [the steps of Freshet](freshet.md) are set out below, in the notation defined there. The code sits in [code/freshet](../code/freshet/README.md). One view at 4, 10, 25 and 100 parties is fixed by [the vectors](../code/freshet/vectors/views.txt).

## 1. Conventions

- Parties are numbered 1 to $`N`$, with $`4 \le N \le 128`$, and a number takes one byte. The integers u16, u32 and u64 are big-endian.
- An element of $`\mathbb{F}`$ takes 26 bytes, as in the [quorum lock](quorum-lock.md#parameters-and-encodings), and a reader refuses any other string. A polynomial in $`Y`$ is its $`f + 1`$ coefficients, lowest first.
- A ring element mod $`q`$ takes 736 bytes, at 23 bits per coefficient with the low end first. A reader of a vote refuses a value of $`q`$ or more.
- A *share* of five ring elements $`x_0, \dots, x_4`$ has $`g = \lceil 5/\nu \rceil`$ ring elements. Slot $`s`$ is the point $`q - 1 - s`$, for $`s = 0, \dots, \nu - 1`$. Element $`k`$ of the shares interpolates to $`x_{k\nu + s}`$ at slot $`s`$, coefficient by coefficient. Votes do not read slots past $`x_4`$, and the check of spares reads them as zero.

| $`f`$ | $`\nu`$ | $`g`$ | most views $`L`$ of a key | bits of a body | last weight of $`\mathbf{x}'`$ in a nonce lot |
|-|-|-|-|-|-|
| 1 | 2 | 3 | 1,024 | 13 | 160 |
| 2, 3 | 3 | 2 | 1,024 | 13 | 160 |
| 4 to 8 | 5 | 1 | 1,024 | 13 | 160 |
| 9 to 12 | 5 | 1 | 1,024 | 14 | 160 |
| 13 to 21 | 5 | 1 | 512 | 14 | 119 |
| 22 to 42 | 5 | 1 | 256 | 14 | 89 |

Lots are drawn by [Nilas's sampler](nilas.md). A key lot has the weights (1, 7) and (1, 3). A nonce lot has (1, 7, 49, 346, 519) and (1, 7, 49, $`w`$), with $`w`$ from the last column.

## 2. What identity keys sign

Identity keys are keys of ML-DSA-65. Party $`i`$ signs the *frame*, u32($`i - 1`$) and a *body*, under the empty context. The frame names the application and has 61 bytes. Since a retirement names no list, each list of members needs a frame of its own. Under a frame shared by two lists, a corrupt second list could record the first list's $`\mathit{tab}`$ and draw an honest retirement, which costs one epoch on lists: with equal frames, $`f`$ corrupt keys and one drawn signature retire the session at $`N`$ = 4, 10 and 25, and with a frame for each list they do not ([test](../code/experiments/attacks-varve-freshet/tests/stores_lists.rs), [outcome](../code/experiments/attacks-varve-freshet/outcomes/freshet-other-retirement.txt)). Keys differ. On a chain of [lists](simplex-lists.md) the frame is the prefix (13) and the domain of the term (48), so these strings are statements of a vote key.

| Kind | Body after the kind byte |
|-|-|
| 12, notarize vote in a locked view | $`\mathit{tab}`$ (64), $`\mathit{chk}_i`$ (32), $`M`$ |
| 13, vouch | the digest of the members (64), $`\mathit{tab}`$ (64), terms |
| 14, retirement | $`\mathit{tab}`$ (64) |
| 15, join | the digest of a join (64) |

A *list* is u16($`N`$), a bitmap of $`\lceil N/8 \rceil`$ bytes in which party $`i`$ is bit $`(i-1) \bmod 8`$ of byte $`\lfloor (i-1)/8 \rfloor`$, and one signature for each set bit, in rising order. Spare bits are zero.

## 3. Objects

| Object | Bytes |
|-|-|
| message $`M`$ | u64(view), length of the note (1), the note of the terms, then bytes of the application |
| terms | length of the note (1), note, u64(first view $`v_0`$), u32(views $`L'`$), u16(span), $`\lceil L'/\text{span} \rceil`$ public keys (1,952 each) |
| entry | u32(number of the nonce), u16($`a + 512b`$), $`\mathsf{w1Encode}(\mathbf{w}_1)`$ (768) |
| table | digest of the plan (64), terms, the $`T`$ parties of the base, one entry for each view |
| card | $`\mathit{tab}`$ (64), terms, a list of vouches |
| holding | party (1), $`\mathit{tab}`$ (64), seed (32), a share of $`\mathbf{s}_1`$ for each key, one record for each view; stored with $`G(\texttt{stored})`$ of these after them, which each load tests |
| record | the rows of $`\Phi_0, \Phi_1, \Phi_2, \Psi`$, then their columns as $`T`$ values each at the base, then the share of $`\mathbf{y}`$ |
| notarize vote | $`\mathit{chk}_i`$ (32), spice (16), row, $`N`$ tags (10 each), and the signature beside them |
| finalize vote | check (24), spice (16), row, $`N`$ tags (10 each), the share under its pad |
| notarization | $`\mathit{tab}`$ (64), $`\varphi`$, a list of $`T`$ signatures |
| finalization | salt (48), signature (3,309) |

Key $`k`$ serves the views $`v_0 + k \cdot \text{span}`$ to $`v_0 + (k+1) \cdot \text{span} - 1`$. The shift is $`\mathbf{y}^+ = (X^a, X^b, 0, 0, 0)`$ with $`a \lt 512`$ and $`b \lt 16`$. The number $`2^{32} - 1`$ marks a view with no nonce, and the rest of its entry is not read. The *spice* is the voter's own salt for its tags.

A reader refuses

- terms with an empty note, with no view, with a span of 0 or above $`L`$, with more than 16 keys, or with $`v_0 + L' \ge 2^{64}`$;
- a table whose base does not rise within 1 to $`N`$, whose numbers of nonces do not rise, in which the nonce of the view at place $`p`$ has a number $`n`$ with $`\lfloor n/\text{span} \rfloor \ne \lfloor p/\text{span} \rfloor`$, or with a shift of 8,192 or more;
- a card or a retirement with $`f`$ signatures or fewer, and any object of another length.

The note names the chain and the epoch. Voters and verifiers refuse a message that does not repeat it.

## 4. Hash calls

$`G`$ is cSHAKE256 with an empty function name and the customization string `freshet/` followed by the label. Its input is the listed parts, joined in this order. The lock byte is 0 for $`\Phi`$ and 1 for $`\Psi`$. To read values mod $`q`$, take 3 bytes as a number with the low end first, clear its top bit, and keep it if it is below $`q`$.

| Label | Input | Output |
|-|-|-|
| `table` | $`N`$, table | $`\mathit{tab}`$, 64 bytes |
| `digest` | $`\mathit{tab}`$, $`M`$ | $`\mathit{dig}`$, 64 bytes |
| `multipliers` | $`\mathit{dig}`$ | 18 values: $`\alpha_1`$, then $`\alpha_2`$ |
| `spice` | seed of $`i`$, lock byte, $`\mathit{dig}`$ | 16 bytes |
| `tag` | $`\mathit{dig}`$, lock byte, spice of $`i`$, $`i`$, $`j`$, the value at $`(j, i)`$ | 10 bytes |
| `check` | $`\mathit{dig}`$, $`i`$, $`\Phi(0, i)`$ | $`\mathit{chk}_i`$, 32 bytes |
| `key` | $`\mathit{dig}`$, $`i`$, $`\Psi(0, i)`$ | the check of the finalize vote, 24 bytes |
| `salt` | $`\mathit{dig}`$, $`\varphi`$ | 48 bytes |
| `pad` | $`\mathit{dig}`$, $`i`$, $`\Psi(0, i)`$ | $`256g`$ values |
| `members` | $`N`$, the identity keys, frame | 64 bytes |
| `stored` | a holding | its check, 32 bytes |
| `rho` | the domain of the deployment (32), which is drawn once and not by the adversary | the seed of $`\mathbf{A}`$, 32 bytes |

The key of a view signs $`\mathit{salt} \Vert M`$ under the empty context, so $`\mu = H(\mathit{tr} \Vert 0 \Vert 0 \Vert \mathit{salt} \Vert M)`$. A verifier calls ML-DSA.Verify on these bytes. A receiver draws its mixing weights from secret coins of its own and the shares that it holds. A false share passes one mix with chance $`1/q`$, so a receiver mixes once more if a polynomial met $`T`$ points and gave no signature. Its guesses may follow a plan that ends. Besides $`T`$ true shares, $`W`$ holds $`t = \lvert W \rvert - T`$ others. Split $`W`$ at random into $`\lfloor (t-1)/(g'-1) \rfloor`$ groups whose sizes differ by one at most, where $`g' \ge 2`$ points are to be erased. One group holds $`g'`$ of the others, so the choices within groups suffice. On top of a first try without the least trusted points, this takes at most 715, 1,210 and 2,100 decodings at $`N`$ = 13, 25 and 100, and 3,876 at worst ($`N = 19`$).<sup>[computed](../code/calc/variants/freshet_walk.py)</sup>

## 5. Sizes

Sizes are in bytes.<sup>[computed](../code/calc/variants/freshet.py)</sup>

| $`N`$ | 4 | 10 | 25 | 37 | 64 | 100 |
|-|-|-|-|-|-|-|
| notarize vote with its signature | 3,449 | 3,561 | 3,841 | 4,065 | 4,569 | 5,241 |
| finalize vote | 2,340 | 1,716 | 1,260 | 1,484 | 1,988 | 2,660 |
| notarization | 10,046 | 23,335 | 56,557 | 83,134 | 142,933 | 222,666 |
| finalization | 3,357 | 3,357 | 3,357 | 3,357 | 3,357 | 3,357 |
| record and entry of a view | 3,502 | 3,390 | 4,214 | 5,462 | 8,270 | 12,014 |

## 6. The preparation

The rounds, flags, verdicts, lives, seals and echoes are those of [range keys](range-keys.md#3-key-generation-nine-rounds-ahead-of-need). A seal signs under the context `freshet/deal`. *Packed* values take 23 bits each in one run. A seed, an opening of a key lot and a master have 17 values, which take 51 bytes in a hash. The *shape* is the terms with no key, u16($`\mathit{xy}`$), u16($`\mathit{xs}`$) and the number of the attempt (1), with 48 and 15 spares by default. For $`\kappa`$ keys a dealer has $`\kappa(1 + \mathit{xs})`$ key lots, of which key $`k`$ owns those from $`k(1 + \mathit{xs})`$ on, and then $`\mathit{ny} + \mathit{xy}`$ nonce lots, with $`\mathit{ny} = \lceil L'(f+1)/N \rceil`$.

A dealer shares two rows. The *low row* has degree $`f`$ and its values at 0: the seeds of all lots, the openings of the key lots, the master, 36 values for each view ($`\Phi_0, \Phi_1, \Phi_2, \Psi`$) and 16 masks. The *high row* has degree $`e`$ and its values at the slots: $`256g`$ values for each lot and 10 masks. The $`f`$ parties that follow the dealer read both rows from one stream, low row first. A test reads a row in chunks, of 128 values in the low row and of one lot in the high row. Each repeat reads one weight $`\beta`$ for each place in a chunk and then one weight $`\alpha`$ for each chunk, and the weights of the low row come first.

| Object | Bytes |
|-|-|
| header | $`G(\texttt{digests})`$, $`G(\texttt{back})`$, $`N`$ values $`G(\texttt{parcel})`$ (64 each), $`N`$ roots (48 each), then packed: 16 scores at 0 and at each follower, 10 scores at each slot and at each follower |
| front | header, seal, the digests of the key lots (64 each) |
| back | the bodies of all lots, then the listed opening of each nonce lot (48 each) |
| parcel | ciphertext (1,568), then the packed points less the stream, unless the receiver follows the dealer |
| column | packed: 36 values for each view, plus the pad; then $`G(\texttt{stamp})`$ (32) |
| showing, for one dealer | the leaves of all lots (48 each), then salt (32) and points ($`736g`$) of each spare |

Absent parties have zeros for digest and root. The dealer has zeros for its digest, and a root under the sieve that its coins give.

| Round | Request | Reply |
|-|-|-|
| 1, 2, 3 | as in range keys | life; keys and the signature on a join; front, back and parcels |
| 4 | front and parcel of each dealer | $`N`$ verdicts, then seed (64) and parcel of each complaint |
| 5 | salt (32), $`T`$ or more dealers | $`N`$ tags |
| 6 | $`N`$ tags | packed: for each dealer the seeds of its spares and the openings of its spare key lots, then two sums for each; one column for each other party outside the base |
| show | dealers, rising | one showing for each |
| 7 | one sum for each key (4,416), $`f + 1`$ makers, the passing dealers | $`N`$ tags |
| 8 | $`N`$ tags | packed: the openings of the kept key lots, by key and then by maker, and the masters of the passing dealers |
| 9 | these openings (51 each), one entry for each view | the signature on the vouch |

With $`p`$ passing dealers there are $`\min(L', \lfloor p \cdot \mathit{ny}/(f+1) \rfloor)`$ nonces, laid out as in range keys, numbered from 0, and a party refuses a number at or above this count, other than the mark of a view with no nonce. It takes the digest of the plan, the base and the keys from its own state. A host that sends parcels directly fetches a missing one through the coordinator, who leaves out a dealer that does not supply it.

| Label | Input | Output |
|-|-|-|
| `once` | seed (64), lasting, digest of the members, party | seed of the one-time key; on $`\mathit{tab}`$ in place of the digest, the seed of the holding |
| `kem`, `ek`, `join`, `header`, `digests`, `plan`, `spot` | as in range keys | as in range keys |
| `session` | $`\rho`$, digest of the members, $`N`$ lives, shape | $`\mathit{sid}`$ |
| `dealer` | seed, lasting, $`\mathit{sid}`$, $`G(\texttt{request})`$ on the request of round 3 (64) | 32 bytes for each party and 32 for the seal, then values: seeds, master, rows at 0, masks at 0, masks at each slot |
| `draw` | $`\mathit{sid}`$, dealer, u16(lot), seed of the lot | the draws of $`\mathbf{x}`$ and $`\mathbf{x}'`$, 48 bytes (opening of a nonce lot), 17 values (opening of a key lot) |
| `commit`; `cover` | $`\mathit{sid}`$, dealer, u16(lot), opening | digest (64) and pad mod $`q`$; 64 unused bytes and pad mod $`2^{b_w}`$. Both pads are read as in [Nilas](nilas.md#1-conventions), not by the rule of section 4 |
| `listed` | $`\mathit{sid}`$, dealer, u16(lot), master | 48 bytes, added to the opening bit by bit |
| `stream`; `link`, `sieve` | $`\mathit{sid}`$, dealer, receiver, secret (32) | values; a key (32). The *link* and the *sieve* are $`\mathit{sid}`$, dealer, receiver and their key. The dealer erases the sieves of others in round 3 |
| `echo`; `stamp` | link, digest; link, the packed column | tag (32) |
| `grain`; `column` | sieve, u16(lot); link | the salt of a leaf (32); values |
| `leaf`; `root` | $`\mathit{sid}`$, dealer, receiver, salt and points of a lot; all leaves | 48 bytes |
| `back`; `parcel` | back; $`G(\texttt{ek})`$ of the key used and the parcel | digest (64) |
| `weights` | $`\mathit{sid}`$, dealer, the header before its scores | values |
| `deal` | $`\mathit{sid}`$, the request of round 5, the digests of the headers | digest (64) |
| `spares` | deal, dealer | $`\kappa`$ values, of which $`u_k \bmod (1 + \mathit{xs})`$ picks the kept lot of key $`k`$, then the values of the shuffle |
| `spins` | plan, u32(nonce) | $`f + 1`$ exponents, two bytes each with the low end first, mod 512 |

On a channel, [chain-locked](../commonware/locked/src/prepare) runs a session in the epoch before the one that it serves. Try $`k \le f`$ for epoch $`E`$ has member $`(E + k) \bmod N`$ as its coordinator, counted from 0. A member joins a try on its coordinator's invitation, which it keeps if it comes early, no earlier than $`k`$ times a set patience after it last entered the epoch before (a restart begins this wait again), and then leaves the try before. It also leaves a try one patience after it has joined, since a member that is left out hears nothing more. While its process lives, a member joins no try for $`E`$ whose number is at or below that of a try that it has begun. After a restart it can join a try again. On new seeds this is one more session. If the source repeats its seeds across the restart, the new process can be a copy in the same session, and the member then counts among the $`f`$ ([proof](../proofs/freshet-resets.md#2-the-theorem)). A mark of epoch and try that is stored before the join and never set back would bar this; the code keeps none. In the code, a step that is under way when the member leaves a try runs to its end and keeps its secrets until then, and a halt is done only after the member's step. After a halt or the start of a new try, nothing of it is sent or stored. The patience ends only the member's own part: the coordinator's part goes on, a check, echo or signature that is under way still leaves, and a session that is being written stays, with no vouch.

Members that enter the epoch or restart late can make all tries end with no card: from a delay equal to the time by which the patience exceeds a try (9.4 s); with silent members, from about two thirds of it (6.3 s); and with cheaters that answer the invitation and then fall silent, from two waits on, whatever the patience (0.8 s). These times are at $`N = 7`$, for a patience of 10 s and a wait of 0.3 s ([test](../commonware/attacks/tests/freshet_tries.rs), [outcome](../commonware/attacks/outcomes/freshet.txt)). An invitation is sent once, so with $`f`$ silent members that lead the other tries, one restart within a try has the same effect at any delay: no card comes after pauses of 0, 0.1 and 5 s ([test](../commonware/attacks/tests/freshet_tries.rs), [outcome](../commonware/attacks/outcomes/freshet.txt)).

A message has the first 8 bytes of the domain of the term, u64($`E`$), $`k`$, its kind, the member that it is about, u32(length) and u32(place), and up to 32 KiB of data. Pieces leave at a set pace and may arrive in any order. The place of a piece is its offset in bytes, a multiple of 32 KiB. Each kind has a greatest length and counts once for a sender. Kinds 12 and 27 count once for each member that they are about, and only if their receiver has named this member to the sender in kind 19 or 11. Other kinds have 0 in this byte. The head and the bodies of kinds 4, 11 and 19 name members by their places in the committee, counted from 0. The requests of rounds 5, show and 7 keep the numbers of parties.

| Kind | Message |
|-|-|
| 0, 1, 2 | the requests of rounds 1 (the empty invitation), 2 and 3 |
| 3 | the list: $`N`$ values $`G(\texttt{front})`$ of 48 bytes, zeros for a front not taken; the reply names the dealers lacking |
| 4 | the dealers whose parcels the receiver may still expect; the reply is that of round 4 |
| 5 to 10 | the requests of rounds 5, 6, show, 7, 8 and 9 |
| 11, 12 | fetch (the receivers, rising, $`f`$ at most); relay (front and parcel of the dealer that it is about) |
| 16 + $`k`$ | the reply to kind $`k`$; for 11 one parcel, about its receiver |
| 32 to 35 | front and parcel, column, card, signature of a retirement |

- A dealer first tests its own seal as its receivers do, and a failure counts as a fault in signing. A dealer sends front and parcel to each receiver, and then front and back to the coordinator, who lists a digest of each front that it took. A receiver reads only fronts on this list, so that all read one header; otherwise a second front names honest parties ([outcome](../code/experiments/attacks-varve-freshet/outcomes/freshet-slip-on-fronts.txt)).
- Receivers report what they lack. The coordinator fetches these parcels, tests them and hands them on, and leaves out a dealer that does not supply one. It drops reports that name more than $`f`$ dealers or come from a member with no flag, and leaves out dealers that more than $`f`$ receivers miss.
- A reply counts only after its request. After $`T`$ replies the coordinator waits until all requests can have left, then half as long again and two set waits at least, for the members heard since the round before. In round 4 it adds the passage of $`f`$ parcels for each reply that is missing, since complaints carry parcels, and it drops a reply that is longer than $`N`$ verdicts and $`f`$ complaints with whole parcels. The wait must exceed a member's longest step and the spread of the times at which honest members enter the epoch, and the patience a whole try plus one and a half times this spread. While its process lives, the coordinator counts in a later try no dealer that it has named in the term. If a false opening of a kept key lot ends a try, the coordinator names one such dealer, and also the senders of false shares and the dealers with false lists that round 8 shows.
- A member writes table and holding to disk before it vouches, as u32(length of the table), table, stored holding and 48 bytes $`G(\texttt{file})`$ of these, and keeps two sessions for an epoch. A file is named u64(epoch) and the 64 bytes of $`\mathit{tab}`$. Their partition holds nothing else. Until it restarts, it joins no try once it has a card with $`T`$ vouches on the terms of its own shape. It erases those that the chain did not record, and the recorded one after its epoch. At a start, before it votes, it erases each file that fails a check of its load other than the comparison that follows. It compares the number of the party that a holding names with its own, which is its place plus one, when it enters the epoch. A node *enters* an epoch each time it starts the engine of this epoch, also after a restart. A whole file of another member gives no locked vote, and it is erased when the member's own would be. Whole files are erased by their names alone. While a member keeps the store of its chain, no file of its own names an epoch after the next one, so each time it enters an epoch it also erases each file that names an epoch after the next one, such as a file from another chain with as many members.
- The coordinator sends the table to all, so the member that hosts it sends 3.5 times as much as another member at $`N = 25`$ ([measured](../benchmarks/designs/freshet.md#t17-n25-f8-views1024-parcels-direct): 23.8 kB a view on top of 9.4). Cheaters can draw up to $`2f^2`$ parcels through it, and can make it wait out each round with nobody named. A try then grows by the passage of about $`6f^2`$ parcels ([measured](../commonware/attacks/outcomes/freshet.txt): 21 at $`N = 7`$ and 50 at $`N = 10`$, with $`2f^2`$ relayed and no showing drawn) and of up to $`f(N + T)`$ showings of spares ([proof](../proofs/freshet-spares.md#5-costs-and-limits)) at the set pace, and by two waits in each round. The coordinator may hold up to $`4f^2`$ parcels or $`2fN`$ showings ([costs](../proofs/freshet-spares.md#5-costs-and-limits)). The patience must be set for a try under attack, and an epoch, which counts heights, must last $`f + 1`$ patiences at the fastest pace of blocks and $`f + 3`$ heights more; otherwise cheaters can keep the chain on lists: there is no card at a patience of twice a calm try, and no session for an epoch of 2.7 patiences at $`f = 2`$ ([tries](../commonware/attacks/tests/freshet_tries.rs), [chain](../commonware/attacks/tests/freshet_chain.rs), [outcome](../commonware/attacks/outcomes/freshet.txt)). These heights leave room for $`f`$ blocks of cheaters, a retirement, the card and the last block. Cheaters who keep honest blocks out until a retirement can lead again before the card is recorded, which takes $`f`$ heights more each time.

## 7. On a chain of terms

This section places the steps on [lists](simplex-lists.md) and [terms](simplex-terms.md), over the published Commonware crates with no patch. Code: [commonware/locked](../commonware/locked/README.md). Member $`i`$ of a committee is party $`i + 1`$. The note is $`\mathsf{dom}`$ and u64(epoch), the first view is 1, the span is the smaller of $`L`$ and the chain's number of views, the attempt in the shape is the number of the try, and $`M`$ ends with u64(parent view) and the digest of the header.

| Object | Form byte, then |
|-|-|
| vote | 0, a signature; 1, a signature and the rest of a notarize vote; 2, a finalize vote. Zeros fill it to 5,756 bytes, and travel as their number in two bytes. |
| certificate | 0, a list; 1, a list, then $`\varphi`$ and zeros (a reader refuses other filler) in 3,309 bytes; 2, a finalization |
| record at the head of a payload | 0, nothing; 1, a card with $`T`$ vouches; 2, a list of $`f + 1`$ retirements |

**Records.** In each epoch the members of the term prepare a session for the next one. A block may record a card for the next epoch if no ancestor in its epoch has, or retire the running session once. The last block of an epoch records nothing, and a turn drops the card, so the first epoch of a term runs on lists. A turn that is final erases both sessions, and each other file beside them. A node with no live vote key erases all its sessions when it enters an epoch. A node erases them too when it marks its chain store as dead, before it asks for the turn, and again at each start on this store. The loaded holding is dropped from memory at these erasures and once the last block of its epoch is final, and the member then casts no further notarize or finalize vote in a covered view of this epoch, except the vote of a row or share being formed at that moment, which is finished first and may still be signed. A node that stops keeps them on disk until it next enters an epoch. A term has no session if it has under 4 or over 128 members or two equal vote keys, or if the chain's number of views is under $`4N`$ or over $`16L`$ for its $`N`$. Terms allow a copied vote key, so one corrupt member that posts a copy of an honest key would leave a whole term on lists (0 signed views in place of 34: [test](../commonware/attacks/tests/freshet_chain.rs), [outcome](../commonware/attacks/variants/freshet-equal-keys.out)). So the chain takes [the rule on distinct keys](proved-lists.md#2-what-validators-add) as [an option with no labels](simplex-terms.md#1-parameters), and a node refuses to start without it. Each node tests that the addresses of genesis differ, and the rule keeps those of each later committee apart. It costs one more signature on each post (3,309 bytes), and it allows [a search on addresses](proved-lists.md#6-limits): about $`2^{64}/m`$ hash calls meet one of $`m`$ honest addresses, which keeps one posted key out of the next committee, so that the old key is carried. A block may record the card of any try. A node stores what the records say before it acknowledges a block, one block at a time, so it knows the card of an epoch before it enters it. A node that starts on an empty chain store, or on the block that opens its term, takes no stored record, since a term opens with none. Tables and holdings lie beside the vote key, out of backups.

**Locked blocks.** A block is *locked* if a session serves its epoch, it is not the last block, and neither it nor an ancestor retires the session. A node learns this when it tests the block, and a block that it has not tested is not locked. This fits the last block, on which validators vote again with no test, and whose list serves newcomers and clients of lists.

**Votes.** In a view that the terms cover:

1. Notarize with a row if the block is locked, the view has a nonce and the node holds the recorded table with a holding of its own. Else cast a plain vote. The row is computed twice, and a difference counts as a fault in signing, since a signed check on a false value can give a second salt.
2. Finalize with a share if the node holds the table with a holding of its own and has formed or checked a notarization of form 1 on this proposal in this process. Else cast a plain vote. The share is computed twice, each time from the notarization's bytes, and a difference or a panic counts as a fault in signing. A row or share that does not leave is wiped.
3. Block the sender of a vote whose form, length, encoding or signature fails. A false row or share only moves its sender back in the order of trials.
4. Accept a list on any subject, form 1 as a notarization under the recorded $`\mathit{tab}`$, and form 2 as a finalization under the recorded keys.

Simplex writes each vote to its journal before it leaves, which keeps the rule of one vote for each view. A node that loses the store of the chain erases its vote key, and a node with no live key sends no row and no share. The store must be kept or lost whole: with the journal alone set back, one second vote, with $`f`$ corrupt members, can reveal the key. On the chain crates a step back by one view gives a forgery at $`N = 4`$ ([test](../commonware/attacks/tests/freshet_chain.rs), [outcome](../commonware/attacks/outcomes/freshet.txt)). On the core, with a model of the node's record, one restart with the record lost gives two finalizations and a forgery at $`N`$ = 4, 7, 10, 13, 16 and 25, and none with the record kept; at $`N`$ = 5 and 6 it takes $`N - 3f`$ restarts ([test](../code/experiments/attacks-varve-freshet/tests/stores_records.rs), [outcome](../code/experiments/attacks-varve-freshet/outcomes/freshet-second-vote.txt)). The loss of a part of the journal is not seen ([limits of terms](simplex-terms.md#8-limits)). A journal that is gone is seen, since the keys note an epoch before the first vote in it, and the node then erases its vote key. Without the note of the epoch, a journal that is gone in view 1 gives two signed blocks and a forgery ([outcome](../commonware/attacks/variants/freshet-late-note.out)).

**Retirement.** A member signs one when it enters an epoch for whose table it has no holding of its own. It also signs if, among $`N`$ covered views in a row, up to one in which it voted a set time ago, more than $`f`$ got its nullify vote and no finalization, or $`f + \min(f + 1, \max(4, \lceil f/2 \rceil))`$ got no finalization. The first two views of the epoch and the newest two do not count. A view whose finalization the member took before any vote of its own stands in this row as if it had voted then. A view in which it did not vote counts as no failure. It tests this when it votes, on each row whose time has come since its last vote. It sends the signature to all members as kind 35 of section 6, with the running epoch and try 0 in the head, and sends it again after each set wait until a final block retires the session, the epoch ends, the node marks its chain store as dead, a fault in signing is found or the process stops.

**The interface.** The certificate traits ask that each vote can be judged alone and that a quorum of verified votes assembles. Here the scheme's check of one vote passes a plain vote, or a notarize vote with a row, on form, length and signature alone, and its check of a batch reports no notarize or finalize vote of a covered view as verified. It holds them, and when they give a certificate, a wrapper under the certificate channel hands it to the engine as a message from the node itself, which also marks the node as active in its own engine. The relay stands under this wrapper, so such a certificate leaves through the engine alone, after the node's own vote is in the journal. The published engine allows this, as [its test](../commonware/locked/tests/simplex.rs) shows; its written contract does not promise it. The [relay](certificate-relay.md) cuts form 0 as a list, form 1 as a list with $`\varphi`$ as one more part, and form 2 as one part. A signed finalization is one part, so with false announcers a pull can take [up to (<i>f</i> + 1)/2 timeouts of the relay](../proofs/relay-delivery.md#5-cases): 1.9 s at $`N = 100`$ on links of 20 ms, and 3.5 s when the cheaters also take the turns of the relay ([test](../commonware/attacks/tests/freshet_pull.rs), [outcome](../commonware/attacks/outcomes/freshet.txt)).

**Clients.** A client that holds the committee reads the card of an epoch with $`f + 1`$ vouches, and then one header, its view, its parent view and one finalization for each block. It tests that note and header name the domain of its own term, and that the note names the epoch of the header's height, and refuses a signature on a last block.

**Seeds.** A locked notarization holds no field of [Varve](varve.md) and a locked finalization no seed, and no rule here joins the two designs in one view.

**What finality rests on.** A locked block is final on ML-DSA-65's MLWE and SelfTargetMSIS instances with random oracles, on unforgeable vote keys, and on ML-KEM-1024 and ML-DSA-87 in the preparation, for at most $`f`$ corrupt members of a term in all, [picked as the run goes](../proofs/freshet-adaptive.md#1-the-game-and-the-theorem), with the erasures of the preparation and seeds that no later state of their source gives. A list needs only unforgeability and a hash that resists collisions. Two [trusted](../proofs/simplex-lists.md#2-what-is-assumed-of-a-term) headers of a chain of terms then fork with at most this chance plus that of lists, where a member that is read, or casts two conflicting votes in a view in whatever forms, counts among the $`f`$ ([Proposition 2](../proofs/freshet-adaptive.md#5-a-chain-of-terms)). This is for Simplex with one view for each leader and a full test of each block before the notarize vote, as in [the lists' model](../proofs/simplex-lists.md#1-the-model) and as [chain-epochs](../commonware/epochs) runs it. The lists' theorems for stable leaders, early votes, the handoff and the deferred wrapper are not carried to Freshet.

The keys of an epoch are recovered from $`N - 2f`$ vote keys ($`f + 1`$ at $`N = 3f + 1`$), with or without states (measured on the crate, with no state: [test](../code/experiments/attacks-varve-freshet/tests/freshet_vote_keys.rs)); from $`f + 2`$ read holdings and no view, up to $`N = 12`$, where $`f + 1`$ leave no full margin, and from $`N = 9`$ some sets of $`f + 1`$ are estimated to give a key that has served its views; or from $`f`$ corrupt members and one read of an honest member's memory from round 1 to round 8 of the preparation ([limits](../proofs/freshet.md#6-limits-and-attacks)).

From $`N = 13`$ on, $`f + 2`$ holdings do not give the key if all makers are honest (rounding gets 26 to 120 of 256 places right at $`N`$ = 13 to 37), and $`f + 3`$ holdings do. $`f + 2`$ holdings also give the key if $`f`$ of them are cheaters that made the key with one honest dealer, or after public signatures (512 at $`N = 13`$, 960 at $`N = 25`$). The thief picks the parties that it reads ([tests](../code/experiments/attacks-varve-freshet/tests/reads_disks.rs), [signatures](../code/experiments/attacks-varve-freshet/tests/reads_signatures.rs); outcomes: [holdings](../code/experiments/attacks-varve-freshet/outcomes/freshet-read-holdings.txt), [makers](../code/experiments/attacks-varve-freshet/outcomes/freshet-read-holdings-makers.txt), [13](../code/experiments/attacks-varve-freshet/outcomes/freshet-signatures-13.txt), [25](../code/experiments/attacks-varve-freshet/outcomes/freshet-signatures-25.txt)).

At $`N`$ = 4, 7 and 13, a read of memory after any one of rounds 1 to 7 gives a forgery and all nonces. The read takes the one-time key after rounds 1 and 2, the KEM seeds after rounds 2 and 3, and the points after rounds 3 to 7. A read after round 1 needs a corrupt coordinator, which takes the thief's dealing and passes $`f + 1`$ dealers alone, so that half of the views have a nonce; the later reads open all dealings. With no read, only the $`f`$ dealings of the corrupt members open, and they give nothing. After round 8 the seeds and points of degree $`f`$ are gone, and a read is that of a holding ([test](../code/experiments/attacks-varve-freshet/tests/reads_memory.rs), [outcome](../code/experiments/attacks-varve-freshet/outcomes/freshet-read-in-rounds.txt)).

With one read of an honest holding, $`f`$ corrupt members know all salts and pads, so $`\nu - 1`$ honest finalize votes give a signature, and $`\nu - 2 = 3`$ at five slots (from $`N = 13`$ on). The chain can then fork ([test](../code/experiments/attacks-varve-freshet/tests/reads_disks.rs), [outcome](../code/experiments/attacks-varve-freshet/outcomes/freshet-one-read.txt)).

Vote keys of $`f + 1`$ members vouch for any key until they are erased, where a list needs $`T`$. At $`N`$ = 4, 5, 10 and 25, $`f + 1`$ keys make a card for a key of the thief and $`f`$ keys do not; a reader that asks for $`T`$ vouches refuses the card ([test](../code/experiments/attacks-varve-freshet/tests/stores_lists.rs), [outcome](../code/experiments/attacks-varve-freshet/outcomes/freshet-vouch-keys.txt)).

This form has no evidence of double votes with rows or shares, though the engine can still report such a pair before it checks it. The scheme counts as not attributable, so Commonware's optional wrapper for reports drops all pairs, including those of plain votes.

A session can be retired by one restart beside $`f`$ members that send calls to retire and nothing else ([measured](../commonware/attacks/outcomes/freshet.txt): 4 of 6 runs at $`N = 4`$ and 3 of 6 at $`N = 7`$, and none of 12 with no restart), and by cheaters who make a later view final before the votes of a far member arrive, as [played](../commonware/attacks/tests/freshet_chain.rs) at $`N = 7`$ ([outcome](../commonware/attacks/outcomes/freshet.txt)). A corrupt coordinator can cost an epoch its session, and the chain then waits once for a retirement: the session was retired by block 17 at $`N = 4`$ and by block 20 at $`N = 7`$ ([test](../commonware/attacks/tests/freshet_chain.rs), [outcome](../commonware/attacks/outcomes/freshet.txt)).
