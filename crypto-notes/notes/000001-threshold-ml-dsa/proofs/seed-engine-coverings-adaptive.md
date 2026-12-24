# The engine on coverings under falls and quantum queries

In this file, the security proofs for Frazil, Serac and Yedoma on a covering are extended from static corruption and classical queries to adaptive corruption and quantum queries. [The engine on coverings](seed-engine-coverings.md) ("the static file") keeps seeds for a family of larger sets. On that engine, Frazil, Serac and Yedoma are threshold signers for the standard ML-DSA-65 verifier (unmodified FIPS 204), among $`N`$ holders with $`f`$ corrupt. The static file proves their security against static corruption and classical queries. The setting here lets a party be corrupted at any time and reveal its entire history, and it lets the adversary then make queries in superposition. In all three cases the bounds have the same form as on all seeds. Theorems 1 to 3 do not guess the corrupt set; such a guess would lose roughly 21 bits for 25 holders of whom 8 are corrupt. The loss for Frazil and Serac is a root of $`\binom{N}{f}`$, below 0.1 bit at this size, and Yedoma loses nothing (Table 1). These three theorems add no bytes or rounds. The streams in the theorems are drawn from Keccak. Theorem 4 is the only theorem that requires new rules: approval comes first, key generation carries no parts, and its form with the factor 1 erases the keys of pads. The specified design that uses these theorems is [Frazil on coverings](frazil-coverings-as-specified.md).

Notation follows the static file, [the engine under adaptive corruption](seed-engine-adaptive.md) ("the frame"), the files on adaptive corruption for [Serac](serac-adaptive.md), [Frazil](frazil-adaptive.md) and [Yedoma on slots](exact-on-slots-adaptive.md) ("Yedoma's file"), and, in section 6, [the lift](seed-engine-quantum.md). Below we state what changes.

The frame runs all parties on a dummy key and shifts a small number of sums. Its exact steps fix a view together with one seed that remains hidden. Since a covering always has such a seed, these steps carry over, in the readings of Lemma 3. New on a covering are the following.

- *Enclosed honest parties.* If one further party lies in every member that contains the corrupt set, the adversary knows everything that seeds give that party, its keys included. With 25 holders at degree ten, between 60 and 63% of the sets of eight enclose one or two parties, and an adaptive adversary picks which. On a second family for 17 signers, around 140 sets enclose a signer, most of them seven signers together. From that moment on, the games treat such a party as open. It continues to hold its pads, its noise and its approval.
- *Hashed parts of replies.* A party may see a part of a reply only through its hash. The static simulator reads such a part from the adversary's call. Here no batch is simulated, so honest calls and the tables supply everything a game needs, and no call is read.

*Words.* A party *falls* when it is corrupted adaptively.

## 1. Results

| | signer and forms | $`F`$ | loss beside the static bound |
|-|-|-|-|
| Theorem 1 | Frazil, on one family or on $`\mathcal{V}_S`$, in three rounds or two | an oracle, set | $`\binom{N}{f}^{1/256}`$ on key-only forgery |
| Theorem 2 | Serac, all three forms | an oracle, set | $`\binom{N}{f}^{1/\alpha}`$, for $`\alpha \le 1024`$ |
| Theorem 3 | Yedoma on one family | an oracle, set at pads and covers | none |
| Theorem 4 | the same, with approval first | an oracle or a PRF, never set | $`P`$ on the stock signer, and on other terms $`P`$ or 1 for an oracle and $`\binom{N}{f}`$ on most for a PRF; 1 for $`P`$ with erased keys, an oracle, no packed place that opens the signature or the public key, and falls between two acts that show store and memory only |
| Corollary 5 | all three, static | never set | none; no call under $`\mathsf{part}`$ is read |
| Theorem 6 | all three, quantum queries | as above | oracle terms of $`2^{-54.8}`$ static and $`2^{-49.3}`$ under falls for Yedoma at 8 of 25; within 0.1 bit of all seeds, at equal checks |

$`F`$ expands seeds and pair keys, $`\mathcal{V}_S`$ is a second family for a fixed signer set $`S`$, and $`P`$ is the frame's factor for carriers, $`N/(N - f)`$ if all send. All rows hold from real messages, for $`N \le 40`$, and with or without [unseen parts](seed-engine-coverings.md#3-parts-of-a-reply-that-some-parties-do-not-see), but for key generation in Theorem 4. Yedoma's sizes are those for $`f \le 12`$. The static file proves the forms of Frazil and Serac over ideal parts, and Corollary 5 joins them to real messages, with $`F`$ as an oracle. This corollary also proves Yedoma's form on one family.

**Table 1.** Bits lost beside $`\log_2n_{\mathsf{key}}`$, at the counts of the signers' files on falls, rounded up. A guess of the corrupt set ([Lemma G](adaptive-tools.md#3-guessing-the-set), part 3) weighs on all terms and comes beside the static loss, which the rows of Theorems 1 and 2 hold (0.71; 0.96 and 0.315; 0.377). The far end is an additive term for a nonce beyond the range of the test, here that of rows 3 and 2s, and Theorem 1 keeps it at $`2^{-94}`$. No byte and no round is added.<sup>[computed](../code/calc/variants/coverings_adaptive.py)</sup>

| $`N`$; $`f`$ | 25; 8 | 28; 9 | 32; 10 | 34; 11 |
|-|-|-|-|-|
| the guess | 20.8 | 23.5 | 26.7 | 28.9 |
| Frazil's far end under the guess, $`\log_2`$ | $`-73`$ | $`-70`$ | $`-67`$ | $`-65`$ |
| Theorem 1 at $`2^{-128}`$; $`2^{-192}`$ | 0.79; 1.04 | 0.80; 1.05 | 0.82; 1.07 | 0.82; 1.07 |
| Theorem 2 at $`2^{-128}`$; $`2^{-192}`$ | 0.334; 0.397 | 0.337; 0.399 | 0.340; 0.402 | 0.342; 0.405 |
| Theorem 3 | 0 | 0 | 0 | 0 |

The Keccak streams assumed by the theorems cost roughly ten times as much per byte as AES streams. With 25 holders a covering compensates for this. At degree ten, producing a signature with a proof under falls requires less work than producing one on all seeds with AES.

**Table 2.** Eight corrupt: kB sent; core-seconds with AES streams; core-seconds with Keccak streams at [0.45 GB/s](../code/calc/variants/unit_rates.py), on one lane. The theorems take Keccak. The AES figures count plain streams and need a further premise, an ideal cipher ([Yedoma](seed-engine-cipher.md#5-yedoma); [Serac](seed-engine-cipher.md#7-proofs-that-set-streams), with premises on reads and layouts; [Frazil](frazil-streams.md#6-adaptive-corruption) for its specified profiles). Plain AES streams void the quantum bounds at depth $`2^{64}`$. Whitened ones keep them for Yedoma and Serac, at [28 to 36% more work](../ideas/across/other-sets.md#streams-from-aes-256) on the crate's batches among 17 holders, and Frazil on coverings has [no quantum bound on AES](frazil-coverings-as-specified.md#8-limits). Four lanes, at the 0.8 GB/s of [the engine's crate](cores.md#6-what-it-costs), take off a third to two fifths. On all seeds any 17 sign, and on a covering one fixed set, on $`\mathcal{V}_S`$. Downloads are in Table 2 of the static file, and set-ups and rounds ahead in its Table 1 and section 5.<sup>[estimated from counts](../code/calc/variants/coverings_adaptive_work.py)</sup>

| | 25, all seeds | $`d = 9`$ | $`d = 10`$ | $`d = 11`$ | 21, all seeds |
|-|-|-|-|-|-|
| Frazil, 17 sign, 3.2 rounds | 22; 47; 264 | 26; 7.1; 37 | **32; 2.4; 10** | 45; 1.3; 4.3 | 33; 9.2; 48 |
| Serac, 17 sign, 7.8 rounds | 38; 45; 389 | 46; 6.4; 57 | 54; 2.0; 16 | 72; 1.0; 6.6 | 50; 7.2; 65 |
| Yedoma, all online, 23 rounds in the first column and else 35 | 46; 91; 740 | 56; 13; 105 | 73; 3.4; 28 | 110; 1.4; 11 | 72; 14; 123 |

For the same number of bytes, the alternative is a key with fewer holders on all their seeds, which the files on falls already cover. Compared with the last column of Table 2, degree ten wins a factor of roughly four. For Serac, 20 holders are closer in bytes (56 kB, 41 s), and there the factor is 2.6.<sup>[estimated](../code/calc/variants/coverings_adaptive_work.py)</sup> [Pingo under adaptive corruption](pingo-adaptive.md) sends 36 kB by count (37 in a run) in five rounds with spare commitments ready, on rung 3 (MLWE at other distributions or sizes), and only among its 17 signers. As implemented, its static form took [1.07 s](../benchmarks/designs/pingo.md#cpu-party-mean-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no) on cSHAKE in four lanes, whereas the bold cell would come to about 6.8 s.<sup>[estimated](../code/calc/variants/coverings_adaptive_work.py)</sup> Its form under falls, [implemented](../specs/pingo.md#late-binding-form-3) together with the rules for cloned or reset signers, took [1.11 s](../benchmarks/designs/pingo.md#cpu-party-mean-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late).

## 2. The frame on coverings

The game, the leak, $`C(\tau)`$, *honest*, *hidden*, *exposed* and *closes* are those of section 2 of the frame, on all set-ups of a key. So the seed of a member $`U`$ of any family is hidden at $`\tau`$ exactly if $`U \supseteq C(\tau)`$, and we then call $`U`$ hidden. Let $`\hat{d}`$ be the largest size of a member in use, $`d`$ or $`d'`$. Then $`M - f \gt \hat{d}`$. $`\kappa`$ counts the slots. *Member of* $`\mathcal{U}`$ means a good one in this section, and for Frazil all are good.

**Inputs.** This file adds no step to those of the frame. [Tables A to D of the static file](seed-engine-coverings.md#1-one-family) hold, with these further tests on a profile, which each holder and each user of a key makes as in Table A there.

| For | Field | Test |
|-|-|-|
| all theorems and Corollary 5 | $`N`$; signer and form | $`N \le 40`$; a form of the table in section 1, and $`f \le 12`$ for Yedoma |
| Theorems 1 to 4 and 6, and Corollary 5 for Frazil and Serac | form of long streams | Keccak, in the terms of each set-up of the key |
| Theorem 4 | approval; parts | rule (Y1), with rows A3 to A5 and A8 to A11 of the frame, with $`d`$ for $`f`$ in panels and sets of senders as in Table D of the static file, and on slots with the senders of Yedoma's file; they replace the rule of the static proof for a free $`O`$; **no parts in key generation** |
| Theorem 4, erased keys | fresh runs, chains, senders | rule (Y3), with row A6 and Table B of the frame; all of $`O`$ send Top, and **no place of $`\rho`$, $`\mathbf{t}`$, Top, Low, Band or Release is packed**; on slots (Y3) stays, and these two clauses are rule (Y4) of [the file on erased keys](exact-on-slots-erasure.md#2-results) with $`d + 1`$ senders |
| Theorems 1 and 6, and Corollary 5 for Frazil | options | none but (1) and (3); no late approval, lever, sealed or robust form or deposits; **the coins of the check are hashed;** row A13 of [Frazil's file](frazil-adaptive.md#1-results) holds, and under adaptive corruption its row A6, also for the origins in reports; late approval is [proved](frazil-coverings-as-specified.md#1-the-game-and-the-theorem) for the four specified profiles with all seeds ($`d = f`$), on classical queries and for wins on messages that are not signed late |
| Theorem 6 | sizes | a batch has at most $`\nu'`$ parts ($`2^{12}`$ for the printed figures), and meets the caps of (Q2) |

**Picks.** For each set $`W`$ of $`f`$ holders a fixed rule picks a member $`C^+ \supseteq W`$ of $`\mathcal{U}`$ and a member $`V^+ \supseteq W`$ of each $`\mathcal{V}_S`$. Let $`C^\circ`$ be $`V^+_S`$ for values in the signers' form of $`S`$, and $`C^+`$ for all others. Cells are sets $`W`$, and not members, since the noise and the anchors of covers count $`f`$.

**Apart and enclosed.** An honest holder $`l`$ is *apart* at $`\tau`$ on $`\mathcal{U}`$ if some hidden member omits it, and on $`\mathcal{V}_S`$ if some hidden $`V`$ has $`l \notin V_S`$. Else it is *enclosed* there. On $`\mathcal{V}_S`$, a member *leaves $`l`$ out* if $`l \notin V_S`$.

**Lemma 1 (enclosure).** (a) An enclosed holder stays enclosed until it falls. (b) A holder outside $`C^+`$, or a signer outside $`V^+_S`$, is honest and apart as long as $`C(\tau) \subseteq W`$. So one that is enclosed then lies in $`C^\circ`$. (c) If all members of $`\mathcal{U}`$ are good, the points of a holder that is enclosed on $`\mathcal{U}`$ read exposed seeds, replies and a dealer's points only. The same holds on $`\mathcal{V}_S`$ for its points in the signers' form. (d) If $`\mathcal{U}^+`$ separates, each honest $`v`$ is left out by a hidden member of $`\mathcal{U}^+`$.<sup>proof; counts [computed](../code/calc/variants/coverings_adaptive.py)</sup>

*Proof.* Hidden members only get fewer, and the picks are hidden while $`C(\tau) \subseteq W`$. A point of $`l`$ reads the members without $`l`$, or those with $`l \notin V_S`$, and none of these is hidden. For (d) pad $`C(\tau)`$ to $`f`$ holders without $`v`$. □

**Filled views.** A party in $`Z_i`$ holds $`h_i`$ and no reply of part $`i`$. *Fill* its view at time $`\tau`$ in the order of rounds. If a party has taken, while honest, replies that give $`h_i`$ under the label of this part, take these. Else take *defaults:* 0 at an input, and at a kept place its true reply on the rounds that are filled so far. A game that holds the tables computes both. Call a wire *plain* if it reads no input, directly or through kept places.

**Lemma 2 (parts).** Let no two honest calls of $`H'`$ on unequal inputs give one digest. (a) Honest parties with one digest hold points of its filled view. So the honest terms of a place sum to its true reply on this view, less the terms on the points of $`C(\tau)`$ there. (b) No default stands behind a digest that more than $`d`$ honest parties hold. This covers a complete Verdict, a bundle that has closed, a place with products that has closed, and each step after a pass. (c) Let Verdict be complete on a true view at some time. At each earlier closing on a prefix of this view, the filled view gives each plain wire the value and the points of the true one.<sup>proof; (a) and (c) [computed](../code/calc/variants/coverings_adaptive.py) on one part</sup>

*Proof.* (a) A party outside $`Z_i`$ has made the call itself, and the points of $`Z_i`$ do not read the part. (b) One of them lies outside each $`Z_i`$. The four cases have $`M - f`$, $`M - f - \kappa + 1`$, $`2d + 1 - f`$ and $`M - f`$ honest parties or more. (c) On a true view each kept place has its true reply, so by induction over rounds the defaults for plain wires are the replies. □

**Lemma 3 (the frame).** Lemmas 1 to 5 of the frame, Lemmas 1 and 2 and section 2 of Yedoma's file, and Lemmas 2 and 3 of Serac's file hold on coverings, with the same terms, in these readings. $`Q_h`$ also counts the calls under $`\mathsf{part}`$.
- (C1) A name is *covered* if it holds the salts of $`\hat{d} + 1`$ preparers, drawn as there for its list of set-ups. A name of attempts also leads to the move that it names.
- (C2) Views are filled. A call under chain or link can be lucky only if each $`h_i`$ behind it came from an earlier call, whose replies then stand in its view.
- (C3) An argument on a view up to a time $`\tau`$ takes one hidden member of each family for $`U`$. For a value known to a holder that is apart, it takes one that leaves this holder out.
- (C4) Lemma 4 of the frame fixes $`W \supseteq C_{\mathsf{v}}`$ and all entries but those of the picked seeds. At $`V^+`$ it also fixes the pieces of values that are known to members of $`V^+_S`$. Sources then have the distribution that [Theorem 2 of the static file](seed-engine-coverings.md#2-more-families-in-one-batch) gives them for these picks. The same holds with any hidden members in place of the picks, and $`C_{\mathsf{v}}`$ for $`W`$.
- (C5) A mark moves among the hidden members of the family of its value, and the last swap puts it at the pick.
- (C6) A game that has dropped the stops on calls of the adversary keeps those at two honest calls on unequal inputs with one digest, at a salt that an honest call holds before its owner draws it, and at equal salts. It keeps no stop at a digest that a later call gives, since a member of $`Z_i`$ may hash $`h_i`$ before an honest party has made the call for it.

The games $`\mathsf{G}_0`$ and $`\mathsf{G}[\mathsf{V}]`$ read no call of the adversary under $`\mathsf{part}`$, but in the stop at $`\mathsf{B}_1`$.<sup>proof</sup>

*Proof.* *Keys.* Lemma 1 there reads one set-up at a time. Each label names its set-up and its set or pair, so $`\varepsilon_{\mathsf{tab}}`$ stands.

*Hashed coins.* $`\hat{d} + 1`$ preparers hold all seeds, and a complete Verdict has $`M - f`$ senders that never fall. A name behind it, that of a move too, was passed by a party that never falls. Its test of Join held, so off $`\mathsf{A}`$ this name holds the salts of $`M - f`$ preparers that never fall. Off $`\mathsf{B}_1`$ a value $`h_i`$ that no earlier call gave is given by no later one. Then no party outside $`Z_i`$ reaches this digest, and no Verdict behind it is complete. For all other calls the replies stand before the call, which is all that Lemma 2 there asks.

*Tests.* *May pass*, $`\chi`$ and $`\mathsf{B}_2`$ are read at a complete Verdict, where Lemma 2 (b) gives the view. By (U1) an honest sender has tested its own list. A product of a blind and a tested wire has degree $`d + \hat{d} \lt M`$, or $`3d`$ with no fold. An opened coin closes on the view of a sender that never falls. This sender has hashed each $`h_i`$ into its chain, so off $`\mathsf{B}_1`$ the replies behind a Verdict that extends this view were fixed by calls before the closing.

*Covers.* A closing has $`M - f - \kappa + 1 \ge d + 1`$ senders that never fall, and $`M - f \ge d + \kappa \ge 2\kappa - 1`$. Anchors read $`f`$. The simulator reads $`\mathsf{P}`$ on closed views, by Lemma 2 (b), and else only the term of a sender that falls.

*Hidden pieces.* $`\phi_{C^+}`$ and $`\phi_{V^+}`$ vanish on $`W`$, $`\phi_{V^+_S}`$ vanishes on $`W \cap S`$, and a value known to a member of $`W`$ has no piece at a pick. So these entries enter no point, list or state of a party that falls. A signer in $`V^+_S`$ outside $`V^+`$ holds a picked seed, and it lies outside $`W`$. For this count fill with the replies at the end of the view, and with 0 for each default. Lemma 2 (a) holds for each value in place of a default. So by (L2) of the static file the view reads honest parties at a closing through the true reply on this filling, and the order of (W2) holds on any replies. By (U2) no coefficient, note, entry or fixed place reads a part. An owned tag key enters kept and loose places only, which are matched to their masks at $`C^+`$. The counts there then stand.

*Marks.* Pieces of one value have one distribution. A swap between two hidden members keeps the value, and it keeps the points of $`C(\tau)`$ and of enclosed holders in the forms of Lemma 1 (c). A hidden member is left after each fall. □

A designated place whose form reads plain wires only takes $`\tau_p`$ on the filled view. All places that the proofs below designate in a key generation are of this kind. All others follow a pass.

## 3. Frazil

In this section *there* is Frazil's file on falls. Protocol and forms are those of [section 4 of the static file](seed-engine-coverings.md#4-the-signers), with keys, noise and messages as there. Moves count as batches. A value known to a signer or garbler comes from $`\mathcal{U}`$ in the first form and from $`\mathcal{V}_S`$ in the second, and *apart* is read on this family.

**Theorem 1.** In both forms, in three rounds and in two, on each row, the bound of Theorem 1 there holds, with $`\binom{N}{f}^{1/\alpha}`$ as the factor for the cells. Margin and primes keep the $`n_0`$ of the static file.<sup>proof</sup>

*Proof.* Follow sections 2 and 3 there, on Lemma 3 above.

*Shut values.* Read $`l`$ *is apart now* for $`l`$ *is honest now* where a value comes from seeds: $`\xi_l`$, $`\xi'_g`$, $`\sigma_l^b`$, $`K_{g,p}`$ and $`\Delta_{g,p}`$. The values $`\beta_p`$, $`\Delta'`$ and $`k_g[j]`$ are shut only while $`g`$ is apart too. So a value also stops being shut when a fall encloses its owner, and the owner then delivers each body whose chain has no shut value left. A value $`\rho^b_{gl}`$ still needs $`g`$ and $`l`$ honest and $`\sigma_g^b`$ shut.

*Lemma 1 there.* For a time $`\tau`$ take any hidden member, and let $`C^\circ`$ be this member $`U`$, or $`V_S`$ for this member $`V`$. Keepers and garblers outnumber $`C^\circ`$. Two signer sets share a party outside it, by $`2T - M \gt d`$ or since $`S`$ is fixed. These parties have been honest and apart so far. Take them for the parties that never fall, and read its part (c) for $`l \notin C^\circ`$. So (c) holds for each $`l`$ that is apart, by a member that leaves it out. An enclosed party may be led to free items at will, and the proof reads none of its marks. Its key and chain value may both be open at a send, and it then sends its true point.

*Marks.* The values $`r`$, $`\hat{r}_0`$ and $`\gamma`$ are marked in their family, and the masks of key generation in $`\mathcal{U}`$. On one family a member enters the points of a response through $`\pmb\mu_U - c\mathbf{r}_U`$, so the move of $`\pmb\mu`$ is as there. A point that an enclosed signer has shown, on any challenge, reads neither member of a later swap, by (a) and (c) of Lemma 1 above. On $`\mathcal{V}_S`$ these points read the move of the key, and no mask of key generation, so $`\pmb\mu`$ stays. Lemma 2 there orders the pieces of one family.

*Lemma 3 there.* Streams are set when their keys stop being shut, also by an enclosure. All covers of a row show only if $`k_g[j]`$ shows for a garbler outside $`C^\circ`$. For the chance of $`\mathsf{B}`$ take a hidden member that leaves the owner out, by (C3), or for $`\rho^b_{gl}`$ one that leaves $`g`$ out. [Proposition 5 of the static file](seed-engine-coverings.md#4-the-signers) reads the main proof for this member.

*Steps 1 to 4.* A move is a sealed batch. In step 2 read the piece of $`\hat{r}_0`$ at a hidden member, and the parties outside its $`C^\circ`$ for those outside $`U`$. An enclosed signer still holds its pads, so a list closes only after it has sent or fallen, and $`M'`$ is then signed. Until then the coin is uniform by its piece at a hidden member. A list names one move, which each honest signer stored at its own pass.

*The last game* runs moves as they are, on the dummy key. In key generation it reads filled views, which have no input. It halts if a place has closed on a view whose filling holds a false reply, at the closing or when an honest party later takes the replies behind an $`h_i`$ of this view. A sender that never falls holds this chain, so nobody passes. By Lemma 2 (c) above the filling changes nothing on a view with a win.

*Step 5.* Pad $`C`$ to $`W`$, halt if a party outside $`W`$ falls, and let $`H`$ hold the members of a panel outside $`W`$, which number $`T_a - f`$ or more. Extend the view by the whole $`d_j`$, by the rounding coins outside $`W`$, and by all entries but those that (C4) leaves out, those of private seeds outside $`W`$ and those of $`\mathsf{Hash}`$ at inputs with a shut value of an owner outside $`C^\circ`$. Add the values for tables of garblers in $`C^\circ`$, which have labels of their own, and from a dealer the points of $`C^+`$ on the lane forms, which are uniform at degree $`d`$ by [Lemma L1](adaptive-tools.md#4-linear-shares-do-not-bind). Then all points of the response at $`C^\circ`$ are known, on each challenge, and with the values at the $`T - \lvert C^\circ\rvert`$ lanes they fix each $`Z_t`$. The reply of a move is matched to the piece of its mask at $`V^+`$, so it reads neither key. The centres of $`H`$ sum to $`\Delta\mathbf{x} + \mathbf{o}`$, where $`\mathbf{o}`$ reads points of $`W`$ and the rounding coins, since a panel outnumbers the degree. Items 1 to 4 then stand, with $`C^+`$ for the pieces of $`\mathbf{x}`$ and the pick of its family for each matched piece and for $`\pmb\mu`$. Step 6 adds $`\binom{N}{f}`$ cells. □

At a corruption the game first swaps. It then treats the corrupted party as there, and **sets each body, lock and cover whose key this corruption opens, from the points after the swap.**

## 4. Serac

In this section *there* is Serac's file on falls.

**Theorem 2.** For the three forms of the static file, the bound of Theorem 1 there holds, with $`\binom{N}{f}^{1/\alpha}`$ as the factor for the cells.<sup>proof</sup>

*Proof.* Lemma 1 there reads private seeds only. In Lemma 4 there each set of openers, $`S`$, the keepers and the holders of dithers have $`f + 1`$ members or more, and with runs each signer opens 768 places or more.

*Step 2.* In the second kind keys of keepers come from seeds. So stop at a call on a wrap or lock only if its owner is apart, on $`\mathcal{U}`$ or on $`\mathcal{V}_S`$, and price it by (C3). In the first kind these keys come from own keys, and the stop is as there. For a tag of an honest $`v`$ take the member of Lemma 1 (d) above for its keys and a hidden member of $`\mathcal{U}`$ for all masks. The keys enter matched places and sums toward $`v`$ only, as in the paragraph on tags of Theorem 2 of the static file. So they are uniform given the view. Join gives all honest signers one move, whose pass makes the moved key true, so a false value has a zero wire only by a lucky call.

*Step 4* takes a hidden member of $`\mathcal{U}`$, which is good, and of $`\mathcal{V}_S`$, and $`S \setminus C(\tau)`$ for $`H`$, since an enclosed signer keeps its noise. Dithers come from $`\mathcal{U}`$ in all forms, and one of their $`d + 1`$ holders lies outside this member. *The last game* reads filled views in key generation and halts as for Frazil.

*Step 5.* Take cells $`W`$ and $`H = S \setminus W`$, with $`h \ge h_0`$. Extend the view by all entries but those that (C4) leaves out, those of own keys outside $`W`$ and the noise of $`H`$, and by the $`\mathbf{u}_j^\circ`$ of $`H`$. In item 2, [Proposition 4 of the static file](seed-engine-coverings.md#4-the-signers) gives the items their distribution for the picks. Take a keeper $`i_0 \notin C^\circ`$, which is apart at all times, or in the first kind a signer outside $`W`$. Keys of keepers in $`C^\circ`$ are known. Each of their first three sums is a form on shown values under a blind that serves once, and the fourth lies behind the wrap of $`i_0`$. Items 3 and 4 read sums only, and $`T \gt d`$ makes the shares $`\mathbf{a}_j`$ and $`\mathbf{z}_j`$ sum as there. A dealer's points show only at $`W`$. □

## 5. Yedoma

We take one family, with the rules of the static file: a gate has a run of $`f + 1`$ leaders with no set, places of degree one have $`d + 1`$ senders or more, runs have no parts, and **each member that lacks a leader of the run gives a piece of one summand or more.** Disjoint families, cut as [the specification](../specs/yedoma.md) cuts them for $`f`$ leaders, meet this.

**Theorem 3.** Theorem 2 of the frame and Theorem 3 of Yedoma's file hold on one family, with the same bound.<sup>proof</sup>

*Proof.* For a good $`C^+`$, Lemma A1 of [the static proof](yedoma.md#3-the-batch) holds, since each dealer of a code outside $`C^+`$ has a piece there and their columns have full rank. With leaders that have a set, $`C^+`$ is this set or it lacks a leader. It lacks a leader of each run, so one summand has a piece there. Propositions 2 and 12 there read no more, and [Proposition 3 on slots](exact-on-slots.md#3-each-step-in-its-slot) reads values only. The argument for one chain of views counts parties that never fall. Now follow the seven steps on Lemma 3.
- *Step 2.* $`\rho`$ is fixed, and $`\mathbf{t}`$ reads public values and kept squares, which are plain. So $`\mathsf{V}`$ names the values of the true view, and on a win $`\tau_p`$ is that of this view, by Lemma 2 (c).
- *Step 3* counts $`M \le 40`$ replies, and $`40p^{-26} + 2^{-299} \lt 2^{-254}`$.
- *Step 5.* Let views also hold all entries of members that are not good. Call a summand *exposed* once no hidden good member gives a piece of it. This set grows, it holds the summands of fallen and enclosed leaders, and it never holds the whole run, since a pick lacks a leader. Each other summand has a piece at a hidden good member, so the premise of Lemma 5 there follows as in the frame.

Steps 4, 6 and 7 read values, closings and sets of $`f + 1`$ or more. □

**With no oracle set.** Take rule (Y1) of the frame, and **let key generation have no parts,** since a carrier may send its Verdict before any honest party has seen a part. This costs downloads once for a key.

**Theorem 4.** Theorems 3 and 4 of the frame and Theorem 4 of Yedoma's file hold on one family, where $`P`$ and $`\Lambda`$ are read over sets of $`f`$ holders, as there.<sup>proof; for erased keys on slots, [Corollary 4](exact-on-slots-erasure.md#2-results) of the file on erased keys</sup> *Proof.* A carrier in $`B`$ must never fall, and it may be enclosed, since it hides its shift under pads and covers. With erased keys the first honest sender adds the shift. It may fall or be enclosed, since the pad that hides the shift comes from a chain, which reads no seed of a member. In part (b) the cell of $`W`$ replaces $`F`$ under $`k_{C^+}`$, and $`\mathsf{V}`$ holds a summand with a piece at $`C^+`$. □

Erased keys give the factor 1, also on slots ([Corollary 4](exact-on-slots-erasure.md#2-results)). If all send, $`P = N/(N - f)`$ costs 0.56 bit among 25, at about 64 and 80 kB for $`d`$ = 9 and 10. The rows of Table 2 cost at most 5.6 and 3.8 bits. With Top, Low and Release packed and Band from all, $`\kappa`$ carriers cost 4.7 and 3.2 bits at about 54 and 71 kB. On nine slots masked fill has 2.5 bits at 46 kB.<sup>[computed](../code/calc/variants/coverings_adaptive.py), masked fill by [another script](../code/calc/variants/engine_adaptive_slots.py); bytes estimated from counts</sup>

**Corollary 5 (static corruption).** Let $`C`$ be fixed at the start. For Frazil and Serac the bounds of Theorems 1 and 2 hold with no factor for cells, and the forger sets no value of $`F`$ or of the expansion of private seeds. For Yedoma on one family [Theorem 10](yedoma.md#6-the-theorem) and [Theorem 5 on slots](exact-on-slots.md#4-the-theorem) hold with $`F`$ as a PRF and $`Q/2^{254}`$ as the last term. No reduction reads a call under $`\mathsf{part}`$, and the one for Yedoma neither sets nor reads $`H`$ or $`H'`$.<sup>proof</sup>

*Proof.* There is one cell, and marks lie at the picks from the start. Beside $`\mathsf{G}`$ and Frazil's $`\mathsf{Hash}`$, all that the last games set lies under keys that never show. So the reductions keep these entries in tables of their own, and they drop the stops that read calls of $`H'`$, by (C6). For Yedoma step 1 of Theorem 10 gives tables under honest pair keys, hidden keys of covers and $`k_{C^+}`$, at $`\varepsilon_{\mathsf{keys}}`$. All steps of the frame then take $`U = C^+`$, with no pool, and $`\mathsf{V}`$ holds a summand with a piece there. □

## 6. Quantum queries

Letters are those of the lift. *The ledger* is [the file on falls and quantum queries together](seed-engine-falls-quantum.md). For $`\nu'`$ parts in a batch put

```math
\mathsf{CC}(\varepsilon) = \Big(\sqrt{N_b(\varepsilon + s\delta)} + 2\sqrt{DQ(2s + \nu'^2N_b)\delta} + n\sqrt{(s + \nu'N_b)\delta}\Big)^2 .
```

Five readings change.
- (Q1) *Addresses.* A store holds the seeds of all set-ups of its list. An address is *full* if its parties include $`\hat{d} + 1`$ preparers, agree as there, and hold points of degree $`d`$ on each wire that key generation or a dealer gave. From a name we also go on to the move that it names.
- (Q2) *Parts in witnesses.* The label $`\mathsf{part}`$ joins the five labels of Lemma 2 there and the stop Clash. A point under chain names each $`h_i`$, and Lucky is read once honest calls give all that stands behind a call. Caps of $`w = 2^{26}`$ and $`\nu = 2^{16}`$ serve.
- (Q3) *Opened coins.* With parts, $`1.02N_b\varepsilon_{\mathsf{link}}`$ gives way to $`\mathsf{CC}(1.02\varepsilon_1) + \mathsf{CC}(1.02\varepsilon_2)`$, for the two parts $`\varepsilon_1 + \varepsilon_2 = \varepsilon_{\mathsf{link}}`$ that belong to $`\mathsf{o}_1`$ and $`\mathsf{o}_2`$.
- (Q4) *Keys.* $`N_k`$ and $`N_2`$ count the seeds of all set-ups. One run for pair keys serves the set-ups of a key, so in the lift $`a = 1 + 2R'`$ and $`m = 2R'`$, with $`R'`$ as under *Labels* there, and $`n_{ct} = R'N(N - 1)`$. In the ledger read $`2\sqrt{2R'}`$ for $`2\sqrt{2}`$ in $`x_2`$, and $`2R' + 1 + m`$ for $`3 + m`$ in $`e_2`$. Layer keys name the set-up of $`\mathcal{U}`$, so $`m_{\mathsf{lay}}`$ stays.
- (Q5) *Shut values.* A value from seeds is adopted only if its owner is apart, in a piece at a hidden member that leaves it out. A value opens when it stops being shut in the sense of sections 3 and 4. So a fall that encloses $`g`$ opens its values from seeds, the values for its tables and each $`\rho^b_{gl}`$. A fall that encloses $`l`$ alone opens no $`\rho^b_{gl}`$. Keys of Answer lie under an own key, and open at a closing or at the fall of their owner only. On one family $`m_L`$ reads $`d + 1`$ for $`f + 1`$.

**Theorem 6.** With these readings, Theorems 2 and 3 of the lift and the claims on forgery in Theorem 5 of Yedoma's file hold for Yedoma on one family, on Corollary 5 and Theorems 3 and 4, with set-ups from own runs on the list of the key and with labels as in Table 2 of Yedoma's file.<sup>proof</sup> Theorems 4, 5 and 6 of the ledger hold, under their premises (for Frazil one profile and rows A4, A6 to A8, A14 and A16 of its file on falls, with section 2 and (Q4) in place of its other rows, and the one on seeds of ML-KEM keys for erased keys), for Serac, Frazil and erased keys, on Theorems 2, 1 and 4.<sup>proof, on the ledger</sup> No solver reads a query under $`\mathsf{part}`$.

*Proof.* *Luck.* With no two equal heads the entries behind a point are unique, those under $`\mathsf{part}`$ among them, and they fix all replies. So the shares of lucky values stand. Behind a complete Verdict each part was hashed by an honest preparer, by Lemma 2 (b), and each name holds the salts of $`M - f \gt \hat{d}`$ preparers that never fall.

*Opened coins.* An honest sender of a coin may hold only $`h_i`$, and for a fixed table many replies give $`h_i`$. So the view does not fix the test, and we use the rule [Closed chain](quantum-lift.md#55-hash-chains) in $`\mathsf{G}_0`$, once for each coin. Hand over all tables but that under $`\mathsf{part}`$ as data. When $`\mathsf{o}_a`$ closes, for $`a`$ = 1 or 2, let the host call a private point, which holds the request, $`a`$, the values of all pieces under the name but those of $`\mathsf{o}_a`$, the weights $`\lambda`$ if $`a = 2`$, the carried and lasting values, the replies that honest parties have taken and each $`h_i`$ of this view that no honest call has given. It names these digests. The host takes the coin from the answer, which has 64 more bytes as its head, and sets one hidden piece to fit. This is exact, since only this closing has read the piece. A witness is this point with one entry for each digest that it names. With no two equal heads these entries fix the test, and by Lemma 3 of the lift a share of at most $`1.02\varepsilon_a`$ of the values is lucky. If Verdict is complete on an extension, honest calls have put all entries into the record.

*The rest.* Lemmas 1 to 3 count views, honest calls and tables, and whether a holder is apart follows from $`C(\tau)`$. So their other steps are free in the sense of the ledger. In (N1) there take the member of (C3). In its Lemma 4 an address is full with $`\hat{d} + 1`$ preparers, the set $`C_0`$ fixes the first mark by a rule, the family with scaled pieces has at most 5,200,300 members, as there, and addresses of under $`2^{37}`$ bits leave its unions as they are. □

If both coins have $`d + f + 1`$ senders, an honest sender sees each part, and (Q3) is idle. At $`Q = 2^{128}`$, $`D = 2^{64}`$, $`\nu' = 2^{12}`$ and the counts of the lift, (Q3) adds under $`2^{-150}`$ to its term and under $`2^{-120}`$ to a bound, and (Q2) adds $`2^{-100}`$ to $`\mathsf{luck}`$. (Q5) moves only Frazil in two rounds on one family: by up to 0.02 bit under falls, and with named inputs by 0.05 among 25 and 0.09 among 32 or 34.<sup>[computed](../code/calc/variants/coverings_adaptive.py)</sup>

With advantages put to zero and one run for pair keys, all oracle terms of Yedoma come to $`2^{-54.8}`$ in the static bound, and under falls to $`2^{-49.3}`$ at 8 of 25 and $`2^{-48.4}`$ at 11 of 34. The guess gives $`2^{-37.4}`$ and $`2^{-29.3}`$, and the latter lies above the $`2^{-33}`$ of the search among challenges. Where all send, Theorem 4 gives $`2^{-46}`$ to $`2^{-45}`$, and its part (b) lies above the search once ML-KEM and the PRF are priced. On these coverings the check folds. On nine slots it does not, and there Yedoma's file has $`2^{-56}`$ for the static bound and $`2^{-122}`$ for the classical terms, against $`2^{-54.8}`$ and $`2^{-120}`$ here. The seeds of $`2^{20}`$ more set-ups move no figure with advantages put to zero if all name one run for pair keys, but each brings a PRF term and its keys of covers, so the priced bound of part (b) rises by 15 to 16 bits, to $`2^{-17.2}`$ at 8 of 25. Under falls each doubling of these runs costs about a bit, as in limit 2 of the lift.<sup>[computed](../code/calc/variants/coverings_adaptive.py); priced figures, the search and the doubling estimated</sup>

## 7. Moves, dropped rules and limits

| Move | What happens |
|-|-|
| Corrupt a set that encloses two signers, and read their keys | Their bodies and points open. The points were known, or are among $`d`$ uniform points of a dealer, and their terms stay under pads. |
| Make enclosed signers free an answered attempt, and list it again | The new list meets the old one in a party outside $`C^\circ`$. |
| Enclose keepers or garblers while $`f`$ fall | One of $`d + 1`$, or of $`f + 1`$ on $`\mathcal{V}_S`$, stays apart. |
| Enclose a signer after it has sent a refused body | Its lock opens on a point of the same kind. |
| Enclose leaders of a gate after Low | Their summands come from the pool, and no good member holds the run. |
| Give one holder a false reply in key generation, corrupt it and finish | No place has closed on its view, so the game goes on. |
| Give all honest senders of $`\mathbf{t}`$ only the hash of a part | The sum is the same for all replies, and the game fills in the true ones. |
| Open a coin before an honest party has seen a part | The hash was called before, or no Verdict completes. |
| Corrupt an owner's neighbours to read its tag key | $`\mathcal{U}^+`$ separates, so a hidden member leaves the owner out. |

**Effects of dropping rules.** [The script](../code/calc/variants/coverings_adaptive.py) exhibits them on small cases. Marks that move can miss the real view in three cases: without a move of $`\pmb\mu`$, with the point of an enclosed signer from before the swap, or if a holder that may be apart answers again. If short pieces and noise are revealed, the last game can read the dummy key without a swap, and for a key dealt at degree $`f`$. On a second family it can do so with $`\pmb\mu`$ and the lanes on the first family. With eight holders on pairs and one fall, an attempt can be live twice if $`2T - M \gt d`$ is weakened to $`2T - M \gt f`$ only. A part filled with zeros instead of the true replies can miss the real view. In a toy with a coin modulo 251, a false tie almost always passes behind a one-byte hash. On disjoint families, a summand of a gate need not stay free even though its leader is apart.<sup>[computed](../code/calc/variants/coverings_adaptive.py)</sup>

**Limits.** The limits of the static file, the frame and the signers' files on adaptive corruption also apply here. In section 6, the limits of the lift and the ledger apply in addition. Additional limits follow, in decreasing order of importance.

1. *Enclosed parties.* An enclosed party keeps its pair keys, own key, owned values, noise and approval, but nothing else that comes from seeds. It is not counted as a good party under copies, and a fall of other parties can enclose it at any moment. Consequently, the higher degree of a covering adds no safety: a step that trusts a key from seeds needs $`d + 1`$ owners, or $`f + 1`$ on $`\mathcal{V}_S`$.
2. *One committee, $`f`$ falls in total.* Any $`f + 1`$ stores that lie in no member reveal all values, whenever they leak. After round 1 of a move of the key, even one that no one passes, any $`f + 1`$ signers of $`S`$ reveal it.
3. *The model.* Theorems 1 through 3 set oracles that share Keccak with the signing hash. The premises for AES streams are the ones stated under Table 2.
4. *No functionality.* Theorem 3 of the static file continues to read one oracle. The bounds on forgery are the only ones free of this.
5. *Families.* Plain coverings are [found](../code/calc/variants/coverings_larger.py) for 25, 28, 32 and 34 holders. Good members, families of owners and second families are built only for 25, and the rows for 28 to 34 assume them. On Keccak the rows for 34 holders need [3 to 17 core-minutes](../code/calc/variants/coverings_adaptive_work.py) per signature (198 to 1,040 s at 0.45 GB/s). [Frazil for large groups](frazil-large.md) needs less than a second on AES. A reduction scans the family at each fall.
6. *The strong form* is proved only for Yedoma, in Theorem 3 and Corollary 5.
7. *Not treated.* Yedoma on a second family, and [Nunatak on cores](cores-adaptive.md) on coverings.

**Lean and code.** No Lean development covers this file. Its theorems depend on the proofs above. Among the signers here, [Frazil on coverings](../specs/moulin-on-coverings.md) is the only one with code, and that code builds only the specified rows, [for 9 and for 25 holders](../code/frazil/README.md#coverings). [A further file](frazil-coverings-as-specified.md) transfers Theorem 1 and Frazil's part of Theorem 6 to its specification.

**Credit.** The frame, the lift and the signers' files cite the sources of their steps, and the static file cites those of coverings. [Benhamouda et al., 2021](../references.md#gprss) define security for seeds on coverings against a static adversary (section 3). An enclosed party resembles a passive corruption alongside active ones, like the mixed adversaries of [Fitzi, Hirt and Maurer, 1998](https://doi.org/10.1007/BFb0055724), except that it retains its pair keys. A coin drawn by an honest party after commitments by hashes is the commit-and-open setting of [Don, Fehr, Majenz and Schaffner, 2022](https://eprint.iacr.org/2021/280) (section 5). Elsewhere in this note, [Pingo's keys](pingo-adaptive-keys.md#2-the-lemma) bear falls on pieces of a covering.
