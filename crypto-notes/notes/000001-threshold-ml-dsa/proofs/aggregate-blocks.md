# Moraine on the blocks of SHA-512

The Moraine proofs treat SHA-512 as a uniform function of whole inputs. Here it is modelled as it is built, a chain of compressions, and only its block cipher, or only its compression function, is idealised, against classical attackers. Without precomputation one birthday term is added, $`1.5 Q^2 2^{-512}`$ for $`Q`$ calls (Theorem B2). Every attacker on blocks gives rise to an attacker on whole inputs in the sense of Definition 1. By this reduction, the theorems that section 3 names hold on blocks, with this term added once and with lists named by pointers. In the forms of Corollaries 7.4 to 7.6, counted offline work of $`Q_0`$ calls adds the same term, evaluated at $`Q_0 + Q`$ calls, and a table of the offline calls (Corollary B3). When the attacker holds $`m`$ bits of advice, the whole, half and registered flat forms lose a factor $`2^{m/J}`$, for a $`J \ge 1`$ of our choice, and a few terms, all confined to extraction (Theorem B7). For two layers, on registered keys, the advice must be computed off the matrices. With drawn salts, the loss for two layers is the same (Theorem B8). With hashed salts, and for an ideal compression function only, all terms are multiplied by 1.971, two terms in $`m`$ appear, the inner game widens and the entropy of keys is read on 56 bytes (Theorem B11).

This file uses the notation of the proofs on [flat and two-layer Moraine](aggregate.md) and on [precomputation](aggregate-precomputation.md), and section 1 records which of their results hold on blocks. A number without a point (Lemma 8) refers to a result of the first, a number with a point (Lemma 3.1) to one of the second, and the results of this file are marked with the letter B.

## 1. Results

| Precomputation | Forms | What the blocks cost | Ideal object | Where |
|-|-|-|-|-|
| none | all flat and two-layer forms | $`1.5 Q^2 2^{-512}`$, and lists named by pointers | cipher | Theorem B2 |
| counted work | the forms of Corollaries 7.4 to 7.6 | $`1.5 (Q_0 + Q)^2 2^{-512}`$, lists named by pointers, and a table of the offline calls | cipher | Corollary B3 |
| advice, or counted work | flat: whole, half, registered | a factor and terms on extraction alone | cipher | Theorem B7 |
| advice off the matrices | two layers, drawn salts | the same | cipher | Theorem B8 |
| advice off the matrices | two layers, hashed salts | a factor 1.971 on all terms, and a wider inner game | compression function | Theorem B11 |

Each result for the cipher holds for a uniform compression function too, which has no inverse calls.

## 2. Model and framing

$`E`$ is a uniform cipher with keys of 1,024 bits and blocks of 512 bits. A *cell* is a pair $`(h, b)`$ of a *start* and a block, and its *value* is $`E_b(h) \boxplus h`$, with addition word by word. A forward call reads the cell that it names. An inverse call on $`(b, c)`$ returns $`h = E_b^{-1}(c)`$ and reads $`(h, b)`$. A *framed input* is a string `B0 || head || body` of [the framing](../specs/moraine-two-layer.md#3-hash-functions), padded as SHA-512 pads it and cut into at most 15,618 blocks of 16 words, the most that registration or a check hashes in the built forms.<sup>[computed](../code/calc/aggregate/block-terms.py)</sup> Its *chain* runs from the constant $`\mathsf{iv}`$, each cell starts at the value of the one before, and the last value is the answer.

*Definition 1 on blocks* computes $`H_{\mathrm{out}}`$, $`H_{\mathrm{mat}}`$ and $`H_{\mathrm{salt}}`$ in this way and lets $`\mathcal{A}`$ call $`E`$ and its inverse. A run makes at most $`Q`$ such calls, those of registration, of the check and of the constant set-up for unregistered keys among them. So a call is one compression, which is what [a trial of a nonce](../specs/aggregate-proof-system.md#3-the-outer-hash) costs, and $`\varepsilon_{\mathrm{ext}} = Q\kappa + Q^2 2^{-\lambda_{\mathrm{dig}} - 1}`$. Any other use of SHA-512, such as a pre-hash, is a sequence of the attacker's own calls. On whole inputs each oracle returns 64 bytes, of which a call may read fewer.

**Lemma B1** (framing).<sup>proof</sup> No padded framed input begins another.

*Proof.* The first block holds the label, the label says how to read the head, and the head fixes the length of the body. Every padded input has a second block, which begins with the head. So two inputs of which one begins the other have one length. $`\square`$

A value of 8 words stands *at offset* $`i`$ of a block if it begins at word $`i`$. For $`i \ge 9`$ it is *cut*: its last $`i - 8`$ words begin the next block. Table B1 is read from the specifications.

| Value | Call that reads it | Block | Offset |
|-|-|-|-|
| $`tr`$ of a key | name; hashed salt | any after the first | 1 or 9 |
| name | $`\mathit{kd}`$; rows and nodes of tree 0 | first | 8 |
| name | identifier (registered flat) | second | 2 |
| $`\mathit{kd}`$ | $`\mathsf{st}`$, whole forms at category 1 | second | 1 |
| $`\mathit{kd}`$; name | $`\mathsf{st}`$, category 3; registered | second or later | $`(3 + B) \bmod 16`$, for a bitmap of $`B`$ words |
| salt, 7 words | identifier (two layers) | second | words 9 to 15 |
| $`\mathsf{id}`$ | $`\mathsf{st}`$ (two layers) | second | 1 |
| $`\mathsf{st}`$ | trees and rounds | first | 8 |

**Table B1.** Where each value is read again. The fifth row is cut when $`B`$ is 6 to 12 modulo 16, first at 321 to 768 keys, and at 449 to 640 keys no block holds more than 320 bits of it.<sup>[computed](../code/calc/aggregate/block-terms.py)</sup>

## 3. No advice, and counted work

**Theorem B2.**<sup>proof</sup> For each classical $`\mathcal{A}`$ on blocks there is an attacker $`\mathcal{A}'`$ on whole inputs with $`\mathsf{Adv}(\mathcal{A}) \le \mathsf{Adv}(\mathcal{A}') + 1.5 Q^2 2^{-512}`$, or $`Q^2 2^{-512}`$ for a uniform compression function. In its run all parties call at most $`Q`$ distinct inputs. $`\mathcal{A}'`$ answers a call of $`\mathcal{A}`$ with one lookup in each of two tables and at most one call of an oracle, whose input it reads by pointers.

*Proof.* A simulator $`\mathsf{S}`$ keeps the triples $`(b, h, c)`$ with $`c = E_b(h)`$ that it has set, and a table of *rooted* values, each with a pointer to the cell that gave it and with the label, head and count of blocks of its path. At first only $`\mathsf{iv}`$ is rooted. A call on a stored triple gets the stored answer. At a new forward call $`(h, b)`$ with $`h`$ rooted, append $`b`$ to the path of $`h`$. If this gives a whole framed input $`x`$, then $`\mathsf{S}`$ calls the oracle of its label and sets $`c = H(x) \boxminus h`$. In all other cases $`c`$ is uniform, and if the path is a proper start of a framed input the value becomes rooted, where a first pointer stays. By Lemma B1 these cases exclude each other. A new inverse call gets a uniform $`h`$. The $`i`$-th new call is *bad* if its $`c`$ or $`h`$ is taken under $`b`$, if a value that becomes rooted is rooted already or is the start of a stored triple, or if an inverse call returns a rooted value.

In a middle game $`\mathsf{S}`$ answers $`\mathcal{A}`$, and set-up, registration and check hash by chains through $`\mathsf{S}`$. With no bad call so far, a rooted value has one path, each cell that starts at it was set later and forward, and so each whole input reaches its oracle once. The answer to each new call is then uniform given all that came before. A lazily drawn cipher also takes a uniform string and keeps it unless it is taken, so the middle game and the game on blocks agree until a bad call. A forward call is bad with chance at most $`((i - 1) + i + (i - 1)) 2^{-512}`$ and an inverse call with at most $`(2i - 1) 2^{-512}`$. The sum of $`3i - 2`$ is under $`1.5 Q^2`$. For a function nothing is taken, and $`2i - 1`$ sums to $`Q^2`$.

$`\mathcal{A}'`$ runs $`\mathcal{A}`$ beside $`\mathsf{S}`$. It passes the chains of the set-up through $`\mathsf{S}`$ first, and those of a registration when $`\mathsf{Register}`$ returns, before it hands the output on. It needs only the list and a drawn salt for this, and signing calls no oracle. It gives up if a chain that it passes meets a stored cell off its path, which the pass shows and which takes a bad call. Until a bad call each chain from $`\mathsf{iv}`$ on a framed input ends in the oracle's value, so registration and check get from the oracles what they get from chains in the middle game, and the verdicts agree. Each input that reaches an oracle ends in a cell of its own, and so costs at least one compression. $`\square`$

$`\mathcal{A}'`$ is an attacker in Definition 1 as it stands. So [Theorems 1 to 4](aggregate.md#1-results), the second forms of Theorems 2 and 3, and the theorems for [the half-aggregate](aggregate-flat-forms.md#3-the-half-aggregate-with-a-digest) and [the registered flat form](aggregate-callers.md#4-the-registered-flat-form) hold on blocks with this term, once, and with $`Q`$ for their count of calls, $`Q_h`$ or $`n`$. Lemma 8 counts new inputs, and the blocks of one output count as one call, which only lowers the count. A reduction programs the oracles on whole inputs, and $`\mathsf{S}`$ writes each such value into the last cell of its chain. Without precomputation the term of Theorem B2 reaches one half at $`2^{255}`$ calls, far above all levels of [section 9](aggregate.md#9-concrete-security) of the main proof.

*Long inputs.* One call of $`\mathcal{A}`$ can complete an input of thousands of blocks. Drawing the oracles lazily, a reduction names an input by its last cell and reads a path in full only when it extracts. It also passes the check's chains, and $`\mathsf{W}_u`$ requires that no pass gives up, so that each honest input is fixed by the last cell. Under a hashed salt, we let a player of Definition 6 or 5.1 submit blocks one at a time, each pointing to the block before it, and name a list by a pointer to its last block. The list is fixed before its salt even so, and none of the wins changes. Otherwise $`\mathcal{Z}_u`$ would write some 8,000 blocks for each salt on the longest lists. [The file on costs](aggregate-costs.md#2-a-reduction-at-most-doubles-the-attacker) counts the gates of these reductions for the whole and registered flat forms and for two layers on registered keys. The Lean bounds on byte strings ([two layers](../lean/ties/Refine/Aggregate/Main.lean), [flat](../lean/ties/Refine/Flat/Main.lean)) take $`\mathcal{A}'`$ at $`n = Q`$ with its inputs written out.

Theorem B2 is the indifferentiability of prefix-free Merkle-Damgård ([Coron et al., 2005](https://www.iacr.org/archive/crypto2005/36210424/36210424.pdf), Theorems 2 and 6), applied to a game whose honest calls are public, as is done in [Dodis, Ristenpart and Shrimpton, 2009](https://eprint.iacr.org/2009/177), Theorems 7.1 and 7.2. For the cipher, [Luo et al., 2009](https://eprint.iacr.org/2009/265) (section 4) show that the simulator of Coron et al. fails at an inverse call on the last block of an input that only the oracle has seen, and mend it by a search among chains. Here $`\mathsf{S}`$ has passed each chain whose answer $`\mathcal{A}`$ is shown, so an inverse call needs no such search.

**Corollary B3** (counted work).<sup>proof</sup> Let an offline stage make $`Q_0`$ calls. [Corollaries 7.4, 7.5 and 7.6](aggregate-precomputation.md#counted-work), with the second form of Theorem 3 as after Corollary 7.5, hold on blocks for counted work, with $`1.5 (Q_0 + Q)^2 2^{-512}`$ added, with the inner games as stated there and lists named by pointers from the first stage on, and with reductions that keep the $`Q_0`$ offline triples of $`\mathsf{S}`$ in addressed memory.

*Proof.* $`\mathsf{S}`$ runs through both stages, and its tables pass on as state. A cell on a path completes at most two hashes $`tr`$, one key and one name of each kind (two of the salts in the identifier for unregistered keys). So the whole inputs that the offline stage of $`\mathcal{A}'`$ calls hold at most $`2Q_0`$ distinct hashes and $`Q_0`$ distinct keys, and no more names than the corollaries count. To play the fresh game, $`\mathsf{S}`$ files each such string with its cell, at one step back along the path or at most 16 for a key. An online cell that completes a string of the source or a recorded name sets a flag, which passes down its path. That an offline cell completes one is the event that Lemma 3.3 charges, at these counts of strings, and a clash is tested against all filed strings. $`\square`$

## 4. Extraction against advice

Advice is a string of $`m`$ bits computed from $`E`$ before the keys are made. This is the ideal-cipher model with auxiliary input of [Coretti, Dodis and Guo, 2018](https://eprint.iacr.org/2018/226), who bound collisions in chains of this shape under a random starting value. [Akshima, Guo and Liu, 2022](https://eprint.iacr.org/2022/885) bound short ones for a random compression function by runs played in turn, after Chung, Guo, Liu and Qian, as Lemma B4 does for its event. Here the starting value is a constant, and keys and salts take the place of a random one. The bound $`Q`$ holds for each string, and, as in [section 2 on precomputation](aggregate-precomputation.md#2-two-models-of-precomputation), the premises are read for programs beside $`E`$. The entropy of keys is assumed as in that section, with $`\varepsilon_{\mathrm{key}}`$. Theorem B2 cannot be used here, for $`\mathsf{S}`$ would have to answer consistently with the advice. Extraction, on the other hand, sets none of the hash's answers. A reduction forwards each call to $`E`$ and keeps a log, which reduces the task to bounding one event, and that bound only counts calls.

**The log.** A reduction files each cell that is read forward and starts at $`\mathsf{iv}`$ or at a filed value, under its own value and with a pointer to the cell before it, at one lookup a call. The value $`\mathsf{iv}`$ is filed first, with the empty path, and the first entry for a value stays. A filed cell that ends a framed input gives that input with its answer, and $`\mathsf{Ext}`$ reads these inputs as in [Appendix A](aggregate.md#appendix-a-extraction-from-a-compiled-proof). $`\mathsf{Miss}`$ says that the check returns a fresh pair, and that $`\mathsf{Ext}`$ returns no witness under the keys of the list or the submitted header is not the one that registration built.

**Round errors.** Names and $`\mathsf{st}`$ are not always new answers here, so the proof runs Lemma 8 again and takes what that lemma takes: the last proof of each form has round-by-round error $`\kappa`$ in the sense of Appendix A, at each table of matrices. This is [Theorem 1](aggregate-rounds.md#6-theorem-1-and-its-proof) and [Theorem 4](aggregate-rounds.md#11-the-flat-proof-at-category-1) on round errors, and for the other forms it is proved in Lean.<sup>Lean: [ring digest](../lean/Aggregate/More/Main.lean#L7 "Aggregate.More.rounds"), [near category 3](../lean/Aggregate/High/Proof/Outer.lean#L66 "Aggregate.High.rules_at"), [whole](../lean/Aggregate/Flat3/Proof/Frame.lean#L99 "Aggregate.Flat3.rules_at") with [its premises](../lean/Aggregate/Flat3/Main.lean#L7 "Aggregate.Flat3.frontShaped, frontSound"), [half](../lean/Aggregate/Half/Main.lean#L13 "Aggregate.Half.sound"), [registered](../lean/Aggregate/Registered/Proof/Frame.lean#L88 "Aggregate.Registered.rules") with [its premise](../lean/Aggregate/Registered/Proof/Bounds.lean#L14 "Aggregate.Registered.three_good, one_good")</sup> In the registered form tree 0 is one more array of the first message. For doom alone, the relation takes its keys from the rows of this tree, and $`\mathsf{Ext}`$ counts as failing only if they encode a table of keys as Derive does.

A *history* is a set of $`N`$ cells with their values, called *old*. Its count of *repeats* $`K`$ is $`N`$ less the number of distinct values. It *holds* a string of 8 words at an offset $`i \le 8`$ if an old block has it there. It holds it at an offset $`i \ge 9`$ if the string is the last $`16 - i`$ words of the block of an old cell, followed by the first $`i - 8`$ words of the block of an old cell that starts at the value of the first. In the flat forms each history contains all chains of $`H_{\mathrm{mat}}`$, under $`2^{74}`$ cells, so that it fixes the matrices that the relation reads, and we take $`Q \ge 2^{74}`$ there.

**Lemma B4** (many runs).<sup>proof</sup> Let $`JQ \le 2^{500}`$. Let $`\mathsf{Miss}`$ have chance at most $`p`$ for each string and each history with $`N \le JQ`$ and $`K \lt J`$, when $`E`$ is uniform among the ciphers that agree with the history. Then $`\Pr[\mathsf{Miss}] \le 2^{m/J} (p + 1.37 J Q^2 2^{-512})`$. If the bound $`p`$ holds for all $`K`$, the last term drops.

*Proof.* Play $`J`$ runs with independent keys, salts and coins on one $`E`$. Given $`E`$ they are independent, so Jensen's inequality and a sum over the $`2^m`$ strings give $`\Pr[\mathsf{Miss}]^J \le 2^m \Pr[\text{all runs miss}]`$ for some fixed string, as in Lemma 3.2. Draw $`E`$ lazily, the cells of $`H_{\mathrm{mat}}`$ first. The history of a run is all that was read before it, at most $`JQ`$ cells, and given the earlier runs $`E`$ is uniform among the ciphers that agree with it. So all runs miss, each on a history with $`K \lt J`$, with chance at most $`p^J`$. The $`x`$-th read gives each value with chance at most $`1/(2^{512} - x)`$, forward or inverse, since $`h \mapsto c \boxplus h`$ is one to one. The chances of a repeat thus sum to at most $`\xi = 1.001 (JQ)^2 2^{-513}`$, and $`J`$ repeats have chance at most $`\xi^J / J! \le (e\xi/J)^J`$. Last, $`p^J + r^J \le (p + r)^J`$. $`\square`$

**Lemma B5** (held strings).<sup>proof</sup> A history holds at most $`N`$ strings at each offset up to 8, and at most $`N + K \min(N, 2^{64(i - 8)})`$ at an offset $`i \ge 9`$.

*Proof.* For a value $`y`$ of an old cell let $`\mathrm{in}(y)`$ count the old cells with this value, and $`\mathrm{out}(y)`$ the distinct first parts among the old cells that start at it. The strings number at most $`\sum_y \mathrm{in}(y) \mathrm{out}(y) \le \sum_y \mathrm{out}(y) + \max_y \mathrm{out}(y) \sum_y (\mathrm{in}(y) - 1)`$. $`\square`$

Let $`s`$ count the strings that the history holds at the offsets where Table B1 reads a name, $`\mathit{kd}`$, $`\mathsf{id}`$ or $`\mathsf{st}`$. The whole forms at category 1 and two layers read offsets 1 and 8, so $`s \le 2N`$. In the other forms $`s \le (16 + 7K) N`$. Put $`\varepsilon_{\mathrm{src}} = U (2N + 2^{64} K) \varepsilon_{\mathrm{key}}`$ for the flat forms, and $`Q_R N 2^{-448}`$ for two layers with $`Q_R`$ drawn salts.

**Lemma B6** (one run).<sup>proof</sup> On a history with $`N`$ cells and $`K`$ repeats, in a flat form or in two layers with drawn salts, $`\Pr[\mathsf{Miss}] \le \varepsilon_{\mathrm{ext}} + \varepsilon_{\mathrm{src}} + Q (4N + 4Q + 2 + s) 2^{-512}`$.

*Proof.* A cell is *new* if it is not old. At the first read of a new cell take a uniform string for the answer, and draw again if it is taken under this block. The read is *bad* in these cases.

1. The string is taken.
2. The value is $`\mathsf{iv}`$, the start of an old cell, of an earlier cell or, if the call is forward, of this cell, the value of an old or earlier cell, or one of the $`s`$ held strings.
3. The call is inverse, and the start that it returns is $`\mathsf{iv}`$ or the value of an old or earlier cell.

The string fixes start and value one to one, so a read is bad with chance at most $`(4(N + Q) + 2 + s) 2^{-512}`$. The run is also bad if the history holds the $`tr`$ of an honest key at offset 1 or 9, or has a drawn salt in words 9 to 15 of a block. Keys and salts are drawn apart from the history, so the entropy of keys with Lemma B5, or the 448 uniform bits of a salt, bound this by $`\varepsilon_{\mathrm{src}}`$. Take a run that is not bad.

*Chains.* Take a chain from $`\mathsf{iv}`$ that the run reads whole, and its first new cell. It starts at $`\mathsf{iv}`$ or at the value of an old cell, so by case 3 it was first read forward. By case 2 the cell after a new cell that was first read forward is another new cell and is first read later, so by case 3 forward too. Hence from its first new cell on a chain is read in order, and its answer is not held. Call a framed input *clean* if its label is that of trees, rounds, $`\mathit{kd}`$ or tree 0 and its first cell is new. No other old or new cell has the value of one of its cells (case 2), so the log files it on one path, and by Lemma B1 its last cell ends no other input.

*The check's calls are clean.* Let the check return a fresh pair. If a value is not held, then a cell that reads it as in Table B1 is new, or one of the two cells if it is cut, and the answer of that call is not held either. In a flat form the list has an honest key, whose $`tr`$ is not held. So the name is not held, the calls for $`\mathit{kd}`$ and of tree 0 are clean, and $`\mathit{kd}`$ is not held. In two layers the second cell of registration's call for $`\mathsf{id}`$ holds the salt and is new, so $`\mathsf{id}`$ is not held. In each form $`\mathsf{st}`$ is then not held, and all tree and round calls under it are clean.

*The header.* In registration's call for the identifier the second cell holds the name or the salt, so all cells after the first are new. Let the submitted header give the same identifier. The value of a new cell is the value of no other cell, so the two chains agree from the end back to the second block. The padding holds the length, so both have as many blocks, and the headers are equal.

*Extraction.* Draw a uniform function $`H^\ast`$ on framed inputs ahead. At the first forward read of a new cell $`(h, b)`$ that ends a clean input $`x`$ on its path, take $`H^\ast(x) \boxminus h`$ for the uniform string. Distinct cells take distinct inputs, so the run keeps its distribution. Stop at the first bad read. What is left is a program that calls $`H^\ast`$ on at most $`Q`$ inputs, where the blocks of one round count as one call. Lemma 8 reads $`\mathsf{st}`$ and the name only as parts of labels and of $`\mathsf{cm}`$, so it holds whatever gives them. Round 0 absorbs all known words again under $`\mathsf{st}`$, so it fixes the statement, with $`\mathit{kd}`$ as its pointer to the keys. The history fixes the matrices, and the round errors hold at each table. In the registered form the header is Derive's, and Derive's calls are in the log. So with no hit the check's first message reads Derive's tree, the table of the list's own keys. The check's calls and the inputs that $`\mathsf{Ext}`$ reads are calls of $`H^\ast`$, and Lemma 8 gives $`\varepsilon_{\mathrm{ext}}`$. $`\square`$

## 5. Flat forms, and drawn salts

**Theorem B7** (flat forms).<sup>proof</sup> Take a whole, half or registered flat form at any count of keys, a classical $`\mathcal{A}`$ on blocks that wins with chance $`\varepsilon`$, a bound $`Q \ge 2^{74}`$ on calls, and $`J \ge 1`$ with $`JQ \le 2^{500}`$. Against $`m`$ bits of advice,

```math
\varepsilon \le \sum_u \mathsf{Adv}^{\mathrm{uf}}(\mathcal{B}_u) + 2^{m/J} \left( \varepsilon_{\mathrm{ext}} + 2.001 J U Q \varepsilon_{\mathrm{key}} + (7J^2 + 15J + 5) Q^2 2^{-512} \right),
```

with relaxed forgery in the half form, and with $`7.37 J + 5`$ for the last factor in the whole forms at category 1. After an offline stage of $`Q_0`$ calls, with $`N = Q_0 + 2^{74} \le 2^{500}`$ and $`\bar{K} = 1.001 N^2 2^{-513}`$,

```math
\varepsilon \le \sum_u \mathsf{Adv}^{\mathrm{uf}}(\mathcal{B}_u) + \varepsilon_{\mathrm{ext}} + U (2N + 2^{64} \bar{K}) \varepsilon_{\mathrm{key}} + Q (20N + 7 \bar{K} N + 4Q + 2) 2^{-512} .
```

*Proof.* A win is a miss, or gives some honest key $`u`$ a fresh pair with a witness. The witness holds a signature for each pair, or digits that unpack to one, in the registered form under the rows that Derive formed from the key at this index. $`\mathcal{B}_u`$ takes the advice, or runs the offline stage, passes all calls to $`E`$, logs those of the online stage and plays as in Theorem 1. It needs no trapdoor. For advice put $`N \le JQ`$ and $`K \le J - 1`$ into Lemma B6, where $`2^{64} \le 2^{-10} Q`$, and apply Lemma B4. For counted work the history is the offline reads with the cells of $`H_{\mathrm{mat}}`$. The bound of Lemma B6 is linear in $`K`$, whose mean is at most $`\bar{K}`$ as in Lemma B4, and no reduction stores an offline call. $`\square`$

On whole inputs, [Theorem 4.1](aggregate-precomputation.md#4-extraction-under-a-name) has a row for the registered form. Its fresh log holds Derive's tree, which the first message reads as in Lemma B6, so the event $`\mathsf{W}`$ there gives a forgery as in this proof. Hence [Corollary 7.6](aggregate-precomputation.md#one-proof) holds for that form too, with $`\varepsilon_{\mathrm{old}}`$ in the bracket and the $`\Delta`$ of that row.<sup>proof</sup>

For two layers let $`\mathcal{M}`$ be the set of blocks that have the form of the second block of a call for a matrix. No first block lies in it, since a label and this head differ in bytes 4 to 7. Advice is *off the matrices* if it is computed from the permutations $`E_b`$ with $`b \notin \mathcal{M}`$ alone, or from those cells of a function whose block lies outside $`\mathcal{M}`$. That the advice be independent of the others is too little, since a value of a matrix can be stored under a pad that other cells give. Let $`h_{\mathrm{mat}}`$ be the value of the first cell under the label of the form's digest. World $`u`$ writes each block $`y`$ of a rewritten stream as $`E_b(h_{\mathrm{mat}}) = y \boxminus h_{\mathrm{mat}}`$. A uniform permutation is a uniform answer at one start and a uniform rest, so Lemmas 3 and 4 hold, for reductions that draw $`E_b`$ with $`b \in \mathcal{M}`$ themselves and pass all other calls on.

**Theorem B8** (two layers, drawn salts).<sup>proof</sup> Let the advice be off the matrices, and $`JQ \le 2^{500}`$. With the game of Definition 6,

```math
\varepsilon \le \sum_u \left( 2\mathsf{Adv}^{\mathrm{mlwe}} + \mathsf{Adv}^{\mathrm{uf}} + \mathsf{Adv}^{\mathrm{in}} \right) + 2^{m/J} \left( \varepsilon_{\mathrm{ext}} + J Q_R Q 2^{-448} + (6J + 5) Q^2 2^{-512} \right).
```

*Proof.* Lemmas B4 and B6, with $`s \le 2N`$ at all $`K`$, replace step 1 of Theorem 3. Steps 2 and 3 stand, since the salts come from the challenger at $`\mathsf{Register}`$ and no reduction sets an answer outside $`\mathcal{M}`$. $`\square`$

## 6. Hashed salts

With hashed salts, $`\mathcal{Z}_u`$ has to place its challenger's salt in a hash answer, and it cannot name the list first. An attacker may fill the head of a list with its own keys, store the value after these blocks in its advice and go on from that point; $`\mathcal{Z}_u`$ then sees the head only at $`\mathsf{Register}`$.

**Definition B9** (inner game, salts first). As Definition 6, but $`\mathcal{Z}`$ asks for salts with no list, and at the end names any list with any salt that it got. Its advantage is $`\mathsf{Adv}^{\mathrm{in1}}`$.

A player of Definition 6 plays this game too, so on the real $`H_{\mathrm{in}}`$ the premise is stronger. Its ideal bounds are the same. Lemmas 5 and 6, [Theorem G1](../security/recursion-inner-game.md#bounds-for-an-ideal-hash) and Theorems 5.2 and 5.5 read a list only through the tree that the challenger builds under the salt, and with no hit this tree is older than the first message that points to it. Its rows hold $`\hat{\mathbf{A}}`$, $`\mathbf{t}_1`$, $`tr`$ and the matrices, which fix whether a digest is true, so two lists with one tree give one relation.<sup>proof</sup> A player of this game names no list before the end, so it needs no pointer.

In this section the compression function $`f`$ is uniform, and the advice is off the matrices. So the cells with a block in $`\mathcal{M}`$ are coins of the run, and $`O`$ is $`f`$ on all other cells. Half of the hashes $`tr`$ are cut after 56 bytes, and a redraw must see its string in one cell. So we take the **entropy of 56 bytes**: any $`i`$ strings hold the first 56 bytes of the $`tr`$ of a new key with chance at most $`i \varepsilon'_{\mathrm{key}}`$, and we put $`\varepsilon'_{\mathrm{key}} = 2^{-256}`$. This premise on SHAKE implies that of section 2 on precomputation, and says the same of a shorter output.

**The marked game** $`F`$. Let $`\ell = 8193`$, which bounds the blocks after the first in a call for a salt on up to 16,384 keys, and let each run begin by reading the cell that gives $`h_{\mathrm{mat}}`$. At its first read a cell is *marked* at level 1 if words 1 to 7 or 9 to 15 of its block are the first 56 bytes of an honest $`tr`$. Else it is marked at level $`i + 1 \le \ell`$ if a cell of level $`i`$ has returned its start, for the least such $`i`$. Cells that start at $`h_{\mathrm{mat}}`$ with a block in $`\mathcal{M}`$ are never marked. A marked cell gets a fresh uniform value, the same at each repeat. A reduction marks with one more lookup a call.

**Lemma B10** (levels).<sup>proof</sup> For $`m \ge 1`$, $`\varepsilon \le 1.971 \varepsilon_F + 10.68 m U Q \varepsilon'_{\mathrm{key}} + 2^{51.5} m Q^2 2^{-512}`$.

*Proof.* For each level $`i`$ draw a list $`Y_i`$ of $`Q`$ uniform values ahead. In game $`G_i`$ a cell has level 1 as in $`F`$, and else level $`j + 1 \le i`$ for the least $`j`$ with its start in $`Y_j`$, with the same exception at $`h_{\mathrm{mat}}`$. The $`k`$-th first read at level $`j`$ gets the $`k`$-th value of $`Y_j`$. On cells that are coins of the run a level changes no distribution. From the real game to $`G_1`$ apply Lemma 3.1 with the first parts of the honest $`tr`$ for $`X`$. A cell names two strings, so $`\varepsilon_{\mathrm{meet}} \le 2 U Q \varepsilon'_{\mathrm{key}}`$, at the constants 1.924 and 5.34. From $`G_i`$ to $`G_{i+1}`$ the lists up to $`Y_i`$ are coins of the round, a cell names its start, $`X = Y_i`$ and $`\varepsilon_{\mathrm{meet}} \le Q^2 2^{-512}`$. Take $`t = \vartheta = 1/(64\ell)`$. A step has the factor $`(e^t - 1)/(t(1 - t))`$, whose power $`\ell - 1`$ is under 1.024, and the constant $`\ln 2/(t^2(1 - t))`$. $`G_\ell`$ and $`F`$ agree until a read starts at a listed value before it was returned, which has chance at most $`\ell Q^2 2^{-512}`$. The constants sum to under $`2^{51.5}`$.<sup>[computed](../code/calc/aggregate/block-terms.py)</sup> $`\square`$

**Theorem B11** (two layers, hashed salts).<sup>proof</sup> For $`m, J \ge 1`$, with at most $`Q`$ salts in the game of Definition B9,

```math
\varepsilon \le 1.971 \Big[ \sum_u \left( 2\mathsf{Adv}^{\mathrm{mlwe}} + \mathsf{Adv}^{\mathrm{uf}} + \mathsf{Adv}^{\mathrm{in1}} \right) + 2^{m/J} \left( \varepsilon_{\mathrm{ext}} + \Delta_F \right) \Big] + 10.68 m U Q \varepsilon'_{\mathrm{key}} + 2^{51.5} m Q^2 2^{-512},
```

where $`\Delta_F = 2^{65} U \varepsilon'_{\mathrm{key}} + J Q^2 2^{-448} + (4J + 3) Q^2 2^{-512}`$.

*Proof.* Lemma B10 moves the win to $`F`$. There let $`\mathsf{Miss}`$ also hold if the check returns a fresh pair and the salt in the header is not the first 56 bytes of a marked cell's value. Play $`J`$ runs of $`F`$ on one $`O`$ as in Lemma B4. A history is the cells that earlier runs read from $`O`$, and a cell is new if it is marked, has a block in $`\mathcal{M}`$ or is not old. Each new cell has a uniform value at its first read. Keep case 2 of Lemma B6, at $`(4N + 2Q + 1) 2^{-512}`$ a read, and call a read bad also if its value begins with words 9 to 15 of an old block, at $`N 2^{-448}`$. Call the run bad if a block in $`\mathcal{M}`$ has the first part of an honest $`tr`$ at one of the two places, which $`2^{64} + 1`$ strings can.

Take a run that is not bad, with a fresh pair on a list that holds an honest key. In registration's call for the salt, the cell with the first part of this $`tr`$ is marked at level 1. Each later cell is first read after the one before it and does not start at $`h_{\mathrm{mat}}`$, by case 2, so it is marked, at a level of at most $`\ell`$. So the salt comes from a marked cell and stands in no old block at words 9 to 15, and the rest of Lemma B6 holds as for a drawn salt.

Off a miss, steps 2 and 3 of Theorem 3 run in $`F`$. Each reduction knows all honest $`tr`$ and marks. $`\mathcal{Z}_u`$ asks for a salt at each marked cell, takes it for the first 56 bytes of the value, and ends with the registered list and the salt of its header. $`\square`$

Theorems B8 and B11 read the outer relation only as Theorem 3 does. So they hold for the ring digest and near category 3 (drawn salts), with one hop and the tail of each world, and for the second form of Theorem 3, whose set of addresses is drawn after the keys.

## 7. Figures

Table B2 is computed with the target at category 1, the prices and the price of seeds of [section 1 on precomputation](aggregate-precomputation.md#1-results), one oracle call being counted as one compression. Each inner game enters at its bound for an ideal hash. The flat forms are evaluated at $`J = m`$, which doubles $`\varepsilon_{\mathrm{ext}}`$, and two layers at $`J = 16 m`$, which multiplies $`\varepsilon_{\mathrm{ext}}`$ by 1.045 with drawn salts and by 2.06 with hashed ones. As in that section, a bound *bears* an amount if the terms it adds stay below an eighth of the target, and factors on the other terms are counted apart. The third column further counts what these factors add, with $`J = 2m`$ in the flat forms at category 1.

| Form | Advice $`m`$ | With the factors counted | The terms on chains, names and salts alone | Counted calls $`Q_0`$ |
|-|-|-|-|-|
| plain list, for comparison | $`2^{96}`$ | $`2^{96}`$ | | $`2^{186}`$ |
| whole flat, category 1 | $`2^{94}`$ | $`2^{93}`$ | $`2^{251}`$ | $`2^{185}`$ |
| whole and half, category 3 | $`2^{94}`$ | $`2^{94}`$ | $`2^{125}`$ | $`2^{185}`$ |
| registered flat, categories 1 and 3 | $`2^{94}`$ | $`2^{93}`$; $`2^{94}`$ | $`2^{125}`$ | $`2^{184}`$ |
| two layers, drawn salts | $`2^{96}`$, off the matrices | $`2^{96}`$ | $`2^{248}`$ | $`2^{186}`$ |
| two layers, hashed salts | $`2^{93}`$, off the matrices | $`2^{90}`$ | $`2^{186}`$ | $`2^{184}`$ |
| unregistered keys | no bound | | | $`2^{182}`$ |

**Table B2.** The most precomputation that each bound bears on blocks, for up to $`2^{28}`$ honest keys.<sup>[computed](../code/calc/aggregate/block-terms.py)</sup> The last column is by Corollary B3, and by Theorem B7 for the registered form. For two layers on registered keys it takes, as after Corollary 7.5, that a key's address does not help the search for its seed. The term of Corollary B3 alone bears $`Q_0 = 2^{229}`$. On the like target for AES-192 a list bears $`2^{32}`$ bits of advice, the flat forms at category 3 bear $`2^{30}`$, and their terms on cut names alone $`2^{61}`$.

In every row the terms for keys and seeds dominate. Without precomputation, the term of Theorem B2 reaches one half at $`2^{255}`$ calls, far above any of the levels in [section 9](aggregate.md#9-concrete-security) of the main proof.

## 8. What the rules are for, and limits

- *The length is fixed by the head* (Lemma B1). Without this, the answer of one call can begin a longer one, and a cell can end one input and continue another.
- *Each tree and round call carries $`\mathsf{st}`$ in its first block.* For Lemma B6 the first cell has to be new. With no name in these calls, stored collisions [open trees late](../security/precomputation.md#position-dependent-hashing-in-the-outer-trees).
- *Keys are hashed once more under the name, and round 0 absorbs the known words once more.* A name, a hashed salt and, in the fifth row of Table B1, $`\mathsf{st}`$ are new and do not bind the blocks preceding their first new cell. A digest of the keys in one pass [forges](../security/precomputation.md#known-advice-strings).<sup>sketch</sup>
- The factor $`J^2`$ in Theorem B7 counts the $`i^2`$ cut strings built from $`i`$ stored cells that converge on one value and $`i`$ that leave it.

The results all concern classical calls. Where calls are quantum, modelling SHA-512 as an oracle is [a premise](aggregate.md#8-quantum-attackers), both here and in [the file on quantum terms](aggregate-quantum.md#9-limits). Theorem 25 of note 000012 proves the quantum step for [prefix-free chains over a random function](../../000012-pq-zcash/notes/quantum-proofs/sponge-quantum-indifferentiability.md#8-chains-over-a-random-function). A compression function built from a cipher is beyond its reach, as are [inputs that are not prefix-free](../../000012-pq-zcash/notes/quantum-proofs/chained-blake2b-oracles.md#quantum-queries). Among the specified forms, those with two layers get no bound on advice on the matrices, be it on whole inputs or on blocks. The rest of the results on precomputation that read these three oracles hold on whole inputs only. With Lemma 3.1 needing independent cells, it is not known whether Theorem B11 holds for an ideal cipher.
