# What the reductions for Moraine cost

This file counts the gates and oracle calls of the classical reductions in Theorems 1 to 3 of [the main proof](aggregate.md) and in the theorem for [the registered form](aggregate-callers.md#4-the-registered-flat-form). It also reports the share of each bound that honest work sets, and the inner player's size. The file relies on the main proof, whose notation is used here, and [Theorem B2 on blocks](aggregate-blocks.md#3-no-advice-and-counted-work). For the cost of quantum calls, see [a separate file](aggregate-quantum.md).

Each reduction of the main proof maps a forger against Moraine to a program that either forges under one key, or solves the lattice problem of a digest, or plays the inner game. The bound obtained is a function of that program's size. The program's work splits into two parts. One is the attacker's gates, run a second time. The other is a fixed term made up of the work of honest parties, which the reduction does itself, the first reads of matrices, and the extractor $`\mathsf{Ext}`$.

The results are as follows.

- Against a classical attacker, each program's expected gate count is at most twice the attacker's gates, plus a fixed term $`F_0`$ that varies with the form between $`2^{95.7}`$ and $`2^{106.9}`$ (Theorem 2).
- If honest provers and verifiers are counted apart from the attacker, the factor becomes four, and the fixed term $`F`$ is between $`2^{107.2}`$ and $`2^{109.6}`$.
- Taking the attacker's work as zero, with $`2^{51}`$ aggregates, honest work leaves in each classical bound a one-off part of at most $`2^{-61.5}`$ and a part of at most $`2^{-94.2}`$ per key (Table 3).
- For $`U \le 2^{28}`$ keys, this classical part falls at least 11 bits short of the allowance of the inner game's yardstick, and it keeps below that allowance up to $`2^{62.9}`$ aggregates.
- The inner player of two-layer Moraine on registered keys is a circuit of at most $`g + 2^{109.3}`$ gates (Proposition 3). This assumes line 1 of the inner game's premise, oracles on whole inputs and at most $`2^{50}`$ aggregates.

## 1. Model

**The machine.** A program has Boolean gates and a memory that starts blank. A read or a write costs one gate for each bit of its address and data, and so does a random bit. Memory has no other price, as in [Lean's count](../lean/Aggregate/Counted/Statement.lean) and in the prices of lattice problems.

**The attacker** has $`g`$ gates. They hold $`g_0 = 2^{17.2}`$ for each call of SHA-512's compression function, which is the convention of [Table G1](../security/recursion-inner-game.md#security-target-in-gates) and the count for Keccak-<i>f</i>. A direct count of the compression gives $`2^{18.3}`$,<sup>[computed](../code/calc/aggregate/reduction-costs.py)</sup> so $`g_0`$ favours the attacker, by 0.8 bit more than the $`2^{18}`$ of [the margins](../security/margins.md#five-cost-models), which [the quantum terms](aggregate-quantum.md#2-model-prices-and-premises) take. The factors 2 and 4 of Theorem 2 hold for each price from $`2^{16.5}`$ on.

**Honest work** is capped at $`2^{64}`$ signatures in all, $`2^{64}`$ checks of aggregates, $`2^{54}`$ lists, and $`A`$ aggregates with 32 checks of inner proofs each, refused calls included. Each call is counted at the most over the classes of its form, for up to $`2^{28}`$ keys and messages of up to a kilobyte. $`\mathsf{Corrupt}`$ counts once for each key, and the attacker signs under corrupted keys itself. The caps are a setting for the figures, and no call enforces them. Definition 1 gives provers and verifiers to the attacker. $`F_0`$ is the fixed work of a reduction in that reading: keys, signatures with their messages, registrations, first reads of matrices and $`\mathsf{Ext}`$. $`F`$ also holds the work of honest provers and verifiers, counted apart from $`g`$. A reduction runs all these parties itself, so it builds constant tables once and a list's tables twice, for registration and for the provers. Lengths of loops on SHAKE and $`H_{\mathrm{in}}`$ are read as for uniform functions.

| Unit | $`\log_2`$ gates | Source |
|-|-|-|
| Keccak-<i>f</i>; a call of $`H_{\mathrm{in}}`$ | 17.2; 16.2 | Table G1 |
| a product of binary polynomials of 256 bits | 15.1 | $`M(2n) \le 3M(n) + 7n - 3`$ ([Bernstein, 2009](https://binary.cr.yp.to/bbe-20090604.pdf), section 2) |
| a product modulo $`q`$ or $`q'`$ with two sums; modulo the 41-bit prime | 12.3; 14.3 | schoolbook, at five gates for a full adder |
| one second of one core | 50.2 | at most two vectors of eight products of 53 bits, one product of 64 bits and three accesses in a cycle, at 3.8 GHz, on [the measured processor](../benchmarks/README.md) |
| $`\mathsf{Ext}`$ | 95 to 106 | [round errors](aggregate-rounds.md#6-theorem-1-and-its-proof), sections 6 and 11 to 13 |
| forgery under one key | 203.8; 191.8 and 189.9 at depths $`2^{40}`$ and $`2^{64}`$ | [Table 1 of the margins](../security/margins.md#five-cost-models) |
| the digests' lattice problems | 310.8 or 399.1; 289.4 or 367.8 with a quantum sieve | [instances](../security/margins.md#instances) |

**Table 1.** Unit prices.<sup>estimated</sup> A problem of price $`P`$ is read by [the linear rule](../security/margins.md#the-linear-rule): a program of $`G`$ gates in the mean has advantage at most $`G/P`$.

## 2. A reduction at most doubles the attacker

**Lemma 1** (answering and filing).<sup>proof</sup> Let all parties read at most $`Q \le 2^{256}`$ cells and send at most $`Q`$ blocks of messages and requests. A reduction runs the simulator of Theorem B2, keeps the log and indexes it for $`\mathsf{Ext}`$ at $`c = 2^{17.5}`$ gates a cell, and reads a stored cell again at $`c' = 2^{16.9}`$. It files signed strings and requests at $`c'`$ a block. It stops early, or meets a bad call of the simulator, with chance at most $`2^{16} Q 2^{-256}`$.

*Proof.* Draw a key $`k`$ of six elements of $`\mathrm{GF}(2^{256})`$, and put $`\mathsf{ad}(x) = \sum_{i \lt 3} (x_{2i} + k_{2i})(x_{2i+1} + k_{2i+1})`$. For $`x \ne x'`$ the difference $`\mathsf{ad}(x) + \mathsf{ad}(x')`$ is a non-constant affine function of $`k`$, so it is zero with chance $`2^{-256}`$. File a triple $`(b, h, c)`$ at the addresses $`\mathsf{ad}(b, h)`$ and $`\mathsf{ad}(b, c)`$ of two tables, and link the triples of one address in a list. The two addresses share the two products on $`b`$, so they take four. No answer depends on $`k`$. So a lookup meets at most $`Q 2^{-256}`$ foreign triples in the mean, and by Markov's inequality all lookups meet more than $`Q`$ with chance at most $`2Q 2^{-256}`$, where the reduction stops. The table of rooted values takes the value itself as its address, and holds two pointers, the head and a count.

An oracle's answer on a whole input is 512 random bits, and the input is named by its last cell. After the check one pass over the cells files those that end a call on the first tree under the final $`\mathsf{st}`$, at head and digest. With no hit these addresses differ, and $`\mathsf{Ext}`$ follows at most $`2^{27}`$ pointers. The four products, three lookups, two writes, the accesses to rooted values and the last pass add up to $`c`$. A stored cell takes three products and one lookup.<sup>[computed](../code/calc/aggregate/reduction-costs.py)</sup>

A string is stored, and hashed by two products of $`\mathsf{ad}`$ and one step of Horner's rule at a further key for each block. Two distinct strings of $`\ell`$ blocks share a hash with chance at most $`\ell 2^{-256}`$. Signed strings are looked up at the end, by length and hash, among the messages of the at most 16,384 returned pairs, and the reduction stops at the first false match. A request is looked up as a cell is, and compared whole. Bad calls have chance $`1.5 Q^2 2^{-512} \le 1.5 Q 2^{-256}`$. $`\square`$

**First reads.** At the first read of an address a reduction draws the stream and computes $`\mathbf{K}\mathbf{G}_a + \mathbf{E}_a`$ by number-theoretic transforms modulo each prime, with those of $`\mathbf{K}`$ made once. This takes $`2^{29.4}`$ gates for the module digest, $`2^{29.5}`$ for the ring modulo $`P`$ and $`2^{30.2}`$ at the 41-bit prime.<sup>[computed](../code/calc/aggregate/reduction-costs.py)</sup> There are $`2^{64}`$ addresses, so $`F_0`$ holds all first reads at $`2^{94.2}`$ or less.

**Naming a list.** Under a hashed salt $`\mathcal{Z}_u`$ names a list at each new call of $`H_{\mathrm{salt}}`$, for which the attacker may pay one block. So it [names a list by a pointer](aggregate-blocks.md#3-no-advice-and-counted-work). A player that writes out each list of 16,128 hashes grows by $`2^{7.1}`$ on such calls.

**Theorem 2.**<sup>proof, at the prices of Table 1</sup> Take a form of Table 2, or two layers on the ring digest, and a classical attacker of $`g`$ gates beside honest work within the caps. Each program $`\mathcal{B}_u`$, $`\mathcal{D}_{u,i}`$ and $`\mathcal{Z}_u`$ in the theorems for this form has at most $`2g + F_0`$ gates in the mean if provers and verifiers are the attacker's, and at most $`4g + F`$ if they are counted apart. The bounds hold on blocks with $`Q_h \le g/g_0 + Q_{\mathrm{hon}}`$, with $`1.5 Q^2 2^{-512}`$ added once and the term of Lemma 1 for each program, at $`Q = g/g_0 + Q_{\mathrm{blk}}`$.

*Proof.* A reduction runs the attacker's own gates as they are, and spends $`c \lt 1.3 g_0`$ in place of $`g_0`$ on a cell. All other work follows a request for a signature, a key or a registration, a first read, a run of an honest prover or verifier, or the end of the game, and section 3 counts it.

The answer of a signer whose request fixes its coins is stored under the request, and the proof of a prover under its statement and the votes or inner proofs that it keeps, after sorting and padding, which its first tree holds whole. So a repeat costs a pass over the request. A new request draws new attempts of a signer. A search for a nonce belongs to one first message, and its trials on new inputs keep their mean. So under $`H_{\mathrm{out}}`$ a trial on an input that the attacker has tried is made again at most once, at $`c'`$. A call of the attacker touches one search, which fails with chance $`e^{-32}`$ and then costs a further attempt of at most $`2^{58}`$ gates. The factor is under 2.1. Under $`H_{\mathrm{in}}`$ the reduction stops a search at 256 times its mean, which adds under 0.02 bit to $`F`$, and $`2^{-369}`$ for each call to the chance of a stop, within the term of Lemma 1.<sup>[computed](../code/calc/aggregate/reduction-costs.py)</sup>

The whole inputs that reach an oracle are those that honest parties complete and at most one for each cell of the attacker. Off a bad call the program acts as the reduction does on the attacker of Theorem B2. $`\square`$

## 3. Honest work

Both fixed terms, $`F_0`$ and $`F`$, contain the first reads of section 2, $`\mathsf{Ext}`$ (Table 1) and the work of honest parties, which a reduction does itself. Here is how that honest work is counted.

- *Signing.* An attempt takes 29 transforms, 70 rows of 256 products and 34 calls of Keccak-<i>f</i>, or $`2^{27.9}`$ gates. FIPS 204 gives 5.1 attempts in the mean (its Table 1), so $`2^{64}`$ signatures take $`2^{94.3}`$. At 814 attempts each, the least cap of its Appendix C, they take $`2^{101.6}`$.<sup>[computed](../code/calc/aggregate/reduction-costs.py)</sup>
- *Registration.* A [key table](../specs/aggregate-inner-proof.md#3-the-key-table) evaluates 436 columns of degree below $`2^{18}`$ on 512 cosets of 8,192 points, each by $`2^{18}`$ products and one transform, and hashes $`2^{22}`$ rows of 23 calls with their tree. [Derive](../specs/moraine-flat.md#8-the-registered-form) does the same for 276 columns of degree below $`2^{20}`$ on 1,023 cosets.
- *Calls of provers.* A prover hashes each row and node of its trees, and makes $`1/\mathsf{pass}`$ trials for a nonce in the mean. An inner proof on 4,096 slots takes $`2^{26.6}`$ calls of $`H_{\mathrm{in}}`$, and so does its key table. The message digests of a check take at most $`2^{14.7}`$.
- *Gates of provers and checks* are measured times ([two layers](../benchmarks/designs/moraine-two-layer.md), [flat](../benchmarks/designs/moraine-flat.md), [with a digest](../benchmarks/designs/agg-flat-digest.md), [registered](../benchmarks/designs/agg-flat-registered.md)) at the price of a second, times 1.5 where two thirds of the class signed and the work grows with the signers.

| Form | A check | The provers of an aggregate | Tables of a list | $`F_0`$ | $`F`$ | $`Q_{\mathrm{hon}}`$ | $`Q_{\mathrm{blk}}`$ |
|-|-|-|-|-|-|-|-|
| flat | 43.4 | 55.7 | 36.8 | 95.7 | 108.1 | 78.8 | 80.0 |
| flat with a digest, 142 bits | 43.8 | 55.7 | 36.8 | 96.1 | 108.4 | 78.8 | 80.1 |
| flat with a digest, 203 bits | 44.2 | 54.8 | 36.8 | 102.0 | 108.5 | 77.9 | 79.7 |
| registered, 142 bits | 42.6 | 58.0 | 51.8 | 106.9 | 109.6 | 80.5 | 82.2 |
| registered, 203 bits | 42.8 | 57.7 | 51.8 | 106.9 | 109.5 | 80.2 | 82.0 |
| two layers | 41.4 | 57.0 | 50.4 | 104.4 | 108.4 | 79.4 | 80.3 |
| two layers near category 3 | 41.4 | 55.6 | 46.9 | 101.1 | 107.2 | 78.9 | 80.4 |

**Table 2.** Upper bounds at $`A = 2^{51}`$, as logarithms to the nearest tenth: gates, the whole inputs that honest parties send to the three oracles, and their cells.<sup>[computed](../code/calc/aggregate/reduction-costs.py)</sup> The bits are those of a round of the last proof, and the form near category 3 shows its digest. The ring digest has the counts of two layers or less.

With two layers, honest parties call $`H_{\mathrm{in}}`$ at most $`2^{83.7}`$ times at $`A = 2^{51}`$, and at most $`2^{92.6}`$ times at $`2^{64}`$. With 814 attempts per signature, no value of $`F`$ in Table 2 goes up by as much as 0.1 bit. In the first two rows $`F_0`$ becomes 101.6, and in the other rows it rises by at most 1.3 bits. Signing alone, at $`2^{64}`$ signatures under each of 16,128 keys, needs $`2^{108.2}`$ gates. For a plain list, $`F = 2^{100.9}`$ with 1,024 keys and $`2^{104.8}`$ with 16,128.<sup>[computed](../code/calc/aggregate/reduction-costs.py)</sup>

## 4. The part that honest work sets

Setting $`g = 0`$ leaves a bound with two kinds of term. One is paid a single time: $`\varepsilon_{\mathrm{ext}}`$ at $`Q_{\mathrm{hon}}`$ calls. The other is paid for each key: the terms $`F/P`$ plus the inner game at [its premise](../security/recursion-inner-game.md#the-premise). Applied to programs on this machine, that premise grants $`2e \cdot 2^{-218}`$ per gate and per honest call. This part of the bound grows with $`A`$. In two layers an aggregate adds $`2^{-113.6}`$ to the first term and $`2^{57.0}`$ gates to $`F`$. The remainder of the bound grows with $`g`$. In that remainder, $`(g/g_0) \kappa`$ exceeds the mixed term $`(g/g_0) Q_{\mathrm{hon}} 2^{-\lambda_{\mathrm{dig}}}`$ by more than 20 bits, and the forger's term exceeds the term of Lemma 1 by 50 bits.

| Form | $`A = 2^{51}`$: once; each key | $`A = 2^{64}`$: once; each key | Quantum, each key at $`F_0`$: depth $`2^{40}`$; $`2^{64}`$ |
|-|-|-|-|
| flat | −63.2; −95.7 | −50.3; −84.1 | −96.1; −94.2 |
| flat with a digest, 142 bits | −63.2; −95.4 | −50.3; −84.1 | −95.7; −93.8 |
| flat with a digest, 203 bits | −125.1; −95.3 | −113.3; −85.0 | −89.8; −87.9 |
| registered, 142 bits | −61.5; −94.2 | −49.0; −81.8 | −84.9; −83.0 |
| registered, 203 bits | −122.8; −94.3 | −110.4; −82.1 | −84.9; −83.0 |
| two layers | −62.6; −95.4 | −49.6; −82.8 | −87.4; −85.5 |
| two layers near category 3 | −127.1; −96.6 | −114.5; −84.1 | −90.7; −88.8 |
| plain list of 1,024 keys | none; −102.9 | none; −102.9 | −97.5; −95.6 |

**Table 3.** Upper bounds on the part, as logarithms to the nearest tenth, with Theorem 2 of the main proof in its second form.<sup>[computed](../code/calc/aggregate/reduction-costs.py)</sup> The first two columns are for classical attackers with honest provers counted apart, and $`A = 2^{64}`$ gives each check an aggregate of its own. The last column takes provers and verifiers as the attacker, as [the quantum theorems](aggregate-quantum.md#2-model-prices-and-premises) do. The forger leads each cell for a key, and the tails of ring digests, at $`2^{-274}`$ or less, do not show.

*Honest provers with a quantum attacker.* Here the first term is [Lemma 9](aggregate.md#appendix-b-extraction-from-a-quantum-prover) at $`Q_c = Q_{\mathrm{hon}}`$, and it departs from Table 3 by at most 0.2 bit. Honest calls change the work at which it reaches 1 by less than 0.05 bit. A forger on a shown digest has no record and pays $`F/P`$. If the record is free against all problems, all other forgers pay $`F/P`$ as well. With two layers the figure is then $`2^{-49.5} + U 2^{-68.9}`$ at $`A = 2^{64}`$ and depth $`2^{64}`$.<sup>[computed](../code/calc/aggregate/reduction-costs.py)</sup>

[Section 8](aggregate.md#8-quantum-attackers) of the main proof works under [the narrower premise (R1)](aggregate-quantum.md#7-the-free-record). Under that premise, the lattice term includes the cost of the $`2^{26}`$ calls on the first tree of each aggregate. At $`A = 2^{51}`$ this term begins at $`2^{-82}`$ per key. Once the attacker uses all its layers, the term is near $`2^{-63}`$ at depth $`2^{40}`$ and near $`2^{-40}`$ at depth $`2^{64}`$.<sup>[estimated](../code/calc/aggregate/reduction-costs.py)</sup> For the figures without a free record, see [Limit 2 on quantum terms](aggregate-quantum.md#9-limits).

## 5. The inner player and the yardstick

**The allowance.** [The yardstick of the inner game](../security/recursion-inner-game.md#security-target-in-gates) allows $`\max(2^{-50}, U 2^{-67})`$ beside a share of key search on AES-128. For $`U \le 2^{28}`$ this lies above the classical part of each form of Table 3 up to $`A = 2^{62.9}`$, and by 11 bits or more at $`2^{51}`$. With the record free against all problems it does so up to $`2^{62}`$ at depth $`2^{64}`$.<sup>[computed](../code/calc/aggregate/reduction-costs.py)</sup>

**Served streams.** [Line 1 of the premise](../security/recursion-inner-game.md#the-premise) lets the player, a circuit, reach salts, $`H_{\mathrm{salt}}`$, the table of matrices and one random function with its record at one gate a call. $`\mathcal{Z}_u`$ must also answer $`H_{\mathrm{mat}}`$, whose blocks depend on the rank of their draws in the stream. For this Definition 6 and line 1 hold one more service: *the challenger draws the streams over which it writes the table, and answers reads of them block by block, at one gate a call.* The further bits are coins that are independent of $`H_{\mathrm{in}}`$, so no bound for an ideal hash moves, and a player can make them itself; the service only waives this work. Counted tightly (compare each draw with $`P`$, count the kept ones, select, undo), a read takes $`2^{20.9}`$ quantum gates, or 2.9 bits over Table G1's price of the call, where its second row allows 1.3. A classical read takes 2.7 bits, within the 3.4 of its first row.<sup>[estimated](../code/calc/aggregate/reduction-costs.py)</sup>

**The record and the text.** In line 1 the record answers a lookup by head and whole digest. A player cannot choose digests, so a table in the record is a tree of pointers, read at over $`2^8`$ gates for each bit of an address, where a round of $`H_{\mathrm{in}}`$ costs about 4 for each bit of state.<sup>sketch</sup> Unfolding the text repeats a written block at no further work.

**Proposition 3.**<sup>proof, at the prices of Table 1</sup> Take two layers on registered keys, in each of the three forms, with the oracles on whole inputs and $`A \le 2^{50}`$. Let the attacker be a circuit in which each site of a request names its system and carries its list, let the caps count sites, and let provers give up after four attempts, [as built](../code/aggregate/prove/src/api/common.rs). Let $`\mathsf{Ext}`$ take $`2^{102}`$ gates as a circuit, and let the other accesses of provers and checks have fixed addresses or fit the price of a cycle.<sup>estimated</sup> Under line 1, $`\mathcal{Z}_u`$ is a circuit of at most $`g + 2^{109.3}`$ gates, with the attacker's quantum gates and depth, beside $`2^{83.7}`$ honest calls of $`H_{\mathrm{in}}`$ on new inputs and $`2^{54}`$ drawn salts. It stops early with chance at most $`2^{-191} + Q 2^{-369}`$ for $`Q`$ classical calls of $`H_{\mathrm{in}}`$ and no advice. Otherwise the second term adds $`2^{-369}`$ to $`\kappa_{\mathrm{in}}`$ in line 2 of the premise.

*Proof.* $`\mathcal{Z}_u`$ passes each oracle call of the attacker to its challenger on the same wires, and $`\mathsf{Ext}`$ reads the record, so nothing is filed. Honest work is classical, and a circuit lays each loop out at a cap. Each signature gets 814 attempts, a selection of its seed among $`2^{28}`$ and its key made again ($`2^{102.6}`$ in all). Each aggregate gets its tables made again, four attempts of each proof, all values of each outer nonce, 256 times the mean of each search under $`H_{\mathrm{in}}`$, and its opened rows by selection, or $`2^{59.0}`$ gates. The calls that these caps lay out are paid in the gates, an idle one repeats an input, and section 3 counts the new inputs. The last choice of a list takes $`2^{84}`$ gates.<sup>[computed](../code/calc/aggregate/reduction-costs.py)</sup> A signature passes its cap with chance $`2^{-256}`$, and a search with $`e^{-256}`$. $`\square`$

This implies that the first, second and last rows of Table G1 are upper bounds up to $`2^{50}`$ aggregates, and that Tables [G3](../security/recursion-inner-game.md#the-premise) and [G4](../security/recursion-inner-game.md#salt-length-and-capacity) hold for this count. If a call holds its label in superposition, routing it to the services of line 1 increases quantum gates 1.28-fold and depth 2.35-fold, and the result stays within the second row.<sup>[computed](../code/calc/security/recursion-calls.py)</sup> The player on blocks has memory, and Theorem 2 limits it to $`4g + 2^{108.5}`$ gates, which is also within the first row. In that setting line 1 speaks of programs on this machine. At one call per gate, the premise is therefore more demanding for them than for circuits. The figures at a whole call are for circuits.

## 6. Beside Lean's count, and limits

[Lean](../lean/Aggregate/Counted/Main.lean) counts the steps of programs on whole inputs, with rounded costs:

- a call costs $`2^{18}`$ or $`2^{19}`$ steps, plus $`2^7`$ per bit of it;
- a request at 1,000 attempts costs $`2^{40}`$;
- a read of a stream costs $`2^{37}`$ or $`2^{38}`$.

Two premises underlie the count. Its honest signers halt the sampler of a challenge at 221 bytes, the lowest limit that FIPS 204 allows, rather than at 256, where the code stops ([bounds](../lean/BOUNDS.md#s4)). Its joined bound for the tree (`wholeCounted`) also trusts the tests on lists that the scripts in [lean/run](../lean/run) carry out ([premises](../lean/BOUNDS.md#premises-that-a-program-tests)). The count charges nothing for the public work of registration. If an attacker saves the state after a prefix, a long call costs it one block, reckoned as $`2^{18}`$ gates. [The exact count](../lean/Aggregate/Counted/Statement/Planted.lean#L194 "Aggregate.Planted.steps") works with 72 steps to the bit and 66 bits to the word. These figures make it shed 7.9 bits on round 0 of the flat form at 203 bits and 1,024 signers, 12.1 bits on the digest of 1,024 keys, and 5.5 bits on round 0 near category 3. With rounded costs, the three losses are 8.8, 13.0 and 6.3 bits.<sup>[computed](../code/calc/aggregate/reduction-costs.py)</sup> On blocks the reductions pay $`c`$ for the block, losing less than one bit. [Table 13 of the margins](../security/margins.md#the-work-of-the-reductions) takes in $`\mathsf{Ext}`$ and the first reads of section 2, and keeps honest work out.

The counts have the following limits.

- [Unregistered keys](aggregate.md#7-unregistered-keys), [the half form](aggregate-flat-forms.md#3-the-half-aggregate-with-a-digest), [the tree](aggregate-tree.md) and flat Moraine on the module digest are left out of these counts.
- Theorem 2 assumes memory that is read by address. Beside the attacker's own memory a reduction keeps under $`2^{13}`$ bits for each cell, at addresses of up to 512 bits. So its memory grows with the attacker's calls even if the attacker keeps none, up to $`2^{139}`$ bits at $`g = 2^{143}`$, and each problem is read for programs with that memory.<sup>[computed](../code/calc/terms/aggregate.py)</sup> Where a circuit files calls itself, it must sort its log. With two layers on whole inputs, the sorting costs $`2^{19.2}`$ gates per call of $`H_{\mathrm{out}}`$, and $`2^{19.8}`$ near category 3.<sup>[computed](../code/calc/security/recursion-filing.py)</sup>
- Trials on new inputs are sums of geometric variables. The probability that they overshoot their mean at the caps by 1% is negligible ([Janson, 2018](https://arxiv.org/abs/1709.08157), Theorem 2.1).
- The price of a second gives an upper bound on what these programs do, and an exaggerated one. For registration, the measured time comes to $`2^{57.6}`$ gates and a direct count to $`2^{50.4}`$.<sup>[computed](../code/calc/aggregate/reduction-costs.py)</sup>

**Credit.** The bound on products of binary polynomials is Daniel J. Bernstein's ([2009](https://binary.cr.yp.to/bbe-20090604.pdf)), and the tail bound on sums of geometric variables is Svante Janson's ([2018](https://arxiv.org/abs/1709.08157)). The reductions counted here appear in [the main proof](aggregate.md) and [Theorem B2](aggregate-blocks.md#3-no-advice-and-counted-work).
