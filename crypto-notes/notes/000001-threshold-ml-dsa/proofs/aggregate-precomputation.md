# Aggregates against precomputation

Here we bound what flat and two-layer Moraine keep when the attacker has worked on the hash functions before the keys exist. In [the main proof](aggregate.md), the oracles are drawn after the attacker's program is fixed. Yet a deployed hash function predates every key, and an attacker may have spent years on it and stored its findings. Section 2 sets out the two models of such precomputation that we treat, bounded advice and counted work. Our method is the one that underlies salting ([Dodis, Guo and Katz, 2017](https://cims.nyu.edu/~dodis/ps/romai.pdf); [Coretti, Dodis, Guo and Steinberger, 2018](https://eprint.iacr.org/2017/937), section 6.1), in which every hash call that a proof relies on contains a value newer than the precomputation, for instance a hash of the keys. Calls of this kind are termed *fresh*. Lemma 3.1 bounds the loss that freshness entails. The remaining sections apply it to the steps of the main proof, which are extraction, the inner game, planting and forging. We keep the model and notation of the main proof. Results there have single numbers (Lemma 8); here they are numbered by section (Lemma 3.1). An informal account is in [the page on precomputation](../security/precomputation.md).

## 1. Results

The outcome for classical attackers in the two models of section 2 appears in Table 1.

| Form | Against $`m`$ bits of advice | Against $`Q_0`$ counted calls | Where |
|-|-|-|-|
| plain list, for comparison | $`m \le 2^{96}`$ | $`Q_0 \le 2^{186}`$ | section 2 |
| flat | $`2^{94}`$ ($`2^{93}`$ by Corollary 7.6 on whole inputs) | $`2^{185}`$ | [Theorem B7 and Corollary B3](aggregate-blocks.md#1-results), on blocks |
| registered flat | $`2^{94}`$ | $`2^{184}`$ | [Theorem B7](aggregate-blocks.md#5-flat-forms-and-drawn-salts), on blocks |
| two layers, registered keys | $`2^{93}`$ with hashed salts and $`2^{96}`$ with drawn ones, for advice computed without reading $`H_{\mathrm{mat}}`$ | $`2^{184}`$ and $`2^{186}`$ | Corollaries 7.2, 7.5; on blocks by [Theorems B8 and B11 and Corollary B3](aggregate-blocks.md#1-results) |
| two layers, unregistered keys | no bound: 57 bytes forge (sketch) | $`2^{182}`$ | Proposition 8.3, Corollary 7.4 |
| the same with the table drawn after the advice | $`2^{85}`$ | | Corollary 7.1 |
| a salt drawn for each of $`2^{32}`$ periods (Table D) | $`2^{83}`$ | | Corollary 7.3; sketch for its inner game |
| name, salt and table hashed from the key list (section 6) | $`2^{93}`$ | $`2^{184}`$ | Theorem 6.2; sketch for the round errors of its inner game (ring digest, up to 1,008 positions) |

**Table 1.** The most precomputation that each bound bears, for up to $`2^{28}`$ honest keys.<sup>[computed](../code/calc/security/recursion-advice.py)</sup> The figures take the two heuristics on keys of section 2, and $`2^{184}`$ for two layers on registered keys takes a third (after Corollary 7.5). Rows with a hop keep its price under advice (section 2). They read each inner game at its bound for an ideal hash. The rows on the flat forms and on two layers with registered keys, and the counted calls for unregistered keys, hold on [the blocks of SHA-512](aggregate-blocks.md#1-results) with its block cipher ideal.<sup>proof; [computed](../code/calc/aggregate/block-terms.py)</sup> All other forms take SHA-512 as a function of whole inputs. Under counted work the reductions on blocks may keep a table of the offline calls. Under advice, hashed salts take an inner game with salts first, a uniform compression function, and the entropy of keys in the first 56 bytes of $`tr`$. Proposition 8.6 shows why held keys are hashed twice.

For quantum attackers we prove no theorem about an entire aggregate; section 9 reports the status of each step.

### Target and prices

A bound *bears* an amount of precomputation if the terms it adds remain below one eighth of the *target* $`\max(2^{-50}, U 2^{-67}) + g 2^{-145}`$ for every attacker of $`g \le 2^{143}`$ gates. Factors on the terms that arise without precomputation are reported separately. When the increase due to those factors is included, the bounds on blocks bear $`2^{90}`$ bits of advice for two layers with hashed salts and $`2^{93}`$ for the flat forms at category 1.<sup>[computed](../code/calc/aggregate/block-terms.py)</sup> Of the two parts of the target, the first is an allowance for the portion of a bound that is set by honest work. Against classical attackers, this allowance [covers that part](aggregate-costs.md#5-the-inner-player-and-the-yardstick) for up to $`2^{62}`$ honest aggregates in the whole and registered flat forms and in two layers on registered keys. The second part is one quarter of the chance of key search on AES-128 ([yardstick](../security/recursion-inner-game.md#security-target-in-gates)). When the reduction guesses a position, the target contains $`U 2^{-61}`$, an allowance not set by any count of honest work. Under the target for a plain list, $`2^{182}`$ would become $`2^{176}`$, while the advice column would stay unchanged. An oracle call is counted as $`2^{17.2}`$ gates and a call of $`H_{\mathrm{in}}`$ as $`2^{16.2}`$ ([Table G1](../security/recursion-inner-game.md#security-target-in-gates)). The cost assigned to a forgery is $`2^{203.8}`$, and that of the digest's lattice problem $`2^{310.8}`$ ([margins](../security/margins.md)). Honest parties make $`2^{85}`$ calls and draw $`Q_R = 2^{54}`$ salts.

## 2. Two models of precomputation

**The oracle.** One uniform function $`O`$ on a finite domain holds $`H_{\mathrm{out}}`$, $`H_{\mathrm{mat}}`$ and $`H_{\mathrm{salt}}`$ under disjoint labels. A *cell* is one input of $`O`$. SHAKE and $`H_{\mathrm{in}}`$ stay fixed functions outside $`O`$, so the hash $`tr`$ of a key is not read from $`O`$. $`Q_h`$ bounds the calls of one run of Definition 1, the check's included.

**Advice.** An unbounded computation reads $`O`$ and writes a string $`\mathsf{a} = f(O)`$ of $`m`$ bits. Then the keys are made, and Definition 1 runs with $`\mathcal{A}(\mathsf{a})`$. The bounds on calls hold for each string. This is the random oracle model with auxiliary input ([Unruh, 2007](https://eprint.iacr.org/2007/168); [Coretti, Dodis, Guo and Steinberger, 2018](https://eprint.iacr.org/2017/937), section 2.2, cited as CDGS).

**Counted work.** An offline stage of $`g_0`$ gates makes $`Q_0`$ calls of the hashes and keeps any state. Then the keys are made, and the online stage plays Definition 1. This is preprocessing with bounded queries, as in [Ghoshal and Tessaro, 2023](https://eprint.iacr.org/2023/856).

Advice bounds how much the precomputation stored; counted work bounds how much it computed. Either model counts keys older than the precomputation as belonging to the attacker. Any work done once a key is known is counted in $`Q_h`$.

**Programs beside an oracle.** Each reduction below takes the attacker's own advice, or runs its offline stage, and passes most calls on to $`O`$. So each premise (unforgeability, MLWE, the inner game) is read for programs that call a uniform function $`O`$, independent of their challenger, and hold $`m`$ bits computed from it. This reading is new beside Theorem 3, and a plain list needs it too in this model. With a real hash for $`O`$, such a program is the real attacker with some calls answered otherwise.

For a search game, the reading is implied by hardness against plain circuits roughly $`mQ_h`$ cells larger (CDGS, Theorem 6). A decision game with error $`\varepsilon`$ requires around $`2mQ_h/\varepsilon`$ cells (Theorem 5). This approach bears $`m`$ only up to approximately $`2^{25}`$,<sup>[computed](../code/calc/security/recursion-advice.py)</sup> which is why we adopt the reading as a premise.

**The entropy of keys.** We assume that any $`i`$ strings hold the hash $`tr`$ of a new key with chance at most $`i \varepsilon_{\mathrm{key}}`$, and we take $`\varepsilon_{\mathrm{key}} = 2^{-256}`$.<sup>estimated</sup> This says that SHAKE maps 256-bit seeds nearly one to one, a premise on rung 4b. (A few collisions change nothing at the counts $`i`$ of a whole run.) Unforgeability bounds the chance of one public key, not of one $`tr`$, and only by about $`2^{-179}`$, the price of a forger that holds one seed. At that value $`m`$ would stop at $`2^{16}`$.<sup>[computed](../code/calc/security/recursion-advice.py)</sup> The assumed bound holds for public keys too, since $`tr`$ is a function of the key. $`Q_{\mathrm{key}}`$ counts the key hashes that the calls of a run hold. A block of 128 bytes completes at most two, so $`Q_{\mathrm{key}} \le 2Q_h`$ if calls are counted in blocks, as all figures do.

**The price of a forgery.** To give unforgeability a figure we charge a generic search for 256-bit seeds: $`2(m+1)Q_h 2^{-256}`$ per key under advice (the order is that of CDGS, Theorem 7, with key generation read as a random function), and $`Q_0 2^{-256}`$ under counted work. That precomputation helps a forger only through seeds is a heuristic: the matrix $`\mathbf{A}`$, the hash $`tr`$ and so each hash input of a signature follow the key.<sup>estimated</sup> It sets the first row of Table 1 and most others, and each bit less in a seed takes one bit from them.

**The price of the hop.** Under advice the figures give MLWE no term in $`m`$ and keep the price of section 1. The matrices, secret and errors of its instance are drawn after the advice and apart from $`O`$, and only the ring and the modulus are older. That advice does not lower the price is a heuristic of the same kind. Corollaries 7.1 to 7.3 need little of it, since their hops stay under an eighth of the target at any price from $`2^{182}`$ on. In Theorem 6.2 a lower price asks for more samples per trapdoor.<sup>estimated; [computed](../code/calc/terms/aggregate_precomputation.py)</sup>

## 3. Fresh cells

Let each cell *name* a set of strings, which its format fixes. A *round* draws coins that do not depend on $`O`$. They fix a set $`X`$ of strings and a program, which reads the advice, calls $`O`$ and wins or loses. Let each run name at most $`Q_{\mathrm{str}}`$ strings in all its calls, and let any $`Q_{\mathrm{str}}`$ strings hold a member of $`X`$ with chance at most $`\varepsilon_{\mathrm{meet}}`$. Write $`\varepsilon`$ for the chance of a win on $`O`$ with $`\mathsf{a} = f(O)`$. Write $`\varepsilon'`$ for the chance when all cells that name a member of $`X`$ are drawn again, while $`\mathsf{a}`$ and all other cells stay.

**Lemma 3.1** (fresh cells).<sup>[Lean](../lean/Aggregate/Advice/Statement.lean)</sup> For all integers $`J \ge 1`$ and all $`t \gt 0`$,

```math
\varepsilon \left( 1 - (J-1) \varepsilon_{\mathrm{meet}} \right) \le \frac{m \ln 2}{J t} + \frac{e^t - 1}{t} \varepsilon' .
```

In particular $`\varepsilon \le 1.924 \varepsilon' + 5.34 m \varepsilon_{\mathrm{meet}}`$ and $`\varepsilon \le 1.024 \varepsilon' + 2885 m \varepsilon_{\mathrm{meet}}`$.

*Proof.* Play $`J`$ independent rounds on one $`O`$. They rarely name each other's strings, so they read disjoint blocks of fresh cells, and $`m`$ bits must be shared among the blocks.

Let $`C_j`$ hold the cells that name a member of $`X_j`$ and of no other set, and $`C_0`$ the cells that name none. Put $`\Phi_j = 1`$ if round $`j`$ is won and names no member of another set. A cell outside $`C_0 \cup C_j`$ names such a member, so $`\Phi_j`$ depends on $`O`$ only through $`C_0 \cup C_j`$. Round $`j`$ on $`O`$ is independent of the other sets, so $`\mathbb{E} \Phi_j \ge \varepsilon (1 - (J-1)\varepsilon_{\mathrm{meet}})`$.

Fix all coins and the values on $`C_0`$, and let $`o`$ be the other values. For a string $`a`$ put $`\Sigma(a, o) = \sum_j \Phi_j(a, o)`$, and let $`\phi_j(a)`$ be the mean of $`\Phi_j(a, \cdot)`$ over $`C_j`$. The blocks are independent, so

```math
Z_a = \mathbb{E}_o e^{t \Sigma(a, o)} = \prod_j \left( 1 + \phi_j(a)(e^t - 1) \right), \qquad \ln Z_a \le (e^t - 1) \sum_j \phi_j(a) .
```

Jensen's inequality gives $`\mathbb{E}_o [ t \Sigma(f, o) - \ln Z_{f} ] \le \ln \sum_a \mathbb{E}_o e^{t \Sigma(a, o)} / Z_a = m \ln 2`$, where $`f`$ is the advice on these values. Now average over the coins and $`C_0`$. The mean of $`\phi_j(f)`$ is the chance that $`\Phi_j = 1`$ when $`C_j`$ is drawn again. Such a run reads only $`C_0 \cup C_j`$, so it also wins when all cells that name a member of $`X_j`$ are drawn again, and the mean is at most $`\varepsilon'`$. Divide by $`Jt`$. For the two cases take $`J = \lceil \vartheta / \varepsilon_{\mathrm{meet}} \rceil`$, with $`(t, \vartheta) = (\ln 2, 1/4)`$ and $`(1/64, 1/64)`$. $`\square`$

In Lemma 3.1, the oracle and the advice stay the attacker's own, so a reduction uses them as they are. This is lost in two earlier methods. Presampling (Unruh, tightened in CDGS, Theorem 6) swaps the advice for about $`mQ_h`$ fixed cells, which a reduction then has to hold. Rounds repeated on a guess of the advice ([Chung, Guo, Liu and Qian, 2020](https://arxiv.org/abs/2006.05650), section 1.4.1, after Aaronson, 2005; their section 1.5 names Goldreich, Krawczyk and Luby, 1993, and Impagliazzo, 2011, for the classical use) leave an oracle conditioned on earlier wins, and no reduction can sample such an oracle.

A new value also has to differ from the values of old cells, which no format marks.

**Lemma 3.2** (old cells miss new values).<sup>proof</sup> Let a round draw $`i`$ uniform strings of $`\lambda`$ bits, and let its program make at most $`Q_h`$ calls. For $`m \ge 1`$, a call returns one of the strings with chance at most $`2 m i Q_h 2^{-\lambda}`$.

*Proof.* Play $`J`$ rounds in turn on one $`O`$. For a fixed $`O`$ and a fixed string they are independent, so Jensen's inequality and a guess of the advice, as in Chung, Guo, Liu and Qian (section 1.4.1), give $`\varepsilon^J \le 2^m \Pr[\text{all rounds hit}]`$ for some fixed string. Sample $`O`$ lazily. Given the earlier rounds, a new string equals the value of an older call with chance at most $`(J-1) i Q_h 2^{-\lambda}`$, and a new call returns one of the strings with at most $`i Q_h 2^{-\lambda}`$. Take $`J = m`$. $`\square`$

**Chains of names.** A check does not put whole key lists into its calls. It hashes them to a short *name*, and puts the name into later calls, which may return names again. A *source* is a set of strings that is drawn after the precomputation and apart from $`O`$: the hashes of honest keys, or values that the game draws and shows during the run. Sort some labels of $`O`$ into levels $`1`$ to $`k + 1`$. Cells of level 1 name strings of the source's kind. Some cells of level $`i \le k`$ return a name of level $`i`$, and cells of level $`i + 1`$ name such names.

*The fresh game* runs $`\mathcal{A}`$ and the check on $`(O, \mathsf{a})`$ with three changes. A call at a cell that names a recorded name, or a member of the source that has been shown, gets a fresh uniform answer, the same at each repeat. If the answer is a name, it is *recorded*. And $`\mathcal{A}`$ loses at a *clash*, when a new name, or a newly shown value of a source that is shown during the run, equals a string of its kind that was recorded or shown before, or that an older call named.

Let $`\varepsilon_0`$ be the $`\varepsilon_{\mathrm{meet}}`$ of the source. If its values are shown during the run, count them among the strings named, and let each keep its entropy given all that came before. For $`i \ge 1`$ put $`\varepsilon_i = n_i Q_i 2^{-\lambda_i}`$, where at most $`n_i`$ calls of a run return a name of level $`i`$, of $`\lambda_i`$ bits, and its calls name or return at most $`Q_i`$ strings of that kind. Let $`\varepsilon_F`$ be the chance of a win in the fresh game.

**Lemma 3.3** (chain of names).<sup>proof; [Lean](../lean/Aggregate/Advice/Statement/Second.lean) for the first bound at $`k = 1`$, where each cell of level 1 returns a name</sup> Let $`k \le 3`$ and $`m \ge 1`$. If the source is drawn before the run starts,

```math
\varepsilon \le 1.924 \cdot 1.024^k \varepsilon_F + 5.34 m \varepsilon_0 + 2^{12.6} m (\varepsilon_1 + \dots + \varepsilon_k) .
```

If it is shown during the run, the constant 5.34 becomes 7.5, and also $`\varepsilon \le 1.024^{k+1} \varepsilon_F + 2^{12.6} m (\varepsilon_0 + \dots + \varepsilon_k)`$. For counted work $`\varepsilon \le \varepsilon_F + \varepsilon_0 + \dots + \varepsilon_k`$, where offline calls count among the older calls, and only they count in $`\varepsilon_0`$ for a source that is drawn before the run.

*Proof.* Use Lemma 3.1 once for each level. The first use has the source for $`X`$. After it, the redrawn cells are coins of the round. Draw their names ahead, so that the $`j`$-th first call at such a cell gets the $`j`$-th name. This is again a round on $`(O, \mathsf{a})`$, and the second use has these names for $`X`$, with the second pair of constants. Go on to level $`k + 1`$.

The last game redraws the cells under a name from the start, and the fresh game from its record on. They agree until a call names a value that is not yet shown, or two values agree. Each value is uniform when it is shown, or has the entropy of its source, so this adds $`\varepsilon_i`$ for each kind inside the factor.

For counted work the offline stage runs on $`O`$ in both games, and the fresh game looks for clashes only among online calls. Couple the two games. Until an older call has named a member of the source or a new name, each redrawn cell is unread, and so uniform. $`\square`$

## 4. Extraction under a name

Every form's check computes the 512-bit value $`\mathsf{st} = H_{\mathrm{out}}(\text{system}, \text{known words of } \mathsf{m}_0)`$, the known words being an identifier and the statement. In the registered flat form, the first block of each call on the tree of keys contains the list's name ([specification](../specs/moraine-flat.md#8-the-registered-form)). Every other tree call, and every round call including nonce trials, has $`\mathsf{st}`$ in its first block and hence in its label ([specification](../specs/aggregate-proof-system.md#3-the-outer-hash)). For an iterated hash the position matters, because a name placed after the row would leave stored collisions of the inner state in force. A name hashed from a list cannot place its fresh value there; [section 8](#lists-that-share-a-name) deals with the consequences. For each form, Table 2 gives the chain that leads to $`\mathsf{st}`$.

| Form | Source | Names, level by level | Factor $`\varphi`$ | Added term $`\Delta`$, over $`m`$ |
|-|-|-|-|-|
| unregistered keys | honest $`tr`$ | salt of an inner proof; $`\mathsf{id}`$, hashed from up to four salts; $`\mathsf{st}`$ | 2.07 | $`5.34 U Q_{\mathrm{key}} \varepsilon_{\mathrm{key}} + 2^{14.7} Q_h^2 2^{-443}`$ |
| registered keys, hashed salt | honest $`tr`$ | salt; $`\mathsf{id}`$; $`\mathsf{st}`$ | 2.07 | $`5.34 U Q_{\mathrm{key}} \varepsilon_{\mathrm{key}} + 2^{12.7} Q_h^2 2^{-443}`$ |
| registered keys, drawn salt | drawn salts | $`\mathsf{id}`$; $`\mathsf{st}`$ | 1.08 | $`2^{12.6} (Q_R Q_h 2^{-443} + 2 Q_h^2 2^{-512})`$ |
| flat | honest keys | digest of the keys, whose input holds them; $`\mathsf{st}`$ | 2.02 | $`5.34 U Q_h \varepsilon_{\mathrm{key}} + 2^{13.6} Q_h^2 2^{-512}`$ |
| registered flat | honest $`tr`$ | name of the list; $`\mathsf{id}`$ and $`\mathsf{st}`$ | 2.02 | $`5.34 U Q_{\mathrm{key}} \varepsilon_{\mathrm{key}} + 2^{14.2} Q_h^2 2^{-512}`$ |

**Table 2.** Inner salts count 443 bits and all other names 512. (The oracle returns 448 bits for a salt, and later calls of $`O`$ read them all, but $`H_{\mathrm{in}}`$ drops five.) Tree Moraine has the chains of registered keys. For counted work $`\varphi = 1`$, and $`\Delta`$ is the sum of Lemma 3.3.

Let $`\mathsf{W}`$ say that no clash occurs, that the check returns a fresh pair, that its $`\mathsf{cm}`$ is the one that registration built (if the form has one), and that $`\mathsf{Ext}`$ returns a witness from the log of fresh calls. Put $`\varepsilon_{\mathrm{old}} = 2 m Q_h^2 2^{-512}`$ for forms with registration, or $`(Q_0 + Q_h) Q_h 2^{-512}`$ for counted work, and $`0`$ for the other forms.

**Theorem 4.1** (extraction).<sup>proof</sup> $`\varepsilon \le \varphi \left( \varepsilon_{\mathrm{ext}} + \varepsilon_{\mathrm{old}} + \Pr_F[\mathsf{W}] \right) + \Delta`$, where $`\Pr_F`$ is taken in the fresh game and $`\varepsilon_{\mathrm{ext}} = Q_h \kappa + Q_h^2 2^{-\lambda_{\mathrm{dig}} - 1}`$ is the bound of Lemma 8.

*Proof.* Lemma 3.3 moves the win to the fresh game. Take a win there. With no registration the check hashes a list that holds the fresh pair's $`tr`$ or key, so the first name is recorded, and the identifier with it. With registration, the list under the check's identifier holds an honest key, so its salt or name is drawn or recorded, and so is $`\mathsf{id}`$. A string $`\mathsf{cm}' \ne \mathsf{cm}`$ with that identifier is a fresh cell, which is a clash, or an old cell, which Lemma 3.2 bounds over all recorded identifiers. So $`\mathsf{st}`$ is recorded.

With no clash each recorded name has one input (here $`O`$ must take whole inputs), all calls under it come after its record, and all are fresh and logged. Read a name in $`\mathsf{m}_0`$ as a pointer to that input, so that the statement is fixed before round 0. Lemma 8 now holds on the fresh cells, whose labels hold the name. In the registered flat form these cells include the tree that registration builds. $`\square`$

When the source is a key, $`\Delta`$ bears $`m = 2^{93}`$ for up to $`2^{28}`$ keys. If a list of 4,032 counts as a single call, it bears $`2^{82}`$. With drawn salts, the figure is $`2^{238}`$.<sup>[computed](../code/calc/security/recursion-advice.py)</sup> This figure, and those of Table 1 for drawn salts, take all bits of a salt as uniform. Lemma 3.3, Theorem 5.2 and Lemma 5.3 read only the largest chance of one salt given the past, so they hold for a weaker source with its min-entropy in place of 443, if the challenger of the inner game draws from the same source. Let each salt be expanded from a new seed of 256 bits, nearly one to one and apart from $`O`$ and $`H_{\mathrm{in}}`$. The first bound of Lemma 3.3 then gives the factor 2.02 and the term $`7.5 m Q_R Q_h 2^{-256}`$, which bears $`m = 2^{61}`$. Under counted work the term $`Q_0 Q_R 2^{-256}`$ of Lemma 5.3, summed over the keys, bears $`Q_0 = 2^{132}`$. Seeds of 320 bits keep the figures of Table 1.<sup>[computed](../code/calc/terms/aggregate_precomputation.py)</sup> Salts that share a seed need a premise on the generator. [A hedged salt](aggregate-stores.md#5-a-hedged-salt) keeps the figures for hashed salts from any source.

These bounds cover the first forgery and become vacuous around $`2^{128}`$ calls. Because labels contain the name, such work is moreover of no use for a second statement.

**Lemma 4.2** (no bulk discount).<sup>proof</sup> Let $`Q`$ count all calls of $`H_{\mathrm{out}}`$ that were ever made, with no advice beside them, and let digests have 256 bits. In the forms with two layers, the expected number of values $`\mathsf{st}`$ under which a check accepts while $`\mathsf{Ext}`$ fails is at most $`Q(\kappa + 2^{-127}) + Q^2 2^{-512}`$.

*Proof.* Such a value has a hit or a lucky call under it (Lemma 8), or it met an older call when it was returned, which gives the last term. Labels hold the value, so the $`x`$-th call under one value hits or is lucky with chance at most $`\kappa + (x-1)2^{-256}`$. Calls with $`x \le 2^{128}`$ add at most $`\kappa + 2^{-128}`$ each. At most $`Q 2^{-128}`$ values get more calls, and each counts once. $`\square`$

Hence at this step every false statement requires at least approximately $`2^{127}`$ calls specific to it. In a flat form, a single collision of the digest of the keys would work for every statement under it, adding $`Q^3 2^{-512}`$.

## 5. The inner game under a salt

Since the inner hash is a fixed function, a program's text is in itself advice on it. The bounds below concern the inner games for an ideal $`H_{\mathrm{in}}`$ against such advice. As in [section 6 of the main proof](aggregate.md#6-what-the-inner-game-asks), the bounds lend support to the premise without proving it. In this section $`m`$ is the number of bits of advice on $`H_{\mathrm{in}}`$, and $`Q`$ the number of calls of $`H_{\mathrm{in}}`$ by the player, registration and the challenger, with the digest of a list counted once per block. A run involves at most $`Q_{\mathrm{salt}}`$ salts, each of $`\lambda_{\mathrm{salt}} = 443`$ bits. Rounds have error $`\kappa_{\mathrm{in}} = 2^{-218}`$. For the inner proofs of the ring digest and of unregistered keys, this holds as [a theorem in Lean](aggregate-rounds.md#12-the-other-forms). Digests are 448 bits long, and chaining values have $`\lambda_{\mathrm{ch}} = 507`$. The keys of the proof systems are fixed and pairwise distinct strings. Their distinctness is publicly checkable, and the advice may read them. As in Lemma 5 of the main proof, the constraint systems are taken to mean what the specification says.

### The game for unregistered keys

With unregistered keys, inner proof $`j`$ takes the salt $`\mathsf{salt}_j = H_{\mathrm{salt}}(tr \text{ of its entries})`$. Its transcript, its trees, the digests of its keys and the digest of its list all run under this salt. The identifier $`\mathsf{id}`$ hashes all these salts, and 443 of its first 448 bits salt the fold. The claim on a list's public words stands in the statement. The circuit ties its point to the inner transcript's own draw, and the check computes its value from that list. Only the tree over the table of matrices keeps a constant salt ([specification](../specs/unregistered-keys.md)).

**Definition 5.1** (inner game, salts on request). $`\mathcal{Z}`$ names a position $`w`$. The challenger draws the trapdoor and table of world $`w`$, builds the table's trees under the salt that serves all lists (the *constant* salt), and shows all this. The circuits and the keys of the systems depend on this salt, so the game is read at each of its values, and a drawn salt gives the mean over them. $`\mathcal{Z}`$ may call $`\mathsf{Salt}`$ on any string and gets a uniform salt, the same at each repeat. It ends with lists of entries, a salt for each list and one for the fold, a submission, a witness and one list $`j`$. The challenger builds $`x`$ as the check does, with these salts. $`\mathcal{Z}`$ wins if $`\mathsf{salt}_j`$ is $`\mathsf{Salt}`$ of list $`j`$'s key hashes, the fold's salt is $`\mathsf{Salt}`$ of a string that holds all the lists' salts, the witness satisfies $`\mathcal{R}_{\mathrm{out}}`$, the native tests pass, list $`j`$ has an entry at position $`w`$, and $`\mathsf{Dec}`$ on digest $`j`$ gives no signature that $`\mathsf{Vf}`$ accepts on this entry.

The other lists' salts are the player's to choose, since a list with no honest key has an old salt. As in Lemma 5, a win shows one of three events: the table's tree opens to a cap or a row that is not the table's, the fold hides a false claim, or the native verifier accepts proof $`j`$ on the table's own cap and rows for a digest that is not true. The other proofs reach the fold only as points and values on fixed tables, which it absorbs before its first challenge. So the last two events lie under fresh salts. Proposition 8.4 shows what fails if the lists' claims are folded too.

### A random function

Let $`H_{\mathrm{in}}`$ be a uniform function of whole inputs, as in Lemma 6. An input is a tree or digest input under a salt, a first message under a salt, or a chaining value with one round's message. Let each salt be uniform and independent of the advice: drawn, or hashed by an oracle that the advice does not read. A *win under a salt* is a win of Definition 6, or of its form on sets of addresses, for which Lemmas 5 and 6 hold as written. It is also a win of Definition 6.1, or one of the last two events of Definition 5.1. In these two games the table lies outside the salt, which adds a small term to $`\xi_0`$ below (after Lemma 5.6 and Definition 6.1).

**Theorem 5.2.**<sup>proof</sup> For $`J \ge 1`$ put $`\epsilon_0 = \kappa_{\mathrm{in}} + 2JQ 2^{-\lambda_{\mathrm{ch}}}`$, $`\epsilon_1 = 161 \cdot 2^{-448}`$ and $`\xi_0 = J Q_{\mathrm{salt}} 2^{-\lambda_{\mathrm{salt}}}`$. A classical player wins under a salt with chance at most

```math
2^{m/J} (J+1)^{1/J} e^{1 + \epsilon_1 Q / \epsilon_0} (Q \epsilon_0 + \xi_0) .
```

With $`J = m`$ and our sizes, this becomes $`2e (Q \kappa_{\mathrm{in}} + 2 m Q^2 2^{-507} + m Q_{\mathrm{salt}} 2^{-443})`$. CDGS already has forms of both terms in $`m`$. Its Theorem 12 has $`mQ^2`$ over the size of a chaining value, and its Theorem 17 with Corollary 19 has $`2mQ`$ over the number of salts, for one salt. Lemma 3.1 would also produce the factor $`Q`$ in the latter term, but the term here lacks it. [Dong, Liu and Wu, 2024](https://arxiv.org/abs/2405.20281), Theorem 4.1, eliminate that factor for one salt, with an independent oracle under each salt. Their bound takes the same form, namely $`2^{m/J}`$ times the bound without advice, plus $`J`$ over the number of salts. Their proof also plays $`J`$ runs, guesses the advice and counts repeated salts. Our game differs in having many salts, and in that only the first call of a chain holds a salt.

*Proof.* **Remove the advice.** Play $`J`$ runs in turn on one hash, with new salts, keys and coins. As in Lemma 3.2, $`\varepsilon^J \le 2^m \Pr[\text{all runs win}]`$ for some fixed string. Sample the hash lazily over all $`JQ`$ calls.

**Assign and mark.** At its first call, an input is *assigned* to an unmarked salt $`s`$ if it is a tree, digest or first input under $`s`$, or if its chaining value came from an input assigned to $`s`$. The call *marks* $`s`$ if its coins are lucky, if its digest meets a digest or pointer of an older input assigned to $`s`$, or if any older input returned or held its chaining value. With $`i`$ older inputs assigned to $`s`$, this has chance at most $`\epsilon(i) = \epsilon_0 + \epsilon_1 i`$.

An input is assigned to one salt at most, since the later of two equal chaining values marks its salt. A run that wins under $`s`$ leaves $`s`$ marked. Otherwise all calls of the challenger under $`s`$ are assigned to it, and the proof of Lemma 6 runs among them.

**Free runs.** A run is *free* if a salt that comes up in it is the winning salt of an earlier run, or the constant salt of Definition 5.1. A new salt does this with chance at most $`J 2^{-\lambda_{\mathrm{salt}}}`$. If $`j_1`$ runs are free, the other $`j_0 = J - j_1`$ win under distinct marked salts.

**Count.** Fix $`\mu_0 \gt 0`$ and $`\mu_1 \ge 1`$. Multiply a weight by $`e^{-\mu_0}`$ at each call, by $`\max(1, \mu_0 / \epsilon(i))`$ at each mark, by $`e^{-\mu_1 J 2^{-\lambda_{\mathrm{salt}}}}`$ at each new salt and by $`\mu_1`$ at each free run. The weight is a supermartingale. The counts $`i`$ of the $`j_0`$ marks add to at most $`JQ`$, and $`\epsilon`$ is affine, so the product of their $`\epsilon(i)`$ is at most $`\epsilon(JQ/j_0)^{j_0} \le \epsilon_0^{j_0} e^{J \epsilon_1 Q / \epsilon_0}`$. Take $`\mu_0 = j_0/(JQ)`$ and $`\mu_1 = j_1/(J \xi_0)`$, or drop $`\mu_1`$ if this is under 1. Markov's inequality bounds the case $`j_1`$ by $`(e J Q \epsilon(JQ/j_0) / j_0)^{j_0} (e J \xi_0 / j_1)^{j_1}`$. Use $`(J/j_0)^{j_0} (J/j_1)^{j_1} \le (J+1) \binom{J}{j_1}`$, sum by the binomial theorem, and take the $`J`$-th root. $`\square`$

Under counted work, a union bound is enough. For a plain sponge, three-block collisions reach the term in $`Q_0 Q`$ of Lemma 5.3, as [Ghoshal, 2026](https://eprint.iacr.org/2026/2695) reports for salts, blocks and outputs of equal size.

**Lemma 5.3.**<sup>proof</sup> Let an offline stage make $`Q_0`$ calls before any salt comes up. A win under a salt has chance at most $`Q \kappa_{\mathrm{in}} + 161 Q^2 2^{-449} + Q_0 Q_{\mathrm{salt}} 2^{-\lambda_{\mathrm{salt}}} + 2 Q_0 Q 2^{-\lambda_{\mathrm{ch}}}`$.

*Proof.* But for the third term, no offline input holds a salt that comes up. But for the fourth, no online call returns a chaining value that an offline input held or returned. Then no offline input lies on a chain or tree under such a salt, and Lemma 6 runs on the online calls. For Definition 6.1 read $`Q_0 + Q`$ in the third term, so that each table is older than all calls under its salt. $`\square`$

### A salt hash that the advice reads

In deployment, $`H_{\mathrm{salt}}`$ is as old as $`H_{\mathrm{in}}`$; only the victim's key is new. Through Lemma 3.3, the reductions of sections 6 and 7 deal with this while incurring a term in $`mQ_h`$. For the ideal game of Definition 6, whether on one address or on sets, a smaller term suffices. Consider salts hashed from lists by a uniform $`H_{\mathrm{salt}}`$ that the advice also reads, and a game that draws key pairs after the advice and hands them over in full. Using coins that it draws itself, the game selects some of them as *victims*, $`n_v`$ on average, and a win counts only on a list that contains a victim. No list has more than $`n_L = 16320`$ keys.

**Theorem 5.4.**<sup>proof</sup> For each integer $`i \ge 1`$, the bound of Theorem 5.2 holds with $`\xi_0 = J Q_{\mathrm{salt}} 2^{-\lambda_{\mathrm{salt}}} + i J n_L n_v \varepsilon_{\mathrm{key}}`$ and the added term $`2^{m/J} y`$, where $`y = (e 2^{\lambda_{\mathrm{salt}}} / J) (e J Q_{\mathrm{salt}} / (i 2^{\lambda_{\mathrm{salt}}}))^i`$.

*Proof.* The runs now share $`H_{\mathrm{salt}}`$. A first call still returns a uniform salt, so call a run free if a first call in it returns an earlier winning salt. A run is also free if one of its victims lies in a list that an earlier run hashed to an earlier winning salt. But for chance $`y^J`$, no set of $`J`$ salts receives $`iJ`$ of the $`J Q_{\mathrm{salt}}`$ first calls, by a union bound over sets. Stop the weight if that count is passed. The lists in question are fixed before the run's keys and victims are drawn, and they hold at most $`i J n_L`$ strings. $`\square`$

With one victim per game, or with victims at the rate of [planting at a random set](aggregate.md#5-two-layers), $`\varepsilon_{\mathrm{key}} \le 2^{-204}`$ is enough, even for $`2^{10}`$ bits of advice per gate of the attacker. Were the victims chosen by the player, $`2^{-220}`$ would be needed.<sup>[computed](../code/calc/security/recursion-salt.py)</sup>

### A random permutation

The real $`H_{\mathrm{in}}`$ is a mode on a permutation of 1,600 bits, and an attacker may call the inverse. A call overwrites 16 lanes with message words and one lane with zero, and keeps eight. A *class* is the 32 inputs that differ in the five counter bits. A round reads its coins from one class, and the *output* of a class is the answer at the input that the mode calls first. A salt has $`n_{\mathrm{iv}}`$ *starting states* that a verifier admits, about two dozen in the module form of the specification, and our figures take $`2^6`$. Put $`\epsilon_{\mathrm{iv}} = n_{\mathrm{iv}} 2^{\lambda_{\mathrm{salt}} - \lambda_{\mathrm{ch}}}`$, the share of chaining values that start a chain under some salt.

**Theorem 5.5.**<sup>proof</sup> Let the permutation be uniform, let $`JQ \le 2^{500}`$, and let salts be as in Theorem 5.2. For each $`h \ge 1`$ the bound of Theorem 5.2 holds up to a factor $`1 + 2^{-1000}`$, with $`\epsilon_0 = \kappa_{\mathrm{in}} + (2JQ + (Q_{\mathrm{salt}} + 1) n_{\mathrm{iv}}) 2^{-\lambda_{\mathrm{ch}}}`$, $`\epsilon_1 = 4 \cdot 2^{-448}`$, $`\xi_0 = (1 + h) J Q_{\mathrm{salt}} 2^{-\lambda_{\mathrm{salt}}}`$ and the added term $`2^{m/J} (e Q \epsilon_{\mathrm{iv}} / h)^h`$.

*Proof.* Draw and show all missing answers of a class at its first forward call. Drawing without replacement costs the factor. Assign classes in place of inputs. Sixteen words complete at most three digests of seven words, so an older class offers at most four targets. A forward call also marks its salt if its output has the chaining value of a class that was touched, of an older output, or of a starting state of its own salt or of a salt of the current run. An inverse call is assigned to no salt. It marks the salt whose output, or whose starting state in the current run, its answer meets. This has chance under $`\epsilon_0`$ in all and weight at most $`\max(1, \mu_0/\epsilon_0)`$, so the supermartingale stands.

If an output under an unmarked salt or an inverse answer meets a starting state of any other salt, call that salt *spoiled*. It takes no more classes and no marks. A call spoils with chance at most $`\epsilon_{\mathrm{iv}}`$, so fewer than $`hJ`$ salts are spoiled but for $`(e Q \epsilon_{\mathrm{iv}} / h)^{hJ}`$. Stop the weight if that count is passed, and call a run free also if a spoiled salt comes up. $`\square`$

At $`h = 2eQ\epsilon_{\mathrm{iv}}`$, spoiled salts contribute a term $`4e^2 m Q_{\mathrm{salt}} Q n_{\mathrm{iv}} 2^{-507}`$ that a longer salt does not reduce. This is why the specification absorbs the length of a list as a word and keeps $`n_{\mathrm{iv}}`$ small. The two terms over $`2^{507}`$ mark the limit of these proofs, and known attacks on chains as short as ours lie well below them. [The page on the inner game](../security/recursion-inner-game.md#salt-length-and-capacity) compares the two and states the least salt that each theorem needs.

### The table's tree under a constant salt

The first event of Definition 5.1 still needs a bound. The trees of the three classes have $`n_C = 2^{24} + 3`$ inputs, including the descriptors of their caps, and their calls are counted in $`Q`$. A tree is *broken* if it opens to a cap or a row that is not the table's.

**Lemma 5.6.**<sup>proof</sup> Let $`H_{\mathrm{in}}`$ be a uniform function. If the table is drawn after $`m \ge 1`$ bits of advice, the tree is broken with chance at most $`324 m Q n_C 2^{-448}`$. If an offline stage makes $`Q_0`$ calls after the tree is built, the chance is at most $`(Q_0 + Q) n_C 2^{-448}`$.

*Proof.* A false opening shows two inputs with one digest, one of them an input of the tree. For counted work the tree is built first, and each call meets one of its digests with chance at most $`n_C 2^{-448}`$.

For advice, play $`J = m`$ runs as in Lemma 3.2, each with a new table. A row holds at least 64 independent uniform values modulo $`q`$, since the matrices $`\mathbf{G}`$ are uniform in each world. So it has over 1,400 bits of entropy, and is a new input but for $`JQ 2^{-1400}`$. A node holds new digests, and is new unless an older input held one as a pointer. An older input offers a new digest at most 161 targets, and a later call one. So each of the $`n_C`$ inputs fails with chance at most $`162 J Q 2^{-448}`$. $`\square`$

If the tree is not broken, an inner proof reads the table's own rows. The proof of Theorem 5.2 needs them fixed before the first message, and each of its $`J`$ runs draws a new table. So read a first message against the table whose cap it holds, and call a run free also if an older input holds the new cap. One path from a row to the cap has ten inputs, and each is new unless an older input held the digest below it. This adds at most $`2^4 J Q 2^{-448}`$ to $`\xi_0`$.

The first case of Lemma 5.6 requires that the advice cannot read the table. A constant table fails this condition, and the string that forges in that case is given by Proposition 8.3.

## 6. Name, salt and table from the key list

A full theorem against advice needs each matrix of the victim's inner proof to be read at a fresh cell (section 8). The table must therefore follow the keys or later randomness, and in this form it follows the keys. The form has no specification apart from this section, whose Table A states its inputs. [The page on precomputation](../security/precomputation.md#alternatives-to-a-constant-table) discusses it.

**The scheme.** The check takes a list $`L`$ of at most $`4W`$ distinct key hashes in rising order, entries $`(\mathsf{pk}, M')`$ whose $`tr`$ lies in $`L`$, and the aggregate. The length of $`L`$ fixes $`W \le 4096`$, and a public map gives each place of $`L`$ a position $`w \lt W`$. The system fixes the count of inner proofs, and the check refuses it unless each has $`W`$ positions or more, spare slots not counted.

1. $`(\mathsf{nm}, \mathsf{salt}) = H_{\mathrm{salt}}(L)`$, with a name of 512 bits.
2. Position $`w`$ has the matrices of the stream $`H_{\mathrm{mat}}(\mathsf{nm}, w)`$. The check refuses a table with a missing matrix.
3. Inner proofs, fold and all digests of keys and entries run $`H_{\mathrm{in}}`$ under $`\mathsf{salt}`$. The first message of each inner proof holds $`\mathsf{nm}`$, which is also the identifier in $`\mathsf{st}`$.
4. The check tests that each entry stands in some inner proof at its key's position, and no two entries of one proof share a position. Other positions hold a fixed public entry with a public signature.
5. The statement holds $`W`$, the name, the salt, a digest under $`H_{\mathrm{in}}`$ of each proof's $`W`$ entries in the order of positions, which the check computes and which that proof and the fold absorb first, each proof's claim on the table, and $`\mathsf{acc}`$. The check runs $`\mathsf{V}^{H_{\mathrm{out}}}`$, and a native test $`\mathsf{Acc}`$ on these claims, the entries and the matrices. The circuit runs each inner verifier on the statement's name, salt and digest, with $`W`$ as its count of used positions, ties the point and values of the claim on the table to that verifier's own, and runs the fold on the statement's salt and digests. No tree commits to the table.

As in Theorem 3, the proof uses that $`\mathcal{R}_{\mathrm{out}}`$ and $`\mathsf{Acc}`$ call no oracle once the matrices are given, and that a witness names one digest for each inner proof.

**Inputs.** Tables A to D read each field by [the general rule](../specs/definitions.md) for tables of inputs, and list what the four forms with no specification add to or change in their bases. The base is [the built form for unregistered keys](../specs/unregistered-keys.md), and for Table C [two-layer Moraine](../specs/moraine-two-layer.md). Each form has a version byte, labels and systems of its own. No system has more positions than its digest bears, and salts enter $`H_{\mathrm{in}}`$ as in the base. The record of a circuit is its statement.

Each step answers as often as it is called, but for the take of Table B and the intake of Table C, and a refusal closes nothing. Checks, circuits, provers, aggregators and holders of a list hold no secret, so the attacker can run their steps itself, and its calls count in $`Q_h`$ and $`Q`$. Each store but the held table, the taken $`tr`$ and the strings $`\mathsf{cm}`$ of registration has a cap, and may drop a value that a later call forms again. Beacon, sources and registration are trusted. Draws of the beacon count in $`n_p`$, the source of roots gives the same root again, and registration gives its stored $`\mathsf{cm}`$ again, as in the base, while each draw counts in $`Q_R`$. The bounds take their words as authentic and have no term for a forged word. A key that authenticates one of them counts as the attacker's if it is older than the precomputation (section 2). Each check, audit, source and registration holds its description, with the fixed tables and files of its systems, whole in its own build or store. Against advice, a test on a hash or on a system's key that is older than the precomputation binds nothing. So a word names a description by its bytes, or by a label that its sender gives to no other.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| start | form, systems with their keys, the rule for $`W`$, the map, the fixed entry with its signature | trusted | the description; the rule gives $`W \le 4096`$; the map gives each place $`n_r`$ positions below $`W`$ ($`n_r = 1`$ in the theorem), and a position at most four places; $`\mathsf{Vf}^-`$ accepts the fixed entry |
| check: the list | $`L`$ | tested | from the caller or the aggregate; 1 to $`4W`$ strings of 64 bytes, strictly rising; tested before any hash |
| | $`W`$ | formed | from the count of strings |
| | system byte | picked | a system of this form; it fixes the count $`k`$ of inner proofs, and each has $`W`$ positions or more, where position $`w`$ is the slot $`w`$ after the spare ones |
| | length of the aggregate | formed | at most the system byte, the $`k`$ bitmaps and the most words of the system, with the claims on the table, picked positions and any $`L`$ |
| | name, salt | formed | from $`L`$, by step 1 |
| check: entries | keys, messages | as the base | from the caller; lengths, forms and the caps on entries and blocks |
| | $`tr`$, $`\mu`$ | formed | from the bytes of key and message; $`tr`$ lies in $`L`$ |
| | $`k`$ bitmaps | picked | one for each proof of the system; length, range and order of records as in the base; none is empty, and each entry is set in one or more |
| | position of a set entry | formed; picked if $`n_r \gt 1`$ | by the map, among the positions of its key; no two entries of one proof share one |
| | $`W`$ records of each proof, key digests, digest | formed | the fixed entry at all other positions; under the salt, in the order of positions |
| check: verdict | point of each claim on the table | free | with each coin that the claim reads |
| | outer proof | as the base | on system, name and statement |
| | matrices | formed | by step 2, once the outer proof has passed; none is missing; all other slots read zero |
| | values of each claim | tested | $`\mathsf{Acc}`$, on the matrices at this point, modulo both primes of $`P`$: all values that the ring check takes from the table (in the base $`A_0, \dots, A_{10}`$ of each half), one by one or batched by a coin that the inner transcript draws after them |
| | $`\mathsf{acc}`$ | tested | $`\mathsf{Acc}`$, on the fixed tables and on the $`W`$ records of each proof; the check then returns the entries, and never the fixed one |
| circuit: inner verifier | $`W`$, name, salt, digest | formed | the first message holds $`W`$, name and digest; each of the first $`W`$ positions needs a signature |
| | digest words, roots, messages, openings | as the base | under the salt; the commitment to the table, its root and its opening leave |
| | claim on the table | formed | its own point and values, equal to the statement's |
| circuit: fold | salt, digests, claims | formed | digests first; it also takes each claim on the entries; the result is $`\mathsf{acc}`$ |
| keep, and load after a restart | matrices, key digests | picked | its own store: matrices under name and position, for a list of the caller or after an accepted call, and key digests under the salt and the 1,952 bytes of the key, all as this call formed them |
| prove, check an inner proof, aggregate | $`L`$, entries, picked positions, signatures, inner proofs | as the check and the base | one $`L`$ and one class for all; at most $`k`$ entries at a position over all proofs |

**Table A.** Name, salt and table from the key list.

**Definition 6.1** (inner game, many tables). Fix a batch size $`B_t \ge 1`$. At the $`j`$-th call $`\mathsf{New}(L, w)`$, the challenger draws a table of $`W`$ matrices as in a world, with $`\Lambda\mathbf{I}`$ at position $`w`$ and trapdoor number $`\lceil j/B_t \rceil`$, and then a uniform name and salt. It shows name, salt, trapdoor and any matrix on request. $`\mathcal{Z}`$ ends with a call $`j`$, a system in which each inner proof has $`W`$ positions or more, entries placed by step 4 on that call's list, the claims on the table, $`\mathsf{acc}`$, a witness, and an inner proof with its entry $`(\mathsf{pk}, M')`$ at that call's position. The challenger writes the statement under that call's name and salt, for this system. $`\mathcal{Z}`$ wins if $`\mathcal{R}_{\mathrm{out}}`$ holds, $`\mathsf{Acc}`$ accepts on the call's table, and $`\mathsf{Dec}`$ gives no signature that $`\mathsf{Vf}`$ accepts on $`(\mathsf{pk}, M')`$.

This is Definition 6 with positions for addresses and one table per list. The table is drawn before name and salt, so it cannot be fitted to the challenges of an inner proof. Theorems 5.2 and 5.5 cover the game with $`J (Q + Q_{\mathrm{salt}}) Q_{\mathrm{salt}} 2^{-512}`$ added to $`\xi_0`$: read a first message against the table of its name, and call a run free if a new name equals an older one or stands in an older first message. They take the round errors of an inner proof with a held table, which are a sketch.<sup>sketch</sup>

**Theorem 6.2.**<sup>proof</sup> Let a classical $`\mathcal{A}`$ with $`m \ge 1`$ bits of advice win Definition 1 with chance $`\varepsilon`$, with at most $`Q_{\mathrm{salt}}`$ calls of $`H_{\mathrm{salt}}`$ in a run. Put $`n_b = \lceil Q_{\mathrm{salt}} / B_t \rceil`$, and let MLWE show $`2 W B_t`$ samples, for the largest $`W`$ that the length of a list gives. There are programs beside $`O`$, each of which takes the same advice and runs $`\mathcal{A}`$ once, with

```math
\varepsilon \le 2.02 \Big[ \varepsilon_{\mathrm{ext}} + \sum_u \big( \mathsf{Adv}^{\mathrm{uf}}(\mathcal{B}_u) + 2 n_b \mathsf{Adv}^{\mathrm{mlwe}}(\mathcal{D}_u) + \mathsf{Adv}^{\mathrm{in}}(\mathcal{Z}_u) \big) \Big] + 5.34 m U Q_{\mathrm{key}} \varepsilon_{\mathrm{key}} + 2^{13.6} m Q_h^2 2^{-512} .
```

*Proof.*

1. *Extract.* The chain is $`tr`$, then $`\mathsf{nm}`$, then $`\mathsf{st}`$, and the cells of $`H_{\mathrm{mat}}`$ name $`\mathsf{nm}`$. Theorem 4.1 applies. Let $`\mathsf{W}_u`$ be $`\mathsf{W}`$ with the first fresh entry under key $`u`$.
2. *Plant.* Number the lists that hold $`tr_u`$ by their first calls, and cut them into batches of $`B_t`$. World $`u`$ draws one trapdoor per batch. It writes a matrix over each stream with $`w \lt W`$ under such a list's name at the stream's first call, with $`\Lambda\mathbf{I}`$ at the position of $`tr_u`$, which the record shows. With no clash no stream is read before its record. A hybrid step moves one row of $`\mathbf{G}'`$ in one batch, as in Lemma 4, and reads at most $`2WB_t`$ samples, by table, position and column. There are $`2n_b`$ steps, and the first hybrid is the fresh game by Lemma 3. $`\mathcal{D}_u`$ picks a step at random, makes all keys, answers fresh cells itself, passes the others to $`O`$, and decides $`\mathsf{W}_u`$ from its log.
3. *Split.* In world $`u`$ the check read a planted table, and the fresh entry stands at the one planted position of its inner proof. The batch's $`\mathbf{K}`$ is a trapdoor there, whatever keys stand elsewhere. Decode that digest. $`\mathcal{B}_u`$ embeds its key, plays as in Theorem 1, and wins if $`\mathsf{Vf}`$ accepts. $`\mathcal{Z}_u`$ makes all keys, calls $`\mathsf{New}`$ at each new list that holds $`tr_u`$, takes name, salt and table from its challenger, and wins if $`\mathsf{Vf}`$ rejects. $`\square`$

*What the proof reads.* Step 1 reads the own form, the outer proof on system, name and statement, that $`tr`$, name, salt and identifier are formed, and that $`tr`$ lies in $`L`$. Steps 2 and 3 read the length and order of the strings of $`L`$, that $`W`$, positions and matrices are formed, with none missing and none kept under another name, that a kept key digest is the one that this call forms, and that each entry is set in one of the $`k`$ proofs that the circuit runs. The strings of $`L`$, the system, bitmaps, picked positions, claims, $`\mathsf{acc}`$ and all proofs are the attacker's, and $`\mathcal{Z}_u`$ hands them on. The challenger of Definition 6.1 repeats the other rows of the check. If check and game both drop one of them, or a row of the circuit, the theorem stays true and the game may be easy to win (Table E).

*Cases that add no term.* Corrupted keys keep their lists fresh. A key with several messages takes several inner proofs. Allowing $`n_r`$ places for one key in an inner proof multiplies the sum by $`n_r`$. The count of Lemma 1 stays under $`\Lambda/2`$, as Lemma 2 needs, up to 5,990 positions. The ring digest takes one hop for two, and needs $`W \le 1988`$.<sup>[computed](../code/calc/security/recursion-advice.py)</sup>

For $`U = 2^{12}`$, $`2^{20}`$ and $`2^{28}`$, the bound of Theorem 6.2 bears $`m = 2^{102}`$, $`2^{97}`$ and $`2^{93}`$, three bits below a plain list. If a list of 3,840 is counted as a single call, 10.5 bits are lost. With keys from 192-bit seeds, $`2^{29}`$ remains ($`2^{32}`$ for a list). At $`W = 960`$, roughly $`2^{17}`$ samples per trapdoor keep the contribution of the hop, taken in isolation, below an eighth of the target, and roughly $`2^{19}`$ keep the figures above with the hop included in the sum. Under counted work, the same proof has factor 1 and the sum of Lemma 3.3, and it bears $`Q_0 = 2^{184}`$ from roughly $`2^{62}`$ samples per trapdoor upward, at the same $`W`$ (the script uses $`2^{65}`$).<sup>[computed](../code/calc/security/recursion-advice.py)</sup>

A reduction generates the keys, keeps the log, runs $`\mathsf{Ext}`$ once and looks up each listed $`tr`$ among $`U`$. For every stream that is called it also computes a planted matrix, at roughly $`2^{29.4}`$ gates ([costs](aggregate-costs.md#2-a-reduction-at-most-doubles-the-attacker)).<sup>[estimated](../code/calc/aggregate/reduction-costs.py)</sup> Since one call can reach any block of a stream, the reduction may be $`2^{12.2}`$ times the attacker. Relative to Theorem 4, the forgers number $`U`$ rather than $`WU`$, a gain of 9.9 bits at $`W = 960`$. Offsetting this are one bit for the factor and these 12.2 bits, for a net loss of 3.3 bits when $`U \le 4W`$. With more keys the loss diminishes, as a stream is planted in at most $`4W`$ worlds. The figures above treat only the attacker's calls as trials of seeds. If the reduction's gates were also counted, they would read $`2^{91}`$, $`2^{94}`$ and $`2^{93}`$ at $`W = 960`$.<sup>[computed](../code/calc/security/recursion-advice.py)</sup>

## 7. The other forms

Each corollary below bounds $`\Pr_F[\mathsf{W}]`$ in Theorem 4.1. Every reduction answers fresh cells itself and forwards the others to $`O`$.

### Advice that does not read the table

**Corollary 7.1** (unregistered keys, table after the advice).<sup>proof</sup> Let the advice be computed without reading $`H_{\mathrm{mat}}`$, and let MLWE show $`2W`$ samples. With $`\Delta`$ from the first row of Table 2 and the game of Definition 5.1,

```math
\varepsilon \le 2.07 \Big[ \varepsilon_{\mathrm{ext}} + 2^{-230} + \sum_{u, w} \mathsf{Adv}^{\mathrm{uf}}(\mathcal{B}_{u,w}) + \sum_w \big( 2 \mathsf{Adv}^{\mathrm{mlwe}}(\mathcal{D}_w) + \mathsf{Adv}^{\mathrm{in}}(\mathcal{Z}_w) \big) \Big] + \Delta .
```

*Proof.* Let $`O`$ hold $`H_{\mathrm{out}}`$ and $`H_{\mathrm{salt}}`$, and let each round draw $`H_{\mathrm{mat}}`$ with its coins. Some stream of the table is short with chance at most $`2^{-230}`$ ([main proof, section 7](aggregate.md#7-unregistered-keys)). World $`w`$ plants before $`\mathcal{A}`$ starts, as in Theorem 4. At a fresh cell that gives a salt or an identifier, $`\mathcal{Z}_w`$ calls $`\mathsf{Salt}`$ on the cell's string, takes these 443 bits and draws the others. The inner proof that covers the fresh entry has a list with an honest $`tr`$, so its salt is recorded, and the cell that gives $`\mathsf{id}`$ and the fold's salt is fresh. $`\square`$

Theorem 5.2 and Lemma 5.6 bound this game for a uniform function. The corollary is also valid if the verifier *holds* the table and tests the claim on it natively, as in step 5 of section 6. In that case no tree is built, and the first event of Definition 5.1 does not arise. Theorem 5.2 needs, in that setting, a name that is drawn with the table and held in each first message, as for Definition 6.1. The game is Definition 5.1 with this name and the claims on the table, and its ideal bound includes the round errors of an inner proof with a held table ([section 6](#6-name-salt-and-table-from-the-key-list)).<sup>sketch</sup> For a constant table the hypothesis fails in both forms. With the tree, a short string forges in that case (Proposition 8.3). With a held table, no such string is known to us, and there is no proof.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| start | form, systems, source | trusted | the description |
| take the table, once | name, matrices | trusted | the authentic word of the source, which names this description; it drew both once, after the advice and uniform, and hands the same bytes to all: 512 bits, and one matrix modulo $`P`$ for each position of the largest system |
| load after a restart | name, matrices | formed | its own store |
| check | system byte | picked | a system of this form |
| | length of the aggregate | formed | at most the system byte, the bitmaps and the most words of the system, with the claims on the table |
| | name, matrices | formed | the statement holds the name in place of the root |
| | point and values of each claim on the table | free; tested | as in Table A, on the positions that this list uses |
| | entries, bitmaps, counts, salts, digests, identifier, claims on lists, $`\mathsf{acc}`$, outer proof | as the base | each list's claim stays in the statement; kept key digests as in Table A |
| circuit | name | formed | in the first message, in place of the commitment |
| | claim on the table | formed | as in Table A |
| | all else | as the base | |
| prove, check an inner proof, aggregate | name, matrices, entries, signatures, inner proofs | as the check and the base | the check of an inner proof tests the claim on the table natively |

**Table B.** A held table. The hop reads the rows on the table, the own form and the matrices of the check. Points are free, since the circuit ties them to its own draws. Work after the table is shown counts in $`Q_h`$ and $`Q`$. Corollary 7.1 does not cover a table that is expanded from a short value or replaced in time. Table D serves these cases.

**Corollary 7.2** (registered keys).<sup>proof</sup> Let the advice be computed without reading $`H_{\mathrm{mat}}`$. Then $`\varepsilon \le \varphi [ \varepsilon_{\mathrm{ext}} + \varepsilon_{\mathrm{old}} + \sum_u ( 2\mathsf{Adv}^{\mathrm{mlwe}} + \mathsf{Adv}^{\mathrm{uf}} + \mathsf{Adv}^{\mathrm{in}} ) ] + \Delta`$, with the game of Definition 6 and the row of Table 2 for the kind of salt.

*Proof.* World $`u`$ plants after the keys and before $`\mathcal{A}`$ starts, as in Theorem 3. For hashed salts, $`\mathcal{Z}_u`$ asks its challenger at the first call on each list that holds an honest $`tr`$. The winning list is one of these. $`\square`$

The second form of Theorem 3 carries over by the same step, with its game on sets of addresses, because the set is also drawn after the keys and before $`\mathcal{A}`$ starts. Tree Moraine takes this step too, using [the tree game](aggregate-tree.md#4-the-tree-game) instead of the inner game.

A change of form makes it possible to drop the hypothesis on the advice. The key at index $`j`$ of a registered list would take its matrices from $`H_{\mathrm{mat}}(\mathsf{nm}, j)`$, for a name that comes from a hash of the list, or is drawn with the salt and recorded in $`\mathsf{cm}`$. The check differs only in how it parses that field. Addresses and their clashes drop out. Theorem 6.2 continues to hold with $`\varepsilon_{\mathrm{old}}`$ in the bracket, the factor and $`\Delta`$ of Table 2 for registered keys, tables with up to $`4W`$ matrices, batches as there, and registration's tree inside the inner game.<sup>sketch</sup> A key's matrices would differ from list to list, leaving registration nothing to reuse.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| intake | a key | tested | 1,952 bytes; its $`tr`$ is formed and not taken, and the earlier key stays |
| load after a restart | taken $`tr`$ | formed | its own store, written in the act of the intake |
| register | keys, weights, kind | as the base | the test on equal $`tr`$ stays, and the test on addresses leaves |
| | name, salt | formed | one call of $`H_{\mathrm{salt}}`$ on all $`tr`$, or 512 and 448 uniform bits, drawn after the list is fixed and for this list only |
| | matrices, $`\mathsf{cm}`$ | formed | by the index in the whole list; no matrix is missing; $`\mathsf{cm}`$ holds the name in both kinds |
| rebuild | list, $`\mathsf{cm}`$ | as the base | name and salt from $`\mathsf{cm}`$, which must come out again |
| audit a hashed list | list, $`\mathsf{cm}`$, $`\mathsf{id}`$ | tested | $`\mathsf{cm}`$ opens under the $`\mathsf{id}`$ that checks take, the rebuild passes, and both name and salt equal the call of $`H_{\mathrm{salt}}`$ on the list |
| open, check | $`\mathsf{cm}`$ | as the base | lengths grow by eight words; $`\mathsf{id}`$ covers the name, which the check does not read |

**Table C.** Registered lists with matrices under a name.

### A salt for each period

Consider a beacon that gives a value at the start of each of $`n_p`$ periods, and a hash $`H_{\mathrm{salt}}`$ that maps it to a name and a salt. The name keys the table and is the identifier in $`\mathsf{st}`$, which also covers the entries' digests. Every inner proof of the period, the digests of keys and lists, the fold and the tree over the table are run under the salt. The check reads the value from the beacon and derives the name and salt. It builds the table and tree, or obtains the root from a source it trusts to do so. This form requires three conditions. First, the beacon is independent of $`O`$, has min-entropy $`\lambda_p`$ given everything before it, and can be sampled by a reduction. Second, a party that picks among $`n_R`$ values counts as $`n_R`$ periods, because all values are recorded and planted, provided the values offered do not follow from earlier picks or are uniform given the past. Third, the check rejects old periods; otherwise a period lasts as long as checks accept it.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| start | form, systems, beacon, schedule of periods, length of the window, any source of roots | trusted | the description |
| check: the period | the time | trusted | its clock, read at each check and after a restart, and never from an aggregate or a store |
| | number of the period | picked | it has begun, and lies in the window that ends now |
| | value | trusted | the authentic word of the beacon, which holds this number and names this description, under the three conditions |
| | name, salt | formed | from the value |
| | system byte | picked | a system of this form |
| | length of the aggregate | formed | at most the system byte, the bitmaps and the most words of the system, with the number and any words of beacon and source |
| | root for the class of the system | formed, or trusted | from the matrices $`H_{\mathrm{mat}}(\mathsf{nm}, w)`$ and their tree, with no matrix missing; or the authentic word of the source, which names this description and holds name, class and root |
| check: the rest | key digests, digests of lists, identifier | formed | under the period's salt; the identifier is the name |
| | entries, bitmaps, counts, claims on lists, $`\mathsf{acc}`$, outer proof | as the base | one salt stands in the statement for all salts of the base |
| circuit | salt, root | formed | tree, root, inner proofs and fold run under this salt, and no salt is a constant |
| keep, and load after a restart | matrices, roots, key digests | picked | its own store: matrices under name and position, roots under name and class, and key digests as in Table A, each once its row has passed |
| source of roots | number, class | picked | as the check; it reads the value from the beacon, and builds and refuses as the check does |
| prove, check an inner proof, aggregate | number, value, root, entries, signatures, inner proofs | as the check and the base | one period for all |

**Table D.** A salt for each period. The number of the period is the attacker's choice within the window, which the proof bears, since all tables are planted. Values that follow from a key older than the precomputation have no entropy against advice. An aggregate ends with its window.

The salt now comes before keys and lists, so the inner game is a new one, which plants by position as Theorem 4 does. $`\mathcal{Z}`$ names a position $`w`$. For each of the $`n_p`$ periods the challenger draws a table with $`\Lambda\mathbf{I}`$ at $`w`$ under one trapdoor, then a salt, and builds the tree. $`\mathcal{Z}`$ picks keys and lists last, and wins in any period, as in Definition 5.1. All three events lie under the period's salt, which follows the table. The proof of Theorem 5.2 does not use the order of salts and lists, so its bound carries over with $`Q_{\mathrm{salt}} = n_p`$.<sup>sketch</sup>

**Corollary 7.3.**<sup>proof</sup> The bound of Corollary 7.1 holds for all advice, with this game, the factor 2.02, $`2 W n_p`$ samples and $`\Delta = 7.5 m n_p Q_h 2^{-\lambda_p} + 2^{13.6} m Q_h^2 2^{-512}`$. Here $`Q_h`$ counts one call for each value that is shown.

*Proof.* The beacon's values are a source that is shown during the run. The chain is value, name, $`\mathsf{st}`$, and the cells of $`H_{\mathrm{mat}}`$ name the name. World $`w`$ plants at position $`w`$ of each period's table. $`\square`$

With $`2^{32}`$ periods, 256 bits of min-entropy bear $`m = 2^{83}`$, 192 bits bear $`2^{19}`$, and 128 bits bear none.<sup>[computed](../code/calc/security/recursion-advice.py)</sup> Work within a period is counted in $`Q_h`$ and $`Q`$, including work done before the keys are made, and at the inner proofs it benefits all keys and messages of that period.

### Counted work

A program *in two stages* runs a first stage before its challenger makes the key or reveals a salt, and retains any state. Taken together it is an ordinary program of the joint size, and without advice a plain program can sample $`O`$ lazily. Hence the premises below add nothing as statements and differ only in cost. The figures charge an offline call its $`2^{17.2}`$ gates, as for a program beside $`O`$. A plain program files each call in a memory of $`Q_0`$ entries that is read by address, for which [Table G1](../security/recursion-inner-game.md#security-target-in-gates) allows $`2^{20.3}`$ gates. At that price $`2^{182}`$, $`2^{184}`$ and $`2^{186}`$ below stay, the hop of Table 3 bears $`2^{227}`$, and the figures with offline gates counted in full fall from $`2^{112}`$ and $`2^{116}`$ to $`2^{109}`$ and $`2^{113}`$. Theorem 6.2 then needs $`2^{65}`$ samples per trapdoor for $`2^{184}`$, and bears $`2^{181}`$ at $`2^{62}`$.<sup>estimated; [computed](../code/calc/terms/aggregate_precomputation.py)</sup>

**Corollary 7.4** (unregistered keys, constant table).<sup>proof</sup> Let the offline stage have $`g_0`$ gates and $`Q_0`$ calls, after $`O`$ is drawn and before the keys are. Count the key hashes in its calls by $`Q_{\mathrm{key},0} \le 2Q_0`$. Then

```math
\varepsilon \le \varepsilon_{\mathrm{ext}} + 2^{-230} + \Delta_0 + \sum_{w} \Big( 2\mathsf{Adv}^{\mathrm{mlwe}}(\mathcal{D}_w) + \sum_u \mathsf{Adv}^{\mathrm{uf}}(\mathcal{B}_{u,w}) + \mathsf{Adv}^{\mathrm{in}}(\mathcal{Z}_w) \Big),
```

with $`\Delta_0 = U Q_{\mathrm{key},0} \varepsilon_{\mathrm{key}} + 5 (Q_0 + Q_h) Q_h 2^{-443}`$. $`\mathcal{D}_w`$ runs both stages on its samples. $`\mathcal{B}_{u,w}`$ runs the offline stage before it gets its key. $`\mathcal{Z}_w`$ plays Definition 5.1, and runs it after the table is shown and before its first call of $`\mathsf{Salt}`$.

*Proof.* World $`w`$ plants its table before the offline stage. This reads no key, so the order of events stands, and Lemmas 3 and 4 hold for both stages together. The fresh game and $`\mathsf{Ext}`$ read only the online log. No reduction stores offline calls, since it passes them to $`O`$. The split is that of Theorem 4, and $`2^{-230}`$ pays for a short stream of the table ([main proof, section 7](aggregate.md#7-unregistered-keys)). $`\square`$

| Term, summed over 1,008 positions | Read as | Bears $`Q_0`$ up to |
|-|-|-|
| forgers and $`\Delta_0`$ | offline work helps only through seeds | $`2^{182}`$ |
| forgers | offline gates count as online gates | $`2^{112}`$ |
| hop | $`g_0 = 2^{17.2} Q_0`$ gates against the lattice problem | $`2^{230}`$ |
| inner game | Lemmas 5.3 and 5.6, for a function | $`2^{295}`$ |
| inner game | a term $`Q_0^2 2^{-507}`$ for chaining values on a permutation (sketch) | $`2^{222}`$ |

**Table 3.** The terms of Corollary 7.4 for the ring digest.<sup>[computed](../code/calc/security/recursion-advice.py)</sup>

With $`Q_0 = 2^{182}`$ the offline stage has $`2^{199}`$ gates, close to the cost of one forgery, so this figure relies on the heuristic of section 2, as the figure for a list does. The same bound, without the term for the tree, holds for a held table (Table B, with the table formed as in the base and a constant for the name; its ideal bound includes the round errors after Corollary 7.1).<sup>proof; sketch for the ideal bound</sup>

In Corollary 7.4 the attacker's text is fixed before $`O`$ is drawn. For a deployed table it consequently covers programs whose text contains no more than what $`Q_0`$ calls can find. Over all programs of a given size, no such bound holds (Proposition 8.3). Keyless hashes are read here as in [Rogaway, 2006](https://eprint.iacr.org/2006/281): short programs that win exist, and the claim covers those that people can write.

**Corollary 7.5** (registered keys).<sup>proof</sup> Theorem 3 holds under counted work with $`\varepsilon_{\mathrm{old}} + \Delta`$ added, for programs in two stages, where the first stage of $`\mathcal{B}_u`$ is shown the address of its key.

*Proof.* An offline stage can read all $`2^{64}`$ addresses, so world $`u`$ must be planted before it. In the fresh game the keys are independent of that stage, so draw them first. $`\mathcal{D}_u`$ runs both stages on its samples. $`\mathcal{B}_u`$ needs only the address to plant. $`\mathcal{Z}_u`$ makes all keys, names the address, and asks for no salt in the first stage. $`\square`$

The second form of Theorem 3 carries over, with its set of addresses drawn beside the keys, and so does tree Moraine, down to the tree game. The address does not help a search for seeds: $`Q_0`$ calls find $`Q_0 2^{-64}`$ seeds with that address, each of weight $`2^{-192}`$.<sup>estimated</sup> On this reading the bound bears $`Q_0 = 2^{184}`$ with hashed salts and $`2^{186}`$ with drawn ones, or $`2^{116}`$ if offline gates count in full.<sup>[computed](../code/calc/security/recursion-advice.py)</sup>

### One proof

**Corollary 7.6** (flat forms).<sup>proof</sup> For each flat form whose verifier holds the keys, $`\varepsilon \le 2.02 [ \varepsilon_{\mathrm{ext}} + \sum_u \mathsf{Adv}^{\mathrm{uf}}(\mathcal{B}_u) ] + \Delta`$ against all advice, and the same with factor 1 for counted work. The half-aggregate has [relaxed forgery](aggregate-flat-forms.md#3-the-half-aggregate-with-a-digest) in place of $`\mathsf{uf}`$.

*Proof.* The extracted witness holds a signature for each pair, or digits that unpack to one. So $`\mathcal{B}_u`$ plays as in Theorem 1, and needs no trapdoor. It passes the calls of $`H_{\mathrm{mat}}`$ to $`O`$. $`\square`$

Corollary 7.6 treats the digest of the keys as a function of its whole input. A single SHA-512 pass without a key would fail against advice (Proposition 8.6), which is why the specification keys this call with a name. For whole inputs the chain begins at the digest, and the reduction forwards the call for the name to $`O`$. Advice on the matrices of a flat form gives a classical attacker nothing; the digest is for the quantum proof, in which its hop runs into the obstacle of section 8. The registered flat form adds $`\varepsilon_{\mathrm{old}}`$ in the bracket, under the reading of its opening given in section 9 of the main proof.<sup>proof, [Theorem B7](aggregate-blocks.md#5-flat-forms-and-drawn-salts)</sup> Its tree of keys needs the list's name. Without the name, a proof would have to show that the rows are new even though the attacker picks most keys, and would then bear $`Q_0 = 2^{149}`$ at 256-bit digests.<sup>[computed](../code/calc/security/recursion-advice.py)</sup>

### What the names add

In the absence of names, Theorems 1 to 4 treat precomputation as calls, so the term $`Q_0 2^{-142}`$ bears only $`Q_0 = 2^{89}`$. An ideal inner hash gives somewhat more for unregistered keys under a single constant salt.

**Proposition 7.7.**<sup>proof</sup> Let $`H_{\mathrm{out}}`$ have no name in its labels, and let $`H_{\mathrm{in}}`$ be a uniform function under one constant salt, with a list's input counted by its blocks. Let the fold absorb the digests of the lists first, as it does for registered keys. Let $`Q`$ count the online calls of both hashes. Let the challenger of the inner game make key pairs after the first stage and hand them over whole, and count wins only at a position that holds such a key. Then extraction errs with chance at most $`Q_h \kappa + (Q_0 + Q_h)^2 2^{-257} + \varepsilon_{\mathrm{in}}`$, and the inner game is won with at most $`\varepsilon_{\mathrm{in}} = Q \kappa_{\mathrm{in}} + 161 (Q_0 + Q)^2 2^{-449} + U Q_0 \varepsilon_{\mathrm{key}}`$.

*Proof.* Follow Lemmas 8 and 6 over all calls of both stages, with the offline log. Read each digest of a key in a list, and each digest of a list in a statement, as a pointer. Hits give the square terms. It remains to show that the lucky call is online. But for the last term no offline call hashes an honest key, so its digest comes from an online call. With no hit a pointer resolves to an older call. So the digest of the list is online, and so is each round of each chain that holds it. $`\square`$

With $`H_{\mathrm{in}}`$ fixed, the extraction step needs a premise: the digest of a list that holds a later key cannot be guessed. Proposition 7.7 bears $`Q_0 = 2^{102}`$ with reductions that store the offline log, and $`2^{181}`$ once the outer calls hold $`\mathsf{st}`$. It further shows that, unless it breaks a lattice problem or guesses a key, a string that forges with probability $`1/2`$ needs at least roughly $`2^{128}`$ calls of $`H_{\mathrm{out}}`$ or $`2^{215}`$ of $`H_{\mathrm{in}}`$.<sup>[computed](../code/calc/security/recursion-advice.py)</sup> The strings of section 8 approach both.

## 8. Attacks and gaps in the proofs

This section shows what happens without the names and salts, and where no name helps. All strings are collisions or second preimages, found by generic search. The three-pair part of Proposition 8.1 runs on the crates, with the salt dropped and digests of 64 bits. Propositions 8.3 to 8.6 run in models.

### Trees with no name open late

In an opening, positions and a batching challenge are drawn, rows are read with their Merkle paths, and the folded rows are added to a running claim. The rows are not absorbed into the transcript, and the proof finishes with one linear test. Because of this, a prover that holds two rows with one digest can wait until after all challenges to choose between them. We demonstrate this on the inner proof for unregistered keys with 1,024 slots, using one constant salt. No input other than the row and its length goes into a row's digest, and nothing other than its children goes into a node's. Rows in the five arrays are 119, 128, 14, 34 and 128 words long, and the arrays receive 104, 64, 72, 72 and 44 queries ([opening](../specs/aggregate-inner-proof.md#9-the-opening), [parameters](../specs/unregistered-keys.md#5-the-inner-verifier)).

**Proposition 8.1.**<sup>proof, [model](../code/calc/security/recursion-open-late-inner.py)</sup> Let all chains of $`H_{\mathrm{in}}`$ run under one constant salt, and let challenges be uniform. A program that holds a pair of rows with one digest for each of the lengths 128, 119 and 14 makes an accepted aggregate for any list, but for $`2^{-25}`$, at the cost of one honest run. With the first two pairs it needs $`2^{44}`$ more calls for each inner proof.

*Proof.* Let $`L`$ be the list. The forger makes a list $`L^\ast`$ of the same length from a key of its own, with valid signatures and the honest witness. It commits each array for which it holds a pair as a tree whose rows all have that digest. It sends the honest messages for $`L^\ast`$, on the transcript that holds the digest of $`L`$ and these trees.

*The tests before the opening.* There $`L`$ enters only through its digest, which is hashed, and through one value $`v_L`$ of its public words at a drawn point. The trees enter only through their caps, which are hashed. With $`v_{L^\ast}`$ for $`v_L`$ each test would pass by completeness. The forger uses the true $`v_L`$, so the gap $`v_L + v_{L^\ast}`$ enters a batched claim, and each sumcheck round multiplies a gap by its challenge. Three tests lie on its way. Each is affine in a value that the prover sends just before it, with a coefficient that is not zero but for $`2^{-240}`$.

At the test on the carried claims, shift the carried value of this link. At the closing test on the circuit's tables, shift the claimed value $`v`$ of the first array and run the closing rounds honestly on it, so that the table values stay true. At the test on the 64 bit sums, shift one sum.

*The last test.* No challenge reads a row, and no round of the opening has a test, so the forger sends any messages. The gap of the last test is $`g_0 + \sum_q \beta_q g_q`$ for its choices $`\beta_q \in \lbrace 0, 1 \rbrace`$. Here $`g_q`$ is a product of later challenges, a power $`\gamma^{e_q}`$ of the batching challenge, and the fold of the difference of the pair. In one tree the $`g_q`$ are $`\varrho\gamma^j`$ for at most 104 consecutive $`j`$, which are independent over $`\mathrm{GF}(2)`$ unless $`\gamma`$ lies in $`\mathrm{GF}(2^{64})`$.

Let $`A`$ and $`B`$ be subspaces of $`E = \mathrm{GF}(2^{256})`$ of dimensions $`a`$ and $`b`$, and let $`\varrho`$ take each value with chance at most $`7/\lvert E \rvert`$. A union over pairs gives $`A \cap \varrho B \ne 0`$ with chance at most $`7 \cdot 2^{a + b - 256}`$. By the trace form, $`A + \varrho B \ne E`$ has at most $`7 \cdot 2^{256 - a - b}`$.

The fold of a difference is a multilinear polynomial in at most 7 challenges. It is constant only if all 32 elements of the difference of length 128 agree, and then the product of the second fold's challenges, which multiplies the gaps of the first fold, takes its place. Add the trees in the order second fold, first fold, second array, first array. At each step these challenges are independent of the span so far, so the 284 vectors span $`E`$ but for $`2^{-25}`$. With 212 vectors, a new message in the last round makes the claim that the test asks for uniform, at one call, and it lies in the span with chance $`2^{-44}`$.

All claims that the inner verifier leaves are true, so the fold and the outer proof are honest. $`\square`$

On the crates, with the salt dropped and digests of 64 bits, the forger with three pairs reaches an accepted aggregate, with 284 openings. The form with two pairs is not played there.<sup>[measured](../code/experiments/attacks-moraine/variants/inner-salt.out)</sup> [The model](../code/calc/security/recursion-open-late-inner.py) starts at the opening, and of the three earlier tests it has only the one on the bit sums. There the opening accepts random claims in 20 of 20 runs, at rank 256, and refuses them under a later salt. With two pairs the rank is 212. The search for the last message took 15 to 290 trials at 8 missing bits and 2 to 60 at 4, so $`2^{44}`$ is scaled from these and not run.<sup>[measured](../code/calc/security/recursion-open-late-inner.py), scaled</sup>

The outer trees hold a position in each call, which limits the use of a collision to one node, and roughly 2,000 of them do the same work (see the sketch in [the page on precomputation](../security/precomputation.md#position-dependent-hashing-in-the-outer-trees)).

### A constant table

**Lemma 8.2.**<sup>proof</sup> Let one index of a set have uniform matrices $`(\mathbf{G}, \mathbf{G}')`$. Then a trapdoor for the set at a given index, in the sense of Definition 5, exists with chance under $`2^{-30306}`$.

*Proof.* For each of the $`3^{8192}`$ matrices $`\mathbf{K}`$, all 1,024 coefficients of $`\mathbf{G}' - \mathbf{K}\mathbf{G}`$, less $`\Lambda\mathbf{I}`$ at the planted index, lie in $`[-6, 6]`$ with chance $`(13/P)^{1024}`$. $`\square`$

For the ring digest the same count, with $`3^{4096}`$ secrets and 4,096 coefficients, gives under $`2^{-166000}`$.

A reduction that decodes must therefore rewrite the matrices at each index whose digits the prover may choose. We expect that no other decoder helps, since 41 indices with uniform matrices give more free bits than a digest has, in each set of its columns ([main proof, section 5](aggregate.md#5-two-layers)).<sup>[computed](../code/calc/aggregate/overview.py)</sup> Advice can read any cell that does not follow an honest key or later randomness. This covers a constant position, and the address of an attacker's key at any length.

The hop does not hold at such cells. At $`W = 960`$, tables with a trapdoor make up a fraction below $`2^{-41545445}`$,<sup>[computed](../code/calc/security/recursion-advice.py)</sup> and with a share that small, one bit of advice tells them apart from uniform tables. The proof has a gap here, but no forgery follows from it. Because we expect almost all digests to be true under uniform matrices, a bound would need to assume that the inner proof demonstrates knowledge under a concrete hash.<sup>sketch</sup>

A tree over the table does give a forgery, whatever else is salted.

**Proposition 8.3.**<sup>sketch, [model](../code/calc/security/recursion-table-row.py)</sup> Let the table be committed under a constant salt, and let $`H_{\mathrm{in}}`$ be a uniform function. But for $`e^{-16}`$ there is a string of 57 bytes with which one honest run of the provers forges for any list.

*Argument.* The circuit takes the cap of the table's tree as free words that must hash to one constant digest. The inner verifier reads the point of a query from the power columns of the opened row, and nine bits of each half-word have no weight ([inner proof, sections 1, 3 and 5](../specs/aggregate-inner-proof.md#5-the-ring-check)). Take trees whose rows all carry one set of weighted values, with the powers of one point $`x_0`$. Set 452 bits with no weight, 226 under each of two digests of the cap, so that nearly all caps differ. Among the $`2^{452}`$ settings of these bits, one gives a second preimage of the constant digest. The string names it.

For each entry the forger picks any short $`\mathbf{z}`$ and any $`\mathbf{w}`$, and derives $`c`$ from $`\mathbf{w}`$, so that the Boolean circuit holds and the ring equation fails. One test merges the ring equations with those of the digest, and it is affine in eleven values that the table should fix. The forger picks them after the slot rounds, so that the test passes. It then commits a second array with two entries in each half that meet two linear equations: the claim on these values, and the value of the one row at $`x_0`$. All queries ask for that value, so the test on the table passes for each batching challenge. The prover's own trees are honest, and all claims that leave are true. $`\square`$

Over a function, $`2^{448}`$ trials are needed for the search. With a permutation, a meet-in-the-middle search through the capacity finds second preimages at all $`2^{22}`$ rows in about $`2^{300}`$ calls, for a string of 0.3 GB.<sup>sketch</sup> The attack would still work if the point were read from the position. Another 127 collisions, spread over seven levels of the tree, let each position open to 128 rows whose values form a progression. The 34 queries now supply 238 bits for a test of 207, a closest vector in dimension 34 passes that test, and the string lengthens to about 14 kB.<sup>sketch, [computed](../code/calc/security/recursion-routes.py)</sup>

### Other keys in the list

Keys chosen by the attacker are also in play, and for any digest that does not follow a fresh value, some pair of keys shares it.

Imagine a list digest that hashes pairs $`(\mathsf{kd}, \mu)`$, with $`\mathsf{kd}`$ a digest of the key under a constant salt, which a verifier could store (a *kept* digest). The attacker holds two keys sharing a $`\mathsf{kd}`$, plus a message prefix for each key, such that SHAKE256 reaches one state after either key's $`tr`$ and prefix. Any suffix now makes two entries with one pair, and $`2^{i}`$ lists end up sharing a digest. With honest trees, the forger proves a list it has built, and it decides which list only after the point of the claim on public words is drawn. Around 260 such entries are enough.<sup>sketch, [computed](../code/calc/security/recursion-routes.py)</sup> If the salt of the proof follows the hashes $`tr`$, the two keys must also agree on $`tr`$, and the effort for that is given below. This is blocked by taking key digests under the salt of the proof, which the victim's $`tr`$ makes fresh. A model over $`\mathrm{GF}(2^{48})`$ uses 58 entries to represent about 260 and grants the collisions. In it the attack forges with two keys and two message prefixes (1 of 1 runs). It also forges with two keys that share $`tr`$, on the base form and on a held table (2 of 2). With key digests under the proof's salt, all three fail.<sup>[measured](../code/calc/variants/aggregate_fresh_inputs.py)</sup>

**Proposition 8.4.**<sup>sketch, [model](../code/calc/security/recursion-fold-trap.py)</sup> Let each inner proof have its own salt, with key and list digests under it, and let the fold also take the claims on the lists' public words. Then two stored keys forge against any key, in an aggregate that also lists 270 entries under them.

*Argument.* Two keys exist with one $`tr`$ and with one digest under the salt of 270 copies of that $`tr`$, since a key has 15,616 bits and the two values have 960. Put the victim in the first inner proof and 270 entries under the two keys in the second. Salts, digests, names and the statement are the same for all $`2^{270}`$ choices of keys. The forger proves both inner proofs on lists of its own, carries their values of the public words, and folds honestly on that table. The check tests one value against the sum of both lists' tables at the fold's point. After that point is drawn, the forger picks the keys by linear algebra. $`\square`$

On functions, the search needs $`2^{480}`$ calls. In sponges with capacity 512, multicollisions ([Joux, 2004](https://doi.org/10.1007/978-3-540-28628-8_19)) lower this to about $`2^{273}`$, using inverse calls of the permutation and memory for two lists of $`2^{272}`$, since one search that takes the capacity from 0 back to 0 can be used seven times. If the last block's free bits also vary, the figure is about $`2^{270}`$.<sup>sketch, [computed](../code/calc/security/recursion-routes.py)</sup> A key is only 14 blocks long, which puts chained collisions without inverse calls at about $`2^{436}`$. A toy with capacity 24 finds the joint collision in 10 of 10 runs, at $`2^{15.8}`$ and $`2^{14.8}`$ calls of the permutation. On functions it needs $`2^{24.3}`$.<sup>[measured](../code/calc/security/recursion-sponge-toy.py)</sup> A second option on a sponge is 270 message pairs that collide one after another in the digest of the second list. This costs about $`2^{266}`$ with one sorted pool of values, or $`2^{272}`$ without memory. With 12 of every 16 places in the layout of the list's digest usable, 270 pairs occupy about 360 entries.<sup>sketch, [computed](../code/calc/security/recursion-routes.py)</sup> With 20 bits and 32 places, the search needed $`2^{16.5}`$ calls when it had the pool, and $`2^{20.5}`$ when it did not.<sup>[measured](../code/calc/security/recursion-sponge-toy.py)</sup> Granted the collisions, the attack forges in the model (1 of 1), and it fails when each list is tested separately.<sup>[measured](../code/calc/variants/aggregate_fresh_inputs.py)</sup> Testing the claim of each list at a point that belongs to that list prevents it, adding 32 bytes per inner proof. One salt derived from all keys would prevent it too, but no inner proof could then begin until the list is completely fixed.

### Absorbed rows

An alternative is to hash the opened rows, or one folded value per query, before the batching challenge. This stops the forger of Proposition 8.1. When the rows are absorbed, the model does not accept it (3 of 3 runs).<sup>[measured](../code/calc/security/recursion-open-late-inner.py)</sup> Propositions 8.3, 8.4 and 8.6 and the kept digests, whose rows are fixed in advance, are left untouched. The change also has no proof by presampling, where the oracle may be set in any way on some cells.

**Proposition 8.5.**<sup>proof</sup> Let rows be absorbed, and let challenges be uniform. There are $`2^{16}`$ rows such that, if $`H_{\mathrm{in}}`$ gives them one digest, the opening accepts any claim on the first array but for $`2^{-61}`$.

*Proof.* The code evaluates a column $`a`$ at row $`x \lt 2^{24}`$ as $`\sum_j a_j \prod_{i \in j} \mathrm{cm}(x \gg i)`$, and $`\mathrm{cm}(x \gg i)`$ lies in $`\mathrm{GF}(2^{16})`$ for $`i \ge 8`$. Fix a row $`\varrho_0 \ne 0`$. Let the entries $`j`$ with bits in 8 to 19 lie on the line $`\mathrm{GF}(2^{16})\varrho_0`$, and let the others be zero. Then each row of the codeword lies on that line, so one tree commits to all these codewords. The prover picks one once the single claim on the first array is known, and is honest from there on.

The claim is linear over $`\mathrm{GF}(2)`$ in the entries. The line alone gives a subspace $`V_0`$ of $`E`$ of dimension 16, but for $`2^{-230}`$. Each further bit of $`j`$ gives $`V_{i+1} = (1 + r) V_i + r V_i`$ for a new challenge $`r`$. Take $`\varrho = r/(1 + r)`$ in the two bounds on subspaces. Five bits give the dimensions 32, 64, 128, at least 192 (from a subspace of dimension 64, but for $`7 \cdot 2^{-64}`$), and 256. $`\square`$

With the first two fixes in the proof of Proposition 8.1 in effect, the claim on the first array is the only false one. A uniform function has no such line, because there are at most $`2^{7616}`$ of them. A count of subspaces shows that it has no smaller set of this kind either.<sup>estimated</sup> In this light, Proposition 8.5 excludes one kind of proof and produces no forgery. On a small schedule, the model accepts when $`2^8`$ rows are fixed in this way, and does not accept with two fixed rows or with none.<sup>[measured](../code/calc/security/recursion-open-late-inner.py)</sup>

### Lists that share a name

The theorems above model $`O`$ as a function of complete inputs. SHA-512 processes blocks one after another, and two inputs that reach one inner state keep colliding under any common suffix. The consequence is that a call binds its input against advice only if none of the blocks before the first fresh value is filled by the attacker. Tree calls, round calls and the identifiers of registered lists all satisfy this. A name hashed from a list does not satisfy it, because the attacker can insert keys it controls in front of all the honest ones. If $`i`$ collisions in a row are stored, as in Joux's multicollisions, then $`2^i`$ lists of equal length share a name, no matter which keys follow. The name is fresh all the same, but the list is not bound by it.

Most forms bind the keys again under the fresh name or salt, using either key digests or a tree. The flat forms where the verifier holds the keys must do the same. In those forms the keys reach the check in no other way than through the following:

- their digest
- the values $`\mu_j`$
- the matrices at their addresses
- six sums $`A_0, \dots, A_5`$, which the verifier computes after the point of the ring check is drawn ([specification](../specs/moraine-flat.md#5-the-verifier), step 4)

The only binding left would be a digest computed in one pass, and that digest fails.

**Proposition 8.6.**<sup>sketch, [model](../code/calc/security/recursion-late-keys.py)</sup> Let SHAKE256 and the compression function of SHA-512 be uniform functions, and let challenges be uniform. Take a whole flat form at category 1 with 1,024 slots, let the digest of the keys be one pass with no key, and fix the count of keys. There is a string of 188 kB with which one honest run of the prover and about $`2^{28}`$ steps forge under all honest keys of a list, if the list begins with 736 keys of the forger's choice.

*Argument.* For each of the first 736 places the string gives a pair of entries. The two keys have one $`\rho`$, differ in one block of $`\mathbf{t}_1`$ and leave SHA-512 in one state, and the two messages give them one $`\mu`$. So all $`2^{736}`$ choices give one digest and one first message. Four seeds of at most 64 bytes fix a pair. The forger makes secret keys of its own under the $`\rho`$ of each slot, the victims' included, signs each $`\mu_j`$, and proves honestly for these keys on the transcript of that digest.

The sums $`A_0`$ to $`A_4`$ read only the $`\rho`$ of each slot. The sum $`A_5`$ is linear in each $`\mathbf{t}_1`$ and lies in a field of $`q^6`$ elements. When the point is drawn, the forger picks one entry of each pair so that $`A_5`$ takes the value of the proved keys. These are six equations modulo $`q`$ in 736 bits, which the algorithm of [Wagner, 2002](https://doi.org/10.1007/3-540-45708-9_19) solves on 32 lists of $`2^{23}`$ sums. With a digest the forger proves on the matrices of the list's addresses. The two keys of a pair must then share an address, which about $`2^{65}`$ calls on their common end give. $`\square`$

The search takes $`2^{267}`$ calls. Fewer pairs leave more steps, such as 184 pairs and $`2^{48}`$ steps, and 672 pairs serve category 3 in $`2^{46}`$ steps. If all entries have one message, the two keys must share $`tr`$. Multicollisions in the sponge give this at about $`2^{279}`$ calls on a permutation, and a common end that is new at each place gives each pair an address of its own.<sup>sketch, [computed](../code/calc/security/recursion-late-keys.py)</sup> The model cuts both hashes to 24 bits, takes a prime of 13 bits with 416 pairs and 32 lists of $`2^{13}`$ sums, and compares the digest, each $`\mu`$, each $`\rho`$ and $`A_5`$. It makes no signature and no proof, and does not show the pick at ML-DSA's modulus. The list is picked after the challenges, so a forgery needs a verifier that takes the list after the proof was made.

Shorter strings are possible. Each pair doubles the chance at a drawn point, and about 15 pairs, or $`2^{15}`$ bits, already exceed an eighth of the target set in section 1.<sup>[estimated](../code/calc/security/recursion-late-keys.py)</sup> If there is no digest, keys can repeat, and four keys fill exactly 61 blocks. With one preimage, found at $`2^{512}`$ calls, the state returns to its start after each group of four keys. At that point four pairs suffice for all places. A count shows that one pair can cover 184 places, in 320 bytes, with $`2^{48}`$ steps remaining. The four pairs and the preimage are demonstrated in the model at 24 bits and $`q = 7681`$. The one-pair figure is a count.<sup>sketch, [model](../code/calc/security/recursion-late-keys.py)</sup> Repetition is prevented if the intake of keys refuses an address that is already taken. Under counted work, the collisions of inner states together add $`1.5 (Q_0 + Q_h)^2 2^{-512}`$ ([Corollary B3](aggregate-blocks.md#3-no-advice-and-counted-work)). This term bears $`Q_0 = 2^{229}`$ and is not the leading term.<sup>proof; [computed](../code/calc/aggregate/block-terms.py)</sup>

The repair is to hash twice, as [the specification](../specs/moraine-flat.md#2-fields-and-hashes) does. A name from the keys' $`tr`$ keys the call that reads the keys' bytes. The name need only be fresh, and the second call must read all keys again. With one name granted to 20 lists, the call gives 20 digests if it reads the keys and 1 if it reads their digest.<sup>[computed](../code/calc/security/recursion-late-keys.py)</sup> This costs half a block per key, once for each list, and no byte and no circuit. On SHA-512 the chain then runs from $`tr`$ to the name, the digest and $`\mathsf{st}`$. With its block cipher ideal, [Theorem B7](aggregate-blocks.md#5-flat-forms-and-drawn-salts) proves the bound on blocks at every count of keys, with factor 1 on the forgers and 2 on extraction. The flat forms then bear $`2^{94}`$ bits of advice by [Theorem B7](aggregate-blocks.md#5-flat-forms-and-drawn-salts), and $`2^{93}`$ by Corollary 7.6 on whole inputs.<sup>proof; [computed](../code/calc/aggregate/block-terms.py)</sup> Absorbing the six sums does not help, since both lists give the same values. A new honest key at the head of the list would also prevent the attack, but a verifier cannot tell which key that is.

In the other forms of Moraine, all hashed salts, the names of lists, the identifier for unregistered keys, and $`\mathsf{st}`$ in the flat forms where a long bitmap comes first are also fresh and non-binding. We are aware of no string that exploits this. Round 0 absorbs the statement under $`\mathsf{st}`$, and lists that share a name share one length and differ only before the first honest entry; as a result, positions agree. With advice, however, the inner games and the tree game must in this case let the player choose the head of a list after seeing the salt. This order is not used by Theorems 5.2 and 5.5. Theorem 5.4 takes $`H_{\mathrm{salt}}`$ over whole lists and is not transferred. For registered keys, [Definition B9 on blocks](aggregate-blocks.md#6-hashed-salts) gives the wider game, a stronger assumption about the real $`H_{\mathrm{in}}`$, and Theorem B11 in that file proves the bound under it, for advice off the matrices, a uniform compression function and keys whose entropy lies in the first 56 bytes of $`tr`$. When work is counted, Definitions 5.1 and 6 hold unchanged, with lists named by pointers (Corollary B3).<sup>proof</sup> For Definition 5.1 under advice, and for every other game, results exist only on whole inputs.

## 9. Quantum attackers

Throughout this section the advice is classical, while calls are made in superposition, in $`d'`$ layers. For such attackers, no theorem about a whole aggregate follows. Table 4 records the state of each step, and the proofs come after it.

| Step | State for quantum calls | Evidence |
|-|-|-|
| fresh cells, Lemma 3.1 | holds with a root: Lemma 9.1, which bears $`m = 2^{38}`$ for key hashes | proof |
| drawn salts and values of a beacon | Lemma 9.1 for the first level, with all values drawn ahead | proof |
| hashed names, Lemma 3.3 | a reduction cannot record them; hidden marks | sketch |
| extraction, Theorem 4.1 | Lemma 9 for labels that hold a name, from a database with old entries | open |
| inner game, drawn salts | Theorem 9.2, if each call holds the salt | proof |
| inner game, hashed salts | Theorem 9.3, under the same condition | proof for layers; sketch with classical calls |
| inner game as built, or on a permutation | only the first call of a chain holds the salt | sketch; open |
| planting, tables under hashed names | a reduction cannot plant on demand | open |
| forging, the search for seeds | order $`(mQ + Q^2) 2^{-256}`$ per key for $`Q`$ calls, with key generation read as a random function, also for advice in qubits ([Liu, 2023](https://arxiv.org/abs/2210.06693), Theorem 1.1); with the constant and the heuristic of section 2, the term in $`m`$ still bears $`m = 2^{96}`$ for a list<sup>[computed](../code/calc/terms/aggregate_precomputation.py)</sup> | cited; estimated |
| counted work, section 7 | an offline stage that keeps qubits | open |
| advice in qubits | steps that only count calls, under one drawn salt ([Liu, 2023](https://arxiv.org/abs/2210.06693), Theorems 6.1 and 7.5) | cited |

**Table 4.** The figure $`m = 2^{38}`$ meets the classical target and the targets at caps on depth of $`2^{40}`$, $`2^{64}`$ and $`2^{96}`$ all together, at $`U = 2^{20}`$ and $`2^{28}`$ ($`2^{43.9}`$ at $`U = 2^{12}`$).<sup>[computed](../code/calc/security/recursion-advice.py)</sup>

### Fresh cells with quantum calls

Let each fixed string lie in $`X`$ with chance at most $`\varepsilon_X`$. Let the classical calls of a run name at most $`n_c`$ strings. Let the quantum calls name at most $`n_q`$, where a call counts the most strings that a cell in its superposition can name.

**Lemma 9.1.**<sup>proof</sup> For $`J \ge 1`$ and $`t \gt 0`$ put $`\zeta = 2 \sqrt{d' (J-1) n_q \varepsilon_X}`$. Then

```math
\sqrt{\varepsilon \left( 1 - (J-1) n_c \varepsilon_X \right)} \le \zeta + \sqrt{ \frac{m \ln 2}{J t} + \frac{e^t - 1}{t} \left( \sqrt{\varepsilon'} + \zeta \right)^2 } .
```

In particular, for $`m \ge 1`$, $`\varepsilon \le 3.85 \varepsilon' + 47 \sqrt{m d' n_q \varepsilon_X} + 22 m n_c \varepsilon_X`$.

*Proof.* Follow Lemma 3.1. Let $`O_j`$ be $`O`$ with zeros at all cells that name a member of another set. Let $`\Phi_j \in [0, 1]`$ be the chance that round $`j`$ wins on $`O_j`$ and makes no classical call at such a cell. It depends only on $`C_0 \cup C_j`$, and the step by Jensen's inequality holds for such scores.

Move the quantum layers from $`O_j`$ to $`O`$, first to last, as in Lemma 7. Each move shifts the final state by at most twice the root of the layer's weight on these cells. The run on $`O`$ is independent of the other sets, so the moves add to at most $`\zeta`$ in the root of the mean. This gives $`\sqrt{\mathbb{E}\Phi_j} \ge \sqrt{\varepsilon (1 - (J-1) n_c \varepsilon_X)} - \zeta`$. With $`C_j`$ drawn again, move the layers to the oracle of $`\varepsilon'`$ in the same way, so the mean score is at most $`(\sqrt{\varepsilon'} + \zeta)^2`$.

For the last claim take $`t = \ln 2`$, and for $`J`$ the smaller of $`1/(4 n_c \varepsilon_X)`$ and the value that balances $`\zeta`$ and $`\sqrt{m/J}`$, rounded up. $`\square`$

No linear form of Lemma 9.1 is known to us in which the reductions keep the real oracle and advice. The lemma applies to a source that a reduction can observe in a cell: honest key hashes in a whole list, or values drawn in advance. Redrawing at each draw adds roots, as with adaptive reprogramming ([Grilo, Hövelmanns, Hülsing and Majenz, 2021](https://eprint.iacr.org/2020/1361), Theorem 1).

Because a single call touches every list, hashed names leave no record. A reduction has to tell from $`\mathsf{nm}`$ itself that it is fresh and where the victim stands. A hidden mark $`(\mathsf{nm}_1, \mathsf{prf}(\mathsf{nm}_1) \oplus w)`$ achieves this at a distance of order $`Q_h^3 2^{-\lvert \mathsf{nm}_1 \rvert}`$ ([Zhandry, 2012](https://eccc.weizmann.ac.il/report/2012/140/), Theorem 7.3 and Corollary 7.5).<sup>sketch</sup> With $`2^{20}`$ keys, the first part needs roughly 330 bits and the mark 140 to 170 bits plus $`\log_2 m`$, leaving room in a 512-bit name for $`m`$ from $`2^{9}`$ to $`2^{43}`$.<sup>[estimated](../code/calc/security/recursion-advice.py)</sup>

Planting cannot wait for a call either, because one call reads the tables of all names. Small-range tables (Zhandry, Theorem 1.1) keep the digits of the digest, but need MLWE at $`2^{420}`$ to $`2^{462}`$ gates, where the instance has $`2^{289}`$.<sup>[computed](../code/calc/security/recursion-advice.py)</sup> Another way assumes MLWE with samples for all names, read in superposition. Memory can hold the $`2^{65}`$ samples of the main proof but not that many, so this assumption stands on rung 4b. Drawn names need neither marks nor these two ways, since their tables are finite.

### The inner game with quantum calls

Assume $`H_{\mathrm{in}}`$ is a uniform function and each call holds its salt. Denote by $`Q`$ the number of all calls, and by $`\varepsilon_q`$ a bound on a win under a salt without advice, for a player that knows all salts from the start. When a tree commits to the table, the bound following Lemma 9 has this form.

**Theorem 9.2** (drawn salts).<sup>proof</sup> The player wins with chance at most $`2^{m/J} ( \sqrt{\varepsilon_q} + \sqrt{J Q Q_{\mathrm{salt}} 2^{-\lambda_{\mathrm{salt}}}} )^2`$.

*Proof.* The first step of Theorem 5.2 stands. Purify the hash as a compressed oracle. Before a run, given the earlier wins, each database holds at most $`JQ`$ entries. Draw the run's salts first, and split the state by whether the database touches one of them, as in Chung, Guo, Liu and Qian, Lemma 7.2. That part has mean weight at most $`J Q Q_{\mathrm{salt}} 2^{-\lambda_{\mathrm{salt}}}`$. On the rest the oracles under these salts are fresh. $`\square`$

For $`m`$ qubits of advice the same holds at $`J = m`$ by Liu's Theorem 6.1, with salts and table handed over as the challenge. The factor $`Q`$ is likely loose: Dong, Liu and Wu remove it for one salt in property-finding games, up to logarithmic factors (Theorem 5.13).

Now let the salts come from an $`H_{\mathrm{salt}}`$ that is drawn after the advice and called in superposition. Let $`C_{\mathrm{salt}} = (\sqrt{Q_c} + 2\sqrt{d' Q_q})^2`$ be the factor of Lemma 7 for these calls. Let all calls of $`H_{\mathrm{in}}`$ lie in layers $`1, 2, \dots`$.

For a salt $`s`$, let $`G_s^i`$ project on databases whose part under $`s`$ has no hit, no lucky input and no more entries than $`i`$ layers can write, and put $`B_s^i = 1 - G_s^i`$. Let layer $`O_i`$ meet $`\sum_s \lVert B_s^i O_i G_s^{i-1} \psi \rVert^2 \le \epsilon_i \lVert \psi \rVert^2`$ for all $`\psi`$, and let $`\sqrt{\varepsilon_q}`$ be the sum of the $`\sqrt{\epsilon_i}`$ with the error of the final check. The bounds of [Chung, Fehr, Huang and Liao, 2021](https://arxiv.org/abs/2010.11658) have this form. For a search of density $`\kappa_{\mathrm{in}}`$, a basis state of the calls with $`k_s`$ calls under $`s`$ moves a weight of at most $`10 k_s \kappa_{\mathrm{in}}`$ (Theorem 5.17). A call lies under one salt, so these weights add over $`s`$, and $`d'`$ layers give $`10 d' Q \kappa_{\mathrm{in}}`$ as in Theorem 5.7.

**Theorem 9.3** (hashed salts).<sup>proof</sup> The player wins with chance at most $`2^{m/J} ( \sqrt{\varepsilon_q} + \sqrt{J Q C_{\mathrm{salt}} 2^{-\lambda_{\mathrm{salt}}}} )^2`$.

*Proof.* Play $`J`$ runs as for Theorem 9.2, each with a new $`H_{\mathrm{salt}}`$. Let $`\phi`$ be the state before a run, given the earlier wins, and $`\psi_i`$ the state after layer $`i`$. Then $`B_s^0`$ projects on databases that touch $`s`$, and $`\sum_s \lVert B_s^0 \phi \rVert^2 \le JQ`$. The player's own steps commute with all projections. Unroll $`B_s^i \psi_i = B_s^i O_i G_s^{i-1} \psi_{i-1} + B_s^i O_i B_s^{i-1} \psi_{i-1}`$ down to $`i = 0`$.

A win under $`s`$ needs a bad part under $`s`$, and that $`s`$ comes up in the check. Apply Minkowski's inequality over $`H_{\mathrm{salt}}`$ and $`s`$. The term that turns bad at layer $`i`$ gives at most $`\sqrt{\epsilon_i}`$. The last term is a program with aborting tests on its own registers, started from $`B_s^0 \phi`$, which is independent of $`H_{\mathrm{salt}}`$. By Lemma 7 for the set $`\lbrace s \rbrace`$, the salt comes up with weight at most $`C_{\mathrm{salt}} 2^{-\lambda_{\mathrm{salt}}} \lVert B_s^0 \phi \rVert^2`$. Sum over $`s`$. $`\square`$

Our figures rely on the finer bound of [Appendix B of the main proof](aggregate.md#appendix-b-extraction-from-a-quantum-prover), which treats classical and quantum calls separately. For that bound we take the same unrolling as a sketch.<sup>sketch</sup> Because only the first call of a chain holds the salt in the built hash, $`\varepsilon_q`$ must start from a database of $`JQ`$ old entries, which adds $`JQ`$ to the count in its term for chaining values, and its labels of tree inputs must hold the salt.<sup>sketch</sup> Assuming these two sketches, a hashed salt needs 399 bits (441 if a call costs one gate) and a drawn salt 319 or 336 ([table](../security/recursion-inner-game.md#salt-length-and-capacity)).

## 10. Rules and what dropping each allows

For some rules of Tables A to D, Table E shows what is conceded when the rule is dropped. The outer proof is assumed ideal, and a trapdoor is planted in the digest of an inner proof. On registered lists the inner proof hashes the row of a message as it stands, as the base does. The advice is a list of collisions of the fixed hashes; the game grants these before the keys, on inputs holding no value of a live period.

A [toy](../code/calc/variants/aggregate_fresh_inputs.py) runs the rows as messages to a check, using ML-DSA-65 signatures, on the base and on the forms without a specification. The toy treats the outer proof, clock, beacon and sources as ideal. It grants collisions rather than searching for them, a world plants only in unread matrices, and the inner proof is a small model: 64 or 128 positions, five values for eleven, claims over $`\mathrm{GF}(2^{48})`$ and one random sum for the fold. The rows of Proposition 8.1 are represented by two whole slots with one leaf digest and one signature, and the opening of that proposition is played by [its model](../code/calc/security/recursion-open-late-inner.py). The toy takes as a rule that a world cannot overwrite what the advice has read, since such a write is the hop that fails in section 8. Each of the 13 honest runs succeeds, and in the 12 on the forms without a specification the unmodified verifier accepts the signature decoded through the trapdoor.

An attack *forges* if the check returns a message of the victim on which no signature was made. It *hides* if the prover holds a signature, as a forger of ML-DSA would, and the trapdoor decodes none, so that the reduction fails. It *stalls* if an honest call is refused.

| Rule dropped | Table | What happens |
|-|-|-|
| a system of the own form | A, B, D | forges, by a second preimage for the constant tree |
| the description held whole | A, B, D | the same, after a second preimage of its hash |
| $`W`$ positions or more, in a circuit with no cap on its count (the built one has a cap) | A | forges: the entry has no slot |
| one bitmap for each proof; each entry is set; one entry at a position | A | forges: the entry stands in no proof that runs, or is covered |
| strings of 64 bytes; $`L`$ rises; $`W`$, name or position formed | A | hides |
| no matrix is missing | A, C, D | hides, after a search for such a list or value; as specified a matrix is missing with chance under $`2^{-250}`$, so the search is cheap only at the toy's size, where it has chance $`2^{-11.9}`$ and 4 of 4 plays hide; at that price it also stalls a registration, a list or a period under all rules |
| salt formed; $`tr`$ formed; $`tr`$ lies in $`L`$ | A | forges, by rows that open late under an old salt (1 of 1 for each rule) |
| the salt of the statement in the circuit | A, D | the same (2 of 2) |
| digest formed, tied to the statement, or in the first message | A | forges, by messages picked after the point |
| the order of positions, at $`n_r = 2`$ | A | forges, by positions picked after the point |
| the source of the fixed entry, with its place in the digest | A | forges, by one record picked after the point |
| key digests under the salt | A, D | forges, by keys picked after the point |
| kept key digests under the salt; under the bytes of the key, in place of $`tr`$ | A, B, D | the same, but the first stalls in D |
| $`W`$ as the count in the circuit; $`\mathsf{Acc}`$ on the records | A | forges |
| $`\mathsf{Acc}`$ on the table; on each value; the tie of the values; the tie of the point | A, B | forges, by a value fitted after the rounds |
| matrices formed | A, B | forges, by a table fitted to the claim |
| matrices or root kept under the name | A, D | hides in A; stalls in D, where matrices kept from a period older than the advice also hide |
| a table after the advice; one matrix for each position; a load from the own store | B | hides (1 of 1 each; in the toy a stored collision holds on the constant table and fails once a world has written over it); without the last, a table fitted to the claim also forges, as two rows below |
| the table is taken once; one draw for all | B | stalls (1 of 1 each) |
| the word of the source on the table authentic | B | forges, by a table that the prover hands in first and fits to its claim (1 of 1) |
| each list's claim in the statement | B | forges, as in Proposition 8.4 |
| the test on equal $`tr`$; a name drawn by registration; for one list; the name or $`\mathsf{id}`$ in the audit | C | hides |
| $`tr`$ at the intake; its load after a restart; a drawn name in $`\mathsf{cm}`$ | C | stalls |
| the end byte in the words of a message, a rule of the base | C | forges a signed message with this byte added; stalls |
| the own clock; the window; the value from the beacon; its word authentic; the number or the description in it; no advice on a live value | D | forges, by a second preimage of a root |
| name formed; salt formed | D | hides; forges, by rows that open late (1 of 1 for the salt) |
| the root formed; the word of the source authentic | D | forges, by a false tree |
| the name or the class in this word; a root kept under its class | D | stalls, after a refused call fills the store |
| the source answers a repeat | D | stalls |
| the name in this word, with the salt in the tree | D | forges, by an old root |

**Table E.** What happens with one rule of a row dropped.<sup>sketch; [measured](../code/calc/variants/aggregate_fresh_inputs.py) in the toy</sup> The toy has 85 plays for this table, one or more for each part of each row: each fails under all rules and works with its rule dropped. Three plays drop a premise, and two drop a pair of rules (joined by *with* in the row). In four more a trusted source breaks its word, both in the run with the rule and in the run without it: it hands out a short table (one matrix for each position) or a second one (the table is taken once), or it gives an $`\mathsf{id}`$ over an old name (the rules on the audit, where the check takes $`\mathsf{id}`$ once the audit has passed).

Theorems 4.1, 5.2 and 5.5 read the salt in the tree and in digests of lists, the salt in the fold of Table A, and the name in first messages, in their tie to the statement, in the record of Table B and in $`\mathsf{st}`$. Check, prover and $`\mathsf{Dec}`$ need only agree on the used positions of Table B. In the toy, when just one of these is dropped, none of 22 plays succeeds, and neither do 2 plays that drop the cut to used positions on both sides. These plays reuse the moves of other rows, so the result does not establish safety. With an ideal outer proof, moreover, no play can reach the name in $`\mathsf{st}`$.

## 11. Scope

[Aggregate/Advice](../lean/Aggregate/Advice/Statement.lean) proves Lemma 3.1 for programs with counted calls (`fresh`, `linear`, `figures`), its core on finite products (`blocks`, for scores in $`[0, 1]`$, which Lemma 9.1 uses), and that a redraw adds no call and names no new string (`counts`). [A second file](../lean/Aggregate/Advice/Statement/Second.lean) proves the first bound of Lemma 3.3 for one level of names, in which each cell of level 1 returns a name, with the factor 1.971, down to the game that records names and loses at a clash (`steps`, `twice`, `recordedCounts`). For strings read from $`O`$, [a witness](../lean/Aggregate/Advice/Witness/Points.lean) shows that Lemma 3.1 fails. Longer chains, sources revealed during the run, counted work, the reductions and everything else in this file are argued with pen and paper.

- The oracles of this file are functions of whole inputs. For classical calls, [the file on blocks](aggregate-blocks.md#1-results) extends Corollaries 7.4 to 7.6 to SHA-512 with an ideal block cipher, at every count of keys and with terms specific to that file, and there the reductions for two layers store the offline calls. It does the same for Corollary 7.2, for advice [off the matrices](aggregate-blocks.md#5-flat-forms-and-drawn-salts). With hashed salts, this requires a uniform compression function, an inner game that provides the salts first, and the entropy of 56 bytes of $`tr`$.<sup>proof</sup> The case of a cipher is unsolved ([limits](aggregate-blocks.md#8-what-the-rules-are-for-and-limits)). The other results on these oracles, including Corollaries 7.1 and 7.3, Theorems 5.4 and 6.2 and Lemma 4.2, are stated for whole inputs alone.
- The premises for programs beside an oracle, the entropy of keys and the cost of a forgery are taken as assumptions.
- For a constant table that the verifier holds, and for advice on the addresses of registered keys, we know neither a proof nor a forgery.
- Theorem 5.4 and Lemmas 5.3 and 5.6 are not stated for a permutation. The term for spoiled salts in Theorem 5.5 is loose, because inverse calls must also return a zero lane.
- Propositions 8.3, 8.4 and 8.6 are read from the specifications and run in models; the three-pair part of 8.1 also runs on the crates with short digests. It is not known whether further strings exist.
