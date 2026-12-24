# Gyre on an untrusted log against quantum queries

We take as given [the proof of Gyre on an untrusted log](gyre-async.md) and sections 1 to 5 of [the quantum lift](quantum-lift.md). From the proof we keep the model, stops, lemmas and hops, and we cite them by their printed numbers.

We lift Theorems 1 to 3 of [the proof of Gyre on an untrusted log](gyre-async.md) and [Theorem 4 on copies](resets-gyre.md#8-gyre-on-an-untrusted-log) to adversaries that make superposition queries to the engine's hash. No digest of [the specification](../specs/gyre-async.md) changes. We assume static corruption. Section 8 explains why the quantum bound for corruption during the run is only a sketch.

Theorem 1 bounds the probability of three events: a forgery, a stop that fires, and the conviction of an honest dealer. Theorem 2 states bounds of the same form on forgery, false shares and false blame when copies are present, within a budget for each session and for identity signers whose randomness the adversary picks. Each of the two reduces to the unforgeability of the identity signatures and to $`\Gamma`$, the terms of printed hops 3 to 9, now with quantum solvers. There are two corollaries. First, Theorem 7 as printed, which concerns committees that are not fit, holds with these bounds. Second, the bound on $`p'`$ used by [Theorem 2 on lasting links](gyre-async-links.md#4-quantum-queries) follows from the same bounds.

In the classical proof, three stops look at the adversary's hash calls. COL compares them all, LATE works from their order, and FIND searches them for secrets. Superposition queries leave no such list of calls, so the lift makes two different arguments instead.

The first argument is about values that a check might wrongly accept. Any such value is determined by a tree of digests, computed by honest members, that runs from the challenge down to the keys and slices of $`f + 1`$ members. If a false dealing, sum or vector passes, a witness to it therefore appears among the honest calls, and the rule Hash chain bounds how likely such a witness is. The second argument looks at the inputs of calls on keys and salts. Each of these calls names its session, its dealing or step, and both ends. This lets the cells under a new key take fresh values at the moment of dealing, at a cost measured in queries and not in dealings. After that the key is never shown. No solver reads a list in superposition, and each search term is what one Grover search costs.

| Printed stop or hop | Classical price | Here |
|-|-|-|
| SIG, LIFE | $`N_{\mathrm{id}} \mathsf{Adv}^{\mathsf{sig}} + N_L^2 2^{-257}`$ | the same |
| COL, LATE, LUCK, TAKE, MULT | $`Q_h \varepsilon_e + Q_h^2 2^{-505}`$ | $`\mathsf{chain}`$, about $`4 \Pi \varepsilon_{\mathrm{luck}}`$ |
| FIND, on storage seeds | within the next row | $`\varepsilon_{\mathrm{seed}}`$, about $`4 \Pi N_{\mathrm{id}} 2^{-512}`$ |
| FIND, on keys and salts | $`Q_h 2^{-256}`$ | $`\varepsilon_{\mathrm{key}}`$, about $`4 \Pi 2^{-256}`$, and $`\varepsilon_{\mathrm{set}}`$ beside a root |
| BIND, hops 3 to 9 | $`\Gamma`$ | the same, for quantum solvers |

**Table 1.** The terms of the two proofs.

## 1. Model and counts

The game is that of the printed section 1. The adversary $`\mathcal{A}`$ is an algorithm of [the quantum model](quantum-lift.md#1-the-model). It makes $`Q_q`$ queries to $`H_e`$ in superposition, in $`d_q`$ layers, and $`\Pi = d_q Q_q`$. Frames, logs, approvals and starts are classical. $`H`$ and ExpandA are fixed functions, which $`\mathcal{A}`$ may use in any way. An *honest call* is a call of $`H_e`$ by an honest process, client or reader. $`Q_c`$ counts the honest calls and the classical calls of $`\mathcal{A}`$, and $`Q = Q_q + Q_c`$. A call counts once, whatever its length. The shapes $`(T, N, f)`$ of the committees that honest parties approve lie in a set that is fixed ahead. The constants in ns are fixed ahead too. Each advantage is that of a quantum solver, which gets its signatures and samples by classical calls.

The *digest uses* of [Table A1 of the byte file](../specs/gyre-async-bytes.md#a3-hash-calls) are sid, slice-leaf, slice, key, total, node, deal, header, kings, check, vector, prove, proof, entry, output, committee, party, state and ping. The stop COL now fires when two honest calls under these uses have different inputs and equal first 64 bytes. LATE and FIND are dropped. Apart from Lemmas 5, 6 (a) and 8, each printed lemma that excludes COL compares only digests that honest processes computed (R2, R10), so it stands. There are two exceptions to R2. The sid of an output to hold lies in bytes whose hash an honest endorser computed (S7). A DEAL or FIX that a start reads by its digest (B2) serves only the acts that R8 allows on a decision that is not held, since R7 echoes a computed hash.

## 2. The theorems

For a shape put $`M = T + a`$ and $`n_S = \binom{f^+ + 1}{a}`$. Let $`\varepsilon_{\mathrm{luck}}`$ be the largest value, over the set of shapes, of

```math
\max\bigl((14 + 21 (M - f - 2) M) n_S, 28 M\bigr) q^{-e} .
```

It is at most $`\varepsilon_e`$, and at most $`2^{-239.4}`$ over all shapes.<sup>[computed](../code/calc/security/gyre-async-quantum.py)</sup> With $`\theta = 2^{-256}`$ and $`\varrho = \sqrt{Q/2^{512}}`$ put

```math
\begin{aligned}
\mathsf{chain} &= \Bigl(A + \sqrt{Q_c \varepsilon_{\mathrm{luck}} + 2 A \sqrt{Q_c \varepsilon_{\mathrm{luck}}}}\Bigr)^2, \qquad A = 2 \sqrt{\Pi} \bigl(\sqrt{\varepsilon_{\mathrm{luck}}} + 2^{18} \varrho\bigr) + 91 Q_c \varrho, \\
\varepsilon_{\mathrm{seed}} &= \Bigl(2 \sqrt{\Pi N_{\mathrm{id}}} + \sqrt{Q_c N_{\mathrm{id}} + N_{\mathrm{id}}^2/2}\Bigr)^2 2^{-512}, \qquad \varepsilon_{\mathrm{key}} = \bigl(2 \sqrt{\Pi} + \sqrt{Q_c}\bigr)^2 \theta, \qquad \varepsilon_{\mathrm{set}} = Q \theta, \\
\Gamma &= N_G B(Q_s) + N_C \mathsf{Adv}^{\mathsf{hide}} + N'_C 2^{-1742} .
\end{aligned}
```

**Theorem 1.** Under Few and Exact, for all $`H`$ and ExpandA,

```math
\Pr[\text{forgery}] \le N_{\mathrm{id}} \mathsf{Adv}^{\mathsf{sig}} + N_L^2 2^{-257} + \mathsf{chain} + \varepsilon_{\mathrm{seed}} + \Bigl(\sqrt{\Gamma + \varepsilon_{\mathrm{key}}} + \sqrt{\varepsilon_{\mathrm{set}}}\Bigr)^2 .
```

The strong form holds with its own $`B`$. A stop fires with chance at most the same bound at $`\Gamma = N'_C 2^{-1742}`$, which carries the printed Theorem 2 (true shares) and Theorem 4 (a) and (b) (progress of a session). An honest dealer is convicted with chance at most $`N_{\mathrm{id}} \mathsf{Adv}^{\mathsf{sig}} + N_L^2 2^{-257} + (2 \sqrt{2 \Pi} + Q_c)^2 Q 2^{-512}`$.<sup>[proof](#4-proof-of-theorem-1)</sup>

For any $`c \gt 0`$, the last term of Theorem 1 is bounded by $`(1 + c)(\Gamma + \varepsilon_{\mathrm{key}}) + (1 + 1/c) \varepsilon_{\mathrm{set}}`$. The square root costs less than 0.01 bit from $`d_q = 2^{16}`$ upward, provided $`Q_c \le Q_q`$, as $`\varepsilon_{\mathrm{set}}`$ contains no factor $`d_q`$. The search terms carry no factor counting sessions or dealings. The only place sets of members enter is $`\varepsilon_{\mathrm{luck}}`$. When classical calls dominate, $`\mathsf{chain}`$ may be swapped for [Theorem 8′](quantum-lift.md#55-hash-chains).

**Theorem 2 (copies).** Take the game of Theorem 4 on copies, with its budget, its cap $`n_d`$ on twin dealings and $`q_{\mathbb{K}} \ge 2^{275.9}`$. The bounds on forgery, false shares and false blame hold there with $`\mathsf{Adv}^{\mathsf{sig}\ast}`$ for $`\mathsf{Adv}^{\mathsf{sig}}`$, with no term in $`N_L`$, and with $`\theta = \max(2^{-256}, n_d/q_{\mathbb{K}})`$.<sup>[proof](#5-proof-of-theorem-2)</sup>

**Corollary (committees that are not fit).** The printed Theorem 7 holds with the bounds of Theorem 1, for a set of shapes that covers the fit committees.<sup>proof</sup> *Proof.* A witness of Lemma 2 reads Few for the session's committee alone, so its share stands, and the stops are read in inner sessions. Step 2 moves all calls under honest seeds. Steps 3 and 4 list cells and give symbols in inner sessions only, whose status the game knows at the first join. Outer code makes proper calls under its seed and plain calls otherwise, all counted in $`Q_c`$. The refusal in S8 reads proper calls alone, so its event joins the hit of step 4 within the share $`Q_c \theta`$. The step on names compares two digests of committees and two sids, which honest calls computed but for the sid in the held output, and an honest endorser signed that one. Step 5 follows the printed proof. $`\square`$

**Corollary (lasting links).** For static corruption, with or without copies, the chance $`p'`$ in [Theorem 2 on lasting links](gyre-async-links.md#4-quantum-queries) is at most the bound above less its term for identity signatures. With copies, $`\varepsilon_0`$ there reads $`\mathsf{Adv}^{\mathsf{sig}\ast}`$.<sup>proof</sup> *Proof.* Count the calls of honest carriers under the use party as honest calls. The proofs below pay COL inside $`\mathsf{chain}`$. Lemma 1 of that file, and its corollary on copies, read only messages and the stops SIG and LIFE. $`\square`$

This corollary covers only the variant with lasting links. Links of items 1 to 4 of [section 8.1 of the specification](../specs/gyre-async.md#81-channels), with keys new in each session, have no written proof as specified, for either kind of query. Under three more premises, U1 to U3 of [the adaptive proof](adaptive-gyre.md#3-gyre-on-an-untrusted-log), with its Table B and [Tables A and B of the printed proof](gyre-async.md#111-links-and-messages), a limit of 128 seeds on any one ML-KEM key and no copies, they have [a proof of their own](gyre-forms-steps.md#2-the-theorem) for both kinds of query, and [a classical one](adaptive-gyre.md#3-gyre-on-an-untrusted-log) in the adaptive proof.

**The rule on answers.** Each leaf in an answer is preceded by a u32, the count of values of $`\mathbb{F}_q`$ in its slice, and an answer is refused whole if a count is not the one that the ask and the own header give (A5, A12). With no copies no step of the proof reads it. Beside copies the proof needs it, and a model of bytes with no such rule shows a dealer's key (section 8).

## 3. Two lemmas

### Fresh values under names

The reprogramming of [Theorem 4 of the quantum lift](quantum-lift.md#53-reprogramming) assigns fresh values to the cells of a drawn list, and its cost is the sum of the masses of all calls. That sum is too large when there are $`2^{80}`$ salts of 32 bytes. But the salts all have different names, and a query holds only one name. Lemma 1 makes use of this by bounding the cost class by class.

**Lemma 1.** Split the cells into *classes*, fixed ahead. In the game of that theorem let each call draw a list inside one class $`c`$, which holds each cell with chance at most $`w_c`$, and let $`c`$ meet at most $`n_c`$ calls on each branch of world 0. Let the player make at most $`s`$ queries before the last call. Then $`\sqrt{p_0} \le \sqrt{p_1} + \sqrt{s \max_c n_c w_c}`$.<sup>proof; [computed](../code/calc/security/gyre-async-quantum.py) on toys</sup>

*Proof.* Follow the run $`\Psi`$ of world 0. For a class put $`\mathcal{N}_c = \sum_{x \in c} \lVert (1 - E_x) \Psi \rVert^2`$, where the projection $`E_x`$ averages over the value of cell $`x`$. By the step "few cells matter" there, a call on $`c`$ adds at most $`w_c \mathcal{N}_c`$ to the squared distance $`\Delta^2`$ between $`\Psi`$ and the third run. Let $`r_c`$ be $`n_c`$ less the calls that $`c`$ has met on a branch, and let $`\Xi`$ sum $`\sum_c r_c w_c \mathcal{N}_c`$ over the branches. It starts at 0 and stays nonnegative. On each tuple of inputs a layer of width $`k`$ reads at most $`k`$ cells and commutes with $`E_x`$ for all others. So it raises $`\Xi`$ by at most $`k \max_c n_c w_c \lVert \Psi \rVert^2`$, and a classical query does so with $`k = 1`$. Instruments, coins and messages keep $`\Xi`$, and a call on $`c`$ lowers it by $`w_c \mathcal{N}_c`$. Stop counting at the last call. Hence $`\Delta^2 \le s \max_c n_c w_c`$. World 1 contains the third run, so $`\sqrt{p_0} \le \sqrt{p_1} + \Delta`$. $`\square`$

On exact states where one query precedes one call, the best test reaches 0.78 of the bound. If a class involved in many calls is counted only once, the bound breaks down.<sup>[computed](../code/calc/security/gyre-async-quantum.py)</sup>

### Luck leaves a witness

We use the rule [Hash chain](quantum-lift.md#55-hash-chains). Its oracle is $`H_e`$ under the digest uses. All other tables (streams, com and ns among them), keys and seeds are data that the player gets at the start. The head of a value is its first 64 bytes, and challenges lie behind it.

- *Parts.* Calls under kings form part 0. Call $`k \le 30`$ of a chain under deal, check or prove lies in part $`k + 1`$. The point shows its part, since call 0 holds three digests or more, and a later call holds one digest and $`k`$. So $`R = 32`$.
- *Names.* A point names the digests in its digest fields. An OPEN also names its output and target, call 1 of deal the totals' root, and a header its roots, for each length of $`\mathcal{Z}`$. A DEAL is read once for each $`M`$ from 3 to 128. A reading with at most $`M`$ statements names at each place the header that more than $`M/2`$ of them name there. A counted header is such a one, since $`2T \gt M`$. So a point names at most $`\nu = 8{,}253`$ heads.

In a table with no equal heads a named digest has at most one entry. So a point of a part fixes the following objects, as far as their entries exist.
- Its *session*: the entry of sid, the output and committees that this OPEN names, and the DEALs that call 0 names. We take ns from the entry of sid, since it can hash later keys, and ask that these objects parse within their ranges, that J3 and Few hold, that the shape lies in the set, and that each DEAL counts $`T`$ dealings. They give $`M`$, $`C`$, $`e`$ and the plan.
- The *holding* of a member under a root: the key behind the key hash, and the slices behind the leaves at the lowest $`f + 1`$ places, which give the item. The *family* of a set $`S`$ of $`f + 1`$ members other than the dealer runs through their holdings.
- Under kings, check and prove, for each dealer $`i`$ that a named DEAL counts by its bytes (D12): its header, on the earlier DEALs, and the family of a set $`S_i`$. For a corrupt $`i`$ this set holds the lowest $`f + 1`$ members outside $`C`$ with a good on this header, and for an honest $`i`$ the lowest $`f + 1`$ members other than $`i`$. These families give the true values of the printed section 3.4, all masks, $`W`$, the true vectors and the true $`U_g`$.

The *claim* before a round is $`S_{k-1}`$, or $`S_\pi`$ before the last call. It follows from the masked values in the inputs of the chain, the masks of the families at the place, and the challenges in the values of earlier calls. A witness holds its last point, the earlier calls of its chain, for check the call under kings behind its digest, and the entries that fix what its row of Table 2 reads.

| Last point | Choice | Its value completes a witness if | Share, times $`q^e`$ |
|-|-|-|-|
| deal, call 0 | $`S`$ | the family of $`S`$ breaks a claim of D5, and $`S_0`$ is the true sum | $`\pi n_S`$ |
| deal, call 0 | $`S`$, $`x`$, a place $`h`$ | the slice at $`h`$ under $`\mathsf{root}_x`$ is false, and the weighted sum of its defect is 0 | $`(M - f - 2) M \lg U \cdot n_S`$ |
| deal, call 1 | $`S`$, $`x`$ | the rooted total of $`x`$ is false, and the score of its defect is 0 | $`(M - f - 2) \lg(f + 1) n_S`$ |
| deal, a later call | $`S`$ | the claim at 0 is false before it and true after it | $`3 n_S`$ |
| kings | none | the sums are false, and the weighted sum of their defect is 0 | $`\pi`$ |
| prove, call 0 | a king $`k`$ | the vector for $`k`$ is false, and it passes M3's test on the true $`U_g`$ | $`\pi M`$ |
| prove, call 1 | none | some $`U_g`$ is false, and $`S_0`$ is the true sum | $`\lg(f + 1)`$ |
| check or prove, a later call | none | the claim at $`j`$ is false before it and true after it | 3 |

**Table 2.** Witnesses. Under deal the dealer $`i`$ is corrupt, $`S`$ lies among the lowest $`f + 1 + M - T`$ members outside $`C`$, and $`x`$ is a member outside $`S`$ other than $`i`$. True items, slices and totals are those of the printed Lemma 6.

**Lemma 2.** (a) These witnesses meet the premises of the rule with $`R = 32`$, $`\ell \lt 2^{22.6}`$, $`\nu = 8{,}253`$ and the share $`\varepsilon_{\mathrm{luck}}`$. (b) If COL, LUCK, TAKE or MULT is the first stop, then the honest calls hold two equal heads or a witness. So this event has chance at most $`\mathsf{chain}`$.<sup>proof; [computed](../code/calc/security/gyre-async-quantum.py) for the counts</sup>

*Proof of (a).* Witnesses read entries and the data of the start, and no message. Each entry but the last is named by another one, and the calls of one chain lie in different parts. Outside parts a witness has at most three entries for sid, output and target, three DEALs, one vector and, for each of $`3M`$ dealings, a header and $`f + 1`$ holdings. A holding takes a root, a key, $`f + 1`$ leaves and slices, and under $`2^{\lg M}`$ nodes. Rows under deal need fewer entries. Fix a table with no equal heads and a new point in a part. The point has one use and one number, so no other entry of a witness can be this point, and the table fixes all that its rows read but the challenges. For each choice these must be a root of a fixed nonzero polynomial, of the degree that the printed Lemmas 5, 6 (a) and 8 give. The two rows for call 0 of deal add. A dealing has $`\pi \le 14`$ and $`\lg U \le 21`$, and any proof has $`\pi \le 28`$. Also $`\sqrt{(R + \ell) \nu + 2} \lt 2^{18}`$ and $`\sqrt{\nu + 1} \lt 91`$.

*Proof of (b).* *LUCK.* An honest dealer gives none, as printed. For a corrupt one the printed proof finds a set $`S`$ whose members passed under the counted header. Each of them computed its session (R2, J5, R15), the whole chain (R10), its root, key hash, leaves and slices (D7). A member that passes or rebuilds, and a relayer that takes a help, computed the key hash, paths, slices and total that it tested. Outside COL all these calls lie under one header, and a member of $`S`$ has only its own slices. The printed argument then shows that one row of Table 2 is met.

*TAKE and MULT.* The taker or king computed its session and the DEALs that it holds. For a corrupt dealer the members of $`S_i`$ exist and passed (Lemma 4 (b)), so they computed header and holdings. For an honest dealer the process that made the counted header did (Lemma 4 (c)). Before LUCK these families are the true ones (Lemma 6 (b)). The taker computed the call under kings, the king computed the hash of the vector, and the $`f + 1`$ honest members whose ends were decoded computed the chain of the held proof. If that chain begins with a false claim, it ends with a true one, since the true ends meet. So some call turns it. The other cases of Lemma 8 are the rows for kings and for calls 0 and 1 of prove. $`\square`$

An honest dealer's $`S_i`$ calls for a separate rule, as at $`T = 2f + 1`$ the dealer's DEAL may hold only $`f`$ goods of other members outside $`C`$. Late preimages do without a stop, because the rule charges for each value whose head is already named.

## 4. Proof of Theorem 1

All games are still: the oracle answers from tables and the present state. A stop ends the game with no win, and reads only what the game keeps of honest processes. An honest call is *proper* if its process makes it on a secret that the rules give it: its own storage seed, a hidden value of a key under the names of its dealing, or a vector between members outside $`C`$ with its salt. All other honest calls are *plain*.

**Step 0** is hop 0.

**Step 1: stops, in the real game.** End the game at SIG, LIFE, COL, LUCK, TAKE, MULT and BIND, and count "BIND fires first" as a win until step 5. The solver for SIG plants its key at one party, holds all else and answers each query from a random function of its own. LIFE reads classical draws. Lemma 2 pays the other four, with the real game as the host: it passes a query under a digest use on by one call, and answers other queries from its data. For the printed Theorem 3 (no false blame) only SIG, LIFE and COL count, and the rule [Collide](quantum-lift.md#54-databases-by-quarter-turns-and-collisions) prices the last.

**Step 2: storage seeds** ($`\varepsilon_{\mathrm{seed}}`$). Number the honest seeds. Let the oracle answer an input of hedge, salt, share-nonce or share-pad that holds seed number $`g`$ from a private table at $`g`$ and the rest of the input. On distinct seeds this only renames inputs. Proper calls read the private table by $`g`$, so the game reads no seed. An input holds one of the seeds with chance $`N_{\mathrm{id}} 2^{-512}`$. The rule [Never shown](quantum-lift.md#57-values-that-are-never-shown) passes to an oracle that knows no seed. Its hit is a pair of equal seeds, or a plain call that holds one. Now keys, salts, nonces and pads are fresh at their first read, and each name has one entry, as in hop 2.

**Step 3: fresh cells** ($`\varepsilon_{\mathrm{set}}`$). Take as classes the cells of stream, key and slice-leaf under one name $`(\mathsf{sid}, b, i, l)`$, and the cells of vector under one name $`(\mathsf{sid}, s, j, k)`$. When an honest process first reads a hidden key $`k_l`$, the game knows $`C`$, since the process has joined. It draws the key, and lists the cells of this class that hold $`k_l(0)`$ under stream or key, or $`k_l(h)`$ under slice-leaf for a member $`h \notin C`$. A cell lies in this list with chance $`q^{-e} \lt \theta`$. When $`j \notin C`$ makes its vector for $`k \notin C`$, the game draws the salt and lists the one cell of this vector and salt, with chance $`2^{-256}`$. Before a stop each class meets one call. Lemma 1 gives all listed cells fresh values, which form a private table $`\mathsf{Prv}`$ over the oracle's first table $`\mathsf{Tab}`$.

**Step 4: keys and salts** ($`\varepsilon_{\mathrm{key}}`$). Draw a hidden key as its $`f`$ values at $`C`$ and its value at 0. Let $`\omega`$ hold these values at 0 and the listed salts, drawn ahead and numbered in the order of use, and give a symbol to each key and to each listed vector with its salt. Honest code carries symbols through frames from honest members to members outside $`C`$, reads $`\mathsf{Prv}`$ at a symbol in a proper call, reads $`\mathsf{Tab}`$ in a plain call, and logs both kinds for COL, with symbols in the inputs. No other rule reads a hidden value:
- frames to $`C`$ hold keys of members of $`C`$, leaves at places of $`C`$ and salts for kings in $`C`$;
- each receiver hashes a value under the names that its sender gave it, since frames are authentic and a member asks a dealer once;
- a rebuild takes valid leaves, which hold the true values once COL has not fired, so it gives the symbol of the key;
- honest complaints, helps and relays never concern an honest dealer (the printed Theorem 3), and any other complaint is tested by plain calls on the values that it holds.

So the game reads only its data and history, and $`\omega`$ is uniform and independent of them. The oracle of step 3 shows $`\mathsf{Prv}`$ on the cells listed so far and $`\mathsf{Tab}`$ elsewhere. This set holds each input for a share $`\theta`$ of all $`\omega`$, since an input has one use and one name. It grows with the history. The rule bears this, since its proof bounds the share layer by layer and the lost values leaf by leaf, along one history, and [Lean states it](../lean/Common/OracleGames/Statement/Tell.lean) for sets that read the state. The game with symbols equals that of step 3 unless a plain call meets a cell that is listed then or later, which is the hit. Classical calls of $`\mathcal{A}`$ and plain calls number at most $`Q_c`$ together. Never shown passes to the game in which the oracle is $`\mathsf{Tab}`$.

**Step 5: the rest is classical.** $`\mathsf{Tab}`$ is one fixed table, independent of the private ones. This is the printed game after hop 2, with no test for FIND. Fix $`\mathsf{Tab}`$. By [the shadow lemma](quantum-lift.md#2-the-shadow) $`\mathcal{A}`$ is a classical program, so each step on the game's own draws holds as printed: hops 3, 4, 5, 7 and 8, and Lemmas 9 and 10. They move only values at 0 and entries of the private tables, and keep all messages to $`\mathcal{A}`$ and all logged inputs. Hop 4 reads each corrupt family from the memories of $`f + 1`$ members that passed, and no preimage. Lemma 14 is a count over the entry of com and an opening that is drawn apart from it, so it bounds BIND for every program. The solvers of hops 6 and 9 set one entry of $`\mathsf{Tab}`$ before the first query, under com or under rho, and answer each query from this entry or from a random function of their own. So [the wrapping lemma](quantum-lift.md#3-pointwise-reductions) makes them quantum programs. The bounds on the online game and on its form for released signatures hold [for any access to <i>H</i>](gyre.md#5-quantum-adversaries-and-unreleased-signatures). This gives $`\Gamma`$.

Steps 2 and 4 add their terms, and step 3 adds a root. $`\square`$

The order of the steps is significant at two points. First, luck must be paid before anything else. Its witnesses contain key hashes, leaves and vectors, and later steps remove these from the oracle. Second, step 3 cannot be left out. Nothing determines $`C`$ until a session is joined, so no set fixed before that point can divide the leaves into those that stay hidden and those that $`C`$ will receive.

## 5. Proof of Theorem 2

We follow section 4, with the lemmas in the form that [the proof on copies](resets-gyre.md#82-proof) gives them. The supplied bytes are classical messages.

*Step 1.* LIFE is dropped, and the solver for SIG passes the supplied randomness on. No witness asks that a life or the bytes of a join be fresh, so Lemma 2 (a) stands. In (b) each good was signed by a process that passed, and a process of an honest dealer made its counted header on the held DEALs. These processes made the calls. By the rule on answers each item starts where its writer began it, so an answer parses or is refused on flags, counts and statements, which hold no hidden value. Each other frame has at most one field whose length the receiver's state fixes, so its length decides, and held DEALs and lists agree within the budget. A leaf that a twin reads at another member's position fails outside COL, since its path ends in another key hash. Its calls count in Lemma 2, and from then on the game refuses it with no call.

*Step 2.* A call under hedge holds the seed, whatever bytes the join was given. So equal inputs give equal keys, and distinct inputs fresh ones.

*Step 3.* A class of keys now meets up to $`n_d`$ calls, one for each distinct dealing. A class of vectors meets one, by the twin lemma, whose claim on vectors reads only true values and held DEALs. So $`n_c w_c \le \theta`$.

*Step 4.* Each distinct dealing has symbols of its own, and a leaf of an uncounted dealing is hashed under its own symbol. An input meets at most $`n_d`$ hidden values under its name. The event SAME reads $`\omega`$, so it joins the hit and is no stop. Each hidden value has a proper call of its own, and meets those of other dealings with chance under $`n_d/q_{\mathbb{K}}`$. So classical calls of $`\mathcal{A}`$, plain calls and SAME together have share at most $`Q_c \theta`$. Short of the hit no two lists overlap, and two frames of one name have equal bodies exactly if they have equal symbols and equal data. (Leaves of two members differ in their key hashes.)

*Step 5.* Hops 3 to 9 stand as that proof gives them. $`\square`$

## 6. What the terms come to

**Table 3.** Base-2 logarithms, rounded up, at $`Q_c = N_{\mathrm{id}} = 2^{80}`$, with all advantages, $`\Gamma`$ and the term for lives set to 0. The last row gives the number of queries $`Q_q`$ from which the sum passes 1, rounded to the nearest.<sup>[computed](../code/calc/security/gyre-async-quantum.py)</sup> The void points are those of these terms only. [The search among challenges](quantum-lift.md#7-what-does-not-lift) voids the bound on forgery once $`d_qQ_q`$ approaches $`2^{225}`$ for one key, from about $`Q_q = 2^{161}`$ at $`d_q = 2^{64}`$.<sup>estimated</sup>

| | 3 of 5 | 7 of 10 | 17 of 25 | 26 of 38 | 67 of 100 | 86 of 128 |
|-|-|-|-|-|-|-|
| $`f`$; $`\varepsilon_{\mathrm{luck}}`$ | 1; −267.7 | 3; −260.7 | 8; −248.4 | 12; −239.4 | 33; −287.2 | 42; −268.7 |
| $`Q_q = 2^{128}`$, $`d_q = 2^{40}`$: $`\mathsf{chain}`$; the sum | −97.7; −85.9 | −90.7; −85.9 | −78.4; −78.4 | −69.4; −69.4 | −117.2; −85.9 | −98.7; −85.9 |
| $`Q_q = 2^{96}`$, $`d_q = 2^{64}`$: the same | −105.7; −93.9 | −98.7; −93.9 | −86.4; −86.4 | −77.4; −77.4 | −125.2; −93.9 | −106.7; −93.9 |
| void from, at $`d_q = 2^{64}`$ | 190.0 | 189.9 | 182.5 | 173.4 | 190.0 | 190.0 |

The search for a salt of 32 bytes is the largest term for small committees and for shapes with $`e = 16`$. For committees in between, the largest term is the union over sets $`S`$, as it is in the classical bound. If $`Q_q = 2^{128}`$ and $`d_q = 2^{64}`$, the digests add $`2^{-154}`$ inside $`\mathsf{chain}`$ and $`\varepsilon_{\mathrm{seed}}`$ equals $`2^{-238}`$. Twin dealings are free until $`n_d = 2^{19.9}`$, or until $`2^{111.9}`$ when all shapes have $`e = 16`$. Past that point each doubling of $`n_d`$ costs one bit where the terms on keys are the largest.

## 7. What the solvers cost

Each solver makes one run of $`\mathcal{A}`$ with the same queries and layers. To answer a query, it compares the input with one point at most and then makes one call to a private random function. Only classical code reads the tables under seeds and symbols, which lets them be sampled lazily. Once the lengths of inputs are capped, a function that is independent on $`2Q_q + Q_c`$ points [can stand in exactly](quantum-lift.md#3-pointwise-reductions), with each query costing $`2Q_q + Q_c`$ products. A pseudorandom function secure against quantum queries costs less and brings in $`N_G + 3`$ terms. One of them precedes the solvers for SIG. The others sit beside $`\Gamma`$ under the root: two around hop 6 and one attached to each online game. The solvers cannot derive this function from $`H`$, as $`H`$ is fixed.

## 8. What does not lift, and what Lean covers

- *Corruption during the run.* When a member is corrupted, the adversary learns its seeds and keys. Steps 2 and 4 can then no longer use the rule Never shown, and the witnesses come to depend on $`C`$. [The adaptive bound](adaptive-gyre.md#4-quantum-queries) is only sketched. [The corollary on old disks](gyre-async-links.md#6-old-disks), in which seeds are read at a later time, is proved for classical queries only.
- *Chosen randomness.* The term $`\mathsf{Adv}^{\mathsf{sig}\ast}`$ enters as an assumption, since $`H`$ may be any function. When $`H`$ is modelled as a random oracle, [Lemma E′](resets-lift-short-keys.md#1-model-counts-and-terms) obtains it from ordinary unforgeability. The derivation loses about $`8 \Pi 2^{-256}`$ for each key, with $`\Pi`$ taken over the queries to $`H`$, and another $`Q_v^2 2^{-257}`$ for $`Q_v`$ signatures.
- *Copies with no rule on answers.* Theorem 2 cannot do without the rule on answers of section 2, and the reason is as follows. An answer carries no name of the ask it belongs to, and the asker parses it against its own ask and header. It is thus possible to hand a twin the answer meant for another twin. Without the count, the leaves are then parsed at a shift, and bits of a hidden $`k_l(h)`$ decide whether the answer is refused as a whole. This breaks step 4, and for classical queries it breaks hop 2 too. Inside an answer, corrupt members pick the bytes and lengths of their statements. This lets them line up the fill bits of a slice with most bytes of a key value (40 of 46 in the run below). The two asks start with the same member. The twin forwards the valid leaf of that member if and only if it accepts the answer (D11), which discloses the bit. One run at 67 of 100, with 99 members listed, recovered a key $`k_l(0)`$ in its entirety from 2,000 answers. It was given the key's values at the 33 corrupt places, which the corrupt members hold, and it used no echo at all.<sup>[computed](../code/calc/security/randomness-gyre-shifted-answer.py) on a model of bytes with no rule on answers</sup> The attack works with a set $`\mathcal{Z}`$ steered by marks (D3). We only sketch how the asks steer the marks.<sup>sketch</sup> D1 and D3 leave a member of $`\mathcal{Z}`$ with no item, and its point is then the stream of $`k_l(0)`$. For $`l \in \mathcal{Z}`$, the key therefore contributes one more point of the dealer's share. The 33 corrupt points and this one determine a polynomial of degree 33, just as 33 + 34 shares determine one of degree 66. Taken with those of the corrupt dealers, the shares of 34 honest dealers then determine $`\mathbf{s}_1`$.
- *The union over sets.* A cheating dealer does pick the members that pass once it has seen the challenges. For $`T \le 2f + 2 \le M`$, the dealer gains a factor of about $`\binom{M - f}{f + 2}`$ from this. At 17 of 25 the factor is 14 bits, while $`\varepsilon_{\mathrm{luck}}`$ pays 27.5 bits.<sup>sketch</sup>
- *Unchanged.* Lemma 15 (d) is still a sketch, and Theorem 5 is [proved](gyre-async-lines.md#2-the-theorem) only for classical queries. Order, Time and Choices stay premises. The bounds count queries and layers; gates and memory go uncounted. Treating $`H_e`$ as a random function alongside SHAKE256 is a modelling assumption.

The rules Hash chain, Collide, Never shown and Reprogram lists are machine-checked in Lean ([Table 1 of the quantum lift](quantum-lift.md#4-the-rules)). A bound on forgery in the square-root form of Theorem 1 is also proved in Lean, under static corruption and with ideal links, identity signatures, pads and draws. Lean proves it [with ideal digests](../lean/Gyre/Async/Quantum/Seeded.lean#L135 "Gyre.Async.Quantum.Seeded.whole") in the ordinary form and in a strong form that counts each accepted attempt as given, and [with partly hashed digests](../lean/Gyre/Async/Quantum/HashedSeeded.lean#L460 "Gyre.Async.Quantum.HashedSeeded.whole") in the ordinary form. With partly hashed digests, slices, leaves, key hashes, totals, roots, vectors and chains are hashed, while sessions, outputs, headers, DEALs, proofs and the digest of K4 [stand for their own digests](../lean/Gyre/Async/Quantum/Statement/Hashed.lean), so the bound is for that variant of the protocol. The model hides keys and salts by the rule Hide, in place of steps 3 and 4, and Lemma 1, step 2 and the entries of witnesses above the roots are on paper. The bound's constants are specific to it; its solvers keep private random oracles and, with ideal digests, a list of dealings that they read in superposition, and their work goes uncounted. The statement covers programs with coins that [represent the adversary](../lean/Gyre/Async/Quantum/Statement/Joined.lean) within any error $`\eta \gt 0`$. Each solver lies within $`\eta`$ of a quantum program around the adversary, and its classical calls are tallied on a twin of the adversary that has the same counts. Both bounds [extend to lasting links](../lean/Gyre/Async/Links/Main.lean#L7 "Gyre.Async.Links.quantum, Gyre.Async.Links.hashedLinks"). These models are bounded. On links, a win counts only if no two honest messages clash in one slot ([links](../lean/BOUNDS.md#s59)). Records there are of bounded length, and a term of the bounds covers any honest message too long to decode. The model refuses any action that its encoding of messages does not admit ([records](../lean/BOUNDS.md#s62)). Each challenge is drawn from the 256 bytes of a single answer of $`H`$. If those bytes run out, the challenge ends up lighter, having fewer than 49 terms ([challenges](../lean/BOUNDS.md#s63)). The final challenge in a proof's chain uses no more than the 3,584 values of one answer and is 0 beyond them ([chain](../lean/BOUNDS.md#s64)). The bounds on false shares and false blame, Theorem 2 and the corollary on committees that are not fit are supported by written arguments. Parts labelled as sketches are not proved.

The four rules come from [the quantum lift](quantum-lift.md), which cites the work they build on. The model, stops, lemmas and hops that this file lifts are taken from [the proof of Gyre on an untrusted log](gyre-async.md) and [the proof on copies](resets-gyre.md#8-gyre-on-an-untrusted-log).
