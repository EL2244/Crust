# The stateless signer for four parties: adaptive corruption and quantum queries

The four-party stateless signer retains its bound for signing on dealt keys, with no loss factor, when the adversary corrupts one party at any time (Theorem A1). The result holds in the classical model, treats $`F`$ as a random oracle that the reduction may program, and assumes a dealer that is never corrupted. The static bound additionally extends to an adversary making superposition queries to $`G'`$, Coin and $`H'`$, both for dealt keys (Theorem Q1, Corollary Q2) and for keys from the specified key generation (Theorems R1 and R8). Each bound contains the term $`\mathsf{core}(Q_a)`$ for a single forger of the listed game. For quantum queries it sits under a square root, which costs it a factor of 17/16, next to a term for hidden salts. For generated keys it becomes $`N_G\,\mathsf{core}(Q_a)`$, alongside terms for the PRF, the EUF-CMA security of ML-DSA-65, the IND-CPA security of ML-KEM and the seed of KeyGen_internal. Both the adaptive and the quantum reductions in this file are pen-and-paper proofs. Lean verifies [the rules of the lift](quantum-lift.md#9-what-lean-covers) and the bound for [the listed game](stateless-four-signing.md#the-listed-game); it does not verify these reductions.

The scheme in question is [a stateless signer](../specs/nunatak-stateless.md), i.e. the four-party signer that keeps no state. The proofs depend on [signing as specified](stateless-four-signing.md#signing-as-specified), to be read first.

For adaptive corruption, observe that prior to the corruption the adversary sees the four pieces only through sums that are symmetric in them. Hence the reduction need not know beforehand which piece will stay hidden. It places the three pieces it will give up in an ownerless pool, assigns owners to them when the corruption happens, and explains the messages sent so far by fixing the pads under which they travelled. With quantum queries, one step cannot be handled by a rule of the lift alone. A hidden salt belongs to a first view, whereas the inputs containing it name only a later view, so no fixed table determines which salt a given input tests. For that step we tag each view with the number of its salt, and the oracle carries this number itself (Lemma Q5). Theorem R8 applies the same tagging to views for the keys of many lists.

## Adaptive corruption

This part proves that the bound for signing on dealt keys holds with no factor when the adversary picks the corrupt party at any time, if $`F`$ is a random oracle that the reduction may set. Symbols and events are those of the proof of signing, and algorithms and numbered tables those of [the specification](../specs/nunatak-stateless.md).

Before the corruption the adversary sees ciphertexts, lengths, facts, MACs, refusals and signatures. These read the four pieces of a secret only through sums that treat the pieces alike. So the reduction keeps three pieces with no owner in a *pool*, sends uniform strings, and names the pieces at the corruption. Then it runs the static simulator on all past requests, and sets each pad so that the string already sent opens to the right message. Masks that are set at a corruption to fit the transcript and a share drawn only then are the device of [Katsumata, Reichle and Takemure, 2024](https://eprint.iacr.org/2024/1033) (section 1.1), and [the tools](adaptive-tools.md#11-credits) credit the sources of tables, pads and pools.

### The adaptive game

Keys are those of Corollary S2: Algorithm 2 runs on a key as in K1 and a uniform nonzero seed, and each party gets its bytes on an ideal link. The dealer gives the adversary $`\mathcal{A}`$ the values $`\rho`$, $`\mathbf{t}`$ and $`\mathsf{kd}`$ before its first step, and shows nothing else. $`F`$ is a random oracle on key, function, version, purpose and input, independent of $`G'`$, Coin and $`H'`$, so samplers end as in K2 with chance 1. All calls are classical, and $`H`$, ExpandA and SampleInBall are as in the model K.

All four parties start honest. $`\mathcal{A}`$ clones, resets and asks instances as in the model K. Once, between two requests, it may name a party $`J`$. It gets the stored bytes of $`J`$ (Table 7) and plays $`J`$ from this time $`\tau`$ on. A party draws nothing, and a cache follows from these bytes and the requests, so this is the whole history of $`J`$, and nothing is erased.

$`\mu`$ is *approved* once two parties that are never corrupted have replied to requests of sessions on $`\mu`$. So a reply of $`J`$ before $`\tau`$ approves nothing. The count reads the sessions that such parties started as evaluators. $`Q_s`$ includes the requests to $`J`$ before $`\tau`$, $`Q_G`$ the calls of $`J`$ and of the dealer, and $`Q_F`$ counts the calls of $`F`$ by $`\mathcal{A}`$.

**Theorem A1.** The chance of a valid pair $`(M', \mathsf{sig})`$ with $`\mu`$ not approved or $`\mathsf{sig} \ne \mathsf{sig}(\mu)`$, in a run whose count is at most $`Q_a`$, is at most $`\mathsf{core}(Q_a) + \varepsilon_A`$, where

```math
\varepsilon_A = \varepsilon_S + \frac{15\,(Q_F + 7)}{2^{256}} = \frac{Q_s}{q^9} + \frac{65\,Q_G + 15\,(Q_F + 7)}{2^{256}} + \frac{3\,Q_G^2}{2^{512}} .
```

The bound also covers a valid pair on an $`M'`$ that no caller approved at a party that was then honest. The terms of $`\mathsf{core}`$ are those of one forger $`\mathcal{B}`$ of the listed game. It runs $`\mathcal{A}`$ once, takes each request before $`\tau`$ twice, sets $`F`$ at $`\tau`$ under the seven keys of $`J`$, and sets no other oracle.<sup>proof</sup>

An adversary that names nobody may name party 0 just before its output. Approvals and the count can only shrink, so a win stays a win. From here on $`\mathcal{A}`$ is deterministic and names one party.

### Before the corruption

Before $`\tau`$ a *guess* is a link MAC, cookie or directed MAC under any key that was not shown on this input, or a party's own slot on a message that was not shown. The *outline* of an answer is the reason of a refusal, or the receivers and lengths of the messages of a reply with its facts, signature and last byte. A view $`V_r`$ is *true* if each slot of each delivery $`r' \lt r`$ in its history is the hash of the message that its sender's code forms at $`V_{r'}`$, or is empty where none is due.

**Lemma A2 (outlines read sums).** Take the real run up to any step before $`\tau`$, with no guess that passes, and with no Clash among the calls "V0", "V" and "slot", those for the slots of guesses left out. (a) A view that two members of a session hold is true, each plaintext that a party opens is that of the honest run on this view, and each fact that holds is true. (b) When an evaluator opens delivery $`E + 3`$, all three members have replied on $`\mu`$ and both evaluators have passed step 4. (c) The outcome of each test, the outline of each answer and the length of each message that a Replay forms on its way are a function $`\mathsf{Out}`$ of the requests and approvals, the earlier answers, the calls "V0", "V" and "slot" on these, and the following values of sessions as in (b): $`\mathbf{g}`$ of a listed nonce, $`\mathbf{w}_1`$ and $`\psi'`$ of a listed attempt, $`\psi`$ of $`(\nu, a^\ast(\nu))`$, and $`\mathbf{z}`$ of $`(\nu^\ast, a^\ast)`$.<sup>proof</sup>

*Proof.* We go by induction on the steps of the run. A party has one state, so by the proof of Lemma S4(c) all its plaintexts at $`V_r`$ are a function of $`V_r`$, also in steps 6 to 9.

(a) Each of the six slots has one of the two members as sender or receiver. A sender tests the slot against its own message. A receiver opened the message under a MAC that the sender showed at this view. A party that opens a message at $`V_r`$ thus shares $`V_r`$ with the sender, so the view is true, and both ran on true facts and on plaintexts of the honest run. A fact holds only on a cookie or MACs that an evaluator showed, on values of such a run.

(b) This evaluator passed step 4 on delivery $`E + 2`$. The other one showed reply $`E + 3`$, so it passed step 4 too, on messages that $`D`$ and this evaluator showed.

(c) Tests of form, order, cache, approval, slots, link MACs and facts read requests, earlier answers and these calls, and a request is refused at its first guess. All other tests read opened plaintexts. Up to delivery $`E + 3`$ they pass, as lengths, proofs and the MAC on masks do in an honest run, and the adder gives the true rounding <sup>[Lean](../lean/Stateless/Steps/Main.lean#L20 "Stateless.Steps.completes'")</sup> (in a model whose [bound on the depth of a plan](stateless-four-signing.md#from-sessions-to-the-stock-signer) changes no answer). Table 12 fixes the lengths of replies up to $`E + 3`$, also on a view that is not true, and the list fixes the length of step 6. In steps 7 to 9 true tags pass, received and own values add to $`\psi'`$ or $`\psi`$, and each entry, report and test follows from LowTest, HighTest and the tests of section 5.3 on $`\mathbf{z}`$. By the proof of Lemma S7(c) the first pass of an interval is $`a^\ast(\nu)`$, and a release is on $`(\nu^\ast, a^\ast)`$. □

A lying coordinator can still lead a party to views that are not true, by the two slots that this party does not test. The party answers there, and nobody opens its messages.

### The reduction with a pool

$`\mathcal{B}`$ plays the listed game $`\mathsf{L}`$ with place 3 hidden, and until the last step of the proof this game has no cap. A *label* is $`\lambda = (V, i, l)`$ for a view, a sender and a receiver. $`\mathcal{B}`$ draws, as it reads them, $`G'`$, Coin, $`H'`$, an oracle $`F_0`$, and
- a uniform $`\mathsf{kd}`$, which it hands to $`\mathcal{A}`$ with $`\rho`$ and $`\mathbf{t}`$;
- the pool: for each place 0, 1, 2 a uniform piece of the key and a random function for the purposes "nonce" and "attempt", from which Algorithms 3 and 4 give the pieces that $`\mathcal{B}`$ names in $`\mathsf{L}`$;
- a random function for MAC for each party (cookies) and each pair (links, facts, notices);
- a uniform stream $`c_\lambda`$ for each label;
- the *secrets*: uniform strings for the 14 keys that Algorithm 2 draws, the dealer's seed and $`\mathit{dd}`$, and a salt for each $`V_0`$ and each seed or pair key.

*Before* $`\tau`$ it answers calls of $`F`$ by $`F_0`$, and requests by $`\mathsf{Out}`$ or, where this is undefined, by a refusal. It makes the calls "V0", "V" and "slot" where the code makes them, but for the slots of guesses. A message of $`n`$ plain bytes at $`\lambda`$ is the first $`n`$ bytes of $`c_\lambda`$ with their MAC, and cookies, directed MACs, notices and digests are formed as specified. A guess is refused with no test. It *passes* if it equals the value of $`\mathcal{B}`$'s function, or the hash of the message so formed. When an evaluator opens delivery $`E + 3`$, $`\mathcal{B}`$ names its $`M'`$, asks for nonces and settles attempts as the forger of Theorem S1 does at step 4. This gives the values of Lemma A2(c), where $`\mathbf{z}`$ takes three dithers and masks from the pool.

*At* $`\tau`$ let $`\sigma_J`$ map the parties $`j \ne J`$ in order to the places 0, 1, 2, and $`J`$ to 3.
1. Read the seeds $`k_j`$ ($`j \ne J`$), the pair keys $`K_{J,l}`$ and $`C_J`$ from the secrets, and let $`\mathbf{s}_j`$ be the piece of place $`\sigma_J(j)`$. Set $`F_0`$ at version $`R`$: "nonce" and "attempt" under $`k_j`$ to the function of place $`\sigma_J(j)`$, MAC under $`C_J`$ and $`K_{J,l}`$ to the functions of $`J`$ and of these pairs, the salts under these keys to those of the secrets, and the pad under $`K_{J,l}`$ to $`c_\lambda`$ at each label whose two ends are $`J`$ and $`l`$.
2. Start the simulator $`\mathsf{S}`$ for $`J`$. Its own functions are those of the other parties and pairs, with $`c_\lambda`$ as pads, so row 7 of Table S2 is the start of $`c_\lambda`$. Take the key tags of $`J`$ from row 6, and form its bytes with a call for their digest.
3. *Replay.* Run the requests, clones and resets before $`\tau`$ again in their order, by the code of $`J`$ at $`J`$ and by $`\mathsf{S}`$ elsewhere. When a message $`m`$ is first sealed under a pad at $`\lambda`$, be it shown or only formed inside a Replay, add $`m`$ to the start of this pad. So the ciphertext is the start of $`c_\lambda`$. Stop if an answer differs from the one given. Else hand over the bytes.

*After* $`\tau`$ it answers by $`\mathsf{S}`$, and calls of $`F`$ by $`F_0`$ as set. In the replay and after it, it settles attempts as in Theorem S1, and it passes on the output of $`\mathcal{A}`$.

So the replay explains each message to or from $`J`$, on true views and on others. The *merged run* is the replay with the steps of $`\mathcal{A}`$ put back in their first order, and then the run after $`\tau`$. Its record is the record of $`\mathcal{B}`$.

Beside the run of $`\mathcal{B}`$ draw the leftover of Lemma S3 for $`J`$, with its salts from the secrets. $`\mathcal{B}`$ reads none of it. Of the secrets it reads nothing before $`\tau`$, and then only the keys of $`J`$ and the salts under them.

**Table A1.** The events, on the run of $`\mathcal{B}`$, the key and draws of $`\mathsf{L}`$, the secrets and the leftover. Calls come in the order in which $`\mathcal{B}`$ makes them, and *after* $`\tau`$ means after the replay.

| Event | Before $`\tau`$ | After $`\tau`$ | Charged to | Chance |
|-|-|-|-|-|
| Search (i): a call of $`F`$ by $`\mathcal{A}`$ has as its key | the dealer's seed or one of the 14 keys | this seed or one of the 7 keys that $`J`$ lacks | a call of $`F`$ | $`15/2^{256}`$ |
| Search (ii): two keys are equal, or a pair key or the seed is zero | at any time | at any time | the run | $`98/2^{256}`$ |
| Search (iii): $`\mathcal{A}`$ calls "dealer-draws" or "key-digest" on an input with the 14 keys or $`\mathit{dd}`$ in their places | at any time | at any time | a call | $`2^{-512}`$ |
| Clash | Table S1 | Table S1, the replay included | a pair of calls | $`6/2^{512}`$ |
| Salt: a call of $`\mathcal{A}`$ holds the salt of the proof that it names | any proof | Table S1 | a call | $`2^{-256}`$ |
| Lucky, by a call on a new input that holds the salt of the proof that it names | none | Table S1 | a call | $`64/(2^{256} - 2^{16})`$ |
| Guess: the first guess of a request passes | as above | Table S1 | a request | $`2^{-255}`$; $`q^{-9}`$ |

Fix $`J`$. Let $`\mathcal{B}_J`$ be this adversary of K\* in the unnamed form. It names $`J`$, $`R_k = R`$ and a uniform $`\mathsf{kd}`$, uniform pieces, seeds and keys of $`J`$, installs one state with true sets at each other party, and holds $`F`$ as coins of its own. It runs $`\mathcal{A}`$ on $`\rho`$, $`\mathbf{t}`$ and $`\mathsf{kd}`$, answers requests to $`J`$ by the code of $`J`$ until $`\tau`$, and halts if $`\mathcal{A}`$ names another party. Beside this game draw *unread strings* for the dealer's seed, $`\mathit{dd}`$ and the seven hidden keys.

**Lemma A3 (the replay is a static run).** (a) Lemmas S3 to S7 hold if Lucky counts only calls that hold the salt of the proof that they name. From here on Table S1 is read in this way. (b) Let $`\Gamma'_J`$ be the set of runs of $`\mathcal{B}`$ in which $`\mathcal{A}`$ names $`J`$ and no event of Table A1 occurs. There the replay does not stop, and $`\Gamma'_J`$ maps one to one, with equal chances, onto a set $`\Gamma_J`$ of runs of $`\mathsf{S}`$ with $`\mathcal{B}_J`$. On $`\Gamma_J`$ no event of Table S1 occurs, the record is that of $`\mathcal{B}`$, and the true values are those of $`\mathsf{L}`$ renamed by $`\sigma_J`$.<sup>proof</sup>

*Proof of (a).* Lemmas S3 to S5 and S7 read Lucky only through the second claim of Lemma S6. There a pass of step 4 on a false claim gives a Lucky call on the chain that $`V_2`$ forms, and each call of this chain holds the salt that the history gives. This salt is a value under a key of $`J`$, so the narrower event still reads only what Lemma S5 allows.

*The map.* Steps 1 to 3 turn a run of $`\mathcal{B}`$ into coins of $`\mathcal{B}_J`$, functions and draws of $`\mathsf{S}`$, leftover and unread strings. The values of $`F_0`$ that step 1 overwrites stay as spare values. The inputs of "nonce" and "attempt" do not name the piece, and $`\mathsf{L}`$ reads pieces only through sums. With its draws kept by $`(\mu, \nu)`$ and $`(\mu, \nu, a)`$, an answer does not read the time of the ask. So the renamed values answer the asks of $`\mathsf{S}`$ as $`\mathsf{L}`$ does, up to Bad and by Lemma S7(c). Split $`\Gamma'_J`$ by the keys of $`J`$ and by the list of labels and messages that step 3 adds. On each part the map renames uniform values and adds fixed strings, so it keeps chances. The induction below shows that the run of $`\mathsf{S}`$ with $`\mathcal{B}_J`$ on the image is the merged run. This run seals these messages at these labels and so shows its part, and the map is one to one.

*Two orders.* Calls with the purposes and streams of section 8, draws of row 3, the slots of guesses and the digest of $`J`$'s bytes *move*: $`\mathcal{B}`$ makes them in the replay, after the calls of $`\mathcal{A}`$ before $`\tau`$. All other calls keep their order. Take the merged run up to a step that the replay reaches, with no guess that passes. It has no Clash. A pair of equal answers is a Clash in each order. A field of a call that stays is still met by each later answer. A field of a call that moves is an earlier answer (at $`V_1`$, one that the prover showed), so an answer that meets it makes a pair of equal answers. With no Clash, a call that gives a string comes before each call that holds it, in both orders. So views have the same histories in both, and calls name the same proofs.

*One induction.* Go through the calls, tests and answers of the merged run before $`\tau`$. Below some step let the run of $`\mathsf{S}`$ with $`\mathcal{B}_J`$ agree with it, with no event of Table S1, no guess that passes and the answers that $`\mathcal{B}`$ gave. By Lemma S3 the real run has the same record there. Its calls that Lemma A2 names are calls of the merged run, so Lemma A2 applies below this step. Now take the step. By the two orders it is no Clash.
- *Pads.* It reads no pad before the first sealing, since $`\mathcal{A}`$ makes no Search and a receiver reads a pad only after a MAC that the sender showed. The messages that $`\mathsf{S}`$ and the code of $`J`$ seal are those of the real parties (Lemmas S5 and S7(c)), so a function of the view, and a label meets one message. A label belongs to one round, so row 7 meets no shift. So the step is the same in both runs.
- *Salt.* A call of $`\mathcal{A}`$ would be Salt of Table A1, and the code of $`J`$ calls no chain whose salt it lacks.
- *Guess.* A guess under any key is the first of its request, as in the run of $`\mathcal{B}`$, since an earlier one ended the request. It meets the same function, or $`c_\lambda`$ at the length of Lemma A2(c). So it does not pass, which covers (a) and (b). Guesses (c) to (e) lie in a message of $`J`$ that has opened. By Lemma A2(a) this is the message of the honest run, with the true pair, string or values, so it holds none.
- *Lucky.* A call of $`\mathcal{A}`$ would be Salt of Table A1. Chains of other proofs start from a $`V_P`$ with another place. On a proof of $`J`$, $`V_2`$ repeats calls of the code of $`J`$, which showed it the levels and any top shares at this view. This code is an honest prover. It tested its four slots in each delivery below $`V_{E+1}`$, so the history holds its own messages and those that its verifiers showed it, and its $`\mathbf{g}`$ is true by Lemma A2(a). So its claim is not false, and no state of its chain is doomed.
- *A test or an answer* is thus that of the real run. By Lemma A2(c) outcome and outline are those of $`\mathsf{Out}`$, and strings come from $`c_\lambda`$ and the same functions. So $`\mathcal{B}`$ went on alike and gave this answer.

So the replay does not stop. After $`\tau`$ both sides run $`\mathsf{S}`$ from one state and with the same calls behind them. A Lucky call on an old input repeats a Lucky call before $`\tau`$, which the induction excludes. So each event of Table S1 is one of Table A1. □

**Lemma A4 (events).** All events of Table A1 together have chance at most $`\varepsilon_A - 2^{-256}`$.<sup>proof</sup>

*Proof.* No event before $`\tau`$ reads $`J`$, and from $`\tau`$ on the run shows $`J`$. Take the key and draws of $`\mathsf{L}`$ as drawn at the start. Each entry is a chance given these and the run of $`\mathcal{B}`$ before the step that pays it. So a step pays once and not once for each party.

*Search.* The secrets are independent of all other draws. Before $`\tau`$ the run has read none of them, and it never reads the seed, $`\mathit{dd}`$ or the seven keys that $`J`$ lacks. There are $`\binom{14}{2} = 91`$ pairs of keys, six pair keys and one seed. *Clash.* Each new answer is uniform. *Salt.* With no Clash so far a call names at most one proof, so one $`V_0`$ and one key, and the run has not read this salt. *Lucky.* Fix also all draws but $`G'`$, Coin and $`H'`$. After the replay all pads are set, so earlier calls fix the claim that a call meets, and the second paragraph of the proof of Lemma S6 applies. *Guess.* Before $`\tau`$ a guess meets a MAC that $`\mathcal{B}`$ has not read, as in (a) and (b) of Table S1. After $`\tau`$ the entries are those of Lemma S3, since $`\mathcal{B}`$ too reads a MAC under a hidden key first when it shows it.

A request pays once, when $`\mathcal{A}`$ sends it. A call pays one of Search (iii), Salt and Lucky, by its purpose and the proof that it names, so under $`65/2^{256}`$. Each call is one of $`\mathcal{A}`$, one that the code or the dealer makes, or a draw of row 3 in its place, so $`Q_G`$ bounds them. □

*Proof of Theorem A1.* Let the dealer's seed be uniform, at $`2^{-256}`$. Let $`E_J`$ be the event that $`\mathcal{A}`$ names $`J`$ and Search does not occur, read on the seed, keys and $`\mathit{dd}`$ of the dealing. On $`E_J`$ drop the digests of the stored keys of all parties but $`J`$, as in Corollary S2. The real game is then K\* against $`\mathcal{B}_J`$, beside the unread strings. The draws of Algorithm 2 are uniform, so any three pieces are uniform and independent of $`\mathbf{s}`$. $`\mathit{dd}`$ and $`\mathsf{kd}`$ are answers to calls that nobody else makes, and the dealing comes before all other calls. Under each hidden key $`F`$ is a random function that only honest code reads.

Let $`W`$ be any event on the record and the true values. Lemma S3 holds for each value of the coins of $`\mathcal{B}_J`$. On its space the real run on $`\Gamma_J`$ has the record of $`\mathcal{B}`$, so $`\Gamma_J`$ lies in $`E_J`$ and $`\Pr[W \wedge E_J] \le \Pr[W \wedge \Gamma_J] + \Pr[E_J] - \Pr[\Gamma_J]`$. The events $`E_J`$ and Search split the real game, and the sets $`\Gamma'_J`$ split the runs of $`\mathcal{B}`$ with no event. Summing over $`J`$ gives

```math
\Pr[W] \le \sum_J \Pr[W \wedge \Gamma'_J] + 1 - \sum_J \Pr[\Gamma'_J] \le \Pr[W \text{ and no event, in the run of } \mathcal{B}] + \varepsilon_A - 2^{-256} .
```

Let $`W`$ be the win. With no event, $`\mathcal{B}`$ names $`M'`$ before $`\tau`$ only when three parties have replied on $`\mu`$ and both evaluators have started (Lemma A2(b)). At least two of the three and one of the two are not $`J`$. From the replay on, Lemma S4(d) applies. So the $`\mu`$ of each named $`M'`$ is approved, a caller approved $`M'`$ at a party that was then honest, and the count holds each settled pair. The run is thus one of $`\mathsf{L}(Q_a)`$, and $`\mathcal{B}`$ wins it as in Theorem S1. □

### What adaptive corruption costs

The terms of $`\mathsf{core}`$ lose nothing. At $`Q_F = Q_G = 2^{128}`$ and $`Q_s = 2^{64}`$, $`\varepsilon_A`$ is about $`(65 + 15) \cdot 2^{-128} \approx 2^{-121.7}`$. With $`F`$ an oracle each PRF term of Corollary S2 is about $`Q_F/2^{256}`$, so the static terms come to $`(65 + 8) \cdot 2^{-128} \approx 2^{-121.8}`$. A guess of $`J`$ multiplies these and $`\mathsf{core}`$ by 4.

`keys::generate` adds three terms, taken first and in the real game. Let its own seed be uniform, in place of the dealer's. A search for it costs $`Q_F/2^{256}`$, and without one the two seeds that it derives are uniform. Steps 1 and 2 of [Lemma 13 on seeds](low-bits.md#from-drawn-values-to-the-standards-seeds) then cost $`\mathsf{Adv}_\xi`$ and $`\mathsf{Adv}_{\rho'}`$.<sup>proof</sup>

### Limits of the adaptive bound

- *The oracle.* In the specification $`F`$ is KMACXOF256, which Theorem A1 treats as an oracle separate from $`H`$; this is an assumption. If $`F`$ is instead a PRF, the proof keeps the guess of $`J`$, as in [Lemma G](adaptive-tools.md#3-guessing-the-set). The win is split according to $`J`$, and a static adversary runs the code of $`J`$ up to $`\tau`$, aborting if a different party is named. The outcome is the bound of Corollary S2 multiplied by 4.<sup>proof</sup>
- *Scope.* The bound applies to a single dealing over ideal links, a single version of the rules, classical calls, a dealer who is never corrupted, and a single corruption over the key's lifetime. [Several versions or dealings](stateless-one-key.md#limits-of-several-signers), [the hand-over](stateless-one-key.md#the-bound-with-this-hand-over), [the beacon](stateless-four-signing.md#the-beacon-on-other-keys-and-its-limits) and quantum queries (Corollary Q2 (c)) are proved with the guess, at a factor 4 per dealing.
- *Key generation* is also proved with the guess, losing a factor 4 ([Corollary G8](stateless-engine.md#adaptive-corruption-with-generated-keys)). In Part B each party's points, proofs and ends are sent in the clear, so answers given before the corruption depend on more than sums. Finding a simulator that explains them afterwards is an open problem.
- *Pads on steps 6 to 9.* Steps 6 to 9 transmit values of individual pieces. [The static proof in Lean](../lean/Stateless/Steps/Main.lean#L25 "Stateless.Steps.unique65'") allows them to be sent in the clear, whereas the pool requires the pads. Lemma A2 requires that no length depend on a single piece. This differs from the close in [step 3 of the three-party signer](nunatak.md#12-the-protocol), which depends on the top bits of one.
- *Timing* lies outside the model. An implementation must ensure that timing reveals nothing about these plaintexts beyond their kinds and numbers. The crate's timing check treats them as public (`step_seven` to `step_nine` in [party.rs](../code/nunatak-stateless/src/party.rs)) and hence does not check this.

## Quantum queries in signing

This part lifts [the bound for signing](stateless-four-signing.md#signing-as-specified) to an adversary that queries the hash functions in superposition, on dealt keys and on keys of a model Kq that generated keys meet too. It changes no step of the specification. It keeps the model, simulator and lemmas of that proof, and uses sections 1 to 5 of [the quantum lift](quantum-lift.md), called the lift.

The simulator programs no oracle and the reductions run the adversary once, so each step on messages carries over by the shadow lemma. The steps that count calls are in Table Q1. One step needs more than a rule of the lift. A hidden salt belongs to a first view $`V_0`$, but the inputs that hold it name only a later view, so no fixed table says which salt an input tests. Lemma Q5 builds such a table into the oracle.

### The quantum model of signing

The adversary is an algorithm in [the lift's model](quantum-lift.md#1-the-model). It issues $`Q`$ queries to $`G'`$, Coin and $`H'`$ across $`D`$ layers and sends classical messages. Here $`D`$ accordingly means a depth, and the dealer of a session is referred to in words. $`H`$, ExpandA and $`F`$ are fixed functions that the adversary may evaluate in superposition. We define an *honest call* as one made by an instance or by the game. The quantity $`n`$ bounds all classical calls, counting every honest call the specification makes, so $`Q_s \le n`$ via the call "answers". Every count is a per-branch cap. Advantages are taken over quantum solvers that run the adversary a single time with its $`Q`$ and $`D`$, query their challengers classically, and keep the random oracles as their own functions. These functions may be replaced, as [for Nunatak](nunatak-quantum.md#2-proof), by [a PRF that is secure under queries in superposition](counted-premises.md#8-private-functions). The substitution adds three PRF terms, one before the terms for $`F`$, one after them, and one to $`\mathsf{core}`$, so that this last one lies under the root below. When $`F`$ is also modelled as an oracle, only the last one is added, except in Corollary Q2 (d), which retains all three. Throughout these parts a *host* means, as in the lift, the honest code running around the adversary in a rule's game.

K2 and K3 speak of earlier calls, which no game can read from a layer. The *model Kq* replaces these two conditions, and Kq\* is Kq with random functions under the hidden keys.

- **K2q.** The game draws $`\mathsf{kd}`$ uniformly from 64 bytes and shows it. The adversary names the other values of K2, $`J`$ among them, at once, with no query between.
- **K3q.** In the named form the adversary declares a pair key of $`J`$ by a string $`x_K`$. The game calls $`G'(\text{"pair-name"}, x_K)`$ for the name, and the key is $`\kappa(\mathsf{kd}, x_K)`$. Here $`\kappa`$ is fixed from the start by $`F`$ and by tables apart from the purposes of Table 6, and solvers hold these tables and compute it. Names of hidden keys are any strings that differ within a pair.

A *salted call* is a call "prover", "coins-start" or "coins" that honest code forms on a hidden salt, which is $`\sigma`$ if both evaluators are honest and $`\sigma_D`$ if $`J = E_1`$. Let $`\mathsf{S}^\circ`$ be the simulator $`\mathsf{S}`$, except that in row 3 of Table S2 it draws $`h_0`$, the five points (outside the nodes) and an evaluator's $`V_P`$, once for each $`V_{E+1}`$ and prover. Its draws of $`V_P`$ and $`h_0`$ count as salted calls. It makes each other honest call at the purposes of Clash° below, whose inputs it knows from Table S2, named values and the messages of $`J`$. Histories and claims are read from the honest calls so far. The run with $`\mathsf{S}^\circ`$, like each game below, *halts* at the first of three events.

- *Clash°.* Two signers draw one $`\mathsf{kd}`$, or two honest calls "V0", "V", "slot", "prover", "coins-start", "coins", "verdict", "coins-used" or "pair-name" give one value, where their inputs differ or one is salted. The digests $`h_1, \dots, h_5`$ under a hidden salt are left out.
- *Lucky°.* An honest evaluator passes step 4, and the claim of the $`V_P`$ that it forms for $`J`$ is false.
- *False.* An honest evaluator starts a session on a false rounding.

Put $`s = Q + n`$, $`s' = 2Q + n`$, $`\delta = 2^{-512}`$, $`\Theta = (2\sqrt{DQ} + \sqrt{n})^2`$ and $`\varepsilon_p = (1 + 2^{-100}) \cdot 64/(2^{256} - 2^{16})`$, and let $`2^b \ge Q_s`$. For $`m \le s`$ signers put

```math
A = 2\sqrt{DQ}\big(\sqrt{\varepsilon_p} + \sqrt{163\,s\delta}\big) + n\sqrt{8s\delta}, \qquad \mathsf{HC} = \Big(A + \sqrt{n\varepsilon_p + 2A\sqrt{n\varepsilon_p}}\Big)^2, \qquad \mathsf{luck} = \big(\sqrt{\mathsf{HC} + 2ms\delta} + \sqrt{ms\delta}\big)^2,
```

```math
x_L = \sqrt{5sn\delta} + 2\sqrt{DQn\delta}, \qquad \Phi = \Big(\sqrt{(4Q + 2n)2^{-256} + 3sn\delta} + x_L\Big)^2, \qquad x_R = 2\pi\sqrt{3s'2^b\delta}\,\big(2\sqrt{DQ} + n\big),
```

```math
x = 2\sqrt{D\Phi} + x_L + 4\sqrt{sn\delta} + 6x_R, \qquad e = \Phi + 9sn\delta + \pi^2s'^3\delta, \qquad \mathsf{B}(y) = \mathsf{luck} + Q_s2^{-238} + 2^{-255} + \Big(x + \sqrt{e + Q_sq^{-9} + y}\Big)^2 .
```

A *pair* $`(x', e')`$ says $`\sqrt{p} \le \sqrt{p' + e'} + x'`$ for the chances of one event in two games, in both directions. Pairs add.

### The bound under quantum queries

**Theorem Q1.** (a) Let $`m`$ signers run side by side in Kq\*, each with its own key of K1, hidden keys and time of K2q, and with all counts summed. Let an event $`W`$ read the record and the true values, and let $`y`$ be the chance of "<i>W</i> and no halt" in the run with $`\mathsf{S}^\circ`$. Then $`W`$ has chance at most $`\mathsf{B}(y)`$. (b) For one signer, the event of Theorem S1 has chance at most $`\mathsf{B}(\mathsf{core}(Q_a))`$ in Kq\*, and at most $`n_F\,\mathsf{Adv}^{\rm prf} + \mathsf{B}(\mathsf{core}(Q_a))`$ in Kq. (c) If $`F`$ is a further random oracle, counted in $`Q`$, $`D`$ and $`n`$, then $`n_F\Theta 2^{-256}`$ stands for $`n_F\,\mathsf{Adv}^{\rm prf}`$. All parts hold with and without the specification's held-set rule, and under the changes of sets in Lemma S9.<sup>proof</sup>

On dealt keys one premise on the fixed function $`F`$ enters. Fix a purpose $`p_0`$ that no step uses, and let $`\iota(k)`$ be the first 128 bytes of $`\mathsf{F}(k; p_0, \text{empty})`$.

- **(I)** The map $`\iota`$ is one to one on keys of 32 bytes. A random function has this but for $`2^{-513}`$.

**Corollary Q2 (dealt keys).** Take the setting of Corollary S2. (a) Under (I) the chance is at most $`8\,\mathsf{Adv}^{\rm prf} + \Theta\delta + 2^{-253} + \mathsf{B}(\mathsf{core}(Q_a))`$. (b) If $`F`$ is a further oracle, $`8\Theta 2^{-256}`$ stands for the first term, and (I) is not needed. (c) One corruption at any time costs the factor 4, with no erasure, also if approval and the count read only parties that are never corrupted. (d) Let the key come from ML-DSA.KeyGen_internal on a uniform seed that nothing else reads, and let nothing but Algorithm 2 read its secret part. This adds $`\mathsf{Adv}_\xi + \mathsf{Adv}_{\rho'}`$ of [Lemma 13 on seeds](low-bits.md#from-drawn-values-to-the-standards-seeds) to (a) and (b). `keys::generate` on a uniform nonzero seed adds these two terms, $`2^{-256}`$, and $`\mathsf{Adv}^{\rm prf}`$ in (a) or $`\Theta 2^{-256}`$ in (b). Part (c) holds for these sums.<sup>proof</sup>

To first order the new terms are $`4DQ \cdot 2^{-250}`$ for false proofs and $`x^2 \approx 16DQ \cdot 2^{-256}`$ for salts. Since $`(x + \sqrt{y})^2 \le (1 + \beta)y + (1 + 1/\beta)x^2`$ for each $`\beta \gt 0`$, the root costs $`\mathsf{core}`$ the factor 17/16 beside the term $`17x^2 \approx 4.25DQ \cdot 2^{-250}`$.

| Classical step | Classical term | Rule | Where |
|-|-|-|-|
| no early call on $`\mathsf{kd}`$ (K2) | a premise | Reprogram lists | Lemma Q4 |
| a name comes before its slots (K3) | a premise | an entry of the witness | Lemma Q4 |
| Clash: equal digests, late preimages | $`3Q_G^2\delta`$ | honest calls alone; Hash chain | Lemma Q4 |
| Lucky | $`64Q_G2^{-256}`$ | load of Coin and $`H'`$; Hash chain | Lemmas Q3, Q4 |
| Salt | $`Q_G2^{-256}`$ | Reprogram lists, Small range, Hide with tests | Lemma Q5 |
| Guess (b), an own slot | $`2^{-255}`$ a request | load of "slot" | Lemma Q3 |
| Guess (a), (c), (d), (e); the listed game | no call | the shadow | proof of Theorem Q1 |
| hidden keys | $`n_F\,\mathsf{Adv}^{\rm prf}`$ | solvers pass queries on; or Never shown | proof of Theorem Q1 |
| digests of stored keys | none | dropped, since the game is still | proof of Corollary Q2 |
| the hop on $`\mathsf{kd}`$ | $`2^{-256}`$ a call | a route through $`\iota`$; Never shown | proof of Corollary Q2 |

**Table Q1.** The steps of the classical proof that count or read calls. The call "held-set" counts in $`n`$ and in no rule: the simulator knows its input if $`J`$ is the dealer, and else its value goes under the pad of a hidden link. The proof of Lemma S9 reads no call of the adversary.

### Loads and false proofs

**Lemma Q3 (loads).** (a) But for $`2^{-256}`$ over Coin and $`H'`$, each point is CoinDraw(Coin(<i>h</i>)) for a share of at most $`\varepsilon_p/64`$ of all $`h`$, and for each $`V_P`$ and each nonzero vector $`\mathbf{e}`$ of under $`2^{19}`$ bits, the weights from $`H'(V_P, h)`$ have $`\sum_j e_j\mathsf{wt}_j = 0`$ for at most this share. (b) But for $`2^{-256}`$ over "slot", for each $`\mathsf{kd}`$, each string $`u`$ of at most $`2^{19} + 64`$ bytes and each $`z`$, fewer than $`2^{18}`$ strings $`t`$ of 32 bytes give the slot $`z`$ to the message $`u \Vert t`$.<sup>proof; [computed](../code/calc/variants/four_quantum_terms.py)</sup>

*Proof.* (a) The $`2^{512}`$ values $`h`$ have independent streams, and each test passes with chance $`2^{-256}`$ or $`1/(2^{256} - 2^{16})`$. By Chernoff's bound the count passes $`1 + 2^{-100}`$ times its mean with chance at most $`\exp(-2^{56}/3)`$, and there are under $`2^{2^{19} + 513}`$ tests. (b) This is [Lemma 3 for Nunatak](nunatak-quantum.md#3-keys-that-are-new-in-each-batch), with one row for each $`t`$. □

Let $`\mathcal{G}`$ be Kq\* with halts and two changes. First, an instance refuses each guess of the kinds (a) and (b) of Table S1, with no test. Then nothing reads a MAC under a hidden key before it is shown, and a request holds one such guess. So for every program this change costs $`Q_s2^{-238} + 2^{-256}`$, by Lemma Q3(b) with the MAC as $`t`$. Second, the salted calls of a proof, and the calls of Coin on its digests, are made once for each $`V_{E+1}`$ and prover, and their answers are kept apart from all other calls.

Lemma S4 holds until a halt, with (a) read for views that an instance holds: an instance makes the calls behind its own views, a name fixes a key of $`J`$ by the call of K3q, and (c) has its true $`\mathbf{g}`$. So clones of a prover repeat its inputs, and so does $`V_2`$, which takes top shares and levels on a hidden link. The second change is thus exact. No halt reads a hidden salt. For an event $`W`$ let $`W^\circ`$ be "<i>W</i> with no halt, or a halt at False".

**Lemma Q4 (luck).** $`\mathcal{G}`$ halts at Clash° or Lucky° with chance at most $`\mathsf{luck} + 2^{-256}`$.<sup>proof</sup>

*Proof.* Fix Coin and $`H'`$ as in Lemma Q3(a). *A fresh start.* At each K2q let the cells "V0" whose input starts with $`\mathsf{kd}`$ get fresh values. A cell lies in this list with chance $`\delta`$, so [Theorem 4 of the lift](quantum-lift.md#53-reprogramming) gives the pair $`(\sqrt{ms\delta}, ms\delta)`$. Two $`\mathsf{kd}`$ are equal with chance under $`m^2\delta`$. Else the new game reads such a cell at an *address*, the input with the number of the signer and the values named at K2q. This is exact, since nobody reads the address earlier, and a host routes each query by one call.

*One game on chains.* Hand the player all other tables as data: Coin, $`H'`$, $`\kappa`$, and for each signer $`\rho`$ and the functions under hidden keys, all drawn ahead. Record the honest calls at the nine purposes. A value is its own head. A point names the views, slots, $`V_P`$ or digest in its input, at most $`\nu = 7`$, and a point "slot" names the first 64 bytes of its message. The part holds the points "coins-start" and "coins".

A *witness* is such a point with the entries behind it, under any salt: the earlier digests, an entry "prover" at the place of $`J`$, the views down to an entry "V0" at an address, the slots of $`J`$'s messages to $`V_2`$ up to delivery $`E`$, and in the named form the entry of their one name. These are at most $`w = 5 + 1 + 1 + 7 + 1 + 7 + 1 = 23`$ entries. With the data they fix the roles, the key that opens $`J`$'s messages, the claim, the levels and all coins, as in Lemma S6, and we ask that the value of the last point lifts a false claim or a doomed state. In a database with no equal heads each name has one entry, so all but the last coin is fixed, and by Lemma Q3(a) and the degrees of Lemma S6 a share of at most $`\varepsilon_p`$ completes a witness. [Lemma 1 on witnesses by size](seed-engine-quantum.md#2-three-lemmas-on-coins), a wider form of Theorem 8 of the lift, bounds equal heads or a witness by $`\mathsf{HC}`$, with $`w\nu + 2 = 163`$.

*The halts.* Before a first Clash° a view fixes the roles, and so whether a salt is hidden, and $`V_P`$ fixes $`V_{E+1}`$ and the prover. So the two calls of a Clash° have different inputs. At Lucky° both verifiers are honest and hold the tables of the claim, and $`V_2`$ has made all calls behind its last point. The claim is false and the test passes, so by the last part of the proof of Lemma S6 one of these calls ends a witness. □

### Hidden salts under quantum queries

A union over the salts would cost $`Q_s\Theta 2^{-256}`$, which passes 1 at $`Q = 2^{128}`$, $`D = 2^{64}`$ and $`Q_s = 2^{64}`$. Nor is the view in a salted input new at its call, since the prover does not test the other two slots and the adversary can hash ahead on them. So we mark each view with the number of its salt.

Let $`\mathcal{T}`$ be $`\mathcal{G}`$, except that a proof under a hidden salt draws $`h_0`$, its points and an evaluator's $`V_P`$ as $`\mathsf{S}^\circ`$ does, and calls neither $`G'`$ on its salt nor Coin.

**Lemma Q5 (salts).** The chances $`p`$ and $`p'`$ of $`W^\circ`$ in $`\mathcal{G}`$ and $`\mathcal{T}`$ meet $`\sqrt{p} \le \sqrt{p' + e} + x`$.<sup>proof</sup>

*Proof. Step 1: pins.* A *pin* is the first showing, under a key and a view $`V_E`$, of a message of reply $`E`$ from the dealer to $`E_2`$ if $`E_1 = J`$, or between two honest evaluators. A request shows at most one. Its *label* is the key and the input of the session's hidden salt, $`(k_J, V_0)`$ or $`(K_{E_1,E_2}, V_0)`$. Until a halt all pins at one $`V_E`$ have one label, since $`V_E`$ fixes $`V_0`$, the roles and, by the slots of delivery 1, the key of the evaluators. Number the labels by their first pins. There are at most $`2^b`$, and their salts are uniform strings $`\omega_1, \dots, \omega_{2^b}`$, drawn ahead.

Pad and MAC are unread until the pin and have 192 bytes or more. So Theorem 4 of the lift gives the cell "slot" of this message a fresh value $`z`$, at masses that sum to under $`n\delta`$. In a second use $`z`$ is the draw, which the host writes into this cell, and the list gives fresh values to all cells "V" on $`V_E`$ that hold $`z`$ at the place of the pin. Together they cost the pair $`(2\sqrt{sn\delta}, 2sn\delta)`$. Give up if a list holds a cell that honest code has read, or if two pins show one message, at $`2n^2\delta`$. A listed cell "V" is now read at its *address*, which spells the input, the pins that have listed it and the number of their label. This is exact, since nobody reads an address before its last pin. The number is the *class* of the address.

*Step 2: classes.* For a permutation $`\lambda`$ of 64-byte strings let $`i_\lambda(v)`$ be the first $`b`$ bits of $`\lambda^{-1}(v)`$. Let a uniform table with 64-byte values have a class $`i(u) \le 2^b`$ for each cell $`u`$, which the cell and other tables fix. [Small range with depth](quantum-lift.md#56-small-range), with the class as [the stem of a point](../lean/Common/OracleGames/Statement/SmallRange.lean), replaces the value at $`u`$ by $`\Gamma(i(u), f(u))`$, for uniform $`\Gamma`$ and $`f`$ with $`2^{512 - b}`$ values of $`f`$, at the pair $`(x_R, 0)`$.<sup>[Lean](../lean/Quantum/Statement/SmallRangeDepth.lean)</sup> The proof of Theorem 9 there holds with the class in the address, since equal addresses still have equal values of $`f`$. The third fact by degree there replaces $`\Gamma`$ by a uniform permutation $`\lambda`$, at $`\pi^2s'^3\delta/6`$. Then the value $`v`$ at $`u`$ has $`i_\lambda(v) = i(u)`$. Do this three times: for the addresses of step 1, which gives $`\lambda_1`$; for all cells "prover", with the class $`i_{\lambda_1}(V)`$ of their view, which gives $`\lambda_2`$; and for all cells "coins-start", with the class $`i_{\lambda_2}(V_P)`$, which gives $`\lambda_3`$. Call the game $`\mathcal{A}`$.

*Step 3: the set.* Let $`S`$ hold the inputs "prover" of an evaluator with the salt $`\omega_{i_{\lambda_1}(V)}`$, the inputs "coins-start" with $`\omega_{i_{\lambda_2}(V_P)}`$, and the inputs "coins" with a level of 480 bytes and $`\omega_{i_{\lambda_3}(h)}`$. Level 1 has 15 values, and each later level an even number. $`S`$ reads only $`\omega`$ and the permutations, which stand in the state from the start, and no solver runs a test for it. It holds each point with chance at most $`2^{-256}`$ over $`\omega`$. Until a halt, each salted call up to level 1 lies in $`S`$. For an honest prover has tested its own slot of delivery $`E`$, so this message was shown, at a pin with the label $`i`$ of its salt, and the slot holds the $`z`$ of this pin. So the prover reads $`V_{E+1}`$ at an address of class $`i`$, and $`V_{E+1}`$, $`V_P`$ and $`h_0`$ lie in class $`i`$.

The *row* of an input is the input less its salt. Write the oracle as a table $`T`$ on $`S`$, read at the row, and a table $`H_0`$ elsewhere, both with the classes of step 2. This is exact, since a row has one input in $`S`$. Let $`\mathcal{A}_0`$ show $`H_0`$ on $`S`$ too, while salted calls still read $`T`$, and all other honest calls count as classical queries of the player. The [semi-classical form of Hide](quantum-lift.md#52-hide-and-search) gives the pair $`(2\sqrt{DF_q}, F_c)`$, for the chances of a find when $`\mathcal{A}_0`$ tests each query for $`S`$.

*Step 4: later digests.* In $`\mathcal{A}_0`$, with or without these tests, no query shows $`T`$, and until a halt no row is read twice, so $`h_1`$ is a fresh draw at the prover's call. For $`j = 1, \dots, 5`$ in turn, Theorem 4 gives fresh values, at the draw of $`h_j`$, to Coin(<i>h</i><sub><i>j</i></sub>) and to the cells "coins" on $`h_j`$ with a level of another length than 480 bytes. The prover forms all levels with no query between and takes no kept answer of another call. So $`h_{j+1}`$ is then a fresh draw, which the host writes into its cell, unless two drawn digests are equal. Let this event end the run and count as the event in hand until the fifth use, and then pay $`n^2\delta/2`$. A chain takes five calls, so each use has masses that sum to at most $`n\delta/5`$, and the five give $`(\sqrt{5sn\delta}, sn\delta)`$.

Now let the oracle keep its old values on these cells, while the prover reads the fresh ones. Call this game $`\mathcal{A}_1`$. It reads no digest but $`h_0`$, so a program names one of these cells with chance at most $`n\delta`$, and Theorem 3 of the lift gives $`(2\sqrt{DQn\delta}, n^2\delta)`$. In all, step 4 costs $`(x_L, 3sn\delta)`$, for $`W^\circ`$ and for a find alike. $`\mathcal{A}_1`$ does not read $`\omega`$, so there a find has chance at most $`(4Q + 2n)2^{-256}`$, by the fourth item on the semi-classical form. Hence $`F_q + F_c \le \Phi`$.

*Step 5: the way back.* In $`\mathcal{A}_1`$ nothing reads $`\lambda_3^{-1}`$. Count the rows of $`T`$ as further cells, and undo step 2 for $`\lambda_3`$, then $`\lambda_2`$ and $`\lambda_1`$. Drop the test of step 1, which only raises the chance, and undo its two uses of Theorem 4. This is $`\mathcal{T}`$. Steps 1 and 2 count twice, and the pairs add up to $`(x, e)`$. □

### From private tables to the stock signer

*Proof of Theorem Q1.* (a) Passing to $`\mathcal{G}`$ and Lemma Q4 give $`\Pr[W] \le Q_s2^{-238} + 2^{-255} + \mathsf{luck} + \Pr_{\mathcal{G}}[W^\circ]`$, and Lemma Q5 passes to $`\mathcal{T}`$. Let $`\mathcal{T}'`$ refuse the guesses (c) to (e) too. It agrees with $`\mathcal{T}`$ until the test of such a guess would pass. Stop it there, and stop the run with $`\mathsf{S}^\circ`$ where this test would pass on the leftover of Lemma S5. Fix all oracles and the true values. The games are still, so by [Lemma 1 of the lift](quantum-lift.md#2-the-shadow) the adversary is a classical program, and we fix its coins.

A *full record* holds the record, the honest calls that Clash° reads, the values of rows 1 to 7 of Table S2 that $`\mathsf{S}^\circ`$ reads, which in $`\mathcal{T}'`$ are those that the parties form at the same labels, and the stop at a guess, if any. It shows each halt. Fix a full record $`\mathsf{rec}`$ with no halt, and take the substitutions of Lemma S5 at the labels, coins and coefficients that $`\mathsf{rec}`$ holds. That lemma and the proof of Lemma S3 read the adversary's calls at four places.

1. *Row 1* reads the history of a view $`V`$ that only the dealer holds yet. Let $`J`$ be an evaluator. Match the honest evaluator's half of a mask at $`V`$ to its share at $`V`$ if it forms one in $`\mathsf{rec}`$, and else to itself. What the dealer forms at $`V`$ meets its draw whatever the masks are, through $`x^{(1)}`$ if $`J = E_2`$ and through the pad of row 7 if $`J = E_1`$.
2. *Rows 3 and 4.* $`\mathcal{T}'`$ draws what $`\mathsf{S}^\circ`$ draws, and the last point does not read $`\mathsf{pv}`$.
3. *Lemma S6* is the halt at Lucky°.
4. *Guess (b)* is refused in both runs, as is (a).

All else reads messages, honest calls and uniform values. With $`\mathsf{rec}`$ fixed, the substitutions have an order (wires by rounds, then the streams of proofs, MACs and tags, then pads) in which each hidden value is a drawn one times a nonzero constant plus a function of earlier values. So they map all draws of one run one to one onto those of the other. By induction on the values of $`\mathsf{rec}`$ in the order in which they are formed, as in the proof of Lemma S3 and with Lemmas S4 and S7 in $`\mathcal{T}'`$, a draw gives $`\mathsf{rec}`$ exactly if its image does. So $`\mathsf{rec}`$ has one chance in both runs ([Lemma V on views](adaptive-tools.md#2-partition-exact-and-ratio-steps-are-free)). By Lemma S7 $`\mathcal{T}'`$ never halts at False. $`\mathsf{S}^\circ`$ never reads $`\Delta`$, $`\chi`$ or the $`v'`$ of an evaluator's proof, so its run stops at a guess with chance at most $`Q_sq^{-9}`$. Hence $`\Pr_{\mathcal{T}}[W^\circ] \le y + Q_sq^{-9}`$.

(b) Let $`W`$ be the event of Theorem S1. The forger in the proof of that theorem, which numbers the pieces anew after K2q, runs the adversary with $`\mathsf{S}^\circ`$, and answers each query by one call of an oracle that nothing changes. It tests no halt, and gives up at an undefined step or at an ask that the listed game refuses. Take a run with $`W`$ and no halt. The map of (a), with no stop at a guess, makes its full record one of $`\mathcal{T}'`$, so Lemmas S4 and S7 hold for it. Then the forger never gives up, and it wins by the end of that proof. The bound $`\mathsf{core}`$ holds for every classical program and every $`H`$, so for the shadow, and $`y \le \mathsf{core}(Q_a)`$. By [Lemma 2 of the lift](quantum-lift.md#3-pointwise-reductions) its solvers run the adversary itself. They set no point, read no query and hold no list. The distinguishers of Lemma S8 pass queries on in the same way.

(c) A hidden key only names points of $`F`$, and a point holds one of them with chance at most $`n_F2^{-256}`$. [Lemma 1 for Nunatak](nunatak-quantum.md#2-proof) moves the calls under these keys to private tables. The $`F`$ that the oracle shows is then apart from them, and Kq\* takes it as a fixed function. □

*Proof of Corollary Q2.* (a) An input of "dealer-draws" holds strings $`k^{(1)}, \dots, k^{(7)}`$ at the places of the seven hidden keys, and $`u`$ elsewhere. Let the oracle answer it by $`T_d(\iota(k^{(1)}), \dots, \iota(k^{(7)}), u)`$, for a uniform table $`T_d`$ on all strings of 128 bytes. By (I) this is a uniform function, so set this route first. Steps (1) to (3) of the proof of Corollary S2 read no query, and a dropped call changes nothing in a still game. Now $`\mathit{dd}`$ reads the hidden keys only through values of $`F`$, so the hybrid of Lemma S8 replaces them. All distinguishers answer such a query by computing $`\iota`$ seven times and one call of $`T_d`$. After these seven PRF terms the cell of $`\mathit{dd}`$ holds seven uniform strings, and the first lies outside the image of $`\iota`$ but for $`2^{-768}`$. Then no query reads this cell, so $`\mathit{dd}`$ is uniform, and it only names the point $`\mathsf{pk} \Vert \mathbf{t} \Vert \mathit{dd}`$ of "key-digest". [Theorem 10 of the lift](quantum-lift.md#57-values-that-are-never-shown) makes $`\mathsf{kd}`$ uniform at $`\Theta\delta`$. This is Kq\* in the unnamed form, and all eight PRF terms came first.

(b) Use Lemma 1 for Nunatak three times: on the dealer's seed; on the cookie key $`C_i`$ of an honest $`i`$, with the points of $`F`$ under it and the inputs of "dealer-draws" that hold it at its place, which makes $`\mathit{dd}`$ a private value; and, after the step on $`\mathsf{kd}`$, on the other six keys. The counts are 1, 1 and 6.

(c) As in [Lemma G](adaptive-tools.md#3-guessing-the-set), draw $`J`$ uniformly, corrupt it at the start, run it by honest code until the adversary asks for it, and stop if it asks for another party. With chance at least 1/4 the guess fits. Then the other three are never corrupted, so the static game has no approval that the run lacks and no larger count.

(d) Take these hops before all others, in (a) after the route. Let the seed of `keys::generate` be uniform and drop its test for zero, at $`2^{-256}`$. Then only Key reads it, under [two purposes](../specs/nunatak-stateless.md#3-oracles). One PRF term in (a), or Lemma 1 for Nunatak on the points of $`F`$ under this seed in (b), makes the seed $`\xi`$ of the key and the dealer's seed uniform and independent. Steps 1 and 2 of Lemma 13 then give a uniform $`\rho`$ and uniform streams for ExpandS, and Algorithm 2 makes no use of $`K`$. The dealer makes the calls that these solvers hand to their challengers, so they are classical. Each solver plays the rest of the game, answers each query by one call, in (a) through the route, and computes the event as in Lemma S8.

A refusal leaves no key, and so no win. It comes on a zero seed of the dealer, at the bound of ExpandA, where Algorithm 2 refuses in the setting of Corollary S2 too, or at the bound of ExpandS, which on uniform streams is independent of the values that are kept. So the chance is now at most that in the setting of Corollary S2. The guess of (c) reads no key, so it applies as it stands. In (a) these solvers join those for $`F`$. In (b) the two for Lemma 13 stand between steps on true oracles, so a PRF in place of their functions adds three terms there too. □

Consequently, the hop on $`\mathsf{kd}`$ incurs neither a search nor a PRF term beyond those already counted. The PRF solvers evaluate KMAC in superposition, with each routed query computing seven values side by side and uncomputing them in [two layers](counted-premises.md#7-what-needs-more-calls). That raises $`Q`$ by a factor 14 and $`D`$ by a factor 2, a loss of 4.8 bits for a key search.

### Concrete values of the quantum terms

| $`Q`$, $`D`$ | $`\mathsf{luck}`$ | $`x^2`$ | of $`x`$, the terms in $`\delta`$, squared | $`e`$ | $`\mathsf{B}(0)`$ | $`8\Theta 2^{-256}`$ | Corollary Q2 (b) at $`\mathsf{core} = 0`$ | beside $`\tfrac{17}{16}\mathsf{core}`$ |
|-|-|-|-|-|-|-|-|-|
| $`2^{96}`$, $`2^{64}`$ | −87.9 | −91.9 | −175.7 | −157.9 | −87.9 | −90.9 | −87.7 | −86.8 |
| $`2^{128}`$, $`2^{40}`$ | −79.9 | −83.9 | −136.8 | −121.6 | −79.9 | −82.9 | −79.7 | −78.8 |
| $`2^{128}`$, $`2^{64}`$ | −55.9 | −59.9 | −112.9 | −121.6 | −55.9 | −58.9 | −55.7 | −54.8 |
| $`2^{128}`$, $`2^{96}`$ | −23.9 | −27.9 | −80.9 | −121.6 | −23.9 | −26.9 | −23.7 | −22.8 |

**Table Q2.** Base-2 logarithms, rounded up, for one signer at $`n = 2^{80}`$ and $`Q_s = 2^{64}`$. The bound of Corollary Q2 (b) is at most $`\tfrac{17}{16}\mathsf{core}(Q_a)`$ plus the last column, which takes $`\beta = 1/16`$.<sup>[computed](../code/calc/variants/four_quantum_terms.py)</sup>

When $`\mathsf{core} = 0`$, the search for a false proof dominates. The last column lies at least 21 bits below [the search among challenges](quantum-lift.md#7-what-does-not-lift) within SelfTargetMSIS, roughly $`DQ2^{-225}`$, to which a standard ML-DSA key is exposed as well. Should $`\mathsf{core}`$ equal this value, the cross term $`2x\sqrt{\mathsf{core}}`$ dominates, and the bound is larger than $`\mathsf{core}`$ by a relative margin of $`2^{-12.4}`$. The figure presumes that an adversary's search among challenges succeeds with probability roughly $`DQ2^{-225}`$.<sup>estimated</sup>

### Limits of the quantum bound

- The bound concerns a single signer per key, in runs whose count of attempts is at most $`Q_a`$. [The count with no cap](stateless-four-signing.md#the-bound-with-no-cap-on-the-count), [the beacon](stateless-four-signing.md#the-beacon), [several signers on one key, the hand-over](stateless-one-key.md) and [progress](stateless-progress.md) have proofs only for classical calls.
- K2q and K3q are assumptions about the set-up. Corollary Q2 meets them for dealt keys and [the next part](#quantum-queries-in-key-generation) for generated keys.
- The term $`\pi^2s'^3\delta \approx Q^32^{-505.7}`$ in $`e`$ reads no depth, and the rows of Table Q2 lie below the range in which it leads the bound. At the counts of that table it passes $`\mathsf{luck}`$ from $`Q = 2^{148.9}`$ at $`D = 2^{40}`$ and from $`2^{160.9}`$ at $`D = 2^{64}`$. At $`D = 2^{40}`$ it passes the search among challenges from $`Q = 2^{160.4}`$. It passes 1 from $`Q = 2^{168.6}`$ at every depth, where this search at $`D = 2^{40}`$ stands at $`2^{-16.4}`$.<sup>[computed](../code/calc/terms/stateless_four.py)</sup> [The notes on the margins](../security/margins-notes.md) give its effect on the level at $`2^{40}`$ messages.
- The terms from step 2 of Lemma Q5 increase with the number of requests and calls. With $`Q = 2^{128}`$, $`D = 2^{64}`$ and 128 calls per request, $`\mathsf{B}(0)`$ remains $`2^{-55.9}`$ up to $`Q_s = 2^{90}`$ and reaches $`2^{-55.0}`$ at $`2^{100}`$.<sup>[computed](../code/calc/variants/four_quantum_terms.py)</sup>
- The square root is due to the layout of salted inputs, which exclude $`V_0`$. It is open whether a bound without the root holds for this layout.
- $`H`$, $`G'`$, Coin, $`H'`$ and $`F`$ are instances of a single sponge and are treated as independent, with no term added ([section 7 of the lift](quantum-lift.md#7-what-does-not-lift)).
- Lean verifies [the rules of the lift](quantum-lift.md#9-what-lean-covers) and the bound for [the listed game](stateless-four-signing.md#the-listed-game), but not this proof, which is on paper.

## Quantum queries in key generation

In this part, Theorem G1 on [generated keys](stateless-engine.md#generated-keys) and Theorem E6 on [the engine](stateless-engine.md#the-engine-under-state-reset-and-cloning) are lifted to an adversary making quantum queries and combined with Theorem Q1. The [key generation](../specs/nunatak-stateless.md#14-key-generation-with-no-trusted-party) of the specification is left unchanged, and the games and notation of these three proofs are retained.

At the steps listed in Table R1, the classical proof counts or inspects the adversary's calls. Below, each such step is dealt with by either a rule of the lift or a lemma, and none of them takes a square root of the forging probability. Theorem R8 does take one, in order to eliminate a union over lists that a dishonest coordinator can drive above 1.

### The quantum model of key generation

The game, the premises P1 to P3 and the counts are those of Theorem G1, with the values of a list read on the bytes that first meet its entries in honest calls. The adversary, the solvers, hosts, pairs, $`Q`$, $`D`$, $`n`$, $`s`$, $`s'`$, $`\delta = 2^{-512}`$, $`\Theta`$ and $`\mathsf{B}`$ are those of the quantum model of signing, so $`Q`$ and $`D`$ are not the quorum and the bound on draws. The failure rate of ML-KEM is written $`\delta_{\rm kem}`$. *Honest calls* here include those of key generation, and those that the game makes for a purpose, for an open place, for a list that opens and for the test of a win. ML-KEM is a fixed function, and purposes split $`G'`$ into independent oracles. Steps on true oracles part the solvers into four blocks: the first hop of Lemma R2; all other hops up to Game 6, once the steps of Game 4 on oracles are taken ahead of them; Game 8; and $`\mathsf{core}`$. So a PRF that stands for the solvers' functions adds seven terms in (a) below, and five in (b), where Game 8 has no solver. The last one is added to $`N_G\,\mathsf{core}(Q_a)`$.

Write $`\Xi(\xi) = H(\xi \Vert 6 \Vert 5, 128)`$ for the first step of ML-DSA.KeyGen_internal, which reads the seed $`\xi`$ nowhere else. $`\mathsf{Adv}_\xi`$ is the advantage in telling $`\Xi(\xi)`$ from uniform bytes, as in [Lemma 13 on seeds](low-bits.md#from-drawn-values-to-the-standards-seeds), and $`\mathsf{Adv}^{\rm euf}_{\rm id}`$ the EUF-CMA advantage against deterministic ML-DSA-65 on a uniform seed, with the context as part of each query, as in [Game 3 of Theorem G1](stateless-engine.md#from-the-run-to-hidden-keys). One premise on $`H`$ enters.

- **(I′)** The map $`\Xi`$ is one to one on seeds of 32 bytes. A random function has this but for $`2^{-513}`$.

Put $`n_1 = cn_\pi`$, so that $`n_h \le 3n_1`$, and $`\varepsilon_{\rm ch} = (1 + 2^{-64}) \cdot 11{,}270/q^{16} \lt 2^{-354.5}`$. Put

```math
A_{\rm ch} = 2\sqrt{DQ}\big(\sqrt{\varepsilon_{\rm ch}} + \sqrt{142\,s\delta}\big) + n\sqrt{5s\delta}, \qquad \mathsf{HC}_{\rm ch} = \Big(A_{\rm ch} + \sqrt{n\varepsilon_{\rm ch} + 2A_{\rm ch}\sqrt{n\varepsilon_{\rm ch}}}\Big)^2, \qquad \mathsf{Col} = 4\big(2\sqrt{2DQ} + \sqrt{n}\big)^2 s\delta,
```

```math
\varepsilon_R = \frac{n_1\Theta + 12n_1^2 + n + 12\,Q_k + 1}{2^{256}} + \frac{N_G}{2^{205}} + 4n_1\Theta\delta + \mathsf{Col} + \mathsf{HC}_{\rm ch} + 3\sqrt{sN_G\delta} + 2sN_G\delta .
```

**Theorem R1.** Let P1 to P3 and (I′) hold. Read $`\mathsf{B}`$ for $`m = N_G`$ signers, with the requests of all signers for $`Q_s`$. (a) The adversary wins with chance at most

```math
\mathsf{B}\big(N_G\,\mathsf{core}(Q_a)\big) + n_{\rm id}\big(\mathsf{Adv}^{\rm euf}_{\rm id} + 2\,\mathsf{Adv}_\xi + 2^{-767}\big) + n_{ct}\big(\mathsf{Adv}^{\rm cpa} + \delta_{\rm kem}\big) + (n_h + n_{ct} + n_k)\,\mathsf{Adv}^{\rm prf} + \varepsilon_R .
```

(b) If $`F`$ is a further random oracle, counted in $`Q`$, $`D`$ and $`n`$, then $`\Theta 2^{-256}`$ stands for $`\mathsf{Adv}^{\rm prf}`$. (c) Lemma G5 holds. So under its premises $`c \le 4`$, and a second list of a purpose that opens may count as a win, so that $`N_G = n_\pi`$ serves. (d) One corruption at any time, as in Corollary G8, costs the factor 4.<sup>proof</sup>

**Table R1.** The steps of Theorems G1 and E6 that count or read calls

| Game | Classical step | Here | Price |
|-|-|-|-|
| 2 | Coll: equal digests, late outputs | honest calls alone, by Collide; no step uses the order of calls | $`\mathsf{Col}`$ |
| 3 | a call on an identity seed | Lemma R2, a route through $`\Xi`$ | $`2\,\mathsf{Adv}_\xi + 2^{-767}`$ a key |
| 4 | a call on a purpose seed | Lemma R3, by Never shown | $`3n_1\Theta\delta`$ |
| 7 | a call on hidden contributions or parts | Lemma R3 | $`n_1\Theta 2^{-256}`$ |
| 10 | Luck, under M3 | Lemma R4, by Hash chain and Search | $`\mathsf{HC}_{\rm ch} + n_1\Theta\delta + 2^{-256}`$ |
| 10 | seeds fixed by earlier calls (M3) | Lemma R5, on the shadow | none |
| 10 | no early call on $`\mathsf{kd}`$ (K2) | Lemma R6, by Reprogram lists | $`3\sqrt{sN_G\delta} + 2sN_G\delta`$ |
| end | a key is declared at each call "pair-name" (K3) | K3q, at honest calls alone | in $`\mathsf{B}`$ |

### Hidden keys under quantum queries

All games are still, and a stop is a loss. Solvers test stops and the win from messages and honest calls. Game 1 is exact, since a call changes nothing in a still game. Games 5, 6, 8 and 9 and the PRF hop of Game 4 hold for all tables in place of the oracles, and their solvers pass each query on by one call. No coin or shared key of ML-KEM enters $`G'`$, so IND-CPA serves with no term for a search. The tests for zero in Game 8 cost $`n/2^{256}`$, since each drawn key comes with two honest calls.

**Game 2** stops only at a *Clash*: two honest calls on different inputs give the same 64 bytes, under "pair-name" or under purposes of $`G'`$ in [Table 14](../specs/nunatak-stateless.md#142-oracle-calls) other than "purpose-seed", "own", "set-seed" and "pair-key". A host runs all honest code and records its calls, so [Theorem 7′ of the lift](quantum-lift.md#54-databases-by-quarter-turns-and-collisions) gives $`\mathsf{Col}`$. Lemmas G2 to G5 and the paragraph *Views fix states* on the engine compare only digests that honest calls gave, so they hold off Clash. This gives (c).

**Lemma R2 (identity seeds).** At the cost $`n_{\rm id}(2\,\mathsf{Adv}_\xi + 2^{-767})`$, each honest key $`i`$ reads its purpose seeds from a table $`\mathsf{Seed}_i`$ that no query reaches, and its seed $`\xi_i`$ serves KeyGen_internal alone.<sup>proof</sup>

*Proof.* Let $`\mathsf{Seed}`$ be a uniform table, and answer "purpose-seed" on $`\mathsf{str}_8(\xi) \Vert x`$, for $`\xi`$ of 32 bytes, by $`\mathsf{Seed}(\Xi(\xi), x)`$. By (I′) this is a uniform function, so the game is the same, and it reads $`\xi_i`$ only through $`\Xi(\xi_i)`$. Replace each $`\Xi(\xi_i)`$ in turn by a uniform string $`\Xi_i`$. The solver takes this string from its challenger and makes key and signatures from it. It answers a query by an evaluation of $`\Xi`$ and one call of $`\mathsf{Seed}`$, so it is pointwise. The strings $`\Xi_i`$ differ and lie outside the $`2^{256}`$ values of $`\Xi`$, but for $`n_{\rm id}2^{-767}`$. Then no query reads $`\mathsf{Seed}_i = \mathsf{Seed}(\Xi_i, \cdot)`$, and the oracle under this purpose is a uniform function apart from these tables. Keep them, and put $`\Xi(\xi_i)`$ back into each key by a second hop. □

**Game 3** is this lemma and the stop at a forged signature. A solver that guesses the key now needs no seed, and off Clash the forged 64 bytes are new, so the stop costs $`n_{\rm id}\,\mathsf{Adv}^{\rm euf}_{\rm id}`$. Seeds of open places are values of $`\mathsf{Seed}_i`$ at other inputs, so the purpose seeds of honest parties are uniform and independent of them, whatever the fresh bytes are.

**Lemma R3 (symbols).** Let some inputs have *key fields*, one or more. Give each key field a set of *candidates* among strings $`\omega_1, \omega_2, \dots`$, by a rule on the purpose and the other fields. Let $`\omega`$ be independent of all else, and uniform among the tuples in which the candidates of each field differ. Let honest code read $`\omega`$ only in *symbolic* calls, which hold a candidate in each key field. Let each such input hold candidates in all its key fields for a share of at most $`\epsilon`$ of all $`\omega`$. In a second game, answer each symbolic call from a table $`\mathsf{Tab}`$, at its input with $`j`$ in place of $`\omega_j`$. Take an event that reads no $`\omega_j`$. Then the first game has this event, or another classical call with a candidate in each key field, with at most the chance of the event in the second game plus $`\epsilon\Theta`$.<sup>proof</sup>

*Proof.* Draw $`H_0`$ and $`\mathsf{Tab}`$. Let $`S_\omega`$ hold the inputs that have key fields and a candidate in each. Let $`H_\omega`$ read $`\mathsf{Tab}`$ at the numbers of these candidates on $`S_\omega`$, and $`H_0`$ elsewhere. The map from inputs to cells is one to one, so $`H_\omega`$ is uniform and independent of $`\omega`$. The first game is thus the game on $`H_\omega`$ in which symbolic calls read $`\mathsf{Tab}`$, and the second is the same game on $`H_0`$. All other calls are queries, and [Theorem 10 of the lift](quantum-lift.md#57-values-that-are-never-shown) applies with no hit. Its proof counts $`\omega`$ as lost where a classical query meets $`S_\omega`$. □

This is [Lemma 1 for Nunatak](nunatak-quantum.md#2-proof) for inputs that hold several strings. Strings are drawn ahead by number, and a game stops at once if two of one kind are equal. The kinds are the purpose seeds, the hidden parts $`p_{i,l}`$ with $`i \lt l`$ and those with $`i \gt l`$, at most $`3n_1`$ of each kind, and for each place $`i`$ the hidden contributions $`b^{(i,a)}`$ and the strings $`T^{(i,a)}`$ below. Here $`a \le n_1`$ numbers the purpose seeds of honest parties at place $`i`$ over all purposes. Together these stops cost under $`12n_1^2/2^{256}`$.

**Game 4** uses the lemma on "own", with all purpose seeds of honest parties as candidates and $`\epsilon = n_h\delta`$.

**Game 7** uses it on four purposes. In "table-entry" and "set-seed" each contribution is a key field, and its candidates are the $`b^{(i,a)}`$ for the place $`i`$ that the input names beside it. In "pair-key" and "pair-name" both parts are key fields, each with one kind of hidden parts as candidates. So $`\epsilon \le \max(n_12^{-256}, 9n_1^2\delta) = n_12^{-256}`$. By the proof of Lemma G3 each honest call on a hidden value is symbolic: each byte for set $`J`$ comes from an honest party, and so do both parts of an honest pair. Clash now compares numbers in place of hidden strings. The two tests differ only once a call that is not symbolic has the input of a symbolic one, and the lemma covers this call. The number $`(i, a)`$ meets "table-entry" at one input, with the purpose of its seed and set $`J`$. So its value there is a uniform string $`T^{(i,a)}`$, which is drawn ahead. Each $`k^0_J`$ is the value of $`\mathsf{Tab}`$ at some $`z = (\mathsf{kd}_0, J, \text{numbers})`$, and Game 8 gives it a random function $`F_z`$, which may be drawn ahead for all $`z`$.

For (b), let $`F`$ be an oracle. Each PRF hop then becomes a use of Lemma 1 for Nunatak, with the keys of this hop drawn ahead and $`S(k)`$ the set of all points under $`k`$: the $`n_h`$ keys $`\kappa`$, the $`n_{ct}`$ shared keys after the hops on ML-KEM, and the two levels of Game 8. The later lemmas take the table of $`F`$ as data.

### The engine under quantum queries

Call it *Lucky* if an honest party passes a check in a context whose chain is not true.

**Lemma R4 (checks).** In Game 9, Lucky has chance at most $`\mathsf{HC}_{\rm ch} + n_1\Theta\delta + 2^{-256}`$.<sup>proof; [computed](../code/calc/variants/four_keys_quantum_terms.py)</sup>

*Proof. Load.* Sixteen draws by BelowQ give a uniform element of $`\mathbb{K}`$, so an element has $`\lambda = 2^{512}/q^{16} \gt 2^{144}`$ preimages under Coin in the mean. By Chernoff's bound it has more than $`(1 + 2^{-64})\lambda`$ with chance at most $`\exp(-2^{-128}\lambda/3)`$, and a union over $`\mathbb{K}`$ leaves under $`2^{-256}`$. Outside this event, Coin sends a share of at most $`\varepsilon_{\rm ch}`$ of all strings into any set of 11,270 elements.

*The game.* Take [the rule on hash chains](quantum-lift.md#55-hash-chains) on the purposes "table-entry", "table", "list", "kd0", "key-start", "key-view", "check", "proof-start" and "proof-level". All other tables are data that the player gets, among them Coin, "set-seed", the strings $`T^{(i,a)}`$ and the functions $`F_z`$. Honest calls are recorded. A head is the whole value. A point names the digests in its input other than $`\pi`$, four at most (in "list"). The parts hold the points under "check" and "proof-level".

*Witnesses.* Go back from such a point along the names, through links, context, views, $`\mathsf{kd}_0`$ and $`\Lambda`$, to the listed tables. Call a set $`l`$ *drawn* if each listed $`T_{i,l}`$ is a string $`T^{(i,a)}`$. Its streams are those of $`F_z`$ at $`z = (\mathsf{kd}_0, l, \text{numbers})`$. For each other set take the entries under "table-entry" on $`(\pi, i, l, b)`$ with the heads $`T_{i,l}`$, and its seed from the table "set-seed". A witness is a point with all these entries and a drawn set, whose value Coin sends into its bad set, as the proof of Lemma E3 defines it for these seeds. Since $`2^{14} \ge 11{,}270`$, it has at most 16 links, a context, three views, $`\mathsf{kd}_0`$, $`\Lambda`$, four tables and nine contributions, 35 entries in all. In a database with no equal heads the entries behind a new point are unique. With the data they fix the seeds, the chain, the windows, the proof so far and all earlier challenges, and so the bad set, of at most 11,270 elements. So a share of at most $`\varepsilon_{\rm ch}`$ of the values completes a witness, and [Lemma 1 on witnesses by size](seed-engine-quantum.md#2-three-lemmas-on-coins) gives $`\mathsf{HC}_{\rm ch}`$, with $`35 \cdot 4 + 2 = 142`$.

*From Lucky to a witness.* The party that passes has formed all links, and a second honest party has given ends in this context. Both hold their bytes of $`\Lambda`$, and each set other than $`J`$ holds one of them. So the record holds all entries above. Set $`J`$ is drawn. Another set is drawn only if an honest call "table-entry" at a place $`i`$ that is not symbolic returns one of the $`n_1`$ strings $`T^{(i,a)}`$, which the rule Search bounds by $`n_1\Theta\delta`$. Else the witness reads the seeds that the parties use, and the paragraph *A pass* there shows a challenge in its bad set. □

**Lemma R5 (simulation).** Let Game 9 also stop at Lucky, and let the simulator $`\mathcal{S}`$ of Theorem E5 stop at Clash and at a pass on a chain that its own draws show to be false. Then Theorem E6 holds for each quantum adversary, with these stops for the bad events and no error. M3 is not used.<sup>proof</sup>

*Proof.* Replace the adversary by [its shadow](quantum-lift.md#2-the-shadow). Fix its coins, all tables of oracles, all draws outside the engine and the hidden parts of inputs, and take a history $`V`$ with no stop. For each record, $`V`$ names the seeds $`k^0_l`$, $`l \ne J`$, that honest parties used, one for each set by Lemma G3 (1). Read the others as zero. A party's reply reads only seeds that it holds, and $`\mathcal{S}`$ reads only seeds that some honest party holds by then. The test for a false chain and the reads of [the engine's host](stateless-engine.md#the-engines-model) come at a pass or later, when all three stand. So in both games the draws that give $`V`$ are those on which the replies and tests, formed with the seeds of $`V`$, agree with $`V`$. Off Clash the labels in $`V`$ match their tuples one to one. The bijections of Lemmas E1 and E2, taken at the seeds of $`V`$, map one set of draws onto the other, as in the proof of Theorem E5. So $`V`$ has the same chance in both games. The rest of the proof of Theorem E6 reads messages and honest calls alone. □

### From generated keys to the model Kq

**Game 10** answers part B by $`\mathcal{S}`$, at the price of Lemma R4. The box of the list that opens at place $`g`$ answers from a uniform pair $`(\rho, \mathbf{s})`$ that is drawn ahead, at $`2^{-205}`$ a list by Theorem E6 (c). When a list opens, the game draws $`o_3`$. If this gives a key, it calls at once the points $`x_3 = (\text{"key-view"}, U_2 \Vert [o_3])`$, $`x_4 = (\text{"key-view"}, U_3 \Vert [\mathbf{t}])`$ and $`x_5 = (\text{"kd"}, \mathsf{kd}_0 \Vert U_4)`$. Clash does not read these three calls.

**Lemma R6 (a fresh digest).** Let a host draw $`U_3`$, $`U_4`$ and $`\mathsf{kd}`$ uniformly when a list opens with a key, and answer $`x_3`$, $`x_4`$ and $`x_5`$ by them from then on, with a stop if two $`U_3`$ are equal. This lowers the chance of a win by at most $`3\sqrt{sN_G\delta} + 2sN_G\delta`$.<sup>proof</sup>

*Proof.* Use [Theorem 4 of the lift](quantum-lift.md#53-reprogramming) three times, each at $`\sqrt{sW} + sW/2`$ for masses that sum to $`W \le N_G\delta`$. First, at each opening the player names the distribution of $`o_3`$, with the list that holds $`x_3`$ (or nothing, if no key arises). A cube takes each value with chance at most $`3/q`$, so the mass is at most $`(3/q)^{5635} \lt \delta`$. A fresh value at $`x_3`$ is a uniform $`U_3`$ that the host draws and writes. Second, with this host in the player, the player draws $`o_3`$ itself. If a key arises, it names a uniform $`U_3`$, and the list holds $`x_4`$, at the mass $`\delta`$. Third, the same holds for $`U_4`$ and $`x_5`$. The stop costs $`N_G^2\delta/2 \le sN_G\delta/2`$. Short of it and of a Clash no point is written twice: the inputs of $`x_3`$ and $`x_4`$ differ in length, and two lists differ in $`U_2`$, $`U_3`$ and $`\mathsf{kd}_0`$. □

*End of the proof of Theorem R1.* The adversary with the host of the last game is an adversary in Kq\* with one signer for each place $`g`$ among the lists that open, which starts only if this list opens with a key. It takes $`\rho`$ and $`\mathbf{t}`$ from K1 of signer $`g`$. At the opening two honest parties hold all $`k^0_l`$ with $`l \ne J`$. So the host takes $`\mathsf{kd}`$ from K2q, writes it at $`x_5`$, and names $`J`$, $`R_k`$, pieces and seeds at once. An honest party forms a pair key for $`J`$ on $`x = \mathsf{kd}_0 \Vert p \Vert p'`$, which the host knows and declares before it installs the state. The function $`\kappa(\mathsf{kd}, x)`$ is Key under "signing-pair" on the value of "pair-key", and reads no purpose of Table 6. Names of hidden keys are values of $`\mathsf{Tab}`$, which differ off Clash. This is K3q, and Lemma G4 gives states, key tags and all other messages. The host answers the purposes of $`G'`$ in Table 14 from its own tables and at most $`3N_G`$ written points. It passes all other queries on by one call, those to Coin among them.

Theorem E6 (b) closes the first way to win and the win of Game 8. The second way reads the record and the true values, so by Theorem Q1 (a) it has chance at most $`\mathsf{B}(y)`$, where $`y`$ is its chance with no halt in the run with $`\mathsf{S}^\circ`$. There a forger of the listed game for signer $`g`$ answers the asks of the other signers from draws of its own. As in the proof of Theorem Q1 (b), a win on $`g`$ with no halt is a win of this forger, so $`y \le N_G\,\mathsf{core}(Q_a)`$. For (d), the static adversary of Corollary G8 passes each query on by one call. □

**Corollary R7 (the rules of the design).** Let four parties follow the rules of Theorem G7 on the calls of Table 14. So $`\kappa_i`$ keys $`F`$ in place of $`\sigma_i`$, $`U_0`$ holds the index, and the cookie on a void index is a MAC under $`\mathsf{Key}(\kappa_i; \text{"void"}, \text{empty})`$. A hello signs its keys or their hashes. Then Theorem R1 holds with the changes of Theorem G7 to $`12Q_k`$, $`n_k`$, the opening of a list and Lemma G5.<sup>proof</sup> *Proof.* Game 4 stays as above. The other rows of Table G2 read messages, fixed functions and honest calls. A witness of Lemma R4 finds the index in the point of $`U_0`$. In the first use of Theorem 4 in Lemma R6 the player names a distribution at the first ask of each index, with no point at a void one, and the masses of a list sum to at most $`2^{32}(3/q)^{5635} \lt \delta`$. The other two uses come once for a list, at $`x^\ast`$. If signing reads the keys of step 6, $`\kappa`$ is the value of "pair-key". □

### Many lists under one purpose

No rule caps $`n_\Lambda`$. With each List request $`J`$ can sign a new table, and an honest party that is neither bound nor banned then forms a new $`\mathsf{kd}_0`$ and sends points under a new $`k^0_J`$. Call $`k^0_J`$ and the drawn $`K^0_{i,l}`$ *list keys*. The union over them costs $`(1 + 3c^2)n_\Lambda\Theta 2^{-256}`$ in (b), since no fixed table says which list an input of $`F`$ serves. So we mark views with a class, as in Lemma Q5. For $`1 \le \ell \lt 256`$ and $`r \ge 1`$ put

```math
\mathsf{sr}(j) = 2\pi\sqrt{3s'2^j\delta}\,\big(2\sqrt{DQ} + n\big), \qquad x_\Lambda = 10\,\mathsf{sr}(\ell) + 2\,\mathsf{sr}(2\ell), \qquad e_\Lambda = (5 + 2^\ell)\,\pi^2s'^3\delta/3 .
```

**Theorem R8 (many lists).** Let $`Y`$ be the bound of Theorem R1 (b) with $`r`$ for $`n_\Lambda`$ in $`n_k`$. In the setting of (b) the adversary wins with chance at most $`\binom{n_\Lambda}{r + 1}2^{-\ell r} + \big(x_\Lambda + \sqrt{e_\Lambda + Y}\big)^2`$. Parts (c) and (d) hold as there, and so does Corollary R7 if signing reads derived keys.<sup>proof</sup>

*Proof.* Only the first level of Game 8 changes. By Table 14 each input of $`F`$ under a list key holds an *anchor*, of a kind that purpose and name tell: $`U_0`$, $`U_1`$, $`\mathit{ctx}`$, the view of "vanish", $`\mathsf{kd}_0`$ or $`\mathsf{kd}`$. Honest code forms it by its own calls from the $`\mathsf{kd}_0`$ of the key.

*Step 1: crowds.* Draw a uniform function $`\mathsf{cl}`$ from 64 bytes to $`\ell`$ bits. After Game 7, stop once honest parties have formed more than $`r`$ values $`\mathsf{kd}_0`$ with one value of $`\mathsf{cl}`$. The run without this stop does not read $`\mathsf{cl}`$, so a union over sets of $`r + 1`$ lists gives the first term.

*Step 2: classes.* A *marking* of a uniform table with values of $`\beta`$ bits is step 2 of Lemma Q5. The cell $`u`$ has a class $`\mathsf{st}(u)`$ of $`\ell`$ bits, which $`u`$ and other tables fix. Its value becomes $`\varpi(\mathsf{st}(u), \mathsf{rest}(u))`$, for a uniform permutation $`\varpi`$ on $`\beta`$ bits and a uniform table $`\mathsf{rest}`$ with values of $`\beta - \ell`$ bits. The first $`\ell`$ bits of $`\varpi^{-1}`$ then read the class from the value. This costs the pair $`(\mathsf{sr}(512 + \ell - \beta), \pi^2s'^32^{-\beta}/6)`$. Mark six tables in turn.
1. "key-start", with the class $`\mathsf{cl}(\mathsf{kd}_0)`$. Call the reading $`\mathsf{cl}_0`$.
2. The cells "key-view" on $`U \Vert [o]`$ with 5,635 values, with the class $`\mathsf{cl}_0(U)`$. This gives $`\varpi_1`$, $`\mathsf{rest}_1`$ and $`\mathsf{cl}_1`$.
3. The table $`\mathsf{rest}_1`$, with $`\beta = 512 - \ell`$ and the class $`\mathsf{cl}_1(U)`$. The host applies $`\varpi_1(\mathsf{cl}_0(U), \cdot)`$ to the answer of its one call. The reading $`\mathsf{cl}_2`$ acts on the last $`\beta`$ bits of $`\varpi_1^{-1}`$ of a value.
4. "check", with the class $`\mathsf{cl}_2(U_2)`$, then "proof", with the class read from $`\mathit{ctx}`$, and then "kd", with $`\mathsf{cl}(\mathsf{kd}_0)`$.

The third marking is needed because $`U_1`$ and $`U_2`$ come from inputs of one form, and a class may not read the permutation of its own table. Now $`\mathsf{cl}_2(U_2) = \mathsf{cl}_1(U_1) = \mathsf{cl}_0(U_0) = \mathsf{cl}(\mathsf{kd}_0)`$ on each chain of calls. So each anchor of an honest call shows the class of its key's $`\mathsf{kd}_0`$.

*Step 3: the set.* For each class $`v`$ draw $`r(1 + 3c^2)`$ strings $`\omega_{v,j}`$ ahead, and give each list key at its first use the next unread string of the class $`\mathsf{cl}(\mathsf{kd}_0)`$. This is exact, since list keys are values of $`\mathsf{Tab}`$, and short of a stop one $`\mathsf{kd}_0`$ has at most $`1 + 3c^2`$ of them. Let $`S(\omega_{v,j})`$ hold the points under this key whose anchor shows the class $`v`$. These sets read only $`\mathsf{cl}`$ and the permutations, and they hold all honest calls under list keys. So Lemma 1 for Nunatak, with $`a = r(1 + 3c^2)`$, gives each list key a private function. It is unread at the first use of its key, so we may take it as $`F_z`$.

*Step 4: the way back.* Undo the markings from the last to the first. At each turn nothing reads the inverse of the permutation that goes. Drop the stop of step 1, which only raises the chance, and go on with the second level of Game 8. The markings count twice and add up to the pair $`(x_\Lambda, e_\Lambda)`$, and moving the terms of earlier games under the root only raises the bound. □

### Concrete values for key generation

| $`Q`$, $`D`$, $`c`$, $`n_\pi`$ | $`n_\Lambda`$ | $`\mathsf{B}(0)`$ | Theorem R1 (b) | $`\ell`$; $`r`$ | Theorem R8 | the better one, beside $`\tfrac{17}{16}`$ |
|-|-|-|-|-|-|-|
| $`2^{96}`$, $`2^{64}`$, 1, 1 | $`2^{64}`$ | −87.9 | −27.9 | 71; 16 | −86.7 | −86.1 |
| $`2^{128}`$, $`2^{40}`$, 1, 1 | 1 | −79.9 | −79.5 |  |  | −78.7 |
| $`2^{128}`$, $`2^{40}`$, 1, 1 | $`2^{64}`$ | −79.9 | −19.9 | 52; 11,238 | −69.8 | −69.7 |
| $`2^{128}`$, $`2^{40}`$, 4, 1 | $`2^{32}`$ | −79.9 | −48.3 | 43; 9 | −76.4 | −76.2 |
| $`2^{128}`$, $`2^{40}`$, 4, 1 | $`2^{64}`$ | −79.9 | −16.3 | 54; 2,871 | −68.0 | −67.9 |
| $`2^{128}`$, $`2^{64}`$, 1, 1 | 1 | −55.9 | −55.5 |  |  | −54.7 |
| $`2^{128}`$, $`2^{64}`$, 1, 1 | $`2^{64}`$ | −55.9 | trivial | 60; 98 | −52.8 | −52.4 |
| $`2^{128}`$, $`2^{64}`$, 4, 1 | $`2^{32}`$ | −55.9 | −24.3 | 54; 4 | −53.2 | −52.9 |
| $`2^{128}`$, $`2^{64}`$, 4, 1 | $`2^{64}`$ | −55.9 | trivial | 61; 68 | −50.0 | −49.9 |
| $`2^{128}`$, $`2^{64}`$, 4, $`2^{10}`$ | $`2^{64}`$ | −55.9 | trivial | 61; 68 | −44.5 | −44.4 |
| $`2^{128}`$, $`2^{96}`$, 1, 1 | $`2^{64}`$ | −23.9 | trivial | 60; 85 | −21.0 | −20.5 |

**Table R2.** Base-2 logarithms, rounded up, for $`F`$ as an oracle, at $`n = 2^{80}`$, $`Q_k = Q_s = 2^{64}`$ and $`N_G = n_\pi`$, with $`\mathsf{core}`$, $`\delta_{\rm kem}`$ and the advantages put to zero. The last column is what stands beside 17/16 times these. In Theorem R8 the two roots add, so there it holds $`17(x + x_\Lambda)^2`$ with the $`x`$ of $`\mathsf{B}`$, the first term, and 17/16 times all other terms.<sup>[computed](../code/calc/variants/four_keys_quantum_terms.py)</sup>

For $`c = n_\pi = 1`$, $`Q = 2^{128}`$ and $`D = 2^{64}`$, the list keys in Theorem R1 (b) double the sum at $`2^5`$ lists, surpass [the search among challenges](quantum-lift.md#7-what-does-not-lift) inside the stock game, reckoned again at $`DQ2^{-225}`$, at $`2^{27}`$ lists, and go above 1 at $`2^{60}`$.<sup>[computed](../code/calc/variants/four_keys_quantum_terms.py)</sup> In every row the last column sits a minimum of 10 bits beneath this search. Identity keys are keys of ML-DSA-65, so $`n_{\rm id}\,\mathsf{Adv}^{\rm euf}_{\rm id}`$, which the table puts to zero, holds this search again [once for each honest key](../security/machinery.md#7-identity-signatures). At three keys and $`N_G = 1`$, this term and $`\mathsf{core}`$ come to about four times the search, a loss of 2 bits.<sup>[computed](../code/calc/terms/stateless_four.py); the search estimated</sup> At $`D = 2^{40}`$ the last column loses 9 bits between one list and $`2^{64}`$ lists, because $`e_\Lambda`$ does not depend on the depth. At larger $`Q`$ the best $`r`$ is about $`2.7\,n_\Lambda2^{-\ell}`$, and the best $`\ell`$ balances the list keys against $`e_\Lambda`$, so the bound grows as $`Q^2\sqrt{D}`$ and the search as $`DQ`$. At $`2^{64}`$ lists and $`c = n_\pi = 1`$ the last column passes the search near $`Q = 2^{141}`$ at $`D = 2^{40}`$ and near $`2^{153}`$ at $`D = 2^{64}`$, where it passes 1 near $`2^{157}`$. At $`c = 4`$ it passes the search near $`2^{139}`$ and $`2^{151}`$.<sup>[computed](../code/calc/terms/stateless_four.py); the search estimated</sup> The rows with $`c = 4`$ and $`n_\pi = 1`$ correspond to the case of one purpose under the premises of Lemma G5. $`\varepsilon_R`$ agrees with the term for contributions to within a tenth of a bit, and that term lies 6 bits below $`\mathsf{B}(0)`$ at $`n_1 = 1`$.

At $`n_1 = 1`$ a search comes within two bits of the term for contributions. Let the coordinator list two dealers, $`J`$ and one honest party $`i`$. Running $`Q/D`$ searches over parts of the 32-byte strings, each made of $`D/2`$ steps of two layers, finds $`b_{i,J}`$ from $`T_{i,J}`$ with a chance of approximately $`DQ2^{-256}`$. $`k^0_J`$ follows from this string, and the key follows from $`k^0_J`$.<sup>proof; [computed](../code/calc/variants/four_keys_quantum_terms.py)</sup>

### Limits of the quantum bound on key generation

- Part (a) leaves the factor $`n_\Lambda`$ on $`\mathsf{Adv}^{\rm prf}`$ in place when $`F`$ is a fixed function. Assuming a search for one key succeeds with chance $`DQ2^{-256}`$, this term is above 1 from $`2^{62}`$ lists onwards, at $`c = 1`$, $`Q = 2^{128}`$ and $`D = 2^{64}`$.<sup>estimated</sup>
- Under cloning no rule caps $`c`$ or $`N_G`$, and both persist as factors. For these $`Q`$ and $`D`$, $`n_{ct}\Theta 2^{-256}`$ taken alone rises above 1 at $`c = 2^{30}`$.<sup>[computed](../code/calc/variants/four_keys_quantum_terms.py)</sup>
- The term for contributions carries the factor $`cn_\pi`$, and its classical counterpart carries $`2c`$. The difference comes from the input of "set-seed", in which the purpose appears only through $`\mathsf{kd}_0`$. We do not know if $`n_\pi`$ can be removed.
- In the first hop of Lemma R2, the solvers evaluate $`H`$ in superposition on every query under "purpose-seed", twice and in [two layers](counted-premises.md#7-what-needs-more-calls), with a loss of 2 bits on a search for a seed. Inside $`\mathsf{core}`$ the solvers read the written points. Lemma R6 uses Theorem 4 three times, forwards. The removal of these points takes those three uses backwards on the forger's win, and adds their cost to $`y`$.
- [Resharing among four parties](stateless-one-key.md#committees-after-a-resharing) and key generation for [the signer on Gyre's circuit](stateless-engine.md#gyres-circuit-on-generated-keys), suited to larger groups, are proved only for classical calls.

## How the Lean model differs

The Lean development checks [the rules of the lift](quantum-lift.md#9-what-lean-covers), including [small range with depth](../lean/Quantum/Statement/SmallRangeDepth.lean), which step 2 of Lemma Q5 invokes, as well as the bound for [the listed game](stateless-four-signing.md#the-listed-game). It leaves the reductions of this file, adaptive or quantum, to proofs on paper. In its static proof, steps 6 to 9 may travel in the clear, but the pool of Theorem A1 needs them under pads. This difference appears as the limit *Pads on steps 6 to 9* of the adaptive bound.

This proof draws its quantum rules (the shadow, pointwise reductions, Hide and its semi-classical form, Search, reprogramming, collisions, hash chains, small range and values that are never shown) from sections 1 to 5 of [the quantum lift](quantum-lift.md). Beyond these, it takes three lemmas on oracles, each proved on paper: [Lemma 1](nunatak-quantum.md#2-proof) and [Lemma 3](nunatak-quantum.md#3-keys-that-are-new-in-each-batch) for Nunatak, and [Lemma 1 on witnesses by size](seed-engine-quantum.md#2-three-lemmas-on-coins).
