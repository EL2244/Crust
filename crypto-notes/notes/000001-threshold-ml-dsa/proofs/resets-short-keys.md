# Nilas and Flurry under copies, restarts and bad randomness

We prove that a Nilas key survives copied processes, restarts, and adversarially supplied or repeated random bytes. The condition is that one signer's run on the key is neither hit nor exposed. A run is *hit* when its draw repeats or its steps are copied onto two branches. It is *exposed* once the adversary has seen both its seed and its party's lasting secret. The exact terms are in section 3.

Theorem 1 recovers the bound of Theorem A of [Nilas's proof](nilas.md), with EUF⁺ in the role of EUF and two terms added, $`n_{\mathrm{id}}Q_h2^{-512}`$ and $`Q_h^22^{-513}`$. Corollary 2 is the counterpart for Theorem B. Copies that reuse no nonce cost a factor $`E`$ on the budget, $`E`$ being the number of branches (Corollary 3). In a variant with handles and tags, the limit on hits attaches to the session, not the key: one offer must stay unexposed and open on one request only, and each session needs one good signer that stands to the end. The leakage budget is still counted over the key, with the factor $`E`$ (Theorem 4).

For Flurry in its plain form, copies and gifts between processes cost a factor $`\varphi`$ on the budget, if at most $`T - 1`$ signers of each session are corrupt or hit and the hit nonces are declared early (Theorem 5). In the gated form they leave the budget intact if no two closed requests share a label and at most $`T - 1`$ signers of each session are corrupt or bind off a trunk (each account has one chosen chain, its trunk; see section 5). Under adaptive corruption the last term of the gated form has a factor $`T`$ (Theorem 6). Both theorems need one honest maker's offer that opens on one request only, and refills with at most $`T - 1`$ unsound givers and no unsound own gift that counts in full. As specified, one snapshot that is resumed again and again breaks the last condition with nobody corrupt, and two variants close this play for one snapshot. The coordinator can store gifts, so beside $`f`$ corrupt makers, $`T - f`$ snapshots taken one after the other still refill new processes, unless all gifts are witnessed by a quorum that tolerates $`T - 1`$ bad witnesses (section 5). Theorem 8 shows that a rule must use shared state to do better. [A sequel](resets-lift-short-keys.md#2-nilas) lifts the theorems of sections 3 and 4 to quantum queries, and the open problems are listed in section 8.

All proofs here are paper proofs for classical adversaries, with corruption static or adaptive as each theorem specifies. Lean covers neither them nor [the quantum forms of the theorems on Nilas](resets-lift-short-keys.md).

Neither design uses rejection in its answers, and both count their leakage in a ledger held in memory. A copy of that memory can do harm by answering twice on one nonce, which reveals a share straight away, or by spending one ledger twice, which reveals the key slowly. For the attacks and their costs, see [the page on local nonces](../security/randomness-local.md). Theorem 1 proves Claim 1 of that note up to the two small terms. Theorems 5 and 6 prove its Claim 2 with exact factors, with all chains but one of a copied state counted as hit.

## 1. Results

| Design | What the adversary must leave alone | Bound | Where |
|-|-|-|-|
| Nilas as specified | one run on the key, for the key's life, and its seed or its party's lasting secret | Theorem A with EUF⁺ (Lemma E), and two more terms, $`n_{\mathrm{id}}Q_h2^{-512}`$ and $`Q_h^22^{-513}`$ | Theorem 1 |
| the same, copies that share no nonce | one offer with its seed or its party's lasting secret, and each of its nonces | the budget times $`E`$, the number of branches (1 with no copy) | Corollary 3 |
| Nilas with handles and tags (variant) | one offer with its seed or its party's lasting secret, and in each session one signer that never falls | the budget times $`E`$, counted at one signer that never falls; terms for ML-KEM | Theorem 4 |
| Flurry, plain form | one offer; $`\nu_S`$ signers in each session, with the hit ones declared early; the gifts | the budget times $`(\lvert D\rvert - f)/(\lvert D\rvert - T + 1)`$ | Theorem 5 |
| Flurry, gated form | the same, with no declarations | the budget as it is; a factor $`T`$ on the last term under adaptive corruption | Theorem 6 |
| any rule with no shared state | | a refill needs an old process that pays or remembers | Theorem 8 |

The proofs refer to the games and lemmas of [Nilas's proof](nilas.md) and [Flurry's proof](flurry.md) by their numbers, and they rely on sections 3 and 4 of [the general analysis](../security/randomness.md). A numbered lemma comes from the printed proof of the design under discussion, and lemmas proved here have letters.

*Words.* A party *falls* when it is corrupted adaptively, and in section 4 and the row on Theorem 4 a signer also falls at a Leak of one of its runs under the key; a *copy* is a cloned or reset process of a party; the *host* is the machine or program, with its store and all processes on that store, that runs a party.

## 2. Three more moves

A *process* is the memory of one running program of a party. Each step reads one *version* of this memory and writes the next. The games of both proofs keep their moves and gain these.

- *Supply.* At any draw $`\mathcal{A}`$ may give the bytes, or have the bytes of an earlier draw of any party served again unseen. It may also *read* the bytes of any draw at any time, and bytes that serve again in part, or outside a hash, count as read. This covers seeds, the 32 bytes of a hedged vouch or claim and, in Flurry, the number $`\mathsf{epoch}`$.
- *Copy.* $`\mathcal{A}`$ may direct a request to any version of a process, old or new. So the versions form a tree. For one run or one key state we keep only the steps that act on it, and a *chain* is a path of such steps that cannot be extended. A snapshot that is never resumed adds no chain, and neither does a process that moves to another machine and stops on the first.
- *Restart.* $`\mathcal{A}`$ starts a process from a disk. Both games have this move already, since a disk holds no share, nonce or ledger.

A reply that is sent again from a cache is no step. Approvals count for each step that passes, in any version. The counts of calls and steps take in all versions. A leak or a fall shows all versions. Identity keys, KEM keys, lasting secrets and pair keys are made as in the printed models, once and from fresh bytes, and these bytes are never read or served again.

In these games, vouches are signed on bytes that $`\mathcal{A}`$ may choose. Let EUF⁺ be EUF with a signing oracle that takes these 32 bytes as an input. FIPS 204's deterministic variant is the case of constant bytes. [Note 000007](../../000007-verified-ml-dsa/README.md#the-game) proves this game in Lean from the lattice problems, in the strong form too; Lemma E reduces it to EUF instead.

**Lemma E.** For ML-DSA with $`H`$ as a random oracle and $`Q_v`$ signing calls, $`\mathsf{Adv}^{\mathrm{EUF}^+} \le \mathsf{Adv}^{\mathrm{EUF}} + Q_h2^{-254} + Q_v^22^{-257} + Q_h^22^{-513}`$.

*Proof.* The reduction asks its hedged oracle once for each new pair of bytes and message, and answers a repeated pair from a table. Compare both games with a third one, in which each new pair gets a fresh uniform seed $`\rho''`$. That game reads neither the key of the hedge nor the seed $`\xi`$ again, so a call holds one of them with chance at most $`Q_h2^{-255}`$. Each real game agrees with it until such a call, two messages with one $`\mu`$, or a repeat of the oracle's own bytes. $`\square`$

## 3. Nilas as specified

**Origins.** The input $`x = \mathsf{seed} \Vert \mathsf{lasting} \Vert \mathsf{lid} \Vert i`$ of an Offer's draw fixes the opening, the secret $`\mathsf{hedge}`$ and the share. Call $`x`$ an *origin*. It is *hit* once two Offers have drawn on it, or the steps of its run no longer lie on one chain. It is *exposed* once $`\mathcal{A}`$ has been shown both its seed and its party's lasting secret. A seed shows when it is supplied or read, or when a run that was served it is leaked. The lasting secret shows at a Leak of any run of the party and at Corrupt, which also shows all its seeds, past and future. An origin that is neither hit nor exposed is *good*, and it has one run on one chain. Supplied or repeated seeds at Commit are no hits.

**The win.** The tests of the printed game pass, and one of two things holds. (V) The list holds, at an index of $`S^\ast`$, the identity key of a party that was never corrupted, and no run of this party finished on $`\mathsf{stmt}^\ast`$. (G) An origin is good at the end, its run finished on $`\mathsf{stmt}^\ast`$, and fewer than $`m`$ Reveals on $`M'^\ast`$ passed in this run.

This win contains the printed one with each hit or exposed run counted as leaked, and it is wider. The statement names no run, so a second run of a party can be copied before Open and steered by a false sum to vouch for the key of the first.<sup>[measured](../code/calc/security/randomness-nilas-copies.py)</sup> The printed notion then drops that party, while (G) still holds its first run.

**Theorem 1.** In this game, with hits at any time and in any number,

```math
\Pr[\mathsf{win}] \le n_{\mathrm{id}} \mathsf{Adv}^{\mathrm{EUF}^+} + [m \gt 1] \mathsf{Adv}^{\mathrm{MSIS}} + Q_h^2 2^{-512} + n_{\mathrm{id}} Q_h 2^{-512} + U\varepsilon_{\mathrm{run}} + U K \left(\mathsf{Adv}^{\mathrm{MLWE}} + \mathsf{Adv}^{\mathrm{STMSIS}} + \varepsilon_{\mathrm{set}}\right),
```

with $`K`$, $`\varepsilon_{\mathrm{run}}`$ and $`\varepsilon_{\mathrm{set}}`$ as in Theorem A.<sup>proof</sup> At the counts given there the terms that name no problem stay under $`2^{-202}`$. For each identity key Lemma E adds $`2^{-126}`$, four times the search for $`\xi`$ that EUF already holds, and $`2^{-129}`$ at $`Q_v = 2^{64}`$. Each reduction runs $`\mathcal{A}`$ once, does the step of each request and keeps all versions, so its memory grows with the requests of $`\mathcal{A}`$ and not with the caps of a run alone. Its calls of $`H`$ are those of Theorem A, with $`n`$ for $`L`$ in Corollary 3.

**Table 1.** The messages of a run. No message leaves under an echo, so the last column is what a hit run gives away.

| Reply | A function of | Leaves under | What a second branch shows |
|-|-|-|-|
| Offer: digest, body | the origin | the pad of the commitment | the same bytes on the same origin and matrix, the share under a second matrix<sup>[measured](../code/calc/security/attacks-nilas-keys.py)</sup>, else a new share |
| Open: opening | the origin; the request fixes $`S`$, digests, salt, terms and sum | nothing | the same opening, after the image is known: a false sum plants a key<sup>[measured](../code/calc/security/attacks-nilas-keys.py)</sup> |
| Finish: vouch | the statement, the identity key, 32 drawn bytes | nothing | a second vouch on a statement that this origin formed |
| Commit: digest, body | seed, $`\mathsf{hedge}`$, $`\mathsf{kid}`$, $`\mathsf{made}`$ | the pad of the commitment | the same nonce if all four repeat, else a new one<sup>[measured](../code/calc/security/attacks-nilas-signing.py), [crate](../code/experiments/resets)</sup> |
| Reveal: opening | the nonce; the request fixes $`\mu`$, digests, salt and sum | nothing | the same opening under a second request<sup>[measured](../code/calc/security/attacks-nilas-signing.py)</sup> |
| Answer: response | nonce, share, request, openings; the ledger decides by public values | nothing | a second challenge on one nonce gives the share<sup>[measured](../code/calc/security/attacks-nilas-signing.py)</sup>; a second ledger gives more responses (4,470 sessions against 2,250 at $`T = 17`$)<sup>[measured](../code/calc/security/randomness-nilas-ledger.py)</sup> |

*Proof.* We follow section 5 of Nilas's proof.

*Paid once.* (V) is a forged vouch. The reduction passes the drawn bytes to its oracle, and signs for each version that reaches the last line of Finish. MSIS and collisions are as printed, since (G) names a run whose key is $`\mathsf{pk}^\ast`$. Add the event $`\mathsf{Last}`$: before the lasting secret of a party $`i`$ shows, a proper call holds it, other than a call of $`i`$'s own Offers. Answer these Offers from a private table on $`(\mathsf{seed}, \mathsf{lid}, \text{index})`$ until the secret shows. Then the view is independent of the secret, and nothing changes before $`\mathsf{Last}`$. So it costs $`Q_h2^{-512}`$ for each party. Add the event $`\mathsf{Seed}`$: a proper call holds a seed that has not shown, other than a draw that was served it unseen. Answer such draws from private tables until the seed shows. This stop takes in all seeds, since $`\mathcal{A}`$ may search among many and then have the one that it found served to an Offer. Each pair of calls adds $`2^{-512}`$, so it costs $`Q_h^22^{-513}`$.

*The target.* Let $`\mathsf{win}_u`$ ask for $`m`$ distinct points, no collision, no $`\mathsf{Last}`$ or $`\mathsf{Seed}`$, and (G) for the origin $`x`$ of Offer $`u`$. All games end in a loss when $`x`$ is hit or exposed. Each reduction sees this moment, since it serves all draws and holds all versions. A copy that takes no step changes nothing. All other origins, with their copies and repeats, run real code on real coins, and two Offers on one origin read the same table entries. So each Leak and Corrupt that is answered hands over true histories.

*Lemma 1* holds for the target, whose steps lie on one chain. *Lemma 2* (a) and (b) stand. In (c) the commitments stand, and the draws change. A call at $`x`$ by an Offer of the same party is a hit. Any other call at $`x`$ holds the lasting secret, which is $`\mathsf{Last}`$ until that secret shows. After that the seed has not shown, and the call is $`\mathsf{Seed}`$. The inputs of the target's nonce draws differ by $`\mathsf{made}`$, whatever seeds are supplied, and all hold $`\mathsf{hedge}`$, which comes from the private stream at $`x`$. A call holds it with chance $`2^{-512}`$. This is one term in the place of the $`L + 1`$ that $`\varepsilon_{\mathrm{run}}`$ counts for draws.

*Game 1* stands. An entry at another index is known if some proper call gave it, also a call of a copy. Such entries may have been opened before, in other keys or sessions, and $`\mathcal{A}`$ may choose the sum with this knowledge. The offsets $`\mathbf{o}`$ and $`\mathbf{o}'`$ are still fixed before the target draws, which is all that the proof reads. *Games 2 to 8* touch only the target's draws, its ledger and $`H`$ at its points, and Lemmas 3 to 7 speak of one run. Copies of other runs add proper calls, which $`Q_h`$ counts. *The end* stands, since only Reveals of the target program points. $`\blacksquare`$

The traps behind [the requirements of the general analysis](../security/randomness.md#implementation-requirements) do not arise for the target. It draws no coin over a fixed secret, all draws pass a hash with a label, its refusals follow from public values, and nothing discloses a nonce. A seed that also serves as a coordinator's salt counts as read.

**Corollary 2 (Theorem B).** Let the key of the party in (G) stand once in $`\mathcal{L}^\ast`$, let this party never be corrupted, and let at most $`E_0`$ of its origins ever be hit or exposed. Then the bound of Theorem B holds with EUF⁺, the two added terms of Theorem 1, the factor $`e \approx 2.72`$ on MLWE-G and on $`\varepsilon_B`$, and the factor $`e(E_0+1)`$ on STMSIS.<sup>proof</sup>

*Proof.* Give each origin, at its first Offer, a secret label with chance $`1/(E_0+1)`$, as in the proof for full-domain hash of [Coron, 2000](https://www.iacr.org/archive/crypto2000/18800229/18800229.pdf) (Theorem 2). The labels are independent of the real view. So the first origin that meets (G) has a label, and no hit or exposed origin of its party has one, with chance at least $`\frac{1}{E_0+1}(1 - \frac{1}{E_0+1})^{E_0} \ge \frac{1}{e(E_0+1)}`$. Run section 6 of Nilas's proof with only labelled runs made ideal, and stop when a labelled origin of $`i`$ is hit or exposed. The step for Offer $`u`$ changes a game only if its origin has a label. $`\square`$

**Corollary 3 (copies that share no nonce).** Weaken (G): the origin is never exposed, all Offers on it have one matrix, all Opens that pass on it have one request, no input of a nonce draw passes two Reveals, and at most $`E`$ of its chains pass Finish. Count Reveals over all chains, and let $`n`$ bound the Commits and the Reveals on one origin. Then Theorem 1 holds with $`n`$ for $`L`$, and with $`K_E = K_9(EB)(1 + \epsilon_{\mathrm{tab}})^{n+1}e^{n\epsilon_{\mathrm{rnd}}}`$ for $`K`$, where $`K_9(EB)`$ is taken at the posterior width for the budget $`EB`$.<sup>proof</sup>

*Proof.* Keep one table entry for each draw input, open the share at the first Open, and draw each nonce at its one Reveal. Game 4 cannot draw ahead, since the tree grows with the view. So keep the challenge of a Reveal if its charge and those of the kept challenges before it on its own path sum to at most $`B`$ at each root of unity. Lemma 6 holds along each path, so only kept challenges are answered, and copies of a bound nonce send the same bytes. Each Reveal lies on a chain, so all kept charges sum to at most $`EB`$. Games 4 and 5 become calls $`\mathsf{Query}(1, c)`$ of Lemma 7 of Flurry's proof with the budget $`EB`$, a refusal is a loss, and game 8 is left out. $`\square`$

**Table 2.** What a share keeps under the budget $`EB`$: the posterior width of its second part, and $`\log_2 K_9`$, both rounded to the nearest digit (the specification rounds widths down).<sup>[computed](../code/calc/security/resets-short-keys-budget.py)</sup> Ledgers that refuse past $`B/E`$ give the first column back.

| $`T`$ | $`E = 1`$ | 2 | 3 | 4 |
|-|-|-|-|-|
| 3 | 7.50; 0.005 | 5.32; 4.4 | 4.35; 44 | 3.77; 135 |
| 17 | 7.50; 0.005 | 5.33; 4.4 | 4.36; 43 | 3.78; 132 |
| 67 | 7.52; 0.005 | 5.36; 4.0 | 4.39; 40 | 3.81; 126 |
| 128 | 7.53; 0.004 | 5.42; 3.5 | 4.45; 35 | 3.86; 113 |

One copy costs about four bits. Beginning at three chains, the bound needs smaller ledgers, or else MLWE at a narrower Gaussian secret (rung 3). For the latter, split the posterior in game 6 as in step 3 of [the proof of Theorem B](nilas.md#6-proof-of-theorem-b), but under $`1/\sigma_0^2 + 1/\sigma'^2 \le 1`$. The four Gaussian sums in the ratio of masses then have width 1 or more and lie within a factor $`1 \pm 2^{-27.4}`$ of their integrals. So a factor under $`1 + 2^{-14}`$ takes the place of $`K_9(EB)`$, and game 7 costs MLWE-G at the width $`\sigma_0`$ in the place of MLWE. All rows keep posterior widths of at least $`(15.44, 4.35)`$ at $`E = 3`$ and $`(13.4, 3.76)`$ at $`E = 4`$, so $`\sigma_0 = (15.4, 4.2)`$ and $`(13.3, 3.6)`$ serve, both above the deviation 2.58 of a stock secret. Theorem 4 takes the same step.<sup>proof</sup>

**Quantum queries.** Theorem 1 and both corollaries hold against queries in superposition, with two more hiding steps before the guess of $`u`$, on seeds and lasting secrets and then on hedges.<sup>[proof](resets-lift-short-keys.md#2-nilas)</sup>

## 4. A variant: Nilas with handles and tags

In Theorem 1 the budget of hits belongs to the key. Hits of all honest signers at different times give the key, since the coordinator reads each share at its copy.<sup>[measured](../code/calc/security/attacks-nilas-signing.py), [and](../code/calc/security/randomness-nilas-copies.py)</sup> The variant moves this budget to the session. It ties each nonce to fresh values of all signers and releases an opening and a response only on a request that all of them have bound. The result is the sealed form of [the compiler](../security/randomness.md#4-compiler) and resembles [Rime's bound sessions](rime.md#69-bound-sessions).

**The change.** Lists carry ML-KEM keys, and parties run Claim, and Pair and Join once, for each list, as in [section 3 of Flurry's specification](../specs/flurry.md#3-pair-keys). All labels take Nilas's customization string, so `lid` and the pair keys differ from Flurry's on the same list. At Open the host derives `link[j] = G(link, K[j] || kid || min(i,j) || max(i,j))` (32 bytes) outside the run, as it keeps the identity key there. It takes the keys that Join stored for the run's `lid` and place, or Open aborts. The input names the pair, so that a call has one candidate key. Pair and Join hash both places into the key too. If neither did, and one party held two places with one KEM key, a corrupt place could replay to the second place a ciphertext that was made for the first, and a Leak there would show the link of two standing places, and at $`T = 4`$ a share is read.<sup>[measured](../code/calc/variants/resets_tags_inputs.py)</sup> `lid` hashes the KEM keys and `rho` as in Flurry, `lab` and `cd` have 64 bytes, and OpenSum reads `lab` after the index. Open also sets `drawn = 0`, and Offer and Finish are unchanged. $`P = 640`$ is the peak of Flurry, and `r` in the code lines runs over the roots of unity.

```text
Handle(run)                                        reply: hd (32 bytes)
 0. abort unless Open has passed and drawn < 2^32 - 1 (4 bytes)
 1. seed <- 64 fresh bytes;  hd = G(handle, seed || hedge || kid || drawn);  drawn += 1;  keep hd

Commit(run; hd[1..T])                              once for each run the list may be empty
 0. take the own handle hd[p], or abort;  lab = G(label, kid || hd[1] || ... || hd[T])
 1-5. as printed, with lab between kid and made in draw-nonce, and between i and op in nonce; the nonce keeps lab

Reveal(run, nonce; as printed)                     reply: sealed (48), tag[j] (32) for j in S, j != i
 2. also abort unless ledger[r] + 2^32 P <= 2^32 B for all r;  ledger += 2^32 P
 4. also cd = G(content, kid || mu || lab || F || salt || sum), and a(j, l) = G(tag, link || kid || cd || j || l)
 5. key = xor of a(j, i) over j != i;  sealed = op xor G(seal, cd || i || key);  tag[j] = a(i, j);
    keep lab and key with the bound nonce

Answer(run, bound nonce; ops || key')              reply: z
 1. also abort unless key' = key                   # at an abort in lines 1 to 3 the reserve stays spent
 5. ledger -= 2^32 P;  abort if e[r] > 2^32 P for some r
 6. ledger += e
```

The coordinator xors the tags to each signer into its key, opens the seals, and sends each signer the openings and its key. It does so also when the peak test will fail. A handle rides on the reply to Reveal, and the list rides on the request that carries Answer and the next Commit. The Commit that rides on Open takes the empty list, since $`\mathsf{kid}`$ already hashes all offers.

**Table A.** The [inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets) of each step. The base is Nilas's specification, and Flurry's for KEM keys and pair keys. All steps that are not listed stand as there, and a host that keeps the count of openings raises it last, before seal and tags leave. A refused Handle changes nothing. An abort ends the run at Open once line 1 has passed, takes the handle or the empty list at Commit once line 0 has passed, and takes the nonce at Reveal and Answer. Handles are named, cached and kept with their run as nonces are. A restart ends all runs with their links, handles, nonces and ledgers, and no step rebuilds them. The disk gives back the identity key, `lasting`, the seed of the KEM key, the stores of Pair and Join and the record of pairings. The counts of a host that keeps them outlive a restart.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| take a list, in each role | list, KEM keys or their digest, form | trusted | from the caller, with the tests of both bases on lists; no printed Commit, Reveal or Answer serves a run under this `lid` |
| | `rho`, `lid` | formed | from the own domain; from the list and the digest, which a party forms from `rho` and the KEM keys |
| Claim, Pair, Join, load | all fields | as the base | claims, signatures under `"flurry/pair"` and distinct ciphertexts; Claim keeps no state and answers each time; Pair and Join pass once for each place, and a refused Join keeps the waiting state; a key hashes `lid` and both places; a store names `lid` and place |
| Offer, Finish | all fields | as the base | under this `lid` |
| Open | offer, terms, $`S`$, `F`, salt, sum | as the base | lines 1 and 2 |
| | `K[j]` for $`j \in S`$ | picked | in the store of a passed Join under the run's `lid` and place, never in a waiting state; they stay with the host |
| | links, `drawn`, handles | formed | from the `kid` of line 3 and both places; 0; none, and the empty list is unspent |
| Handle | run | picked | opened, and of this requester; the host refuses at $`2n_o`$ unspent handles and drops none |
| | seed; `drawn` | trusted; formed | fresh, or as section 2 allows; below $`2^{32} - 1`$, and raised in this act |
| Commit | `hd[p]`, or the empty list | picked | held by this run and unspent |
| | the other handles | free | $`T - 1`$ of 32 bytes, in the order of $`S`$ |
| | `lab` | formed | from `kid` and the list; it enters draw and commitment, and stays with the nonce |
| | seed, `made`, cap | as the base | $`n_o = \lfloor B/P \rfloor`$ at hosts and coordinator alike |
| Reveal | nonce, `F[p]`, context, message, approval | as the base | lines 1 to 3 |
| | salt, other digests, sum | free | at their lengths |
| | reserve | formed | it fits the own ledger at each root, and is taken once all tests of line 2 pass |
| | `lab`, `cd`, key, tags | formed | from the nonce, the request and the links of this run |
| Answer | bound nonce | as the base | taken first |
| | `key'` | tested | equal to the kept key, in constant time; no step shows this key or the tags in it |
| | openings | as the base | against `F`, under the `lab` of the bound nonce |
| | $`c`$, charge | formed | the peak test, the one abort that returns the reserve |
| list of handles, at the coordinator | handles | free | one unused handle of each signer, or once the empty list; it asks for no Handle at $`2n_o`$ unspent ones, counted from the sending of the request until the reply to the Commit that takes the handle has arrived, and sets nobody aside for a refused riding Handle; it files each commitment under the list that it sent, and a request takes commitments on one list |
| open the seals | tags; seals | free; tested | it forms `cd`; against the digests under `lab`; a failure names nobody for $`T \gt 2`$, at $`T = 2`$ it avoids this pair and sets nobody aside, and the session stays open in its ledger; a pass leads to Answer, also above the peak, where a refusal sets nobody aside |
| its ledger | none | formed | $`P`$ for each Reveal that it sends, until each signer has replied to the request that carries Answer (above the peak, by the Commit that rides on it, which a host runs after the Answer); then the charge, or 0 above the peak; no Reveal without $`P`$ left at each root; it replaces the key once no Reveal may go and no open session still waits for a reply |
| Combine | responses | as the base | with pads under `lab` |
| check a certificate, at a verifier or an approver | all fields | as the base | vouches on the `lid` that it formed, for this form alone |

**The game.** A place of a list is honest if it holds both public keys of one honest party, and runs start only at such places. Sign serves neither the context of vouches nor that of pair messages. Corrupt also shows the disk and the coins of Pair. A place of $`S`$ *stands* under $`\mathsf{kid}`$ while it is honest, its party is not corrupted and no run of it under $`\mathsf{kid}`$ is leaked. It *falls* when this ends, which may also be at the Open of a run that was leaked before. A *token* is the nonce of one draw input. A request $`\mathsf{rq}`$ is what $`\mathsf{cd}`$ hashes. It is *closed* from the first time at which each standing place has bound it in some version, by a Reveal or by the fall of the last place that has not. $`\mathcal{A}`$ wins by (V), or by (G′): an origin finished on $`\mathsf{stmt}^\ast`$ under a name $`\mathsf{kid}^\ast`$, fewer than $`m`$ requests on $`(\mathsf{kid}^\ast, \mu^\ast)`$ are closed, and four conditions hold at the end.

- (K1) The origin is not exposed, and all Opens that passed on it had one request.
- (K2) No two closed requests list one token of this origin.
- (K3) Some place of $`S^\ast`$ that still stands has at most $`E`$ chains that passed Finish under $`\mathsf{kid}^\ast`$.
- (K4) At most $`n`$ Commits and $`n`$ Reveals ran on the origin.

(K2) holds if each label has a signer that stands to the end and binds at most one request on it. Indeed, a token fixes its label, and that signer has bound each closed request. A signer does this whenever its steps on the handle and the token lie on one chain and the draw of the handle does not repeat, outside a collision of its handles. This has chance $`n_h^22^{-257}`$ for $`n_h`$ handles while its origin is not exposed, and $`Q_h^22^{-257}`$ after, which is $`1/2`$ at $`Q_h = 2^{128}`$, since $`\mathcal{A}`$ can then search for seeds ([quantum queries](resets-lift-short-keys.md#4-what-does-not-lift-and-limits) find such seeds much sooner). For the empty list the offer takes the place of the handle. So a copy with a sound source is good again in both branches on each label whose handle it draws later. No step ends a label that waits, so a handle, a token or the empty list that the coordinator holds back puts copies made at different times into one session, and kept tags outlast a copy.<sup>[measured](../code/calc/variants/resets_tags_inputs.py)</sup> The good signer may differ from session to session.

**Theorem 4.** Let $`Q_e`$, $`Q_t`$, CCA and $`\delta_{\mathrm{kem}}`$ be as in Flurry's proof, and read $`\varepsilon_{\mathrm{run}}`$ and $`\varepsilon_{\mathrm{set}}`$ with $`n`$ for $`L`$. Under adaptive Leak and Corrupt,

```math
\Pr[\mathsf{win}] \le n_{\mathrm{id}} \mathsf{Adv}^{\mathrm{EUF}^+} + Q_e(\mathsf{Adv}^{\mathrm{CCA}} + \delta_{\mathrm{kem}}) + [m \gt 1] \mathsf{Adv}^{\mathrm{MSIS}} + \varepsilon_{\mathrm{once}} + U\varepsilon_{\mathrm{run}} + U K_E \left(\mathsf{Adv}^{\mathrm{MLWE}} + \mathsf{Adv}^{\mathrm{STMSIS}} + \varepsilon_{\mathrm{set}}\right),
```

with $`\varepsilon_{\mathrm{once}} = (4Q_h^2 + n_{\mathrm{id}}Q_h)2^{-512} + (3Q_h + Q_t)2^{-255}`$ and $`K_E`$ as in Corollary 3.<sup>proof</sup> At $`Q_h = 2^{128}`$ and $`Q_t = 2^{64}`$, $`\varepsilon_{\mathrm{once}}`$ is $`2^{-125.4}`$, from the searches for secrets and keys of 32 bytes. The bound also holds if a place counts as honest by its identity key alone. Under (G′) the party of the origin has passed Pair and Join, so [the corollary on false KEM keys](adaptive-flurry.md#2-gated-flurry) applies with EUF⁺, and (V) reads no KEM key.<sup>proof</sup>

**Table 3.** The messages that change.

| Reply | A function of | Leaves under | What a second branch shows |
|-|-|-|-|
| Handle | seed, $`\mathsf{hedge}`$, $`\mathsf{kid}`$, a counter | nothing; its own label | the same handle if all repeat, else a new one |
| Commit | as printed, and the handles of all signers | the pad of the commitment | on another list a new nonce; on the same list the same token or a second one |
| Reveal: sealed opening | the token and the request | a pad keyed by the tags of all co-signers on this request | a uniform string, until that request closes |
| Reveal: tags | link keys and the request | nothing | tags on the other request, which open nothing without the good signer's tag |
| Answer: response | token, share and the closed request | the echo: the key must come back | a refusal on a request that has not closed; the same bytes on the same one |

**Lemma B (the budget).** Call a closed request *charged* if all its entries were known when the target first bound it and its challenge passes the peak test. Outside the stops below, (K3) gives $`\sum_{\text{charged}} \lvert c(\zeta)\rvert^2 \le EB`$ at each root of unity $`\zeta`$.

*Proof.* Let $`j`$ be the place of (K3). It has bound each closed request in some step, and this step lies on a chain. On that chain the request holds the reserve $`P`$ until an Answer passes its tests of key and openings. Such an Answer computes this $`c`$, since the request fixes row, digests and sum, and keeps $`e \ge 2^{32}\lvert c(\zeta)\rvert^2`$ (Lemma 6 of Nilas's proof, first claim). The ledger of a chain never passes $`B`$, and there are at most $`E`$ chains. $`\square`$

*Proof of Theorem 4.* **Game A (paid once).** Pay vouches, pair messages, MSIS, collisions, $`\mathsf{Last}`$ and $`\mathsf{Seed}`$ as in Theorem 1. Make pair keys uniform and hidden while both ends are uncorrupted, as in games 1 to 4 of [Theorem 2 on gated Flurry](adaptive-flurry.md#2-gated-flurry), where the searches for a secret of ML-KEM and for a key cost $`Q_h2^{-255}`$ together. A call under `link` or `tag` names $`\mathsf{kid}`$ and two places, so it has one candidate key once late preimages of names are excluded, and a replayed ciphertext gives an unrelated key. Stop at a call that holds a link key of two standing places and is not theirs.

Stop also at two events for a standing $`i`$ and a request that some other standing $`j`$ has not bound: a call at $`(\mathsf{cd}, i, \mathsf{key})`$ under `seal` by anyone but $`i`$'s Reveal, and an Answer of $`i`$ that accepts its key. The key holds the tag $`a(j, i)`$, which is uniform and unsent, so each call or test hits with chance at most $`1/(2^{256} - Q_h - Q_t)`$. All these events are local ([Lemma R](adaptive-tools.md#2-partition-exact-and-ratio-steps-are-free)), and they sum to the terms before $`U`$.

**Game 0 (the guess).** Fix the Offer $`u`$ of the target origin, and lose when (K1), (K2) or (K4) breaks. Keep one table entry for each draw input and serve all versions from it. Stop also when another origin gives the opening of the target's offer. A call under `draw-share` does so with chance $`2^{-384}`$, within the $`(n+1)2^{-384}`$ that $`\varepsilon_{\mathrm{run}}`$ allows for each call. So each run at the target's place under its $`\mathsf{kid}`$ is on its origin, and this place stands by (K1). In place of Lemma 1: the share opens on one request, all versions hold one $`\mathsf{kid}`$ and finish on one key, a token is answered only on a closed request (game A), and so on one request (K2), and the response is a function of token and request.

**Game 1.** Draw the share at the first Open. Draw a token's opening at its Commit, and its nonce when the first request that lists it closes, before the step or the fall that closes it is answered. Until then each sealed reply is the opening under a cell of `seal` that nobody else has read, one cell for each request. So the opening is uniform given the view, and Lemma 2 (c) holds with "closed" for "opened". No cell of `seal` is programmed. Late preimages are counted for each of the $`n + 1`$ stored lists. The offset $`\mathbf{o}'`$ and the rotation are fixed when the target first binds the request, so before the draw.

**Games 2 and 3** stand, with closings for Reveals and $`n`$ for $`L`$. A request is closed once and sets one point. **Games 4 and 5.** At a closing draw the answer of $`H`$ first. If the request is charged, call $`\mathsf{Query}(1, c)`$ of Lemma 7 of Flurry's proof with the budget $`EB`$, and lose if it is refused, which Lemma B excludes under (K3). Otherwise no version of the target answers, and the game draws the nonce itself. **Games 6 and 7** stand at the posterior width for $`EB`$, and game 8 is left out. **The end.** Set points with $`\mu^\ast`$ belong to closed requests on $`(\mathsf{kid}^\ast, \mu^\ast)`$, one each. $`\blacksquare`$

**Free fields and refusals.** The other handles enter $`\mathsf{lab}`$, and salt, digests and sum enter $`\mathsf{cd}`$ beside it. So each other value gives another label or another request, which the games bear as they bear all requests. False tags or seals at the coordinator only stop a session. Each version tests one key for each bound nonce, and $`Q_t`$ counts these tests. All other refusals read public values.

**The traps.** The only coin after Commit is the next handle, a hash under a label of its own, which neither the opening nor the response of the committed nonce reads. Refusals read public ledgers and challenges. Nothing discloses a nonce. A tag at Reveal covers the last release, since the request fixes all that Answer reads. A good signer must stand to the end: its later fall closes the stored branches, and (K2) counts them. [Link keys by period](../security/randomness.md#6-adaptive-corruption-and-link-keys) would lift this.<sup>sketch</sup>

**Each part is needed.** The table counts the seeds, out of five, on which each play works at $`T = 3`$ with one corrupt signer. The script takes key generation, draws, challenge and verifier from the reference code, writes the signing steps of the five forms itself, and draws pair keys at random.<sup>[measured](../code/calc/security/randomness-nilas-copies.py)</sup>

| Play | Neither | Tags alone | Handles alone | Both | Both, sealed |
|-|-|-|-|-|-|
| an honest session signs | 5 | 5 | 5 | 5 | 5 |
| a copy gets a second request with the old openings: share read | 5 | 0 | 5 | 0 | 0 |
| a copy brings its nonce to a new session of the good signer: share read | 5 | 5 | 0 | 0 | 0 |
| signers 1 and 2 copied in turn, with no label open across both copies: a forgery verifies | 5 | 5 | 5 | 0 | 0 |
| two signers bind different messages: both openings show | 5 | 5 | 5 | 5 | 0 |
| both honest signers copied, each token on one closed request: a challenge chosen ahead is answered | 5 | 5 | 5 | 5 | 0 |
| both honest signers copied in one session: share read | 5 | 5 | 5 | 5 | 5 |

Under (K2) the seal is needed. Without it, let each honest signer be copied once after Commit. The first copies bind different requests, so none closes and all openings show. The second copies bind one request, whose false sum sets a challenge that was chosen ahead. Then [one answer is enough](../security/randomness-local.md#one-answer-can-be-enough) to forge, at about $`2^{76}`$ hashed points and list entries for 15 such sessions at $`T = 3`$ with one corrupt signer.<sup>sketch; cost [estimated](../code/calc/bounds/open-sessions-shared.py)</sup> Beside a good signer we know no attack without the seal. But two challenges are then fixed at once, a later copy completes the one that the coordinator likes, and no simulator can plant both. The reserve at Reveal makes the factor exactly $`E`$. With the printed ledger one branch can bind many requests that another answers, and only the count of $`EL`$ nonces bounds the sum. The tail bound in section 7 of Flurry's proof then asks for 21% more at $`T = 17`$ and $`E = 2`$, for a chance of $`2^{-128}`$.<sup>[computed](../code/calc/security/resets-short-keys-budget.py)</sup> The factor is met: $`E`$ sets of copies that never meet each spend a whole budget.

**Ablation of the rules in Table A.** [A toy](../code/calc/variants/resets_tags_inputs.py) runs these attacks on the reference code with ML-KEM-1024. The one change is that the hash G is replaced by SHAKE256 on label and input. An attack succeeds if the rule in its row is dropped, or if all rules of a bracketed group are. Of the 55 attacks, 26 have $`T = 3`$, one corrupt signer and one copy; 24 use no copy; four use two or more copies; and one has $`T = 4`$. All 26 of the first kind are among the 30 attacks that read a share or forge. Attacks whose result is silence, a stall or a false name involve an honest coordinator and no copy. The six forgeries on pairing and Open also expose the other honest signer's origin, through a supplied seed together with a read of another run. Other plays read a run under another key or the pair keys on Flurry's list, tear a store, restart on a saved image or repeat a seed.<sup>[measured](../code/calc/variants/resets_tags_inputs.py)</sup>

| Step | Rule that is dropped | What follows |
|-|-|-|
| lists | one form at a host; Nilas's string; `lid` covers `rho`; one form at a verifier; `lid` formed there | share; share, where one encoded list with one set of KEM keys serves both designs and a party's pair keys in Flurry are read; forgery; forgery; a key of another domain passes |
| pairing | (the own KEM key at Claim, Pair, Join); (claims, the own key at Pair, Join); signed ciphertexts; the check value | forgery |
| | (distinct KEM keys, places in the pair key, places in the link); one Pair | share; stall |
| Open | the store of Join; of this `lid` | forgery |
| | `K` stays with the host; `kid` in the link; a restart ends runs | share |
| Handle, Commit | range of `drawn`; `drawn` or the seed in the handle; held; spent; one empty list; `lab` in the draw; (`lab` in `cd`, in the commitment) | share |
| | requester; cap on handles; `lab` kept; $`n_o`$ from $`P`$ | silence; no bound on handles; stall; silence |
| Reveal, Answer | `mu`, `F`, salt or sum in `cd`; `cd` or the direction in a tag; the test of the key; no step shows tags | share |
| | the seal | a challenge chosen ahead is answered |
| | the reserve fits; is taken; stays at an abort; the peak test | charges pass $`B`$; for the peak test by luck alone, a challenge above the peak (chance about $`10^{-4}`$ at $`P = 640`$) in one of the last sessions of a key |
| | the refund at the peak | silence |
| coordinator | a false seal names nobody; names no pair; responses under `lab` | honest parties are named |
| | unused handles; handles within the cap, counted until the Commit replies; credit after the replies; a false seal stays open; $`P`$ left; no setting aside above the peak | silence |
| | filing by list; a new key once nothing waits; Answer above the peak | stall; stall; the key retires early |

*Silence* in the table is the outcome in which an honest coordinator sets an honest signer aside for a refusal. Even with every rule in place, some attacks read a share or forge, and each of them violates a premise:

- two copies in one session;
- a copy beside two corrupt signers;
- a label or the empty list held back across two copies;
- one copy at a time with kept tags;
- a collision of handles truncated to 3 bytes (with an exposed signer and two supplied seeds) or to 1 byte (by their number);
- a copy beside two corrupt signers and a source that repeats;
- for the printed form, one seed in two domains.

The toy tests budgets, caps and the wrap with a smaller $`B`$ or $`P`$ and a counter of one byte.

**Cost.** Each list takes Claim, Pair and Join first. No round is added to key generation, or to a session whose Handle and Commit ride as above. In each session a signer sends $`32T`$ more bytes and receives $`32(T+1)`$ more.<sup>[computed](../code/calc/security/resets-short-keys-budget.py)</sup>

| $`T`$ | 2 | 3 | 7 | 17 | 67 |
|-|-|-|-|-|-|
| bytes added, up; down | 64; 96 | 96; 128 | 224; 256 | 544; 576 | 2,144; 2,176 |
| share of the printed bytes, up; down | 1%; 5% | 2%; 6% | 4%; 9% | 11%; 14% | 42%; 22% |

With each party the list becomes 1,568 bytes longer, pair keys are kept on disk, and ML-KEM is added to the assumptions. A key retires at 640 units (otherwise 450), and an open session holds back 640 (otherwise 2,402).

Identifiable abort is weaker. A response that fails the test still names its sender. A seal that opens falsely, on the other hand, may stem from a false tag of another party. The most it shows is that $`S`$ holds a cheater, and only at $`T = 2`$ does it name a pair. At no step may the tags that a signer expects be shown, for they open its seal and pass its Answer.

The variant is of no help if all honest signers of one session are hit ([Limit C](../security/randomness.md#5-limits-without-a-good-party)). In particular, nothing is gained against $`T - 1`$ corrupt signers together with a copy that holds a nonce, or together with any copy and a source that repeats. In 3 of 3 plays each of these gives a share, and in 0 of 3 a copy with no nonce on a sound source does.<sup>[measured](../code/calc/variants/resets_tags_inputs.py)</sup>

## 5. Flurry: ledgers, gifts and two variants

Notation is that of Flurry's proof. The letters $`\beta`$, $`h`$, $`w`$ and $`\omega`$ below are local and not those of FIPS 204. Put $`f = \lvert C \cap D\rvert`$ and $`g = T - 1 - f`$, so that $`D`$ has $`\nu_D + g`$ honest makers.

In Flurry as specified, an old process of a party may hand its whole ledger to a new one. One snapshot at a time, this can be repeated with all parties honest. The coordinator snapshots a process of party 1 and resumes the snapshot $`M`$ times, and in each resumption the snapshot gives its ledger to a new process of party 1. Next the snapshot is deleted and the same is done for parties $`2, \dots, T`$, in order. The result is $`M`$ sets of $`T`$ processes signing on full ledgers. None of these processes was ever copied, no two parties were under copy at the same time, and no Take had more than one giver. On the reference code at 3 of 5, 3 ledgers funded 60 through 20 resumptions of each party.<sup>[measured](../code/calc/security/randomness-flurry-gifts.py)</sup> The play needs $`M`$ concurrently entered states of one party, and a host's cap on such states accordingly bounds it for each snapshot. In a second play, $`T - 1`$ corrupt givers and a snapshot of one more party refill a restarted party again and again ([the note](../security/randomness-local.md#flurry)).

Variants A and B each close the first play for one snapshot. Variant A counts such a gift like any other gift. This adds no bytes but uses some budget. In Variant B the gift is witnessed, which costs no budget and adds one round to a restart. The coordinator can store gifts, so with $`f`$ corrupt makers, $`T - f`$ snapshots taken in sequence still refill new processes, unless all gifts are witnessed by a quorum that tolerates $`T - 1`$ bad witnesses.

Each variant appends a byte that names it (1 for A, 2 for B1, 3 for B2) to the input of `list`. So all states under one key have one rule on gifts. Else an old process that asks for no witness can fund a new one that counts its own gift in full: four resumptions funded 4 ledgers, against 0 under the rule.<sup>[measured](../code/calc/variants/resets_gifts_inputs.py)</sup>

**Variant A (an ordinary gift).** Line 3 of Take becomes: add the kept amounts, the own one among them, less the $`T - 1`$ largest.

**Variant B (witnessed gifts).** Each ledger belongs to an *account*, whose name fixes a list `W` of $`n_w`$ *witnesses*. A witness $`(w, \mathsf{life}_w)`$ is one named key state of another maker. The terms hold a number $`\beta`$ and a least $`n_w`$, which each application tests against its own values at Open and Enter, and $`h = \lfloor (n_w + \beta)/2\rfloor + 1`$. A gift takes an interval $`[a, a + \mathsf{amt})`$ of a number line of the account, and each witness tags only rising intervals, which it tracks by a *mark*. Form B1 asks for witnesses on own gifts, and form B2 on all gifts. Finish sets `W` to the digests of all other makers, `acct = G(account, kid || i || life || W)` and `given = 0`.

```text
Witness(key of w; j || acct || a || amt || i || to):          reply: tag (32 bytes)
 1. abort unless j is in D, j != w, 1 <= amt < 2^56, a < 2^63, the application approves, and mark[j, acct] <= a;
    mark[j, acct] = a + amt                                   # a mark starts at 0
 2. tag = G(witness, K[j] || kid || w || j || life || acct || a || amt || i || to)

Give(key of j; i || to || amt || a || entries (w, tag[w])):   a, the entries and line 0 only where witnesses are asked for
 0. abort unless given <= a < 2^63, ledger[r] >= a + amt - given for all r, the w rise, and h or more
    tag[w] are true for a witness (w, life) of W              # nothing changes yet
 1-2. as printed, with the taker's account name, to, in the place of inv; where line 0 ran and
    the tests of line 1 have passed, also ledger -= a - given and given = a + amt

Take(key of i; inv || W || entries):
 0. abort unless W rises within D, leaves out i and reaches the least size in the terms;  acct = G(account, kid || i || inv || W)
 1-3. as printed, with acct in the place of inv in the tags;  keep W and acct;  given = 0
```

A Give that is refused must change nothing. Else a resumed snapshot is sent the stored tags of old gifts while its application refuses them, $`\mathsf{given}`$ rises at no cost, and the snapshot gives its whole ledger again on the next interval. With $`\mathsf{given}`$ raised in line 0, 20 resumptions for each of three parties funded 60 ledgers under B1 and B2, against 3 with the order above.<sup>[measured](../code/calc/variants/resets_gifts_inputs.py)</sup> A witness must be named ahead, since a new process remembers nothing. Marks live in the key state from Finish or Enter on, and Take keeps them. The coordinator proposes `W` at Take. Lemma S holds for each size $`n_w`$, but a short list gives way at once beyond $`\beta`$: at $`n_w = \beta + 1`$, that many bad witnesses let a gift count without bound: four resumptions funded 4 ledgers on a list of 2, against 2 on a list of 4.<sup>[measured](../code/calc/variants/resets_gifts_inputs.py)</sup> So the terms also hold a least $`n_w`$, which Take tests. The rising mark is that of [Theorem 7 on copies](lower-bounds/copies.md#sets-of-other-sizes), kept by witnesses. Rising counters in the memory of named peers, under the same quorum, are the rollback guard of [ROTE](https://eprint.iacr.org/2017/048) (sections 4.4 and 5.2), which also treats new instances offered in the place of old peers (section 3.2). The givers' tags name the taker's list, so two copies of a taker that take the same gifts hold the same account.

**Table B.** The [inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets) that change. The base is Flurry's specification, and all steps that are not listed stand as there. A refused Witness or Give changes nothing, and neither does a Take that aborts before it takes `inv`. A lost reply of Witness or Give is sent again from the cache of the base. A restart ends all states with their ledgers, accounts and marks.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| take a list, in each role | the rule on gifts | trusted | from the caller; it enters `lid`, which loads, Open and vouches test |
| Open, Enter (B) | $`\beta`$, least $`n_w`$ | tested | the third and fourth free bytes of the terms, since the base reads the first two; under [a root](../specs/nilas-root.md) they are part of the name, so only the plain format serves, on a suffix that holds them; equal to the values of the application; each later step reads them from the terms of its state |
| | the rest | as the base | an entered state has no mark yet, and no account before Take |
| Finish (B) | `W`, `acct`, `given`, marks | formed | from $`D`$ and `F` without the own place; from `life` and `W`; 0; none |
| Witness | key state | picked | finished or entered, and of this requester |
| | $`j`$ | picked | in $`D`$, and not $`w`$ |
| | `acct`, $`i`$, `to` | free | 64, 1 and 64 bytes |
| | $`a`$, `amt` | tested | the ranges of line 1; $`a`$ reaches the mark, which is filed under $`j`$ and `acct` alone |
| | approval | trusted | on $`j`$, $`i`$ and `amt`, for one tag; the host refuses at a cap on marks, which the coordinator knows and which covers the accounts of a key's life, and drops none |
| | tag | formed | with the own `K[j]`, `kid` and `life`; a host that keeps the count of the base raises it last, after the mark and before the tag leaves |
| Give | key state, $`i`$, `amt`, approval | as the base | the approval is tied to `to` |
| | `to` | free | 64 bytes |
| | whether witnesses are asked for | formed | never in A, for $`i = j`$ in B1, always in B2; a request that has or lacks $`a`$ and entries against this rule is refused |
| | `W`, `acct`, `given`, $`h`$ | formed | from the own state, the size of `W` and $`\beta`$ |
| | $`a`$ | tested | the range and the ledger in line 0 |
| | entries | tested | rising; it forms each string with the life that `W` names; false ones and those outside `W` do not count and name nobody |
| Take | `inv`, entries | as the base | tags on `inv` in A, on `acct` in B |
| | places of `W`; their lives (B) | picked; free | line 0; 64 bytes each |
| | `acct`, amount added | formed | from `inv` and `W`; by line 3 of the own rule; marks stay |
| erase a state | none | as the base | but never for budget in B; such states count toward the cap on entered states, which covers them |
| ask for a gift, at the coordinator (B) | `W`, `to`, $`a`$, `amt` | formed | states of other makers that stay live, filled up to the least size with states that have ended, and no gift if $`D`$ is too small for this; the account on this `W`, which Take repeats; the highest end that it has asked a witness to tag for the giver's account; from 1 up to the least value of its copy for the giving state less the gap $`a - \mathsf{given}`$, and else no gift |
| | tags | free | it passes all on and names nobody; it keeps a copy of the ledger and one of `given` for each state, and Enter empties none of an older state; the copy of `given` is 0 at Finish and Take, and when it sends Give, also for an own gift, it lowers the giving state's copy of the ledger by $`a + \mathsf{amt} - \mathsf{given}`$ and sets `given` to $`a + \mathsf{amt}`$ |

The free fields of Witness and Give stand in the tags, so a false value gives a tag that no giver or taker counts, or raises a mark. A free life names a state that exists, whose tags Lemma S counts, or one that never tags, or one of a corrupt party. Refused tries read only tags, which $`Q_t`$ counts, and public ledgers. No approval reads $`a`$, so the requester can stop an account for good by high marks, as it can stop a key by silence: one approved tag at each witness stops the handover.<sup>[measured](../code/calc/variants/resets_gifts_inputs.py)</sup>

**Trunks.** In the printed form and in variant A, let the account of a key state be its $`\mathsf{life}`$. A chain of an account starts at a Finish or an Enter, and in variant B at a Finish or a Take. After the game we pick at most one chain for each account of an honest party under $`\mathsf{kid}^\ast`$, its *trunk*. A witness is *bad* for an account if its party is corrupt, or if it tagged two different gifts of the account with overlapping intervals. Marks rise along a chain, so this needs two chains under the witness's life, by a copy or by a repeated draw. A Give is *sound* if it lies on a trunk, or if it is witnessed, at most $`\beta`$ witnesses are bad for its account, and the trunk passes a witnessed Give with the highest end $`a + \mathsf{amt}`$. A choice of trunks is *valid* under two conditions on each Take that lies on a trunk.

- (T1) Among the entries from which the largest are dropped, at most $`T - 1`$ were made by no sound Give.
- (T2) An own entry that counts in full was made by a sound Give.

**Lemma S (supply).** Exclude forged tags, collisions and equal invitations from different inputs.

- (a) If $`b \lt h`$ of the $`n_w`$ witnesses are bad for an account, each point of its line lies in at most $`r = \lfloor (n_w - b)/(h - b)\rfloor`$ different witnessed gifts. For $`b \le \beta`$ it lies in at most one.
- (b) Under a valid choice, the payments of bound tokens on trunks sum to at most $`(\nu_D + g)B/\nu_D`$ at each root of unity.

*Proof.* (a) A Give passes on $`h - b`$ or more tags of good witnesses. Such a tag is true, as in Lemma 1 (c) of Flurry's proof, and names witness, account and gift. Gifts that share a point have disjoint sets of good witnesses.

(b) On a trunk, the amount that Finish or Take added equals the ledger, the payments and what Give took off. The sound gifts of an account sum to at most the last part. For witnessed ones this holds since different gifts have disjoint intervals below the highest end, which $`\mathsf{given}`$ reaches on the trunk, and $`\mathsf{given}`$ is what witnessed Gives took off there, since a refused Give changes nothing. The name $`\mathsf{kid}^\ast`$ fixes one first account for each maker, so Finish adds $`B/\nu_D`$ on at most $`\nu_D + g`$ trunks. A Take on a trunk adds at most the amounts of sound gifts, by (T1), (T2) and the rule on the largest. A gift names the taker's account, whose trunk has one Take with rising givers, so no gift counts twice. Sum over accounts and cancel the gifts. Ledgers stay nonnegative. $`\square`$

The printed form needs (T2) as a premise, and both plays break a premise: the first (T2), the second (T1). Variant A has no (T2). In variant B, (T2) holds for a snapshot that is resumed any number of times, if at most $`\beta`$ witnesses are bad and the trunk is laid through the highest gift. In B2 a valid choice exists as soon as each account has at most $`\beta`$ bad witnesses, since only corrupt givers are left for (T1). So under a variant, while (T1) holds and, in B, each account has at most $`\beta`$ bad witnesses, the steps off the trunks are only those of copied memory or of a repeated draw, and they end when these states end. Both counts run over time, since the coordinator keeps tags. (T1) counts all givers to one invitation, however long it waits, and $`\beta`$ counts witnesses over the life of an account. Let new states enter and wait, and let snapshots of $`T - f`$ makers give to all of them in turn. This breaks (T1) with one party under copy at a time. It refills all waiting states under A. Under B1, for $`\lvert D\rvert \gt T`$, it refills those of the other makers, and under B2 the same takes snapshots of $`h - f`$ witnesses and then of the giver: at 3 of 5 and four resumptions, four sets of new states fill and sign under A and B1, and under B2, on own gifts at $`h = 3`$, the same with snapshots of three witnesses of each giver, against one set with none; beside a corrupt witness two snapshots serve.<sup>[measured](../code/calc/variants/resets_gifts_inputs.py)</sup> Under B1 the refilled makers pass a ledger on to the rest.<sup>sketch</sup>

**Table 4.** The messages of Flurry.

| Reply | A function of | Leaves under | What a second branch shows |
|-|-|-|-|
| Offer: digest, body, padded points | seed, own key, list, epoch, count; pair keys | the pad of the commitment; cells that name the digest | the same bytes on the same input, else a new offer: the offer returns when seed and epoch repeat, and is new under another epoch<sup>[measured](../code/calc/security/attacks-flurry-keys.py)</sup> |
| Open: opening, agreement tags | the offer; the request fixes $`D`$, digests, salt, sum and terms | nothing | the opening after the image is known, and tags for a second key: a planted key, and a second key on the same piece whose certificate passes, 3 of 3 each; refused at hosts that keep the count<sup>[measured](../code/calc/security/attacks-flurry-keys.py)</sup> |
| Finish: vouch, `keep` | statement, digests, share, identity key, own key, 32 drawn bytes | the echo of all makers' tags | a second ledger and a share that differs by a known value: two whole ledgers and such shares in 3 of 3; refused at hosts that keep the count<sup>[measured](../code/calc/security/attacks-flurry-keys.py)</sup> |
| Commit | seed, own key, $`\mathsf{kid}`$, life, $`\mathsf{made}`$; gated: the label | the pad; gated: also the cover | plain: the same token if all repeat, and a copy before Commit on a repeated seed forges. Gated: a new nonce on another label, and on the same label the same token or one that stays shut; no forgery on another label, and one with the label left out of the draw<sup>[measured](../code/calc/security/randomness-flurry-copies.py)</sup> |
| Reveal, plain: opening | the token | nothing | the same opening under a second request: share and forgery beside two corrupt signers<sup>[measured](../code/calc/security/randomness-flurry-copies.py)</sup> |
| Reveal, gated: slots | token and request | gates keyed on the request | a uniform string until that request closes; two branches on two requests show no opening beside a good signer, 0 of 3<sup>[measured](../code/calc/security/randomness-flurry-copies.py)</sup> |
| slow path: tags, then the opening | the request | the opening waits for the tags of all of $`S`$ | tags alone: no opening under all rules; it shows with the test of tags or their direction left out<sup>[measured](../code/calc/security/attacks-flurry-signing.py)</sup> |
| Answer: response | token, share, request, $`\tilde{c}`$ | masks keyed on request and $`\tilde{c}`$ | a uniform vector unless all honest signers answer there; on the same request the same bytes, up to a known value; with no good signer in the session two responses on one token give $`\mathbf{s}_1`$ in 5 of 5, in both forms (the plain one after a search over salts for equal rotations)<sup>[measured](../code/calc/security/resets-short-keys-branches.py)</sup> |
| Enter: invitation | seed, own key, $`\mathsf{kid}`$, epoch, count, salt | its own label | the same invitation, so old gifts count in a second branch: 1.6 $`B`$ from one ledger of a third<sup>[measured](../code/calc/security/randomness-flurry-copies.py)</sup> |
| Give: tag | taker, invitation or account, amount | nothing, or the echo of $`h`$ witnesses where they are asked for | a second gift from one ledger, 1.6 $`B`$ from eight returns of a giver<sup>[measured](../code/calc/security/randomness-flurry-copies.py)</sup>; where witnesses are asked for, a refusal or a gift on a higher interval that pays the gap |
| Witness: tag | witness, account, interval, taker | nothing | a tag on an overlapping interval, which makes the witness bad: giver and witnesses resumed together fund 4 ledgers from four resumptions<sup>[measured](../code/calc/variants/resets_gifts_inputs.py)</sup> |

## 6. Flurry: the theorems

Each of the two theorems below holds under the printed rule on gifts and under variants A and B. In each, EUF⁺ replaces EUF, $`3Q_h^22^{-512}`$ is added to $`\varepsilon_0`$, tests of the witnesses' tags are counted in $`Q_t`$, and $`K_9`$ is evaluated at the posterior width for the stated budget, maximised over the sets of makers in use. Counting corrupt places by identity keys leaves both theorems intact, since the corollaries on false KEM keys ([static](flurry.md#3-theorems), [adaptive](adaptive-flurry.md#2-gated-flurry)) read only the stops on signatures and collisions, and Pair and Join pass once.<sup>proof</sup> As in section 4, a token is what one draw input gives, across all versions and processes, and an offer is defined the same way. The condition on the key is the same. (F1) The offer of some honest maker of $`\mathsf{kid}^\ast`$ passed Open on one request only.

**The plain form.** Corruption is static. A token is *clean* until $`\mathcal{A}`$ *declares* it hit. A declaration is allowed only while no clean token, this one included, has bound a request that lists it. Let $`k'`$ count the honest places at which a request lists a clean token. The request is *ripe* once each honest place lists a token that was made at this place under this key, $`k' \ge \nu_S`$ and all clean ones have bound it. So signers with declared tokens count as having approved, and with no declarations a request is ripe exactly when it is complete. $`\mathcal{A}`$ wins if the tests pass, fewer than $`m`$ requests on $`(\mathsf{kid}^\ast, \mu^\ast)`$ are ripe, and (F1) to (F4) hold under $`\mathsf{kid}^\ast`$. (F2) Each clean token binds one request. (F3) Each request that all honest signers bind has $`k' \ge \nu_S`$. (F4) Under some valid choice, each clean token of a ripe request has a binding step on a trunk.

**Theorem 5.** The bound of Flurry's Theorem A holds with the budget $`\varphi B`$, where $`\varphi = (\lvert D\rvert - f)/(\lvert D\rvert - T + 1)`$.<sup>proof</sup>

*Proof.* **Games 1 to 4.** The first stop of game 1 stays for Pair. For all other draws, stop instead at a call that holds an honest own key, which the last step of game 3 prices, now also under the labels of draws and invitations. Such a call names a place, or a key and a life, so it has one candidate once no oracle returns an invitation or account name that an earlier request or call named. Add this stop to game 2, with collisions of account names, and stop at equal invitations only for different inputs. Keep one table entry for each draw input.

Lemma 1 holds with "some version of $`i`$" for $`i`$. In Lemma 2, item 1 is (F1) for the target, item 2 is (F2) for clean tokens, and item 3 stands. Item 4 becomes: two values that one party sends under one mask come from one token, and differ by $`c\lambda_{i,S}`$ times the difference of two shares, which is known by Lemma 4 (b). Item 5 holds for clean tokens. If the openings of an Answer pass while a listed clean token has not bound the request, this token is bound elsewhere and its party never answers here.

**Game 5.** An honest voucher finished on $`\mathsf{stmt}^\ast`$, so by Lemma 1 (a) each honest maker opened an offer under $`\mathsf{kid}^\ast`$ and this sum. Guess the offer of (F1), and lose at an Open on a second request. **Games 6 and 7.** A token gets its real draw when it is declared, and its nonce is then known. Lemma 4 stands. In Lemma 5, if all honest signers answer, the request was ripe before the first response by (F3) and item 5, and $`\bar{\mathbf{r}}`$ sums the $`k'`$ clean nonces. A later response of the same party is the first plus a known value.

**Game 8** defers among the clean binders of each request. The rule on declarations fixes their number at the first of them. **Game 9** programs when a request turns ripe. On a request that cannot turn ripe, since $`k' \lt \nu_S`$ or an honest place lists no such token, some honest party never answers, so the game draws $`\bar{\mathbf{r}}`$ itself and sets no point.

**Game 10** calls $`\mathsf{Query}(k', c)`$ with the budget $`\varphi B`$ and loses at a refusal. Each of the $`k'`$ binders holds a payment of $`\lvert c(\zeta)\rvert^2/\nu_S^2`$ or more on its trunk, as in the second part of Lemma 3. So $`\lvert c(\zeta)\rvert^2/k'`$ is at most $`(\nu_S/k')^2 \le 1`$ times these payments, and Lemma S (b) bounds the sum by $`\varphi B`$ at the end, so at all times. No reduction searches for trunks. Before game 1, replace (F4) by what it gives outside the stops, the bound $`\varphi B`$ on this sum, which each reduction can test. **Games 11 and 12** stand, with ripe requests for complete ones. $`\blacksquare`$

Deferral needs the rule on declarations: having shown a uniform vector and holding no nonce, a binder that is not last cannot turn out to be last after all. Late hits lead to no attack that we know of.

**The gated form.** Take the game of [Theorem 2 on gated Flurry](adaptive-flurry.md#2-gated-flurry), with closed requests, and read $`C`$, $`f`$ and $`g`$ at the end. No declarations are needed. $`\mathcal{A}`$ wins if the tests pass, fewer than $`m`$ requests on $`(\mathsf{kid}^\ast, \mu^\ast)`$ are closed, and these hold under $`\mathsf{kid}^\ast`$: (F1) for a maker outside $`C`$; (G1) no two closed requests share a label; (G2) under some valid choice, each closed request has a binding step on a trunk at $`\kappa_S \ge 1`$ places outside $`C`$. (G1) holds if each label has a signer outside $`C`$ that binds at most one request on it, as a signer does whose life does not repeat and whose steps on this label lie on one chain. Put

```math
\psi = \max_S \frac{\nu_S^2 (\nu_D + g)}{\nu_D (\nu_S + g) \kappa_S} .
```

**Theorem 6.** The bound of that Theorem 2 (A) holds with the budget $`\psi B`$, as it is for static corruption and with a factor $`T`$ on the last term for adaptive corruption. At $`\kappa_S = \nu_S`$, that is with at most $`T - 1`$ signers in each session that are corrupt or bind off a trunk, $`\psi = 1`$. All chains but one of a state that is copied, also between sessions, lie off the trunk. With one signer on a trunk in each session $`\psi \le \nu_D`$, and $`S = D`$ meets this. The factor is met: 2.00 and 2.99 at 2 of 3 and 3 of 5 by the rule of the ledger, and 2.29 on parties at $`B = 2{,}000`$.<sup>[measured](../code/calc/security/randomness-flurry-ledgers.py)</sup> Then $`\log_2 K_9`$ is 52, 217, 432, 1,275 and 2,743 at the five sizes of Table 5, so the bound on rung 2 says nothing from 3 of 5 on (the last is read at width 1.04, below the $`\sigma \ge 2`$ of Lemma 5 (c) of Nilas's proof).<sup>[computed](../code/calc/security/resets-short-keys-budget.py)</sup> Without the factor $`T`$ the adaptive bound holds at $`\kappa_S = \nu_S`$ with the budget $`\lvert D\rvert B/\nu_D`$.<sup>proof</sup>

*Proof.* **Games 1 to 5** change as above, "two equal lives" is a stop only for different inputs, and (G2) is replaced by the bound on the sum. A fall of the maker of (F1), the end of its list's admissibility and a break of (G1) are losses, tested before a fall is answered. **Tokens.** A draw input holds the label, so tokens on different labels have independent nonces, also at hit signers. A label may now have several tokens of one party. **The gate.** A request fixes the token at each place, so all versions send one vector under its gates. By [Lemma Z](adaptive-tools.md#6-zero-sums-show-a-sum-and-nothing-else) an opening stays hidden until a request that lists it closes, on the slow path too. By (G1) each label opens at most one token of each standing party. So each party sends once under the cover, and its other tokens are drawn at its fall. Under the masks of a closed request a later response of a party is its first plus a known value, by item 4 above, so Lemma Z is given the first.

**Side branches.** After the closing the openings are known, and a copy may pass Answer on another request of the label. That request never closes, so its masks never close, and Lemma Z needs the value only at the fall of the sender, where nonce and share are handed out. Its challenge is the oracle's own. Before the closing no Answer passes the test of the own opening.

**Pool and core.** For static $`C`$ the core holds all $`k \ge \nu_S + g`$ honest nonces. For adaptive $`C`$ split the win by the final $`f`$, which takes at most $`T`$ values, and stop when more makers fall. Then at most $`f - \lvert S \cap C(\tau)\rvert`$ signers can still fall, and the core has $`\lvert S\rvert - f = \nu_S + g`$ nonces. **Game 10** calls $`\mathsf{Query}`$ with the size of the core. The $`\kappa_S`$ payments sum to $`\kappa_S\lvert c(\zeta)\rvert^2/\nu_S^2`$ or more, and Lemma S (b) with the final $`C`$ gives $`\psi B`$. At $`\kappa_S = \nu_S`$ the ratio is $`\frac{\nu_S}{\nu_S + g}\cdot\frac{\nu_D + g}{\nu_D} \le 1`$. With no split keep the printed core of $`\nu_S`$ nonces, and use $`\nu_D + g \le \lvert D\rvert`$. **Games 8, 9, 11 and 12** stand. $`\blacksquare`$

**Corollary 7 (counting parties).** Call a party *spoiled* from the first time at which one of its states under $`\mathsf{kid}^\ast`$ is copied or one of its lives repeats. In place of (F4), let each request that turns ripe list $`\nu_S`$ clean tokens of parties that are not spoiled at that time, let only tokens of spoiled parties be declared, and let each Take at an unspoiled party have at most $`T - 1`$ givers that are corrupt or spoiled at that time. Then Theorem 5 holds with the budget $`B`$.<sup>proof</sup>

*Proof.* Let $`X`$ hold the corrupt makers and the first spoiled ones, up to $`T - 1`$. Use Lemma S (b) with $`X`$ for $`C`$, and count only steps of parties that are not yet spoiled. If $`X`$ never fills, this is Lemma 3 for the set $`X`$. Else the supply is $`B`$. Before $`X`$ is full, all spoiled parties lie in it, and afterwards all its members are corrupt or spoiled. So (T1) holds throughout, own gifts are sound, and each ripe request has $`\nu_S`$ payers outside $`X`$. $`\square`$

A run with no corrupt party attains the factors: all makers sign, and each time $`T - 1`$ of them are resumed from snapshots on old tokens. In this run the ledgers all drain beside $`\nu_D`$ clean nonces. A model of the ledgers at one root put the result at 1.65 of $`\varphi = 1.67`$ at 3 of 5 and 2.77 of 2.78 at 17 of 25, and from 0.98 to 1.00 of 1 in the gated form; with the rule of the ledger at 128 roots the values were 1.66, 2.77 and 1.00. Rotations leave reused nonces visible. At 3 of 5, least squares on one polynomial in the model showed the error of 3 nonces ($`3.00 \pm 0.04`$), and with new ones the error of 5 ($`5.04 \pm 0.06`$); on parties with small budgets the variance corresponded to $`2.99 \pm 0.08`$ nonces in the plain form and to $`4.96 \pm 0.14`$ in the gated form, and at 7 of 10 to 4.1 and 10.2 respectively.<sup>[measured](../code/calc/security/resets-short-keys-budget.py), [and](../code/calc/security/randomness-flurry-ledgers.py)</sup>

**Table 5.** The plain form with nobody corrupt: the factor, the posterior width of the second part, and $`\log_2 K_9`$ (6.0 and 0.7 at $`\varphi = 1`$).<sup>[computed](../code/calc/security/resets-short-keys-budget.py)</sup>

| $`T`$ of $`\lvert D\rvert`$ | 2 of 3 | 3 of 5 | 7 of 10 | 17 of 25 | 67 of 100 |
|-|-|-|-|-|-|
| $`\varphi`$ | 1.50 | 1.67 | 2.50 | 2.78 | 2.94 |
| width; $`\log_2 K_9`$ | 4.92; 12 | 4.67; 22 | 3.82; 123 | 3.63; 173 | 3.53; 204 |

In view of these figures, Theorem 5 on rung 2 says little from 7 of 10 on unless ledgers start at $`B/\lvert D\rvert`$, a choice that shortens the key's life by $`\varphi`$. The split under Table 2 keeps the ledgers and moves to rung 3: in game 11, MLWE-G of widths $`(20.8, 3.3)`$ serves all five sizes, with a factor under $`1 + 2^{-14}`$ for $`K_9`$. It serves Theorem 6 too, at the budget $`\lvert D\rvert B/\nu_D`$ with these widths, and at $`\psi = \nu_D`$ up to 7 of 10 with $`(18.2, 2.8)`$.<sup>proof</sup> The gated form loses none of the budget at $`\kappa_S = \nu_S`$.

We take the traps that the general analysis describes in turn. Coins are never drawn over a fixed secret, and draws, invitations and account names carry labels. The peak test and the ledgers operate on public values. There is one disclosure, on the slow path; it waits for all of $`S`$ and shows no key. Leaving after Reveal does not stop a binder from protecting the session, as its masks never show. False tags from witnesses identify no cheater. A witness or a signer that falls later is bad from the start, given that its pair keys make tags for stored copies.

## 7. No rule without shared state does better

Take the model of [the bounds on copies](lower-bounds/copies.md), sections 1 and 2: processes share only the network and a clock, responses leave with no refusal after the challenge, and each carries a public weight as in its Theorem 5. $`Q`$ and $`\varepsilon`$ are its ceiling. Flurry refuses by a public test on the challenge, which [section 2 there](lower-bounds/copies.md) allows for counts and for sure weights, at a ceiling that grows by the inverse of the test's rate. We add one demand: at a time $`t_0`$ the attacker holds snapshots of a set $`\mathcal{E}`$ of honest processes, and may resume them as often as it likes. A process is *new* if it starts from a disk after $`t_0`$, and *old* if it runs at $`t_0`$ and lies outside $`\mathcal{E}`$.

**Theorem 8.** Let $`G_1, \dots, G_r`$ be disjoint sets of old processes. For each $`j`$ let a strategy serve only $`G_j`$, resumed snapshots, new processes and the attacker's own parties, and reach the weight $`\omega_j`$ on messages of its own, but for a chance $`\delta`$. If $`\sum_j \omega_j \ge Q`$, the merged attacker finds the key with chance at least $`1 - r\delta - \varepsilon`$.<sup>proof</sup> Two cases follow.

- (a) *A refill needs an old process.* If a strategy with no old process reaches a weight $`\omega \gt 0`$ with chance $`p`$, then $`M`$ worlds that run it, each on its own resumptions, find the key with chance at least $`p - Q/(M\omega) - \varepsilon`$, whatever $`f`$ is.
- (b) *A free handover needs a quorum.* Let $`f = T - 1`$. Let a process in $`\mathcal{E}`$ hand a fraction $`x`$ of $`Q`$ to a new one whenever any $`h`$ of $`n_w`$ named processes help, and let no helper lose anything by it. Let $`b \lt h`$ of the named ones be corrupt or in $`\mathcal{E}`$. Then the fraction counts $`r = \lfloor (n_w-b)/(h-b)\rfloor`$ times: the key survives only if $`rx`$ and the fractions that old processes give alone sum to less than 1.

*Proof.* Take the state at $`t_0`$ as the point $`\alpha`$, with one process for each resumption. World $`j`$ holds $`G_j`$, its own resumed snapshots and its own new processes. By Lemma 1 there each world has its lone distribution in the merged run, and Theorems 4 and 5 there give the bound. (a) is Theorem 4 (b) there, with the cut-off $`\omega`$. For (b) split the $`n_w - b`$ other named processes into $`r`$ groups of $`h - b`$. After its handover each world splits again, and each new process and each helper signs alone beside the coalition. $`\square`$

Snapshots may also be taken at different times, from processes that receive no input from $`t_0`$ until then: placing into $`\alpha`$ the coins that such a process draws while idle makes its resumptions share one first state. At $`f = T - 1`$ a process in $`\mathcal{E}`$ that can also sign is already a case of (a), so (b) goes beyond (a) only for one that can give and cannot sign. For smaller $`f`$ the same split leads to $`r`$ handovers, with the first claim weighing the sessions. The two plays of section 5 have the shape of case (a). With Flurry's test they fall under the first claim with sure weights, or, for counts at $`f = T - 1`$, under (a). Each rule must therefore make an old process pay or remember. If helpers pay, [grants are paid](lower-bounds/copies.md#the-theorems) by those outside the coalition; the rule on the largest gifts works this way.

If they remember, the factor is 1 only for $`2h \gt n_w + b`$, the quorum of variant B. The fractions in (b) are those of $`Q`$, and a ledger is a small one. At 3 of 5 least squares needs about 5,200 ledgers by a scaled estimate (the slow loss, below). So one factor $`r = 3`$ leaves this attacker far short of the key, and what it breaks is the budget on which Theorems 5 and 6 rest. The number $`r`$ coincides with the bound on multiple spending in quorum systems of [Bezerra and Kuznetsov, 2022](https://arxiv.org/abs/2205.14076) (Theorem 3.6), and an epoch that a quorum closes is bound by it too. A rule that is content with $`b + 1`$ tags lets a copied ledger count $`n_w - b`$ times, once with each snapshot and not with each resumption: at 3 of 5 and $`h = 2`$, with one corrupt witness, 3 ledgers became 9.<sup>[measured](../code/calc/security/randomness-flurry-gifts.py)</sup> Lemma S (a) shows that variant B stays within the factor $`r`$ at each $`h`$: through witnessed gifts, a copied account adds to the supply at most $`r - 1`$ times its funding. If $`r \gt 1`$, copying a funded account in turn multiplies the factors: for $`r = 2`$, three levels lead to 2, 4 and 8 ledgers.<sup>[measured](../code/calc/variants/resets_gifts_inputs.py)</sup> Monotone counters and logs that cannot be forked are not in the class (section 9).

**Table 6.** What the variants cost, with $`n_w = \lvert D\rvert - 1`$.<sup>[computed](../code/calc/security/resets-short-keys-budget.py)</sup> $`\beta = T - 2`$ serves where the copied giver is one of $`T - 1`$ bad parties, and $`\beta = T - 1`$ where it comes on top of them.

| $`T`$ of $`\lvert D\rvert`$ | 2 of 3 | 3 of 5 | 7 of 10 | 17 of 25 | 67 of 100 |
|-|-|-|-|-|-|
| A: share of each ledger left after one planned restart | 0.67 | 0.75 | 0.80 | 0.90 | 0.97 |
| A: after all makers restart in turn | 0.30 | 0.24 | 0.11 | 0.07 | 0.06 |
| A: after all makers hand over at once, each in $`\lvert D\rvert`$ equal gifts | 0.67 | 0.60 | 0.40 | 0.36 | 0.34 |
| B, $`\beta = T - 2`$: $`h`$; witnesses that may be gone | 2; 0 | 3; 1 | 8; 1 | 20; 4 | 83; 16 |
| B, $`\beta = T - 1`$: the same | 2; 0 | 4; 0 | 8; 1 | 21; 3 | 83; 16 |
| B with $`h = T - 1`$ at $`b = T - 2`$: $`r`$; witnesses gone | 2; 1 | 3; 2 | 4; 3 | 9; 8 | 34; 33 |

Variant A adds no bytes, and under it a planned restart costs about as much as a crash: each of the others gives $`1/(\nu_D + 1)`$ of its ledger, and the old ledger counts among the dropped gifts.

Variant B does not alter signing. A witnessed gift runs one round longer: each witness that is asked is sent 146 bytes and answers with 32, the giver's inbound traffic grows by 8 bytes plus 33 for each tag, and the taker's grows by $`1 + 65n_w`$. The figures are tallied from the fields in the steps of variant B, where an index occupies 1 byte, an amount 8, a tag 32 and a name 64. Among 25 parties with threshold 17, the total is 5.8 kB if only $`h = 20`$ witnesses are asked and 6.6 kB if all 24 are. Under B2 a refill after a crash takes $`T`$ or more witnessed gifts, and only the taker's part comes once. It adds 73 kB with 17 givers and 103 kB with 24 at $`h = 20`$, 77 and 108 kB at $`h = 21`$, and 1.7 MB at 67 of 100 with 99 givers at $`h = 83`$.<sup>[computed](../code/calc/terms/serac_robust.py)</sup> A witness dies with its process. Any key state may be named as a witness, so in variant B a host erases no state for budget. An account renews its list by making an own gift to a new state in the same process, and the old state lives on as a witness. After a planned restart of one maker, every other maker is down one witness. Sometimes another lost witness cannot be tolerated, as in a group of five with threshold 3 and $`\beta = T - 1`$. There the other makers' accounts preserve their witnessed gifts only by renewing their lists while the old process is still running. A renewal cannot proceed without a ledger and $`h`$ live witnesses. Each renewal spends an Enter and a witnessed gift. The spread of its ledger is lost, as in every handover, and the process is left holding a new state that the caps on states and marks must leave room for. The renewal also puts all of the ledger at risk on these tags. If one witness is false or silent, the coordinator's copy is emptied, and when all others renew, no session starts. In a group of five with threshold 3 and $`h = 4`$, after a planned restart, renewals let all five handovers through, and without them one of the five gets through. Renewals with one false witness leave the honest coordinator's copies empty, and for that reason it starts no session of three honest parties. Without a renewal, the same parties sign.<sup>[measured](../code/calc/variants/resets_gifts_inputs.py)</sup> We do not supply a sequence of renewals, Takes and planned ends that avoids both stalls. If all makers restart, Enter goes first at every one of them, and the handover is made while the old processes are still running. If a mark rises and no gift goes with it, the giver forfeits the gap, much as the reserve of a dropped session is forfeited. Without the witness that went down with the crashed taker, no refill succeeds under form B2 with 2 of 3, or with 3 of 5 and $`\beta = T - 1`$. With 3 of 5, $`h = 4`$ lets no gift out of four through, and $`h = 3`$ lets all four through.<sup>[measured](../code/calc/variants/resets_gifts_inputs.py)</sup>

The table below reports the ledgers that new processes obtained over 20 resumptions of each snapshot, on the reference code at 3 of 5 with $`n_w = 4`$.<sup>[measured](../code/calc/security/randomness-flurry-gifts.py)</sup>

| Play | Printed | A | B1, $`h = 3`$ | B1, $`h = 2`$ | B2, $`h = 4`$ | B2, $`h = 3`$ |
|-|-|-|-|-|-|-|
| two corrupt givers and a snapshot refill party 2 (1 with no copy) | 20 | 20 | 20 | 20 | 1 | 2 |
| nobody corrupt, three snapshots in turn, own gifts (3 with no copy, 0 under A) | 60 | 0 | 3 | 6 | 3 | 3 |
| the same with one corrupt witness | 60 | 0 | 3 | 9 | 3 | 3 |
| control: the witnesses are resumed from snapshots too | 60 | 0 | 60 | 60 | 60 | 60 |
| new processes are offered as witnesses | 60 | 0 | 0 | 0 | 0 | 0 |
| nobody corrupt, three snapshots in turn, each gives to the same 20 waiting states of parties 4 and 5 (1 with no copy) | 20 | 20 | 20 | 20 | 1 | 1 |

In the first three rows, gifts that need witnesses have counts $`r`$ times those with no copy, for the $`r`$ of Lemma S (a) at $`b`$ = 2, 0 and 1. The gifts of row 1 go to another party and need none under B1. If witnesses are not named ahead of time, new processes become witnesses and B1 comes to 60. Three more results put a size on the slow loss and show what dropped conditions give away. Models give the first two and the reference code the third.<sup>[measured](../code/calc/security/resets-short-keys-budget.py), [and](../code/calc/security/resets-short-keys-branches.py)</sup>

- *The slow loss.* On one polynomial of $`\mathbf{s}_2`$ beside two corrupt signers, least squares found 11 to 21 of 256 coefficients at full width after the whole budget (three ledgers, 96% used). With the noise divided by 8 and the budget by 64, it found 255 or 256 after 8,000 ledgers. Scaled by a rule that holds at four scales, this error takes 29 million sessions or 5,200 ledgers at full width. On the reference code such a session shows $`c\mathbf{s}_2`$ under the second part of one nonce and the rounding.
- *The budget.* In a model of the ledgers at one root, with no messages, random schedules of 20,000 steps of copies, restarts, gifts and sessions ran at $`f = 0`$, $`T - 2`$ and $`T - 1`$ against their bound, $`\varphi B`$ in the plain form and $`B`$ in the gated form. Without (T1), (T2), the witnesses' marks or one sound signer they reached 18 to 35 times it in the plain form and 13 to 35 times it in the gated form, figures that grow with the number of steps. Without the place of the trunk they reached 1.2 to 1.5 times it in the plain form, and 0.96, 1.18 and 1.45 times it in the gated form. Under all premises they reached at most 0.99 of it.<sup>[measured](../code/calc/security/resets-short-keys-budget.py)</sup>
- *Side branches.* In sessions, a copy's second response showed the share in 5 of 5 in the plain form with the request left out of the masks. In the gated form it did so in 5 of 5 with the request and $`\tilde{c}`$ both left out, and in 0 of 5 with $`\tilde{c}`$ kept, since the copy then answers the old challenge for a larger set, which a gated nonce refuses. Under the rule it did so in 0 of 5. On a repeated seed the gated form drew a new nonce on another label (5 of 5) and the same one on the same label, and the plain form drew the same one.

The table below shows what follows at 3 of 5 when one rule of Table B is dropped, or both rules of a pair in brackets. *More* means more ledger than the premises allow (for the least size, more than $`r = 2`$ at $`\beta + 1`$ bad witnesses; for the count, more than one ledger with all witnesses set back; for the values at Enter, more than the values of the new processes allow; for the own place, more than one ledger at $`\beta = T - 2`$ with the giver copied and one witness corrupt; for places outside $`D`$, more than $`f = 0`$ corrupt makers allow; in the plays on the count, the giver's host keeps no count). [A toy](../code/calc/variants/resets_gifts_inputs.py) on the reference code plays 64 attacks at 3 of 5, with snapshots resumed four times or twice; each fails under all rules and works with the rule of its row dropped, or both rules of a pair. It replaces G by SHAKE256, draws pair keys at random, keeps counts in an ideal store and wraps numbers at 64 bits, which the plays on ranges need.<sup>[measured](../code/calc/variants/resets_gifts_inputs.py)</sup> For eight rules of Table B, each dropped alone, no play was found, and they rest on the argument: $`j \in D`$, $`j \ne w`$, $`\mathsf{amt} \ge 1`$ and the raise of the count as the last act at Witness, $`\mathsf{kid}`$ and $`i`$ in the tag of a witness, and at Take no own place and rising places in `W`.<sup>sketch</sup>

| Step | Rule that is dropped | What follows |
|-|-|-|
| list, Open, Enter, Finish | the rule in `lid`; the values at Open, where one application asks for less; those at Enter, where new processes ask for more than the terms hold; (both, on common values); `W` formed at Finish | more; with no rule in `lid` a verifier for B2 also takes a key made under A |
| Witness | finished or entered; ($`j \ne w`$, no own place at Take); the range of $`a`$, or of `amt`; $`a`$ reaches the mark; the mark rises, names no taker, is never dropped; the count; its raise before the tag leaves; (its raise last, the request whole in memory first); `life`, `acct`, $`a`$, `amt`, `to` or both places in the tag | more; for the count and its raise, 4 ledgers against 1 in each play |
| | requester; approval; the mark names the account; the cap | a stall each, for the approval a lasting one from the state's own requester with no approval; for the cap, 16 marks against a cap of 8<sup>[measured](../code/calc/variants/resets_gifts_inputs.py)</sup> |
| Give | the rule asks for witnesses; $`h`$ formed; $`h`$ true tags; rising entries; lives from `W`; the ledger covers the gap; the gap is charged; a refusal changes nothing | more |
| | $`\mathsf{given} \le a`$; the range of $`a`$, on the tags of $`h`$ corrupt witnesses; (the range of $`a`$ at Witness, at Give) | more, with no copy |
| | `given` is raised | a stall |
| Take | least size; places within $`D`$; gifts name the account; `W` in the account; line 3 of A; marks stay | more |
| | `inv` in the account; one Take | more, with no copy |
| erasure, coordinator | none for budget; live states; `W` filled up; `W` repeated; the highest end; `amt` leaves the gap; all tags go on; its copy falls by the gap; no gift to a short list | a stall; for `W` repeated and for the last, a lost ledger |
| | a refused Give names nobody | an honest giver is named |

Under all rules, the attacks beyond the premises behave as in the table above of ledgers from 20 resumptions of each snapshot. At 3 of 5 under B2 at $`h = 3`$, snapshots of one, two and three witnesses and then of the giver fund 1 ledger, 2 ledgers and one ledger for each resumption, 4 at four resumptions. The test at Enter only keeps processes with higher values off a key that was made at lower ones: on a key with $`\beta = 0`$ and a least size of 1, beside one corrupt witness, each resumption of a snapshot funds a ledger at states that entered in an old process, under all rules, 4 ledgers from four resumptions against 0 at states that entered in new ones.<sup>[measured](../code/calc/variants/resets_gifts_inputs.py)</sup> These attacks are judged by ledgers.

Where copies are concerned, the gated form does without declarations and loses no budget so long as $`\nu_S`$ signers of each session bind on a trunk. For gifts, variant A changes the least, and B1 makes sense for deployments with frequent planned restarts. Both are defeated by $`T - f`$ successive snapshots (B1 when $`\lvert D\rvert \gt T`$), which B2 withstands at $`\beta = T - 1`$. At $`f = T - 1`$ no variant helps against a snapshot with a ledger: it signs with the corrupt parties as many times as it is resumed (Theorem 8 (a)). With B2 at $`h = 4`$ and two corrupt parties, four resumptions of a state holding the reserve of one session led to 4 signatures; with no copy the count was 1.<sup>[measured](../code/calc/variants/resets_gifts_inputs.py)</sup> The only help B2 gives there is against a snapshot that can give and cannot sign.

## 8. What is open

- Late hits in the plain form of Flurry, and the variant of Nilas without its seal beside a good signer in each session.
- Versions of Theorem B for Theorems 4, 5 and 6, which do not use the host's count. For Nilas as specified, Theorem B holds under the count.<sup>[proof](short-keys-count.md#2-theorems)</sup>
- State reset, cloning and supplied bytes in Pair and Join.
- Good signers and witnesses that fall after the key has ended, under pair keys that are erased.
- Faults and unequal builds, which fall under [containment](../security/randomness.md#3-model) alone.
- For forms other than [Nilas as specified](short-keys-count.md#2-theorems), a theorem for the host's count of section 9.

## 9. The host's count

Section 7 sets aside a store that no copy reaches. The specifications of [Nilas](../specs/nilas.md#7-what-an-implementation-must-ensure) and [Flurry](../specs/flurry.md#8-what-each-check-protects) call for one at a host that cannot rule out a return to an older state. It holds a count for each run; no crate implements it. The only design with a theorem under the count is Nilas as specified ([proof](short-keys-count.md#2-theorems)), and for the other designs what follows is a sketch. Here a state of Flurry, from its Offer or Enter on, also counts as a *run*. Versions are those of section 2, but now a copy may be taken at any moment, including inside a step, and it is not read. A *call* is a request from the host to the store to make, raise, compare or close a count, and it *passes* once the host has taken the store's yes.

**Table C.** The [inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets) of a host that keeps the count, and of its store. All other inputs are as the base. A call of a step that is refused or gets no answer ends the run, and a refused one ends Flurry's whole process, which serves one list. The host then wipes the reply that it held back, and acts as at any refusal of its design. A refusal at the store changes nothing. A restart of the host ends all runs, and the store keeps their counts.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| set-up | the store | trusted | one for all processes, machines, lists and domains of a party; no copy, backup, restore or new start sets it back |
| | the link to it | trusted | inside one machine, where nobody else sees a call, calls or repeats an answer, or under a key of both ends, of 32 fresh bytes, drawn apart from the source of seeds and stored at both ends with a check value that each load tests, as Flurry's pair keys are, with a label each for digest, call and answer; this key serves one list and lies outside the memory of runs, and a read or a write of it counts as a return of the store for this list, in Nilas as a Leak of all runs of the party on this list, past and future ([premise C1](short-keys-count.md#1-model)) |
| | the clock of the store | trusted | for progress only; it reads each list's dates in the unit of that list, which is set with the key; a clock that runs ahead ends the list for good |
| start of the store | counts, marks, keys of links | trusted | from one store with a check value, which each load tests; a list gets its key once, in one store, and never again; a store that fails the test or starts empty holds no old key and serves no `lid` of an earlier store, so the party goes on with new lists only |
| a step of Table D | request, and the words of the application | as the base | both are whole in memory before the first test of the step, and step and digest read these bytes |
| | name, `lid`, last date | formed | from the draw of the run as Table D says, never from a request or a name of the transport; from the list of the run; in Nilas, Offer refuses before its call a name that the host holds, and the host drops a name only in the act that erases all that is filed under its run (nonces, bound nonces, approvals) |
| | count in memory | formed | a field of the run, of 8 bytes; 0 at make, raised on a pass, never read from the store |
| | digest | formed | 64 bytes, a tag under the key of the link (inside one machine a hash serves) on the kind of call, step, name, count, whole request, all that the application gave the step (terms, context, message) and, for a last call, the reply; each part follows its length in 8 bytes, and `mu` may stand for context and message |
| | order | formed | a last call follows all draws, once the run has kept what the step keeps and the reply is whole in memory; until a call passes, the run serves no other step, a riding one neither, and the reply enters no cache and does not leave; a request that comes meanwhile waits, or is dropped with no step run |
| each call, at the store | caller | tested | a host of this party for the `lid` of the call, by a tag of 32 bytes or more on kind, name, count, `lid`, date and digest, at fixed lengths; a call whose tag fails gets no answer; the answer goes under the same key |
| | digest | free | the answer repeats it |
| make | name, last date | free | refused if the name has a count or `lid` has a mark; else 0 is filed under the name, with `lid` and date |
| raise, compare | name | picked | it has a count, filed with the `lid` of the call |
| | count | tested | equal to the stored one, and below $`2^{64} - 1`$; a raise then files the count plus 1, and a compare writes nothing |
| close | name, last date | free | refused if the name is filed with another `lid`; else the count becomes $`2^{64} - 1`$, whatever it was; a name with no count is filed at this value, with `lid` and date, unless `lid` has a mark |
| each call | answer | formed | test and durable write are one act among all callers and the drop, and the answer follows it; the store keeps no record of calls, so it answers a compare or a close as often as it comes, and a second make or raise fails its test |
| answer, at the host | yes or no | tested | from the store, by a tag of 32 bytes or more on digest and verdict, compared in constant time; the digest is that of the call that waits; any other answer is dropped, and each false answer is one guess; after a timeout the host does not ask again, but for a close |
| end of a run by host or application | none | formed | a close, where the end must outlast a return: the host erases the run but for name, count, `lid` and last date, asks until the store says yes, and only then reports the end; its digest is formed as above, with no request, words or reply |
| drop the counts of a list, by the store alone | none | formed | once its clock has passed their last date; a lasting mark on `lid` is always written first; no other act lowers or removes a count or a mark |
| coordinator | a refusal | as the base | it names nobody |

Three rules of Table C close attacks that [a second toy](../code/calc/variants/host_count_rules.py) plays. Without the test at Offer, or where a name is dropped before all that is filed under its run, a seed that repeats and a repeated yes give two runs with one `lid`, index and `kid` in one memory, side by side or in turn, and a host that files nonces by these shows the share. Without silence at a failed tag, one false call to all stores collects their tags on one string, and a search meets all keys of links at once. With no test of the caller, a stranger makes a new name on the digest that waits and passes the yes on, which shows the share in 20 of 20 plays, against 0 under the rule.<sup>[measured](../code/calc/variants/host_count_rules.py)</sup>

**Table D.** The calls of each step. A step of a riding pair calls for itself, in the printed order. Variants and other designs add the names and steps that their tables name. A name there may hash a request if all draws of the run hash it too, an end is a close, and a step with several counts calls for each in turn, on the whole request, with all its runs held until the last call passes.

| Design | Name | Make, last | Raise, last | Before the tests | No call |
|-|-|-|-|-|-|
| Nilas | the digest of the offer | Offer | Open, Reveal | | Finish, Commit, Answer |
| Flurry | `life`, which is the digest of the offer from Offer on | Offer, Enter | Open, Finish, Reveal of either form, Give | | Commit, Answer, Take, the slow path |

For Nilas as specified, the forgery theorems hold under the count with EUF⁺ and small added terms, at their budgets and factors, assuming the premises [C1 to C4](short-keys-count.md#1-model). Within them, a run that is reset or cloned after the set-up, and not read, does not count as a hit.<sup>[proof](short-keys-count.md#2-theorems)</sup> The proof hinges on one line of calls ([Lemma 2 there](short-keys-count.md#3-the-count)): the store says yes to one make, and to one raise from each value, and a yes passes only on its digest. This lines up the steps of a name that make or raise in one sequence. For the other designs the proofs class a reset run as hit or corrupt, and Flurry has no theorem under the count.

For Flurry the same line of calls gives a sketch. Each version that passes a call holds the same request, the same words of the application and the same reply, and versions that differ by steps with no call can pass it on a repeated yes. Take a version that passes the last call of a name. Its chain has passed all calls, took each nonce that was revealed, paid each reserve and gift, and holds at most one Take. The steps with no call show little. A Commit is padded until a Reveal, and `made` rises along this chain, so no nonce is revealed twice. An Answer is a function of the bound nonce, and the chain holds only the refunds of its own Answers. A second Take lies between two calls, and gives each chain only a first Take.<sup>sketch</sup>

The free fields at the store come from a host of the party for this list, and a call that is held back or repeated raises a count at most once.<sup>[proof](short-keys-count.md#3-the-count), for Nilas</sup>

These are the limits of the count. $`U`$ counts all makes, and the caps on Commits hold only chain by chain, because rates, caps, names of requests and approvals that no step of Table D has spent return with memory. After each return, a refusal that reads a secret before a call (a tag at Finish, a wrap, a link, a tag of the slow path) can be retried, each retry guessing 32 bytes or more. In Nilas and Flurry a return repeats Answer, and on a source that returns it repeats Commit and, in Nilas, Finish as well, so faults pile up there. On a link under a key, the carrier of the calls can replay a yes. At a call before the tests, on the same request and words, it passes for any reply. At a last call it passes if and only if a step formed again on them gives the same reply. Each return therefore tests one fault, and faults add up at raising steps too, unless the digest also includes bytes that no return repeats. In the toy's model of mixed lots below, Answer makes its call first and the digest of that call includes no reply. There a return to any state after Reveal repeats Answer: nine faulty replies on one yes gave the share.<sup>[measured](../code/calc/variants/host_count_inputs.py)</sup> A close cuts off later calls and nothing more. A copy can spend any approval given before it, a yes that was held back still passes, and steps that make no call still run. A response or a vouch may therefore leave after the end is reported. In Flurry, a close ends a life and Enter starts another. A crash raises nothing, so an old version of its runs can carry on. The count leaves out Pair, Join and the record of approvals for Approve. The carrier of the calls can end any run by withholding one answer, and Flurry's process by repeating one call. The toy described below acts out these limits under all rules: faults at repeated Answers deliver the share in Nilas, Flurry and mixed lots, and faults at repeated Commits deliver it in Nilas on a source that returns; a false tag at Finish in Flurry is retried in 20 of 20 plays; a vouch leaves after the end is reported; a copy spends an approval while the close waits; Enter starts a new life; an old version signs after a crash; holding one answer ends a run, and repeating one call ends Flurry's process.<sup>[measured](../code/calc/variants/host_count_inputs.py)</sup> Wraps, links, the slow path and faults in vouches are backed by the argument.

[A toy](../code/calc/variants/host_count_inputs.py) with vectors of nine values, challenges ten bits long, counts four bits long, and ideal hashes and signatures plays out the attacks of Table 7. Each attack fails under all rules and works when the rule of its row is dropped. Beside Nilas and Flurry it models [mixed lots](../ideas/test-skipped/mixed-lots.md) and [Nilas on groups](../ideas/test-skipped/nilas-groups.md). In mixed lots Offer makes the count, Open, Deal and Reveal raise it last, and Answer raises it before the test of its tag. On groups Invite makes it, Share, Open, Commit, Reveal and Answer raise it last, and Answer also compares it before its tests. The plays on the reply in the digest and on the key of the digest, and the play that gives a key through the cache, run on these two models. The coordinator cannot read a snapshot. It is accompanied by one corrupt party except in the stalls, and in two plays by a host of another list. The plays on make run on a source that returns with memory, and those on a new count at Finish or at Take on a fresh source. A host starts no step after the last date of its list, so plays beyond that date either hold a call back across it or use a host clock that returns with memory or trails the store's clock. A fault zeroes one value chosen by the adversary. The play on the check value loads zeros in place of key and check value, and afterwards returns the host to its state before this load. The play on a new count at Finish keeps the raise, goes back to the moment at which it waits, and repeats its yes. With all rules in force, faults and a repeated yes show the places of zeros in a piece on groups, and a held yes passes after a close.<sup>[measured](../code/calc/variants/host_count_inputs.py)</sup>

**Table 7.** What follows when a rule is dropped. *More* means more sessions than one ledger pays, and *late* a forgery toward a verifier that replays a past date.

| Step | Rule that is dropped | What follows |
|-|-|-|
| set-up | no return reaches the store; one store for all machines; a key for each list; its check value | share; forgery; share; share |
| | no empty start under an old key, or under a new key for an old list | forgery |
| host | name formed; count formed; words read once | forgery; share; share |
| | name, count (where no cache holds a Give), request, words or lengths in the digest; the reply; the key | share; key (the toy uses 300 returns at each honest maker, on lots as wide as its largest challenge; at the three rows of mixed lots with more than $`T`$ makers least squares needs about $`2^{19.5}`$, $`2^{20.1}`$ and $`2^{21.0}`$ returns<sup>[estimated](../code/calc/variants/host_count_inputs.py)</sup>), share under faults; share under faults |
| | the call comes last; no other step while it waits; no cache before the pass; no offer before its make | share; share, forgery; share, key; share |
| store | caller; the list of the name; make refuses a name; make tests the mark; a missing count | stall, share; stall; forgery, more; late, more; late; with no test of the mark or of a missing count, also a forgery at the present date where hosts and verifier lag behind the clock of the store |
| | equal counts; no wrap; one act; the write before the answer | share; for no wrap, only on the toy's counts of four bits, since counts of 8 bytes take $`2^{64}`$ raises |
| answer | authentic; on this digest; a refusal ends the run; so does a timeout | share |
| end | a close, also on a name with no count, and the report after the yes; from any count | an ended run reveals anew and signs; the end is never reported |
| drop | the last date; a mark; the mark first | stall; late, and a forgery where the verifier's clock lags; late (4 of 4 and 3 of 3, on a held make with true clocks at the hosts and on clocks that return or lag; 0 under all rules)<sup>[measured](../code/calc/variants/host_count_inputs.py)</sup> |
| Nilas | Open; Reveal, with a raise at Answer in its place | forgery; forgery from one answer on each nonce, on one nonce and on a sum of three, by a search over challenges of ten bits ([the cost at full size](../security/randomness-local.md#one-answer-can-be-enough)) |
| Flurry | Open; Reveal; Enter, Give, no new count at Finish or at Take | forgery; share; more |
