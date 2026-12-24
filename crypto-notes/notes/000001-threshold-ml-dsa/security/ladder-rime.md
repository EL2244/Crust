# Security of Rime

*Part of [the ladder](ladder.md), whose Sections 1 and 2 explain the rungs and how to read a bound.*

The sections below go through the forms of Rime one after another, with their assumptions, the losses in their bounds and the part that Lean checks.

Two words carry a fixed sense on this page. A party *falls* when it is adaptively corrupted, and the *host* of a party is the machine or program, with its store and all processes on that store, that runs it.

## 6. Designs with a programmed hash and keys that are sums of local pieces

Both SHAKE256 and SHAKE128 are modelled as random oracles. The reduction embeds $`\mathbf{A}`$ in ExpandA and programs $`H`$ at challenge inputs. A proof that ends at M65 and ST65 has an alternative endpoint, key-only forgery of stock ML-DSA-65, with one more use of M65 in place of ST65 ([proof](../proofs/sums.md)).

### Rime

[Theorems 1 and 2](../proofs/rime.md#4-the-theorems) contain the bounds, stated for $`2^{64}`$ sessions per key, whether signed or not. Counting these sessions is the callers' task, and the protocol keeps no count of them. The factor 1.51 below, which 4.1 includes, has an exponent linear in this count. At the theorems' Rényi order of 4,096 its 0.6 bit becomes at most 2.4 bits at $`2^{66}`$ sessions and 9.4 at $`2^{68}`$.<sup>[computed](../code/calc/terms/relay_delivery.py)</sup> Within the scope of the theorems are three notions of unforgeability:

- weak, in which no honest party approved the message;
- released;
- strong.

Runs of key generation are counted by the host from their second round onward, and the paper proof takes that count as its bound on $`G`$. The host also [caps the starts of runs](../specs/rime.md#10-what-the-caller-must-ensure), by a second count that it raises before a run draws and never lowers. Where no run is copied, the caps on starts bound $`Q_{\rm run}`$, and $`G`$ in Lean, where a run counts from its start. No step enforces either count. Neither the protocol nor the host counts offers or commitments, so their numbers are premises.

| Assumption | Role | Rung | Uses | Power |
|-|-|-|-|-|
| M65 (the hidden piece is a stock key) | core | 2 | $`1.51\ G`$ | 0.9996 |
| ST65 | core | 2 | $`1.51\ G`$ (weak), $`4.1\ G`$ (released) | 0.9996 |
| MS65, strong form | core | 2 | $`G`$ | none |
| ML-DSA-87, EUF-CMA, hedged | machinery | 1 | $`N - f`$ | none |
| ML-KEM-1024, IND-CCA, keys for one of $`Q_{\rm run}`$ runs of key generation | machinery | 1 | $`Q_{\rm run}(N - 1)`$ | none |
| KMACXOF256 as a PRF | machinery | 1 | $`G (\binom{N-f+1}{2} + 1)`$ | none |

#### Lean and further terms

For the weak and released notions, Lean proves the same core terms. The Lean statement is in closed form and static, with the hashes inside ML-DSA-87 and ML-KEM held apart from the oracles. The terms are stated for a party named in advance, and for an arbitrary party they are multiplied by $`N - f`$. In Lean the strong notion is handled only inside an inner game.

The remainder of the bound in Lean is $`2^{-77}`$ for one party, or $`2^{-74}`$ when summed over the honest parties, at $`2^{24}`$ runs with fewer than $`2^{52.7}`$ uses of IND-CCA. In the proof on paper the corresponding values are $`2^{-101}`$ and $`2^{26}`$ uses. Lean's figures take the chance that signing with ML-DSA-87 aborts as zero, and Lean does not bound that chance.

One theorem gives the bound as a whole in numbers, under adaptive corruption and against classical adversaries with $`2^{128}`$ hash calls and $`2^{93}`$ moves. It takes these counts of runs, a row with stock pieces or with $`T \lt N`$, and a chance of at most $`2^{-240}`$ for that abort. The bound is then at most $`2^{-70} + 2^{31}x^e + 2^{33}y^e + 2^{59}a`$, where $`x`$, $`y`$ and $`a`$ bound the advantages against MLWE, ST65 and the other primitives, and $`e`$ is the power 0.9996 ([Lean](../lean/Rime/AdaptiveNumbers/Main.lean "Rime.AdaptiveNumbers.Main.unforgeable")). A forger that fixes a challenge and hashes until it comes out wins with chance $`2^{-98.4}`$ at this many calls,<sup>[computed](../code/calc/terms/search_floors.py)</sup> so $`y`$ cannot be taken smaller. Take $`a = 2^{-116}`$, the floor that [advice sets for the PRF](../proofs/counted-reductions.md#limits). At $`x = y = 2^{-97}`$ the bound is under $`2^{-56}`$. If advantage is work over [the price in core-SVP](margins.md#five-cost-models), solvers that make $`2^{134}`$ calls have $`x`$ and $`y`$ up to $`2^{-47}`$ and the same $`a`$ (estimated), and the bound is under $`2^{-13}`$.

With ML-DSA-87 read as code on the oracles with bounded loops, the bounds in Lean are exact, and these figures form no part of them.

$`e^{0.01}`$ and the power $`1 - 2^{-14}`$ are due to the samplers and are already counted above. Adaptive corruption puts a factor $`\binom{N}{T-1}`$ on the bound. In the released and strong notions the factor is instead the sum over all sets of fewer than $`T`$ parties.

#### Quantum queries

Against quantum queries, Lean's bound is not in closed form, and no proof shows that its solvers reach every term. [A paper proof](../proofs/rime-quantum.md#2-the-theorems) has a bound under a single root. The core terms take the classical factors, and KMAC and SHA3 are modelled as [fixed functions](../proofs/rime-carried.md#1-shared-oracles).

Under bound sessions, the same factors on the lattice terms stand, with larger terms for ML-KEM and the PRF, [when state is copied](../proofs/resets-lift-rime.md#2-the-theorems), on three conditions:

- a session always includes an honest signer that binds once and is never corrupted, then or later;
- of the runs of key generation behind a key, one is never copied and never fed chosen or repeated bytes;
- that run takes place at a party that is never corrupted.

[Cloned or repeated](../proofs/resets-rime.md#5-keys-from-seeds) runs of key generation put $`Q_{\rm run}`$ where $`G`$ was, or $`(N - f)G`$ if hosts keep [a count that holds under copies](../proofs/rime.md#the-count-of-runs), and one ML-KEM key may face up to $`Q_{\rm run}`$ challenges. The condition is a run, at a party that is never corrupted, that is neither cloned nor repeated. If bound sessions are off and $`f \gt N - T`$, only the $`T - f`$ honest parties with the lowest indices qualify as that party. To these conditions add the premises of repair, which must hold on all keys of the description.

All figures above, classical and quantum, are for up to five parties. The proof reaches further, to the larger rows that meet its conditions, all with accept bits first, at a factor of up to 1.56 and outside Lean.

Rime with accept bits first and Rime on a ramp have [quantum bounds](../proofs/rime-quantum.md#2-the-theorems) in the paper. Of the forms with earned responses, the first has a quantum bound and the others have none, and [that bound is a separate one](../proofs/rime-earned-properties.md#7-quantum-queries). For earned responses under quantum queries, [a guess of the corrupt set adds adaptive corruption](../proofs/rime-earned-together.md#2-the-theorems), across all kinds of key and all winning conditions. The same goes for a setting with a guard, or with bound sessions, whose one honest signer per list must stay uncorrupted to the end, but not for one with deposits or several descriptions.

Bounds against quantum queries under state reset and cloning are proved for these:

- [parameter sets 1 to 8, 11 and 12](../proofs/resets-rime.md#6-cloned-runs-and-quantum-queries);
- Rime on a ramp;
- [group estimates](../proofs/rime-wider-groups.md#6-quantum-queries-adaptive-corruption-and-cloned-state);
- [earned responses](../proofs/rime-earned-together.md#2-the-theorems);
- the forms that the file on quantum bounds names.

#### Faults in Rime with earned responses

Faults are beyond the theorem for the form with earned responses, and that form should be used in the way its [specification](../specs/rime-earned.md#10-what-the-caller-must-ensure) requires. Its guards catch many faults, and the ones below do harm despite them:

- During a run of key generation, a fault can weaken the key check or skip it, expose a piece, or leave the key with $`T - 1`$ cheaters ([attack run](../code/experiments/attacks-earned/variants/earned-faults-in-runs.out)).
- In a session, a fault can expose a word of the share or leave a response unmasked. With one draw skipped at Commit, the share appears in one response after one struck Commit. On a fixed set of three, one such fault at each party reveals the key, even with no cheater taking part. With pieces and groups, forgery is open to $`T - 1`$ cheaters ([attack run](../code/experiments/attacks-earned/variants/earned-faults-in-sessions.out)).
- A faulted credit can have responses released uncharged. In one run, 8 openings that earn 6 responses produced 17 ([attack run](../code/experiments/attacks-earned/variants/earned-faults-in-sessions.out)).
- A fault in a deal can put the key within anyone's reach. After a zero key has been dealt, forgery is possible without any signed message ([attack run](../code/experiments/attacks-earned/variants/earned-faults-on-groups.out)).

#### Forms

Classical queries are the setting of the table below.

| Form | Corrupt | Core | Machinery | $`H`$ | What the bound pays | Evidence |
|-|-|-|-|-|-|-|
| [Rime with accept bits first](../proofs/rime.md#4-the-theorems) | $`T - 1`$; up to 5 parties, some groups up to 8 | 2: M65, ST65; MS65 in the strong form | 1: ML-DSA-87, ML-KEM-1024, KMAC | programmed | Rime's bound, with $`KT`$ more hash queries per commitment for $`K`$ attempts per session, and a weaker second notion, in which set accept bits count as the release (played on this form: [copies and repeats](../code/calc/security/randomness-rime-accept-bits.py), [the rules of Respond and spoilers](../code/calc/security/attacks-rime-accept-bits.py), [chosen sums](../code/calc/security/attacks-rime-accept-bits-sums.py) and [labels](../code/calc/security/attacks-rime-accept-bits-labels.py)); [counted by responses](../proofs/rime-answered.md#1-wins-and-theorems), $`\min(e(4Q_s + 1), Q_a + 1)`$ on ST65, 66 to 67 bits at $`2^{64}`$ sessions, or $`Q_s + 1`$ for a message with no answered attempt; up to 1.56 for 1.51 above five parties | proof; Lean up to five parties, for the weak notion and the count at set bits |
| [Rime on a ramp](../proofs/rime-wider.md#5-unforgeability-on-a-ramp) | $`f \lt T/2`$ among all $`N \gt T`$, with $`T - f \ge 4`$, on certified tables (in full below) | 3: MLWE with continuous errors at widths (7.04, 1.40), for a hidden sum of many pieces; ST65 (2) | 1: ML-KEM-1024, ML-DSA-87, a PRF | programmed | $`G`$; about 1 bit at $`2^{64}`$ sessions per key; 20 bits or more at 17 of 25 if adaptive (in full below) | proof, static, also for quantum queries; lemmas in Lean, with no game (in full below) |
| [Rime with earned responses](../proofs/rime-earned.md#2-the-theorem) | $`T - 1`$; no copied state (in full below) | 3: MLWE with continuous errors at widths (5.19, 1.721), or in ML-DSA-87's shape at (1.0, 0.663) or (0.7, 0.45), the last with no known end at integer errors; on stock pieces M65 (2) or M87 (2, for that verifier); ST65 (2), or SelfTargetMSIS at 769,537 (2, for that verifier) | 1: ML-KEM-1024 and ML-DSA-87 in key generation; KMAC; SHA3 as an oracle in key generation on small groups, and cSHAKE256 as a programmed one | programmed | a short-life form, for $`2^{44}`$ attempts of each party and one run: $`G`$, and 1.0 bit on MLWE at ML-DSA-65, 2.0 at ML-DSA-87 and more on four rows, by estimate (in full below) | proof; Lean for forms in ML-DSA-65's format, static and classical; specified and built on nine rows (in full below) |

**Rime on a ramp: corruption and premises.**

- $`f \lt T/2`$ among all $`N`$, $`N \gt T`$ and $`T - f \ge 4`$ on certified tables, or any $`f \lt T \lt N`$ with [Rime's own test](../proofs/rime-wider-own-test.md#1-the-form-and-the-theorem) on a row that meets its conditions (not built; on [the three computed rows](../code/calc/variants/rime_wider_own_test.py), 3 of 5, 5 of 7 and 7 of 10 beside 1, 2 and 3 corrupt parties, about 0.6 bit at $`2^{64}`$ sessions, and under 2.6 on ST65 if set accept bits count as releases).
- Keys from key generation, or from [an honest dealer](../proofs/rime-wider-dealt.md#2-the-theorems) that forgets, published only after all parties have loaded (one bit for each doubling of the deals).
- A generated share lives in memory, and no step stores or recovers it.
- Fewer than $`T`$ stores can give the key: with all holder sets and true contributions [any 12 at 13 of 19 and any 15 at 17 of 25](../proofs/rime-wider-stores.md#3-the-rows) (proof), and on the drawn family of holder sets at 17 of 25 [144 sets of 12 hold every piece](../code/experiments/attacks-earned/tests/ramp_above.rs) (computed, with a forgery on the crate).
- Long-term keys serve one group description, or [several](../proofs/second-committees.md#8-rime) at a larger count on ML-KEM, [also adaptive, quantum and with bound sessions under state reset](../proofs/second-committees-rime-nunatak.md#23-the-theorems), if a host keeps each approval and state with its record.

**Rime on a ramp: what the bound pays.**

- $`G`$.
- About 1 bit at $`2^{64}`$ sessions per key, signed or not, which no step counts, and 2.2 to 2.4 more on ST65 if set accept bits count as releases, or 66 more [if responses do](../proofs/rime-answered.md#1-wins-and-theorems).
- Tables [certified](../proofs/rime-wider-tables.md), for 7 of 10, 9 of 13, 13 of 19 and 17 of 25 alone (on a drawn family of holder sets, also given [a test on integers](../code/calc/security/rime-wider-family.py) at each corrupt set), and another row must lose under 0.5 nat at this count, which no step tests.
- A PRF term and $`Q_h 2^{-256}`$ per hidden seed, $`2^{14.6}`$ of them per run at 17 of 25 with 8 corrupt, up to $`2^{21}`$ with fewer. [If adaptive](../proofs/rime-wider-adaptive.md#1-results), without bound sessions and with falls counted over all keys of a description and for all time, a guess costs 20 bits or more at 17 of 25, also for quantum queries. A form that is not specified needs no guess on the lattice terms: 0.2 bit more than static (0.4 on equal terms), on rows with all holder sets, at slightly narrower variances (3), with no released or strong notion, if no party falls or is read while its co-signers wait, and else the guess again (proofs, with that form's constants in double precision and its factor for failed key checks read in a model that takes rests as normal; [a sketch](../proofs/rime-wider-adaptive.md#7-quantum-queries) for quantum queries in that form).

**Rime on a ramp: evidence.**

- Proof, static, also [for quantum queries](../proofs/rime-quantum.md#9-wider-rime-the-ramp-and-group-estimates) with the oracle for the PRF, as specified (else a sketch), by pointwise solvers [on the padded opening](../proofs/rime-wider-quantum.md) of the specified key generation. Proof [beside copies](../proofs/resets-glaze.md#3-rime-on-a-ramp-with-bound-sessions), in [an option that the key names](../specs/rime-wider.md#bound-sessions), which is built, with its calls tied in Lean to a reading of the specification and no bound. That proof holds if lasting seeds come from a sound draw, each key generation and session holds a good party, and hosts keep the cap on runs of key generation, the count of sessions, which copies raise, and, for the views of key generation, [a journal of replies](../proofs/resets-glaze.md#35-a-journal-for-runs) outside the copied image and over all copies, also [for quantum queries and under adaptive corruption](../proofs/resets-lift-ramp.md#2-the-theorems), by a guess of the corrupt set and up to 0.42 bit more, or with no guess in a variant that is not specified, which also veils its commitments, on rows with all holder sets, with no released or strong notion, if no release is waived, beside a good party that is never corrupted on lists where a signer binds twice. In both forms the good party stands at least until the last step on its list or run (copies that can still run after its fall give the key), and the small quantum terms pass the search among challenges near $`2^{27}`$ views of key generation at one party if static (proofs, with the constants of the variant with no guess in double precision and its factor for failed key checks read in a model that takes rests as normal). Lemmas in Lean, [both lattice steps](../lean/ties/Refine/RimeWider/Core/Main.lean) at the rows among them, with no game.

**Rime with earned responses: corruption and premises.**

- $`T - 1`$, also adaptive with no erasure (for releases if $`N \gt T`$, and on small groups, by [a further file](../proofs/rime-earned-properties.md#3-adaptive-corruption)).
- Seventeen rows in two formats, for 9, 13, 17 and 25 at $`N = T`$, and from 7 of 10 to 17 of 25.
- No party counts attempts or responses, and each process keeps a credit in memory for each key and caller, which starts at zero and is never written, loaded or passed on.
- Any number of processes of a party at a time.
- Uniform, unseen bytes and no copied state (a copy, or two processes on equal bytes, date and names, gives a key part away, played under all rules ([sessions](../code/calc/variants/rime_earned_inputs.py), [copies](../code/calc/variants/earned_copies_inputs.py)), and measured on the crate for all three kinds, 38 pairs of responses in 40 trials at 3 of 3 to 7 of 10 and one at 17 of 25, each the true share and a forgery, on one approval ([copies](../code/experiments/attacks-earned/tests/earned_responses_copies.rs), [starts](../code/experiments/attacks-earned/tests/earned_responses_starts.rs)); [guards and bound sessions](../proofs/rime-earned-properties.md#4-copies-restores-and-repeated-bytes) are treated in the further properties).
- A key serves this form only.
- Key generation of Rime, read past five parties, or of Rime on a ramp if $`N \gt T`$, with runs counted on disk and none copied or played again (marks on disk if $`N \gt T`$, else a duty of the host).
- Stores that nobody else reads or changes.
- With no key check the application approves each signer set.
- On small groups a key from one named dealer (fresh bytes, all erased, one deal by a mark on its disk, and a slip inside the deal counts as the dealer's corruption: one parcel on the coin of another [gave six cheaters a forgery](../code/experiments/attacks-earned/variants/earned-keys-slip-coin.toml)) or from key generation in five rounds, on lasting seeds for it alone, for one description, which serves runs or a deal and never both.

**Rime with earned responses: what the bound pays.**

- A short-life form, with every figure for $`2^{44}`$ attempts of each party, which no party counts.
- The bound is void by $`2^{56}`$ to $`2^{64}`$ attempts, on four rows by $`2^{48}`$ to $`2^{52}`$.
- The factor $`G`$, with failed key checks counted if $`N \gt T`$, and on small groups deals that are dropped after a hand-out.
- The bound of two counts with three levers at $`Q_a`$ opened attempts and $`Q_a/D`$ responses of each party, over all its processes, for the row's price $`D`$ of a response, and $`N - T + 1`$ times these if $`N \gt T`$.
- Openings need no approval, and a hundred cores can pass $`2^{44}`$ in 3.6 years on the fastest built row ([measured](../code/rime-earned/examples/step-times.rs), [scaled](../code/rime-earned/runs/step-times.txt)), so the host rations them.
- For $`2^{44}`$ attempts and one run, with modelled pass rates and read at the estimated price of each instance, MLWE loses 1.0 bit on ML-DSA-65 (0.7 on stock pieces), and on ML-DSA-87 2.0 bits, or 16.8, 37.5 and 61.7 on four rows that give the proof all but 1.5 bits of the room over ML-DSA-65's level ([the rows](../proofs/rime-earned.md#6-rows-and-prices)).
- If set accept bits count as releases ($`T - 1`$ taken as corrupt if $`N \gt T`$), 2.2 to 3.6 bits in all on ST65 for $`2^{44}`$ attempts, and on ML-DSA-87's instance 4.2 to 6.4, or 21.5 to 66.0 on those four rows.
- Past $`2^{44}`$ the loss grows two to four times for each factor of four (8.2 bits at $`2^{48}`$ and 39 at $`2^{52}`$ for 13 of 13 on ML-DSA-65).
- Three rows on ML-DSA-87 keep ML-DSA-65's level up to $`2^{48.8}`$ to $`2^{51.3}`$ attempts, and those four only to $`2^{44.1}`$ or $`2^{44.2}`$ at the order and split that the proof prints (on [a longer list of orders and splits](../code/calc/variants/earned_quantum_orders.py) $`2^{49.0}`$ to $`2^{51.6}`$ and $`2^{44.3}`$ to $`2^{44.5}`$, with 7.7 and 35 bits for 8.2 and 39).
- Figures past $`2^{44}`$ take draws within $`2^{-68}`$ an attempt, which [the specification meets](../proofs/rime-earned-premises.md#draws-and-programs) ($`2^{-74.6}`$ on its rows in both formats).
- $`2^{-124}`$ per key for the check, or for the bound over keys in its place.
- The other terms of two counts, printed for that form's rows only ([2<sup>−98</sup> in all](../proofs/rime-capped.md#2-model-and-theorem), [2<sup>−95</sup> if <i>N</i> &gt; <i>T</i>](../proofs/rime-capped-any.md#2-model-and-theorem), beside the terms of ML-KEM and KMAC, at $`G = 2^{24}`$ and $`2^{24}`$ runs).
- On small groups, for $`m = N - T + 1`$, $`\binom{m+1}{2}`$ terms of KMAC and $`Q_h2^{-246}`$ per deal or $`Q_h2^{-254}`$ per run, where the specified link adds $`m Q_{\rm ask}`$ terms of ML-KEM-1024, $`m + 1`$ of ML-DSA-87 and $`Q_h 2^{-256}`$ ([proof](../proofs/rime-earned-deal.md#3-the-theorem)), and with key generation $`Gm(m - 1)`$ terms of ML-KEM-1024, $`m`$ of ML-DSA-87 and smaller terms, under a cap of $`2^{20}`$ runs.
- Each doubling of runs costs a bit, so for $`2^{44}`$ attempts rows on ML-DSA-65 leave its level at the second run (the row on stock pieces lies 0.7 bit under it at the first) and those four rows at the third or if adaptive, at the order and split that [the proof prints](../proofs/rime-earned.md#6-rows-and-prices) ([with both chosen again](../code/calc/variants/earned_quantum_orders.py) they bear 7 to about 100 runs or, in the one of them on stock pieces, the guess), while five other rows, on the narrower key, bear $`2^{16}`$ runs on the lattice terms if static and for $`2^{44}`$ attempts, where the terms of the key rise to $`2^{-108}`$.
- On MLWE ten rows lie 26 to 62 bits under a stock ML-DSA-87 key, and stock pieces at 13 of 13 two bits under, where ML-KEM-1024 binds about 8 bits under (all [estimated](../proofs/rime-earned.md#8-limits-of-the-claim), in gates, at the prices of [the margins](margins-notes.md)).
- A message counts once one honest party approved, which can give four signatures in a session and 45 in 12 sessions ([on a toy](../code/calc/variants/earned_strong_toy.py); [on the crate](../code/experiments/attacks-earned/tests/earned_responses_approvals.rs), 4, 3, 3 and 3 signatures in four sessions, and a fifth ask refused).
- A factor $`\binom{N-f}{T-1-f}`$ if $`T - f`$ must approve, or $`\binom{N}{T-1}`$ if adaptive, 4.1 bits at 17 of 17 and 15.6 at 13 of 19 (3.7 on ML-KEM-1024, which binds on stock pieces at 13 of 13 on ML-DSA-87).
- Adaptive corruption [beside bound sessions](../proofs/rime-earned-together.md#7-bound-sessions) costs 25.4 bits on MLWE and SelfTargetMSIS in place of 21.0 at 17 of 25, and 20.1 in place of 4.1 at 17 of 17 (proof, with the bits [computed](../code/calc/variants/earned_join_costs.py)).
- [The strong form](../proofs/rime-earned-properties.md#2-the-strong-form) and [quantum queries](../proofs/rime-earned-properties.md#7-quantum-queries) have bounds of their own in the further properties.

**Rime with earned responses: evidence.**

- Proof, as changes to the proofs on two counts and on three levers (a centred row, a fixed coefficient of the challenge and a hashed pick, under that form's conditions), for a row fixed at set-up, on their premise on draws, proved for the nine specified rows ([proof](../proofs/rime-earned-premises.md#draws-and-programs)), in both formats, with the sampled key check, or [with a check on listed sets or none](../proofs/rime-earned.md#3-rows-with-no-key-check).
- [Remarks](../proofs/rime-earned.md#2-the-theorem) carry it to a form with no credit, where a session gives at most four responses, and to a counted number of copied credits, each of which adds its ceiling to the attempts that earn responses.
- [Sketches](../proofs/rime-earned.md#9-the-other-forms-under-counts), whose steps are notes (a) to (e) of that section, carry the credit to other forms under counts, as ideas with no price.
- A credit in place of a ledger of leaks is covered only where it saves under 0.1% of the attempts (proof, in [Lean](../lean/EarnedProperties/Statement/Ledger.lean) for the ledger of the forms with no lever, as a bound on the untested share and not on attempts, in numbers for one row at its rated widths; [computed](../code/calc/variants/earned_wider_counted.py) on five rows), and on one row with a ledger about $`2^{31}`$ responses would give the key part ([computed](../code/calc/variants/earned_wider_counted.py), on ideal releases).
- All rows take stricter filters on challenges.
- These theorems need no bound on the share of fit challenges, since each row meets a condition on list and pick ([proof](../proofs/rime-earned-premises.md#the-share-of-fit-challenges), for under $`2^{-15}`$ bit on SelfTargetMSIS).
- Prices read this share, and so do the bits lost on rows with a key check, through the chance to pass.
- A count puts it at 0.0074 to 0.0246 or more, with an error chance under $`2^{-128}`$ on strings that are read as uniform ([measured](../code/calc/variants/rime_earned_fit.py)).
- Proof too for [the key on small groups](../proofs/rime-earned.md#5-the-key-on-small-groups), on ML-DSA-87 with no key check, as changes to the lemmas on that key, with the test of the specification on a rounded rest ([proof for test and rounding](../proofs/rime-earned-premises.md#draws-and-programs)), and the specified link of the dealer on rows 13, 14 and 17 ([proof](../proofs/rime-earned-deal.md#3-the-theorem), under a bound on asks and two further duties of the hosts), an ideal one on rows 15 and 16.
- Adaptive corruption there (a guess of 7.7 to 21.0 bits) and several descriptions are proved among [the further properties](../proofs/rime-earned-properties.md#6-several-keys-a-lost-store-and-a-new-committee).
- One party can keep a veto from key generation ([played on the crate](../code/experiments/attacks-earned/tests/earned_keys_veto.rs) at 7 of 10 and 3 of 5, and on the five rounds of the base at 7 of 10, [also on a model](../code/calc/variants/earned_keys_inputs.py)). Together with $`T - 1`$ stores, one leaked pair key or a few unmasked responses can give the key: a pair key in two to six releases where small denominators reach the range of the key (76% of pairs and coalitions at 7 of 10, 77% at 17 of 25, [measured](../code/experiments/attacks-earned/tests/earned_responses_masks.rs) on the crate), for nearly all others at 7 of 10 by least squares in up to 91,000 ([computed](../code/calc/variants/earned_keys_inputs.py); 60 on the one pair played), while 9% at 17 of 25 are not reached.
- One unmasked response shows $`\mathbf{s}_1`$ modulo 3 or 4 and holds at most 3.1 bits at a place (3.6 with the other response of the pair) against 5.3 of the key, and three on sets that the cheaters pick give the key, and a lost seed has no repair but by a deposit ([further properties](../proofs/rime-earned-properties.md#6-several-keys-a-lost-store-and-a-new-committee)).
- The rows of the proof are prices on models, with constants computed, and nine rows stand in integers in the specification, with counts for the key check that are fitted to [simulations](../code/calc/variants/rime_earned_maker.py).
- Any 17 of 25 beside sixteen has no row on ML-DSA-65, and on replicated pieces only estimates with no theorem.
- The precision of the reductions' draws is not priced.
- Any signer can spoil a session, or force further ones by a false wait ([measured on the crate](../code/experiments/attacks-earned/tests/earned_responses_stalls.rs): 0 of 16 sessions sign under cleared flags, and [a false wait](../code/rime-earned/tests/host.rs) costs $`\lceil D/K \rceil`$ sessions; [played under all rules](../code/calc/variants/rime_earned_inputs.py); on dealt keys and rows that are not priced, with no key check, admission, stock pieces or exact samplers, the same toy gave 175 signatures that stock verifiers accept, up to 5 of 5 in both formats and up to 7 of 10 and 17 of 17 on ML-DSA-87), and nobody names it but, under further rules, [an honest coordinator on private links](../proofs/rime-earned-properties.md#5-identifiable-abort), which convicts a false wait and names other moves over many sessions. The coordinator's links are also authentic, deliver a request at most once and tie a reply to its request. It is never copied, writes its lists of charges to disk before any act reads them, and never loads an older copy. The proofs on names take static corruption, a transport that names accounts truly, and replies whose time shows no secret (at Commit, only failed draws). Names need five more rules of the coordinator, among them that it takes sessions in turn and draws stand-ins that nobody sees. The bound on a false name then loses 55 bits on M65 or M87 for the last party of a fixed set, and [a bound on what unnamed cheaters take](../proofs/rime-earned-names.md#3-the-two-theorems) follows (on a fixed set it leaves them 4 to 6% of the signatures for ever, [computed](../code/calc/variants/earned_names_rates.py) on a model, and else it ends at the accept bits).
- [Lean](../lean/RimeEarned/Main.lean) has the form with no lever in ML-DSA-65's format, static and classical, on an ideal key or, for a fixed set, [from key generation](../lean/RimeEarned/Keygen/Main.lean) (on messages, static, at $`GT^2`$ terms of ML-KEM per run, with $`G`$ counted at a party named in advance, samplers and tests as premises, identity keys whose forger picks the signer's randomness and whose hashes stand apart from the oracles, and four checks that the specification lacks, not joined to bytes or the crate), for any set only beside one fixed set of $`T - 1`$ corrupt parties, and, also static, classical and in that format, [with the levers](../lean/RimeCapped/Levers/Earned/Main.lean) on an ideal key with a check, where three rows of the specification (one [for any set](../lean/RimeCapped/Levers/Earned/Any/Main.lean)) meet its premises on parameters for $`2^{44}`$ attempts and no copied credit, for all sound tests (the specified tests and samplers are not shown sound), given the share of fit challenges and with no pass rate or count of work.
- [Specified](../specs/rime-earned.md#11-beside-the-proof), with listed departures, on those nine rows (none on stock pieces, on listed sets or with the room given to the proof), at 1.0 or 2.0 bits on MLWE and up to 3.7 on ST65 if released, for $`2^{44}`$ attempts, and [built](../code/rime-earned/README.md), where the whole key check [has run](../benchmarks/designs/rime-earned.md) on a few keys, one for each row that has such a check, at 7 of 10, 9 of 9, 13 of 13 and 17 of 17.
