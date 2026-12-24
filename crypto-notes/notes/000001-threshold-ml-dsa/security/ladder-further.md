# Assumptions and bounds: further forms

[The ladder](ladder.md) continues here. Its sections 1 and 2 explain how to read a bound and the step on the scale of assumptions, or *rung*, on which it rests.

Terms used on this page:

- A *rung* is one level in the ranking of assumptions: 1 the standards; 2 ML-DSA-65's lattice problems; 2* those of ML-DSA-87 and ML-KEM-1024; 3 MLWE at other distributions or sizes; 4a another studied problem; 4b no known reduction.
- For a party, to *fall* is to be corrupted adaptively.
- A *copy* is a party that has been cloned or reset.
- The *host* of a party is the machine or program, with its store and all processes on that store, that runs it.
- An oracle is *set* when its answers are chosen by the reduction.

## 8. Further forms

The main seed-based designs support further models: cloned or reset processes, corruption during the run and quantum queries. This section goes through them and states, for each, what the bounds lose.

Each form below starts from one of the designs in the earlier sections and changes it. Full bounds are in the linked files. Their security notions and residual terms can be weaker than the parent design's. Unless noted otherwise:

- Rows that do not say otherwise concern classical queries and static corruption.
- A dealer or an ideal step supplies the keys, unless a row counts $`G`$ or its file says otherwise.
- Under Nunatak on cores, figures for AES streams on seeds refer to the mean seed. The most-read seed adds up to half a bit.

### Cloned and reset processes

[Variants of Yedoma, Serac and Nunatak on cores](../proofs/resets-seeds.md) are offered as options by their specifications ([Yedoma](../proofs/resets-seeds-specified.md#2-the-sealed-form), [Serac](../proofs/serac-resets-as-specified.md#2-the-sealed-form), [Nunatak on cores](../proofs/nunatak-cores-resets.md#2-the-sealed-form)), and these options obey the rules of this proof. They tolerate:

- a running process having its stores swapped between two steps;
- on each set that some process has ever admitted, a counted number of clones.

The rungs are unaffected, and the reduction sets an extra oracle<sup>proof</sup>. In two cases the clone allowance is zero: at a signer where $`f + 1`$ sign beside $`f`$ corrupt parties, and in Yedoma on a free online set of $`2f + 1`$ among $`3f + 1`$.

The proof stays within these limits:

- static corruption and classical queries;
- seeds and slots, with coverings and whitened streams left out;
- set-ups in the form the variants define, whose ML-KEM keys are used by no other;
- a party's store counts as read when its long-term key or the seed of its ML-KEM key is read;
- no dealer is involved. Dealt set-ups have proofs of their own for [Yedoma](../proofs/yedoma-imports.md#5-bad-draws-state-reset-and-cloning) and [Nunatak on cores](../proofs/nunatak-cores-imports.md#5-bad-draws-state-reset-and-cloning).

Terms for AES, a PRF or short verdicts increase with the number of resumptions.

Frazil gets the same result from [a further theorem](../proofs/resets-seeds.md#8-frazil), again as an option of its specification, with core, factor and power untouched. On a fixed set of $`2f + 1`$ signers a batch tolerates $`f`$ clones beside $`f`$ corrupt parties, but on a free set among $`3f + 1`$ it tolerates none<sup>proof</sup>. This proof, like the first, is static and classical. Combined with the theorem for that form, it holds under late approval as well.

### Quantum queries and adaptive corruption

Both results are extended by [a lift](../proofs/resets-lift-seeds.md#2-results) to quantum queries and to corruption during the run<sup>proof</sup>. Frazil's extension to quantum queries holds under the premises of its plain lift. For corruption during the run, each [name](randomness-seeds.md#model-and-terms) of a batch or a key generation must keep among its guards a *good* party that is never corrupted and, where machines fall, never falls. The *guards* are all holders in key generation, the signers of a batch on cores, and in Yedoma and Frazil the fixed set, or all preparers if the set is free. An honest party is good for a name if at most one of its processes ever joins the name or holds a view, wire or output of it, apart from a stored share. The name needs:

- one such guard for a fixed set;
- one in the intersection of any two free sets;
- under Yedoma's lean seals, as many as there are slots, key generation included.

Each of these counts as corrupting a holder: a later read of its store, a read of its ML-KEM seed, or a read of its further long-term key alone. If a name has no good guard that is never corrupted, clones combined with [at most <i>f</i> later reads](../proofs/resets-lift-seeds.md#8-a-later-fall-and-links) can disclose the key<sup>proof</sup>.

No rung changes. If streams come from an oracle that is set, no set is guessed. Under Nunatak on cores, this is true for shares that admit their set-up once. At $`2^{128}`$ queries of depth $`2^{64}`$, with one key and one set-up, the oracle terms are:

- close to $`2^{-54}`$ under static corruption;
- at most $`2^{-48.6}`$ among 25 under adaptive corruption, without a guess.

Under adaptive corruption these bounds for Nunatak on cores and Frazil hold for one profile. Frazil has [the turns and shared streams of its specification](../proofs/frazil-quantum-as-specified.md#5-adaptive-corruption-options-and-limits) available. The specified sealed forms of [Nunatak on cores](../proofs/nunatak-cores-resets.md#24-the-theorem) and [Serac](../proofs/serac-quantum-as-specified.md#6-other-committees-the-sealed-form-and-fips-204) reach these bounds, which for Serac hold on all rows and with its turn. Under adaptive corruption, at 12 of 25 and $`2^{128}`$ classical calls, the hashed-coin terms of Nunatak on cores and Serac grow to $`2^{-117.2}`$.

### Further options

**Late bytes.** The option of late bytes, available for Nunatak, Serac and Frazil, contributes terms of order $`Q_h^22^{-512}`$ and leaves the factors untouched.

**Erased link keys.** Erased link keys, in Yedoma and Nunatak, let the good guard be corrupted once its period is over<sup>[proof](../proofs/resets-lift-seeds.md#8-a-later-fall-and-links)</sup>. Yedoma under lean seals is an exception. The result concerns a variant found in no specification, and it requires:

- streams from an oracle that is set. Proofs that go through a guess or a PRF get no benefit from erasure.
- the party's draw for these keys is uniform, stays secret, serves once and is fixed by no state of its source that a later corruption shows;
- no process at the time of the corruption, and no stored image that outlives the period, holds these keys, or the bytes, coins or secrets behind them.

**Four options with the lift.** [Four options](../proofs/resets-lift-seeds-options.md#1-results) are covered jointly with the lift, for tags of 32 bytes as in the lift<sup>proof</sup>:

1. Late approval for Frazil under adaptive corruption and quantum queries, with a loss of 1.28 bits on $`\mathsf{KO}`$ and no guess.
2. Parts of replies that some parties do not see.
3. A PRF replacing the oracle that is set, on cores, under adaptive corruption and quantum queries. This calls for two rules the specification lacks: a round of approval, and all holders sending $`\rho`$ and $`\mathbf{t}`$. Oracle terms at 12 of 25 are in the region of $`2^{-31}`$, higher than the $`2^{-33}`$ of a search among challenges. The core loses 3.7 bits for one set of signers, and the masks and the machinery, the 24 bits of a guess.
4. The erased link keys described above, for Serac and Frazil, under [one more rule](../proofs/resets-lift-seeds-options.md#5-links-for-serac-and-frazil) on the lists, items and steps that a link key serves.

All four also admit late bytes, at the terms of that option.

### Hosts serving other committees

[Another file](../proofs/second-committees-seeds.md) extends the engine, Serac, Frazil, Yedoma and Nunatak on cores beyond one list of holders, to hosts that also serve committees of the adversary<sup>proof</sup>. Outside its scope are:

- dealt values, coverings or larger groups;
- set-ups among fewer holders;
- whitened streams;
- the variants that tolerate clones;
- keys under optimisations or late approval. [A file on Frazil](../proofs/second-committees-frazil.md#7-late-approval) deals with late approval.

Other files, modelling AES as an ideal cipher, cover whitened streams in the parts they name for [Yedoma](../proofs/seed-engine-cipher.md#5-yedoma), [Serac](../proofs/serac-streams.md#7-other-games-and-forms), [Frazil](../proofs/frazil-streams.md#5-options-and-other-forms) and [Nunatak on cores](../proofs/nunatak-cores-lifts.md#5-beside-other-committees). The rungs do not move, and the counts get larger.

Coverage when adaptive corruption and quantum queries are combined:

- **Yedoma.** Covered.
- **Nunatak on cores.** [A further theorem](../proofs/nunatak-cores-lifts.md#5-beside-other-committees) covers generated keys. It is valid on streams from Keccak, or on whitened streams with an ideal cipher, which its specification excludes.
- **Frazil.** [A file devoted to it](../proofs/second-committees-frazil.md#1-the-game-and-the-theorem) covers generated keys on streams from Keccak:
  - no guess is involved, and late approval costs 1.28 bits on $`\mathsf{KO}`$;
  - oracle terms catch up with the search among challenges in the vicinity of $`2^{16}`$ lists of 25 at depth $`2^{64}`$, or earlier if ML-KEM keys serve many lists;
  - the theorem needs each host to fix at the draw whether an ML-KEM key serves plain or sealed set-ups.
- **Serac.** Covered [by a guess](../proofs/serac-quantum-as-specified.md#6-other-committees-the-sealed-form-and-fips-204), whose cost leaves no useful bound among many lists. It holds on streams from Keccak, for keys stored by a holder that is never corrupted.

Other costs and requirements in this setting:

- A guess, or a PRF under adaptive corruption, loses a factor equal to the number of lists.
- The quantum terms for ML-KEM rise with the number of set-ups.
- Ciphertexts to a long-term ML-KEM key must be capped, and a count that the host stores with each key provides the cap.

[The proof](../proofs/second-committees-seeds.md) is on paper, and it takes for granted duties that no step tests:

- on lists, links, keys for reports, admission, and the labels of other signers and forms on a set-up;
- operators' commands arrive on a channel that no one else writes to;
- no two acts of one host, dealer or owner overlap, over all its processes, except that an act of a host that reads and writes only the memory of one process and fresh bytes may overlap an act that neither reads, changes nor ends that process, provided each act takes its message or command when it starts, each act that erases or changes a form, a record or a key ends all other processes holding a copy, and processes end and machines fall only between the acts that they reach (a test of a list of names, a count or an absence reads the store);
- no ML-KEM key comes from more than 128 seeds.

### Duties of callers

Callers carry some of the duties. Clones add to the counts of set-ups, key generations, batches and attempts without drawing afresh. Hence callers must raise these counts inside the act by which a process forms a name, rather than when a salt is drawn. No cap is enforced by a count that clones keep separately or that a restore rolls back. [The theorems on clones](../proofs/resets-seeds.md#5-what-it-costs) and [their lift](../proofs/resets-lift-seeds.md#9-caps-labels-and-scope) take these caps as premises. The lift is a pen-and-paper proof without a dealer, and it provides no bound for quantum queries at depth $`2^{64}`$ on AES streams.

### Dealers and admission of set-ups

**The dealer.** For the engine on seeds, a dealer of pair keys or seeds draws them uniformly. To the holder at each number it sends them on one link, under a key named by its list, and afterwards it erases them.

The specification instead has the dealer draw from 64 fresh bytes. That adds, per deal, one PRF term, a term near $`Q_h2^{-512}`$ and one for repeats of these bytes. Under quantum queries it adds the terms of [a further theorem](../proofs/seed-engine-quantum-specified.md#2-the-theorem), with the bounds given in [Lemma 4 there](../proofs/seed-engine-quantum-specified.md#4-dealt-set-ups-names-and-labels). That theorem holds on Keccak streams, on ideal links, and for a dealer that no party reads.

The dealer is trusted with every signing key for which its values are used. Proofs under adaptive corruption never corrupt it; for this reason it is not a holder.

**Admission.** A holder accepts set-ups for a key only if its caller admitted them for that key by origin and name. With outside helpers, the caller admits set-ups for this key or for its profile. The rules:

- After the first set-up, the holder rejects every set-up or run if a dealer of it, of its run or of its keys is neither named by the profile nor among the origins that the holder stores with the key for as long as the key lives.
- It accepts a set-up from its own run only if every party that the set-up lists holds the key (all holders, or a set that the profile admits), each holder at its number and under its authentic ML-KEM key. A run that makes pair keys only may list more parties, and it lists these holders in the same way (for a dealt run, under the keys of their links to its dealer).
- $`f`$ is counted by number across all of the key's set-ups.
- The holder itself forms the name of a dealt key, and that name includes the dealer's key.

**Outside holders.** In the specified engine the helpers make pair keys and seeds in a single run. Hence a key with outside holders needs a second run, on ML-KEM keys specific to that run. No file but [Frazil's file](../proofs/outside-tables.md#5-the-theorem) on outside signers writes this out; its result holds if each helper keeps one place in both runs<sup>proof</sup>.

### Summary table

The columns show:

- the corruption model;
- the rung for the signature distribution (core) and for the mechanism that computes it (machinery);
- whether the proof programs $`H`$ or leaves it unread;
- the loss in the bound;
- the evidence.

| Form | Corrupt | Core | Machinery | $`H`$ | What the bound pays | Evidence |
|-|-|-|-|-|-|-|
| [Nunatak on cores](../proofs/nunatak-cores.md#3-the-theorem) | $`f`$ of $`2f + 1`$ or more that prepare, $`N \le 31`$ on the engine in $`\mathrm{GF}(32)`$, or 27 with five wires packed; any $`f + 1`$ holders get the key; no cloned or reset party (in full below) | 1, and 2 for the masks: $`\mathsf{KO}`$; M65 | 1: a PRF, ML-KEM under authentic keys, hashes as oracles; AES for streams, as priced | programmed | $`G`$; $`3GQ_s`$ terms of M65 for $`Q_s`$ prepared attempts (in full below) | proof from real messages on seeds, slots and dealt values, static and classical; [a nonce that opens in five parts](../proofs/nunatak-cores.md#4-variants) has [a proof on the engine](../proofs/nunatak-cores-programs.md#6-parts-of-the-nonce), static and classical; [Lean](../lean/NunatakCores/Wire/Main.lean) on the messages of signing, over ideal batches, key generation, private seeds, pair keys and digests, with [each term on the masks a term of M65](../lean/NunatakCores/Main.lean "NunatakCores.Main.ownInstance") |
| [Serac](../proofs/serac-keys.md#3-the-joined-bound) | $`f`$ of $`N \le 25`$ holders, of whom $`2f + 1`$ or more prepare and $`T \ge f + 1`$ named ones sign; seeds for all sets of $`f`$; any $`f + 1`$ holders get the key; no cloned or reset state, no refresh (in full below) | 1: $`\mathsf{KO}`$ | 1: ML-KEM under authentic keys, and signatures such as ML-DSA-87 on the real link of a dealer; hashes and a PRF (KMAC) as oracles; AES for streams, as priced, or whitened, as an ideal cipher | programmed | $`G`$; no term of M65; under 0.32 bit, apart from the step to the standard's own game, for $`2^{67}`$ entered attempts per key and $`2^{65}`$ releases, where all holders prepare (in full below) | proof from real messages, static and classical, with further proofs; Lean for programs that differ from the specification's (in full below) |
| [Frazil](../proofs/frazil.md#5-the-theorem) | $`f`$ of $`N \le 25`$ holders, on seeds for all sets of $`f`$; no cloned or reset state, no refresh (in full below) | 1: $`\mathsf{KO}`$ | 1: ML-KEM under authentic keys; hashes and a PRF (KMAC) as oracles, one hash apart from $`H`$ set, the PRF also under keys that cheaters hold; AES for streams, as priced, for the specification only, as a pseudorandom permutation, also against short fixed tests (advantage $`2^{-18}`$ or less at 17 of 25, and in two rounds $`2^{-99}`$ on 21 seeds down to $`2^{-120}`$ on 12, with a larger term on ten or fewer), or whitened, as an ideal cipher | programmed | $`G`$; no term of M65; at most 0.71 bit for $`2^{65}`$ committed attempts per key (in full below) | proof from real messages, static and classical, with further proofs; Lean for the signer over ideal steps; no bound on the code (in full below) |
| [robust Frazil](../proofs/frazil-robust.md#5-the-theorems) | $`f`$ of $`N = 3f + 1 \le 25`$ holders, on seeds for all sets of $`f`$ (in full below) | 1: $`\mathsf{KO}`$ | 1: ML-KEM under authentic keys, ML-DSA-87 on claims in disputes; hashes and a PRF (KMAC) as oracles, one hash apart from $`H`$ set, the PRF also under keys that cheaters hold; AES for streams, as priced, for the specification and classical queries, as [a pseudorandom permutation](../proofs/frazil-robust-streams.md#1-the-theorem), also against short fixed tests from 13 holders on, and as an ideal cipher for adaptive corruption with no guess | programmed | $`G`$; no term of M65; at most 0.71 bit for $`2^{65}`$ committed attempts per key (in full below) | proof, static and classical, with further proofs; Lean for forgery and parts of progress; no bound on the code (in full below) |
| [Frazil for outside signers](../proofs/outside-tables.md#5-the-theorem) | $`T - 1`$ holders and $`h \lt M/2`$ of $`M \le 25`$ helpers, on fixed, disjoint lists (in full below) | 1: $`\mathsf{KO}`$ | 1: ML-KEM under authentic keys; hashes and a PRF (KMAC) as oracles, one hash apart from $`H`$ read and set, the PRF also under keys that cheaters hold; AES for streams, as priced, as [a pseudorandom permutation](../proofs/outside-tables-streams.md#1-the-theorems), also against short fixed tests (as specified, from 13 helpers on), and as an ideal cipher for adaptive corruption with no guess, under caps on batches and set-ups, and for dealt keys and other profiles if helpers read streams after Join only, under a premise on the layout | programmed | $`G`$; no term of M65; at most 0.72 bit for $`2^{65}`$ attempts handed off per key (in full below) | proof from real messages, static and classical, with further proofs; Lean for one dealt key on a model; no bound on the code (in full below) |
| [Frazil for large groups](../proofs/frazil-large.md#4-the-verdict-and-the-theorem) | $`f`$ of $`N`$ holders, written for 25 to 200, on pair keys with no seeds (in full below) | 1: $`\mathsf{KO}`$ | 1: ML-KEM under authentic keys; hashes and a PRF (KMAC) as oracles, one hash apart from $`H`$ set; AES for streams, as priced | programmed | $`G`$; no term of M65; under 0.69 bit for $`2^{65}`$ committed attempts per key (in full below) | proof from real messages, static and classical, with further proofs; Lean on a model with ideal keys; no bound on the code (in full below) |
| [one engine on seeds](../proofs/seed-engine.md#6-the-theorem) | $`f`$ of $`N`$ holders, with $`2f + 1`$ or more preparers, who all answer in each batch; $`N \le 31`$ on $`\mathrm{GF}(32)`$, or 255 on $`\mathrm{GF}(256)`$; any $`f + 1`$ stores give all values, of past batches too; no copied memory; pair keys from a dealer, who is trusted with each signing key, or from ML-KEM under authentic keys | the signer's | 1: a PRF (KMACXOF256), an oracle apart from $`H`$ that is never set, ML-KEM-1024 for pair keys; AES for long streams, as priced, or whitened, as an ideal cipher | not read | about $`2^{-121}`$ at $`2^{128}`$ calls and $`2^{64}`$ batches, beside the signer's bound and terms for the primitives (in full below) | proof; Lean for a model, of which the specified engine is no instance (in full below) |
| [the engine for large groups](../proofs/seed-engine-large.md#4-the-theorem) | $`f`$ of $`N`$ holders, written for 25 to 200 with a third corrupt; all prepare; no cloned memory (in full below) | the signer's | 1: a PRF (KMACXOF256), an oracle apart from $`H`$ that is never set, ML-KEM-1024 for pair keys; AES for streams, if a profile takes it | not read | about $`2^{-121}`$ at $`2^{128}`$ calls and $`2^{64}`$ batches, beside the signer's bound and terms for the PRF, ML-KEM and AES streams (in full below) | proof, static and classical, with further proofs; Lean for a class of sealed programs on a model (in full below) |
| [Ogive, three signers](../proofs/ogive.md#2-three-signers-under-one-test) | 1 of $`N`$, also adaptive, for $`N`$ from 3 to 13; no copied or resumed state (in full below) | 2 or 3: M65 on stock pieces, or MLWE at variances 54.7 and 2.23 on Gaussian pieces; ST65; MS65 for the count of signatures | 1: ML-KEM-1024 and ML-DSA-87 in key generation; KMAC; hashes as oracles, some apart from $`H`$ set too | programmed | $`G`$; 2.0 to 2.7 bits on stock pieces and 1.6 to 2.1 on Gaussian ones, for $`2^{70}`$ prepared attempts per key; a factor $`N`$ if adaptive (in full below) | proof on computed rows; Lean for an ideal key; specified and built up to $`N = 5`$ (in full below) |
| [Ogive, two pairs](../proofs/ogive.md#3-two-pairs-with-local-tests) | 1 of $`N`$, also adaptive; two teams hold one piece each; no copied or resumed state (in full below) | 2 or 3: M65 on stock pieces, or MLWE at variances 57.4 and 2.18 on Gaussian pieces; ST65; MS65 for the count of signatures and the strong form | 1: ML-KEM-1024 and ML-DSA-87 in key generation; KMAC; hashes as oracles, some apart from $`H`$ set too | programmed | $`G`$; Rime's factor 1.51 and power 0.9996, for $`2^{64}K`$ opened attempts per key; a factor $`N`$ if adaptive (in full below) | proof for Rime's printed rows; Lean for an ideal key; specified and built up to $`N = 16`$ (in full below) |
| [Pingo's default form](../proofs/glaze-bound-late.md#1-three-forms) | $`f`$ among all $`N`$, static or adaptive, on sixteen rows with $`T = 2f + 1`$; $`e`$ more may be cloned if $`f + e \lt T`$ (in full below) | 3 or 2: MLWE with continuous errors on a ramp key, or M65 on stock pieces or coefficients; ST65 | 1: ML-KEM-1024 and ML-DSA-87 in key generation; SHAKE, cSHAKE and SHA3 as oracles, with streams that the reduction sets under adaptive corruption | programmed | $`G`$, or up to $`NG`$ under cloning; 0.34 to 0.59 bit at $`2^{-192}`$ with cloned or reset parties in the bound form, and under 0.01 bit more in the default form, if static; adaptive corruption pays more (in full below) | proof on its rows, classical, and for quantum queries under conditions; no bound in Lean; specified and built on ramp keys (in full below) |
| [Pingo for helpers and larger groups](../proofs/glaze-helpers-whole.md#4-the-theorems) | $`f`$ among all $`N`$, with $`T = 2f + 1`$; twenty rows on seeds, Pingo's sixteen and two with dealt masks (in full below) | 3 or 2: MLWE with continuous errors at widths (7.2, 1.475) on Gaussian pieces, which the dealt rows take, or M65 on stock pieces or coefficients; ST65 | 1: ML-KEM-1024 and ML-DSA-87 in key generation; SHAKE, cSHAKE and SHA3 as oracles | programmed | $`G`$; 0.34 to 0.64 bit at $`2^{-192}`$, by row (in full below) | proof, static and classical; specified and built in part (in full below) |

In the Lean games linked from this table, sampling a challenge reads 256 bytes of hash output, as the code does, and keeps a lighter challenge if these run out ([bound](../lean/BOUNDS.md#s3)).

**Nunatak on cores: corruption and premises.**

- $`f`$ of $`2f + 1`$ or more that prepare, with $`f + 1`$ or more signers named ahead, $`N \le 31`$ on the engine in $`\mathrm{GF}(32)`$, or 27 with five wires packed.
- Any $`f + 1`$ holders get the key.
- No refresh (its own proof is among the terms below).
- No cloned or reset party, fresh bytes and salts (known bytes that do not repeat, restored disks and a budget of clones or repeats [are covered apart](../proofs/nunatak-cores-resets.md#33-the-theorem), for the profiles of the specification and keys with no dealer or import, static and classical).
- A key imported from an owner that nobody reads until it has erased it ([proof](../proofs/nunatak-cores-imports.md#3-the-bounds-on-forgery) on seeds and slots, static, adaptive and quantum, on ideal links and under duties of callers, with four terms for SHAKE256 under secret prefixes if it comes from the standard's seed; it ends at $`\mathsf{KO}`$, or at $`\mathsf{EUF}^{\mathbf{t}}`$ if the owner signs), or key generation on the engine under authentic ML-KEM keys.

**Nunatak on cores: terms of the bound.**

- $`G`$.
- $`3GQ_s`$ terms of M65 for $`Q_s`$ prepared attempts, approved or not, of which each caller joins at most the share $`(f + 1)/(N - f)`$, summed over all splits of a key, since a holder need not see all batches (each further list of holders can add $`Q_s`$ more).
- A message counts once all honest signers of an attempt took it, which can be one.
- [The strong form](../proofs/nunatak-cores-strong.md#2-the-theorems) counts by marks, since a release does not fix the string, and adds MS65 (2): at no further factor if each attempt counts that is settled and not refuted, with a factor 2.63 on $`\mathsf{KO}`$ and $`2.63GQ_s`$ more terms of M65 if a release is read at the opening of the nonce, or a factor $`Q_s + 1`$ and $`GQ_s`$ more terms at the last message. Only [the form with the hash left alone](../proofs/nunatak-plain-cores.md#4-the-theorem) counts released signatures and ends at $`\mathsf{SUF}^{\mathbf{t}}`$, with $`GQ_s`$ more terms of M65 (proof; at their own widths the masks absorb these terms, in that form up to $`2^{63.6}`$ attempts in quantum core-SVP, for one key generation and no guess, estimated).
- [Joined to the engine on seeds](../proofs/cores-joined.md#4-the-theorem), about $`2^{-120}`$ at $`2^{62}`$ batches among 25, led by $`Q_h2^{-249}`$, beside ML-KEM for pair keys and a PRF term per honest key.
- AES streams add about $`2^{-92}`$ per joined batch of 32 at 12 corrupt among 25 ($`2^{-88}`$ at 128), failed ones too, or $`2^{-30}`$ over $`2^{62}`$ batches of 32, which for classical queries on seeds may stand as [a factor near 1](../proofs/seed-engine-adaptive.md#7-streams-from-aes-slots-and-erasure), and 4.4 bits more on pair keys (under $`2^{-87}`$ a batch).
- [If adaptive](../proofs/cores-adaptive.md#1-results), with no dealer of pair keys or set-ups and no owner of an imported key that falls, no factor on all seeds, [on slots too](../proofs/seed-engine-falls-quantum.md#3-the-signers-on-cores), with streams from an oracle that is set, or [on AES](../proofs/seed-engine-cipher.md#7-proofs-that-set-streams), read as an ideal cipher that is set, a factor for repeats of blocks and a search among the keys of streams, both over all seeds and all names that callers join, else 24 bits on all terms, that of AES too, at 12 of 25 by a guess.
- The guess holds on dealt values too ([proof](../proofs/nunatak-cores-lifts.md#3-the-guess-on-each-supply), classical). Quantum bounds are void on plain AES only.
- [Oracle terms](../proofs/seed-engine-quantum.md#6-signers-on-cores-and-serac) near $`2^{-54}`$ at $`2^{128}`$ quantum queries of depth $`2^{64}`$, for one key and one set-up on seeds, and void there on AES streams (proof, [also for the hashed salts of the specification](../proofs/seed-engine-quantum-specified.md#2-the-theorem)), or near $`2^{-49}`$ among 25 [if adaptive too](../proofs/seed-engine-falls-quantum.md#3-the-signers-on-cores), with no guess, also on slots and with a term for hashed salts (proof).
- [A refresh among the same holders](../proofs/nunatak-cores-refresh.md#4-the-theorems), not specified, keeps the bounds on ordinary forgery for generated keys on seeds and slots (static, adaptive with streams from an oracle that is set, and quantum; static and classical for a drawn import; no guess, dealt values, dealt set-ups or sealed form), with $`f`$ counted in each period and each failed try and no new factor on the core, under true erasure and an outside channel for keys and words.
- With such a refresh, under quantum queries with adaptive corruption, each doubling of the tries costs the term for ML-KEM a bit (proof).

**Serac: corruption and premises.**

- $`f`$ of $`N \le 25`$ holders, of whom $`2f + 1`$ or more prepare and $`T \ge f + 1`$ named ones among these sign.
- Seeds for all sets of $`f`$.
- Any $`f + 1`$ holders get the key.
- Fresh bytes, no copy of memory or of the store, and no refresh ([a move on a chain](../proofs/serac-key-move.md#2-the-theorems) has a proof of its own, on keys of the second kind among $`3f + 1`$, under seven rules that no specification has, classical, on streams from Keccak, for corruption that is fixed before a party draws its keys for a committee, with counts summed over all committees, which no step keeps, and terms for ML-KEM and ML-DSA-87 that grow with the committees).
- Honest code computes alike.
- One list of holders for all keys.
- Key generation on the engine, or an honest dealer that draws the key, erases all and never signs under it, with no key of a corrupt dealer beside it ([a further proof](../proofs/second-committees-seeds.md#3-serac) lifts this limit and the one on lists, under six more premises, among them duties that no step tests). The dealer's links and signatures are ideal in this bound.
  - On the rows of the specification [a link from ML-KEM-1024 and signatures](../proofs/serac-deals.md#4-forgery) adds one term of ML-KEM for each handing, under a cap at the dealer, one for forging under each key that signs, the chance of two equal ciphertexts, and $`2^{-128}`$, or $`2^{-125}`$ if adaptive, at $`2^{128}`$ classical calls and $`2^{30}`$ handings.
  - With this link, wrong deliveries and blind faults of its store are borne for keys that an honest party has taken, where in the second kind the forger also reads the calls of one hash and runs the stock signer.
  - All this holds if nobody reads or controls the dealer or its backups before its last act has ended, stolen keys of links and for reports count as corruptions, writes are whole and callers keep rules 1 to 5 and 9 there.

**Serac: terms of the bound.**

- $`G`$, each run counted that an honest holder joins or a dealer starts (as specified, one caller's total beside all deals).
- No term of M65.
- Under 0.32 bit (0.38 at $`2^{-192}`$), apart from the step to the standard's own game, for at most $`2^{67}`$ entered attempts per key, $`2^{65}`$ of them with a call of the release, counts that [one caller's totals](../proofs/serac-as-specified.md#6-what-callers-count) of attempts and new nonces bound as specified, where all holders prepare, or, [in blocks](../proofs/frazil.md#7-short-circuits-serac-in-blocks-and-what-dropped-rules-give-away) of attempts side by side, $`2^{68}`$ attempts and $`2^{65}`$ calls of the release, which doubles the added terms (proof, static and classical, not joined to the variants).
- About $`2^{-99}`$ per key generation, and about $`2^{-120}`$ for the engine on seeds at $`2^{128}`$ calls and $`2^{62}`$ batches among 25, beside smaller terms for locks and weights, read at $`2^{67}`$ kits, where failed batches count too, a holder counts those that it joins in memory only, and no call stops at this count, so each caller keeps a lasting total of batches over all its keys and stops at a cap of its choice (as specified, totals of $`2^{62}`$ batches and of $`2^{68}`$ attempts and kits at each caller keep these sizes, and with the caps per key they leave about $`2^{64.7}`$ signatures to one key).
- ML-KEM for pair keys.
- [AES streams](../proofs/serac-streams.md#1-the-theorem) add one term for each hidden key ($`2^{67}`$ or fewer at $`2^{64}`$ joined batches in all, failed ones too, and $`2^{65}`$ releases over all keys, so about $`2^{-61}`$ at $`2^{128}`$ calls of an ideal cipher) and a factor under $`1 + 2^{-27}`$ on the rows of the specification (proof, static), or $`1 + 2^{-23}`$ with 12 corrupt of 25 (estimated, under a premise on the layout).
- [Whitened streams](../specs/seed-engine.md#13-whitened-streams), which a feature of the crate admits and no profile names, add under $`2^{-288}`$ for each call of an ideal cipher in place of the terms for keys, at these counts and with the same factor, or $`2^{-269}`$ and 0.01 bit at 17 of 25 under adaptive corruption, where all seeds and callers count. This holds if callers cap the names that they join and test the form in fresh reports of all holders (proof; [quantum queries](../proofs/serac-streams.md#6-quantum-queries) add a search under $`2^{-95}`$, or $`2^{-75}`$ if adaptive, at 17 of 25 and $`2^{128}`$ queries of depth $`2^{64}`$).
- A message counts once all honest signers, $`T - f`$ or more and at least one, asked for high bits on it.
- No strong form.

**Serac: evidence.**

- Proof from real messages, static and classical, also [for the parties of the specification](../proofs/serac-as-specified.md) on streams from Keccak, at one more term (under $`2^{-189}`$ at $`2^{68}`$ attempts and kits and $`2^{30}`$ key generations).
- Further proofs, for the main form only.
  - For [adaptive corruption](../proofs/serac-adaptive.md#1-result), with a dealer that is never corrupted (as specified, [a read of store and memory](../proofs/serac-deals.md#4-forgery) at a dealer of the key after its last act is borne), at up to 0.022 bit more with streams from an oracle that is set, or as specified [from AES as an ideal cipher](../proofs/serac-streams.md#5-adaptive-corruption), which at 17 of 25, $`2^{64}`$ batches and $`2^{65}`$ releases in all adds under 0.01 bit and, on plain streams, one search among the keys under all seeds ($`2^{-38.7}`$ at $`2^{128}`$ calls).
  - For [quantum queries](../proofs/seed-engine-quantum.md#6-signers-on-cores-and-serac) under static corruption, [also for the hashed salts and the dealer of the specification](../proofs/seed-engine-quantum-specified.md#2-the-theorem), with oracle terms near $`2^{-54}`$, or $`2^{-49}`$ among 25 [under adaptive corruption too](../proofs/seed-engine-falls-quantum.md#4-serac) (proof, with no guess and with a term for hashed salts), at $`2^{128}`$ queries of depth $`2^{64}`$, for one key and one set-up. Both bounds also hold [for the specification](../proofs/serac-quantum-as-specified.md#1-the-theorem), under three duties of callers, on the order of the list, the count of set-ups and the form of streams. They are [kept as specified on whitened streams](../proofs/serac-streams.md#6-quantum-queries) from an ideal cipher, and void there on plain AES.
- [Its variants](../proofs/serac-variants.md) are proved over ideal parts, for classical calls and outside Lean, and [their join to real messages](../proofs/serac-variants-joined.md) is proved too, at under 0.34 bit on computed bounds for their table, if all keys have one $`f`$, and either all sign on seeds or all in a ring on dealt values.
- A proof from real messages, static and classical, on keys of the first kind and not joined to the variants or blocks, for [signers in turns](../proofs/serac.md#6-rows-and-costs) beside further approvers, at $`2^{-256}`$ for each tested MAC.
- [Lean](../lean/MoulinCores/Main.lean), in three settings.
  - The signer over ideal steps, including quantum calls, with the bounds on its table and coarser small terms ($`2^{-101}`$ at $`2^{65}`$ tests), assuming a uniform matrix and without counting work.
  - For one key and classical calls, the signer on messages and on a model of the engine. The model has a dealt key without the steps of the deal, exact noise or the samplers at a factor of roughly 1.0044, ideal seeds, pair keys and digests, and, if keys are of the first kind, for $`T \le 2f + 1`$ with a tag check, also blinds and own keys. It adds at most $`2^{-122}`$ at $`2^{127}`$ calls to each hash, $`2^{114}`$ other moves and $`2^{62}`$ requests at 17 of 25 and at 5 of 9 in two stages, with batches and pools holding up to 256, whereas the specification admits pools of 1,024. Tests, attempts and requests are counted over all parties, which [a total of 2<sup>53</sup> batches at each caller](../proofs/serac.md#verification-in-lean) keeps under the caps. With the samplers the bound also goes [on to](../lean/MoulinCores/MainEnds.lean "MoulinCores.Main.endsOnEngine, endsOnEngineFirst") the standard's game over ideal draws, or to M65 and ST65, at under 0.4 bit for a drawn key and 0.01 more for one that has passed its test.
  - For a dealt key, the signer over the engine as specified, from its set-up onward, except for listed departures and on streams of fixed length, with a term for the share that runs out ($`2^{-260}`$ in the figures, as a [premise](../lean/BOUNDS.md#s10)), with ideal parts for the steps after the message. It holds for programs that differ from those of the specification. Here the terms for solvers and for collision finders have no numerical value and may dominate.

**Frazil: corruption and premises.**

- $`f`$ of $`N \le 25`$ holders, on one set-up of seeds for all sets of $`f`$.
- $`M \ge 2f + 1`$ named ones all prepare, for the life of the key, and any $`T \ge 2f + 1`$ of these sign if $`2T - M \gt f`$ (else a set that each batch names), in three rounds or two, one form per key.
- Any $`f + 1`$ holders get the key.
- Uniform, unseen fresh bytes, since one repeated salt beside $`f`$ cheaters gives the key.
- No cloned or reset state, no refresh.
- Honest code computes alike.
- One list of holders, and no key of a corrupt dealer beside this one ([a further proof](../proofs/second-committees-seeds.md#4-frazil) adds strangers' lists and keys on the same hosts, under duties that no step tests and if no ML-KEM key comes from more than 128 seeds, while [a further theorem](../proofs/second-committees-frazil.md#1-the-game-and-the-theorem) carries adaptive corruption and quantum queries together there, with no guess).
- Key generation on the engine, or an honest dealer that erases all and never signs.

**Frazil: terms of the bound.**

- $`G`$, a dealer's runs too.
- No term of M65.
- At most 0.71 bit (0.96 at $`2^{-192}`$), apart from the step to the standard's own game, for at most $`2^{65}`$ committed attempts per key, approved or not.
- $`2^{-94}`$ per key generation, or $`2^{-186}`$ at $`2^{128}`$ calls on two of the three rows of constants for two rounds.
- $`Q_h2^{-254}`$ for messages, beside smaller terms.
- The error of [the engine on seeds](../proofs/seed-engine.md#6-the-theorem), at most Serac's $`2^{-120}`$ at $`2^{128}`$ calls.
- ML-KEM for pair keys and terms for hidden keys.
- A factor under 1.002 for samplers and key generation.
- [Plain AES streams](../proofs/frazil-streams.md#1-the-theorems), for the specification and at most $`2^{64}`$ joined requests, add four terms for the cipher per request ($`2^{-62}`$ in all at $`2^{128}`$ calls, for an ideal cipher), a factor under $`1 + 2^{-26}`$ and, in two rounds on up to ten seeds, up to about $`Q_h2^{-239}`$ for known errors at an advantage of $`2^{-124}`$ for short fixed tests, while [whitened streams](../specs/frazil.md#13-option-whitened-streams), an option with the pieces for roundings from Keccak, add about $`Q_h2^{-286} + 2^{-182}`$ and the same factor, if AES is an ideal cipher and the caller tests the form in fresh reports of all holders and joins at most $`2^{64}`$ requests per set-up ([proof](../proofs/frazil-streams.md), classical, also for late approval, the levers and coverings).
- A message counts once all honest signers of a list approved, $`T - f`$ or more, and an approval gives at most one release.
- No strong form.

**Frazil: evidence.**

- Proof from real messages in both forms, static and classical, also with a nonce over several slots, other circuits or keys of the coin from the view.
- Further proofs, with no nonce over several slots and no keys of the coin from the view.
  - For [adaptive corruption](../proofs/frazil-adaptive.md#1-results), with a dealer that is never corrupted, at up to 0.09 bit more with streams from an oracle that is set.
  - For [quantum queries](../proofs/frazil-adaptive.md#5-quantum-queries) under static corruption, [as specified](../proofs/frazil-quantum-as-specified.md#1-the-theorem), for one choice of sizes, batches of at most 128 attempts and one list of holders, in an order that callers fix before the first set-up and that does not follow from the keys, if callers cap set-ups and key generations and test that streams come from Keccak. The oracle terms are near $`2^{-54}`$ at $`2^{128}`$ queries of depth $`2^{64}`$, for one key and one set-up, and the bound is void there on plain AES streams.
  - For [both together](../proofs/seed-engine-falls-quantum.md#5-frazil), with no guess, under the same premises, near $`2^{-49}`$ among 25.
- [Lean](../lean/MoulinTables/Main.lean), in three settings.
  - The signer over ideal steps, in both forms, with the bounds on its tables, exact pieces, ideal digests, one ideal counter of attempts and coarser small terms, also for quantum calls of $`H`$ with the other oracles classical and, for one key, with the samplers or down to M65 and ST65.
  - The signer on its messages, in both forms, over ideal batches.
  - For a dealt key and a 256-bit check field, the signer on a model of the engine and on the engine as specified. The second is taken from its set-up onward, except for listed departures, in its form that draws streams from Keccak rather than AES, on streams of fixed length, with a term for the share that runs out ($`2^{-260}`$ in the figures, as a [premise](../lean/BOUNDS.md#s15)), and for programs that differ from those of the specification.
  - In the third setting, also with pads, noise and digests from oracles, [one bound](../lean/MoulinTables/MainFine.lean "MoulinTables.MainFine.wholeBound, wholeBoundTwo, digestsInWork, digestsInWorkTwo") goes down to M65 and ST65 for up to $`2^{208}`$ calls and $`2^{99}`$ steps of honest parties. In it the forger adds at most 1,088 calls of $`H`$ per signing move (1,632 in two rounds), and its work goes uncounted (and [passes the price of M65](../proofs/frazil.md#5-the-theorem) at around $`2^{142}`$ calls). The forger's own calls (roughly $`2^{137}`$ if all $`2^{127}`$ moves under the caps sign, or $`2^{138}`$ in two rounds) let a guess of the challenge give $`2^{-89}`$ or so (estimated, at two calls per guess). The set-up terms for solvers and for collision finders have no numerical value and may dominate. [One instance](../lean/MoulinTables/Witness/Engine/Met.lean "MoulinTables.Run.Witness.whole_met") satisfies every premise, with its bound evaluated only on a dealt set-up, which the specification rules out, and for blank outputs.
- [A build](../code/frazil/README.md) signs in both forms, where all holders prepare and no dealer makes the key, with most calls joined to a Lean form of the specification by [refinement proofs](../lean/TIES.md#frazil), in a build that cargo does not make, and no bound on the code, on [a specification](../specs/frazil.md) for which [a further file](../proofs/frazil-as-specified.md) proves the classical bounds, static and adaptive, on streams from Keccak and for keys on one line of its table, at one more term, under $`2^{-182}`$ ($`2^{-162}`$ under adaptive corruption) at $`2^{128}`$ calls, $`2^{70}`$ attempts and kits and $`2^{30}`$ key generations.

**Robust Frazil: corruption and premises.**

- $`f`$ of $`N = 3f + 1 \le 25`$ holders, on one set-up of seeds for all sets of $`f`$, which serves this form only.
- $`2f + 1`$ or more prepare, and any $`2f + 1`$ of these sign, in three rounds.
- One list of holders for all keys (for the specification on streams from Keccak and unseen bytes, forgery and certificates also [beside lists that the adversary holds](../proofs/frazil-robust-committees.md), under duties that no step tests and if no ML-KEM key comes from more than 128 seeds, at counts over all lists, with one term for each ML-KEM ciphertext that a key may take and for each key for claims).
- Any $`f + 1`$ holders get the key, named ones too.
- Uniform, unseen fresh bytes (as specified, for classical queries, streams from Keccak and one list, those of starts [may be known](../proofs/frazil-robust-adaptive-specified.md#1-results) if they never repeat at a holder and are not all zero, for a second term of ML-DSA-87), since one party whose bytes repeat gives the key beside $`f`$ cheaters.
- No copied or reset state, no refresh.
- Honest code computes and draws noise alike and, for names and progress, numbers wires alike, and a party whose fault opened a key for pads counts as corrupt.
- Key generation on the engine, or an honest dealer that erases all and never signs, beside an authentic profile and no key of a corrupt dealer.
- Keys for claims are authentic and stay as secret as shares.
- Progress takes an honest coordinator with hidden coins, timely, authenticated links (callers settle openings of a link that cross, or whose answer was held back, which the model leaves out), all honest approvals of each list, with no cap on lists for a message, and one batch and one list at a time (as specified one of the two, with all holders chosen as preparers).

**Robust Frazil: terms of the bound.**

- $`G`$, a dealer's runs too.
- No term of M65.
- At most 0.71 bit (0.96 at $`2^{-192}`$), apart from the step to the standard's own game, for at most $`2^{65}`$ committed attempts per key, approved or not, so $`2^{64}`$ joined at each holder, and as many batches (about $`2^{63}`$ signatures if all prepare, where the bound on progress ends; [estimated](../code/calc/variants/names_tables_costs.py)).
- $`2^{-94}`$ per key generation.
- $`Q_h2^{-254} + 9Q_h2^{-256}`$, beside smaller terms.
- The error of [the engine on seeds](../proofs/seed-engine.md#6-the-theorem), near $`2^{-120}`$ at $`2^{128}`$ calls by Serac's count.
- ML-KEM in the set-up.
- A factor under 1.002 for samplers and key generation.
- $`N`$ terms of ML-DSA-87 per set-up, at the count of parts of accounts and disputes that a holder takes, refused ones among them, which callers cap at $`2^{64}`$ for a key.
- [AES streams](../proofs/frazil-robust-streams.md#1-the-theorem) add, under static corruption, one term for each hidden key of the cipher, $`2^{73.7}`$ among 25 at these caps, a factor under $`1 + 2^{-24}`$ and, for an ideal cipher, $`2^{-86.8}`$ with no call, from the keys of other streams.
- A message counts once all honest signers of a list, $`f + 1`$ or more, approved, on approvals that name no set ([level 1](../proofs/frazil-robust-committees.md#6-levels) on streams from Keccak).
- Progress, with the claim that no honest party is named, adds $`Q_h2^{-127}`$ for tags of 16 bytes, smaller terms per call (with the pairs of weights that accounts take), and $`2^{-63}`$ per event for audits (also [as specified](../proofs/frazil-robust-progress.md#2-results)), for counts also $`2^{-129}`$ per attempt, where a mean adds the sum of all terms times twice the cap on attempts, and finds false noise only by chance.
- No strong form.

**Robust Frazil: evidence.**

- Proof, static and classical.
- Set-up and key generation identify nobody.
- A further proof for [adaptive corruption](../proofs/robust-seeds-adaptive.md#5-robust-frazil), with no guess and a dealer that is never corrupted, at up to 0.77 bit among 25 (0.69 if static, on its row of constants) with streams from an oracle that is set. It also holds [as specified](../proofs/frazil-robust-adaptive-specified.md#1-results), where no key is dealt, if callers cap set-ups and key generations, and there also [on AES](../proofs/frazil-robust-streams.md#5-adaptive-corruption), read as an ideal cipher, at 0.6 bit more and a term of $`2^{-32.5}`$ at $`2^{128}`$ calls ($`2^{-65}`$ with none) for one key among 25 at caps of $`2^{64}`$ on joins and parts.
- A further proof for [quantum queries](../proofs/robust-seeds-adaptive.md#8-quantum-queries), with oracle terms near $`2^{-49}`$ among 25 at $`2^{128}`$ queries of depth $`2^{64}`$, for one key, one set-up and one profile. It also holds [as specified](../proofs/frazil-robust-quantum-specified.md#1-the-theorem), where a static bound has $`2^{-54}`$, on unseen bytes of starts and if callers fix one list of holders, in an order that does not follow from the keys ([under other duties](../proofs/frazil-robust-committees.md#1-the-game-and-the-theorem) the adaptive bound also holds for several lists and profiles), cap set-ups and key generations and test that streams come from Keccak. It does not cover AES streams.
- Names and progress hold under adaptive corruption, and [under quantum queries](../proofs/frazil-robust-names-quantum.md#1-results), the counts as tails and capped means, at terms near $`2^{-49}`$ for names and $`2^{-48}`$ for counts with tags of 32 bytes, or up to about $`2^{126}/D_1`$ queries with 16, for the depth $`D_1`$ of one round.
- [A sketch](../proofs/frazil-robust.md#6-two-further-forms) with no clock after the message, where a message counts once $`2f + 1`$ holders approved, corrupt ones counted, and progress needs $`2f + 1`$ honest parties that approve, have prepared all items of the list and still hold them, and one timer of any length at the coordinator, and the form in two rounds is open.
- [Lean](../lean/RobustTables/Main.lean) for forgery and parts of progress (on a run that begins at the key, with timers that never end, no restart or new link, and holders that keep any number of batches and lists) over ideal batches, runs that fix the audited set, accounts, claim signatures, pair keys, values from seeds, digests and key generation, for one key and one pair of panel sizes and widths, with wires numbered alike at all honest holders (there a premise for forgery too), static and classical, with work not counted. Lean also bounds forgery under a dealt key in [a narrower game](../lean/RobustTables/MainWhole.lean) with batches, these runs and some accounts and claims on messages, from which no bound follows for the holders of the proof, and proves apart [lemmas](../lean/RobustTools/Main.lean) on keys, words, tallies, accounts and certificates.
- [Specified](../specs/frazil-robust.md#9-beside-the-proof), with a [proof of forgery for the specified form](../proofs/frazil-variants-as-specified.md#7-the-robust-form) at under $`2^{-127}`$ more, and [built](../code/frazil-robust/README.md), with no bound on the code.
  - Items have short names there, which can lose a batch with nobody named: by a union bound over names of eight bytes, $`64 \cdot 2^{-64}`$, about $`2^{-58}`$ per batch beside 64 kept ones, or per hash call in a batch of coins alone, which the crate does not order ([proof](../proofs/tables-forms-steps.md#3-short-names), not in Lean).
  - Up to $`f`$ faulty holders, a restarted or late one counted, cannot make a batch or list end for want of the rows that test an account or of a step of the search in a failed batch, by [a proof](../proofs/frazil-robust-disputes.md) at $`Q_h2^{-127}`$ and smaller terms, classical, on streams from Keccak.
  - Progress is [proved for this form](../proofs/frazil-robust-progress.md), under five rules of the coordinator, six duties of callers and up to 180 stays of an honest holder, with counts only for keys that reach a given rate of signing, which is [estimated](../proofs/frazil-robust-progress.md#6-figures).
  - After a holder's restart the claim on progress starts only once the open work has ended and the coordinator's caller has reported the new link, which it does only once this link has answered a fresh value, and which makes this holder late and strikes it from the supply. This report changes nothing while the coordinator has formed no message for this holder, so at a launch the caller waits for the links, up to a deadline, before the first batch.

**Frazil for outside signers: corruption and premises.**

- $`T - 1`$ holders and $`h \lt M/2`$ of $`M \le 25`$ helpers, on fixed, disjoint lists, with no key of another design, other lists or another $`h`$ or $`T`$ on the same set-up or run. For generated keys of the specification [a further proof](../proofs/outside-tables-second-committees.md) bears lists that the adversary holds and parties in both roles, and lets a set-up serve other lists of holders, other profiles and other designs that keep their names apart, while a run serves one profile and its lists, in this design alone. It takes premises on seeds, stored forms, approvals and caps that no step tests, and one term for each ciphertext that the cap of an ML-KEM key admits. Parties that leave take further premises on erasure, later draws and channels; on AES they and adaptive corruption take an ideal cipher.
- Callers admit each set-up and each run of pair keys by origin and name, for one profile, and name or admit honest dealers only (a run of a cheating dealer that the caller of one holder admits makes a key of the adversary valid at that holder).
- All helpers prepare, on seeds for all sets of $`h`$, for signers named before the batch.
- Helpers keep the key, and any $`h + 1`$ of them get it, as do any $`T`$ holders that are read while they keep pair keys or a running signer, or their ML-KEM seed before the run for these keys has ended (the bound for parties that leave counts later reads of a seed too, all but one in a run), also after they have left.
- No cloned or reset memory and no repeated salt, but as [a further proof](../proofs/outside-tables-resets.md) allows for the specified form, static and classical, on streams from Keccak, for one pair of lists and with no dealer (one good signer for each item, hit helpers among the $`h`$).
- No refresh.
- Honest code computes alike.
- Key generation on the engine, or an honest dealer in neither list, on ideal links, that erases all and never signs.

**Frazil for outside signers: terms of the bound.**

- $`G`$, a dealer's runs too.
- No term of M65.
- At most 0.72 bit (0.97 at $`2^{-192}`$) with key generation, apart from the step to the standard's own game, for at most $`2^{65}`$ attempts handed off per key, which no signer gates.
- $`2^{-94}`$ per key generation.
- At $`2^{128}`$ calls $`2^{-120}`$ for the engine on seeds and $`2^{-126}`$ for guesses of tokens and coin seeds.
- $`2^{-128}`$ for guesses of lasting lock keys at $`2^{67}`$ items, which only hosts cap (as specified for each key, so the term grows with the keys).
- ML-KEM for pair keys, over all runs and set-ups, failed and unused ones too, which only callers cap.
- AES streams add a term for each of four keys per batch that passes Join, also one that no signer asked for ($`2^{-69}`$ at $`2^{128}`$ calls of an ideal cipher under the cap of $`2^{57}`$ batches for one key, $`2^{-62}`$ under that of $`2^{64}`$ for a set-up, which only callers keep), and a factor under $`1 + 2^{-34}`$ ($`1 + 2^{-27}`$).
- A message counts once all honest signers of a list approved, which can be one, and an approval gives at most one release.
- No strong form.

**Frazil for outside signers: evidence.**

- Proof from real messages, on Frazil's lemmas, static and classical, on Frazil's tables, whose bounds Lean proves for discrete smoothing noise.
- A further proof for [adaptive corruption](../proofs/outside-adaptive.md#3-frazil-for-outside-signers), also [as specified](../proofs/outside-tables-adaptive-specified.md), with no guess and a dealer that is never corrupted, at up to 0.09 bit more with streams from an oracle that is set (on AES, as specified, with an added term of about $`2^{-67}`$ to $`2^{-49}`$ for one key at its cap and $`2^{128}`$ calls of an ideal cipher), where a message counts once each member of a set approved or was corrupted.
- A further proof for [quantum queries](../proofs/outside-adaptive.md#7-quantum-queries), also [as specified](../proofs/outside-tables-quantum-specified.md), for one profile, where the hash of the late shift names key and coin, with oracle terms near $`2^{-54.5}`$ if static and $`2^{-52.0}`$ to $`2^{-45.5}`$ if adaptive, as specified for 5 to 64 holders, at $`2^{128}`$ queries of depth $`2^{64}`$, for one key, one set-up and one run of pair keys, and not on AES streams or for a dealer that expands its deal from one seed.
- [Lean](../lean/OutsideTables/Main.lean) for one dealt key on a model of the engine, of which the specified engine is no instance, with an ideal deal, set-up, pair keys, lock keys, digests and salts of signers, no circuit or turn that a request picks, and work not counted.
- [A build](../code/outside-tables/README.md) signs, with no bound on the code, on [a specification](../specs/outside-tables.md#6-beside-the-proof) that has [static](../proofs/frazil-variants-as-specified.md#6-outside-signers), [adaptive](../proofs/outside-tables-adaptive-specified.md) and [quantum](../proofs/outside-tables-quantum-specified.md) proofs of its own.

**Frazil for large groups: corruption and premises.**

- $`f`$ of $`N`$ holders, written for 25 to 200, on pair keys with no seeds.
- All $`N \ge 2f + 2\kappa - 1`$ prepare, on $`\kappa \ge 2`$ slots fixed for the life of the key, and any $`T \ge \max(2f + 1, f + \kappa)`$ sign if $`2T - N \gt f`$.
- Any $`f + 1`$ holders get the key, also from pair keys and the coordinator's record after shares are erased.
- One list of holders and one profile for all keys of a party, on pair keys that serve this design only, with no key, set-up or pair keys from a corrupt dealer (for the specified form and classical queries [a further proof](../proofs/large-second-committees.md) lifts these, admitting other lists, other designs on the pair keys and keys from corrupt dealers, on runs of its own, under five more premises, among them duties that no step tests, with ML-KEM counted by a cap for each key).
- No cloned or reset state, no known or repeated fresh bytes, no refresh ([as specified](../proofs/frazil-large-resets.md), static and classical, these are borne: up to $`f`$ corrupt or cloned holders in all, restored disks under counts that no restore rolls back, and a known source that repeats no salt if ML-KEM seeds, links and dealers draw soundly).
- Honest code computes alike.
- Key generation on the engine, or an honest dealer that erases all and never signs.

**Frazil for large groups: terms of the bound.**

- $`G`$, a dealer's runs too, or, static and classical, on keys from the key generation with no link or from a dealer, $`r + r'`$ if $`f + 1`$ holders cap their key generations at $`r`$ and dealers start $`r'`$ deals ([Lemma 8](../proofs/frazil-large.md#5-key-generation-and-the-joined-bound)).
- No term of M65.
- Under 0.69 bit (0.94 at $`2^{-192}`$), apart from the step to the standard's own game, for at most $`2^{65}`$ committed attempts per key, approved or not.
- $`2^{-100} + Q_h2^{-256}`$ per key generation.
- $`Q_h2^{-254}`$ for messages, beside smaller terms.
- The error of [the engine for large groups](../proofs/seed-engine-large.md#4-the-theorem), led by a term under $`Q_h2^{-248}`$.
- ML-KEM for pair keys and terms for hidden keys.
- A factor $`\exp(Q_sN2^{-88.4})`$ for samplers, if at most $`f + 140`$ holders add noise at a place, and $`1 + 2^{-14}`$ for key generation.
- [AES streams](../proofs/serac-large-keys.md#2-serac-from-real-messages) add one term for each hidden key and a factor for repeats of blocks: among 100 on pair keys, at $`2^{64}`$ batches joined over all callers, failed ones too, $`2^{75.2}`$ keys, so $`2^{-52.8}`$ at $`2^{128}`$ calls of an ideal cipher (one bit more if labels name dealer and receiver, as specified), and a factor under $`1 + 2^{-12}`$, under a premise on the layout (a stream stays under $`2^{20}`$ blocks and $`2^{19}`$ strings for residues, and a refusal asks for one more string and block at most).
- A message counts once all honest signers of a list approved, $`T - f`$ or more, and an approval gives at most one release.
- No strong form.

**Frazil for large groups: evidence.**

- Proof [from real messages](../proofs/frazil-large.md#5-key-generation-and-the-joined-bound), with a key generation that needs no link, or with a dealer, static and classical, for three rounds per attempt, on lists of one attempt or chains of up to 16.
- [A further proof](../proofs/seed-engine-large-adaptive.md#5-frazil) runs from real messages, for one profile, with a dealer that is never corrupted, [the key generation with a link](../proofs/serac-large-keys.md#2-serac-from-real-messages) under two more rules, or [the one with none](../proofs/tables-large-keys-adaptive.md) (for long streams from the PRF, as specified), on streams from Keccak, at 0.72 bit if static and 1.07 among 100 or 1.42 among 200 if adaptive, with pads from an oracle that is set and wider check rings. It also covers quantum queries, with own streams and the notes of the check from fresh bytes, with oracle terms near $`2^{-53}`$ and $`2^{-45}`$ among 100 at $`2^{128}`$ queries of depth $`2^{64}`$, for one key and one run of pair keys, and not for a dealer that expands its deal from one seed, as the specified one does.
- On the check rings as printed the engine's terms grow to $`2^{-76}`$ and $`2^{-31}`$, and the quantum terms to $`2^{-10.8}`$ among 100, void among 200. The specification keeps these rings, and [its own proof](../proofs/frazil-large-adaptive-specified.md#1-the-theorem), for classical queries, with pads and streams from an oracle that is set and a dealer that is never corrupted, at 1.07 bits among 100, gives $`2^{-78}`$ among 100 for the check on keys with no absent holders, whatever other keys of the row share the runs.
- Loss and terms computed, on Frazil's tables, whose bounds Lean proves for discrete smoothing noise, and in the further proof on [the proved share of keys](../proofs/serac-large-keys.md#3-the-share-of-keys) that pass the key test, 0.98 or more.
- [Lean](../lean/LargeTables/Main.lean) on a model of which the specified protocol is no instance, static and classical, with ideal keys and digests and drawn and mixed sources only. Work is not counted, except the forger's calls of the hash, at most $`h + 544w`$ for $`h`$ calls of the adversary and $`w`$ requests for Commit, List or Number ([`forgerWork`](../lean/LargeTables/Main.lean "LargeTables.Main.forgerWork")), so that a guess of the challenge, worth about $`2^{-98}`$ at $`h = 2^{128}`$ and $`w \le 2^{100}`$, may exceed the added terms.
- [Specified](../specs/frazil-large.md#8-beside-the-proof), with [a proof for the specified form](../proofs/frazil-variants-as-specified.md#4-large-groups-and-absent-holders), also [under adaptive corruption](../proofs/frazil-large-adaptive-specified.md#1-the-theorem) on its rings, and no step that shows holders that a dealer has erased all.
- [A crate](../code/frazil-large/README.md) signs among 7 to 100 on generated keys, with no bound on the code.

**One engine on seeds: terms of the bound.**

- For programs that meet its rules (the roundings, cores with short masks, leaders and Pingo's coins do), beside the signer's bound, $`3Q_h^22^{-512} + Q_t(2^{-256} + q^{-11}) + Q_h2^{-249} + N_b2^{-190}`$ ($`2^{-194}`$ on fields of 260 bits) for $`Q_t`$ tests and $`N_b`$ joined batches, about $`2^{-121}`$ at $`2^{128}`$ calls and $`2^{64}`$ batches (with the link in one list, an option with no build or Lean, $`Q_h`$ takes the place of $`N_b`$, which gives $`2^{-62}`$, or $`2^{-66}`$ on the larger fields).
- A PRF term per key of an honest pair, up to $`N(N - 1)`$ in each run that makes pair keys, failed ones too, beside up to $`N(N - 1)`$ terms of ML-KEM and $`2Q_h2^{-256}`$, up to two more PRF terms per set-up, and $`2^{-256}`$ per tested MAC there (no step counts set-ups or runs for pair keys, so each caller caps those that it joins, failed and unused ones too).
- $`G`$ on the signer's bound with its key generation.
- AES adds one term per key of a hidden long stream and, in the square of the blocks, up to $`2^{-93}`$ to $`2^{-88}`$ per joined batch at 12 corrupt of 25, failed ones too, or $`2^{-33}`$ to $`2^{-30}`$ over $`2^{64}`$ signatures if none fails, both for the mean seed (up to 0.6 bit more for the seed that reads most) and without spare blocks for refused strings, a few per cent more modulo $`q`$ (estimated).
- In a signer's static bound on forgery the term in the square of the blocks can stand as [a factor](../proofs/seed-engine-adaptive.md#7-streams-from-aes-slots-and-erasure), under $`1 + 2^{-26}`$ if no batch fails (proof).
- [Streams whitened on both sides](../proofs/seed-engine-cipher.md#3-two-lemmas-on-the-cipher), [an option of the specification](../specs/seed-engine.md#13-whitened-streams) that no profile names (so callers test it in fresh reports), built and not in Lean, pay about $`Q_h2^{-281}`$ at $`2^{71}`$ streams of under $`2^{31}`$ blocks, and in bounds on forgery a factor near $`1 + 2^{-23}`$ or less while the squares of the blocks read under hidden seeds sum to about $`2^{106}`$ or less over a set-up, a duty of the signing layer, in place of the terms for AES, if AES is an ideal cipher. There are proofs for [Yedoma](../proofs/seed-engine-cipher.md#5-yedoma), [Serac](../proofs/serac-streams.md#1-the-theorem), [Frazil](../proofs/frazil-streams.md#1-the-theorems) and a version of [Nunatak on cores](../proofs/nunatak-cores-lifts.md#4-streams-from-a-cipher) that admits them, also for Nunatak on cores [under adaptive corruption](../proofs/seed-engine-cipher.md#7-proofs-that-set-streams), and these do not cover the robust forms or the sealed form.
- Where a value opens with no mask, a lie shows the batch, which the signer's proof must bear.

**One engine on seeds: evidence.**

- Proof.
- [Lean](../lean/SeedEngine/Main.lean) for a model with one key and one set-up, where a party whose stream of the hash runs out takes an ideal uniform tuple, a chance that no theorem on this model counts ([fallback](../lean/BOUNDS.md#s16)), also [on uniform keys](../lean/SeedEngine/Keyed/Main.lean) with a PRF term for each hidden one, and for [the set-up](../lean/SeedEngine/Setup/Main.lean) from a KEM or a dealer, joined for one admitted set-up, a join that Yedoma's theorems take.
- The specified engine is no instance of this model. [A form near it](../lean/SeedEngine/Specified/Main.lean), to which the theorems of [Serac](../lean/MoulinCores/Main.lean "MoulinCores.Main.onSpecified"), [Frazil](../lean/MoulinTables/Main.lean "MoulinTables.Main.asSpecified") and [Yedoma](../lean/ExactSeeds/Specified/Main.lean "ExactSeeds.Joined.Specified.unforgeable") are carried, is proved too, on streams of fixed length, with a term for the share of streams of coins and weights that runs out ($`2^{-260}`$ in the figures, as a [premise](../lean/BOUNDS.md#s15)), with no runs after the message, no digests of stored forms, of dealt strings or beside reports, no dealer that sends keys to a wrong holder or twice, and the terms for AES apart (over $`2^{-14}`$ there at $`2^{64}`$ names among 25).
- The simulator's work is on paper, as are the programs apart from Serac's in one form, a form of Frazil's batch in two rounds and in three, the second also for outside signers, and a form of Yedoma's batches and key generation.
- A proof for [quantum queries](../proofs/seed-engine-quantum.md#3-the-engine), at about $`2^{-55}`$ for $`2^{128}`$ queries of depth $`2^{64}`$ on streams from Keccak, for one key, one set-up and one ML-KEM key at each holder, and not for Pingo's coins, the steps of the secret rounding after the message, or the salts and dealt keys that the specification derives from 64 bytes.
- Proofs for [adaptive corruption](../proofs/seed-engine-adaptive.md#1-results), signer by signer, at a guess of the corrupt set or, for $`N \le 31`$, with no guess if the PRF is an oracle that is set, on streams from Keccak or [on AES as an ideal cipher](../proofs/seed-engine-cipher.md) ([apart for Frazil](../proofs/frazil-streams.md#6-adaptive-corruption); at a factor near 1 and a search for the keys of streams under all seeds, for Yedoma among 25 about $`2^{-38}`$ at $`2^{128}`$ calls and $`2^{64}`$ signatures, or $`2^{-134}`$ if whitened, estimated; if it is not set, Yedoma, Nunatak on cores and its exact form pay a factor under further rules, and Yedoma none on erased keys under an oracle), with no ideal functionality, and with a dealer, if any, that is never corrupted and so is no holder.
- Under the same premises (signer by signer, no ideal functionality, a dealer that is never corrupted), a proof for adaptive corruption [together with quantum queries](../proofs/seed-engine-falls-quantum.md#1-results), near $`2^{-49}`$ among 25 on streams from Keccak, for one key and one set-up, with that oracle set and a dealer's values drawn one by one.

**The engine for large groups: corruption and premises.**

- $`f`$ of $`N`$ holders, written for 25 to 200 with a third corrupt.
- All $`N \ge 2f + 2\kappa - 1`$ prepare and send in each round, for $`\kappa \ge 2`$ slots that one profile fixes for the life of the key, with $`N + \kappa \le 256`$.
- No seeds, one list of holders, one design for each run of pair keys or group keys, and one set-up for all holders.
- Any $`f + 1`$ holders read all values, over the life of the keys.
- No cloned memory, no known or repeated fresh bytes (with Frazil [as specified](../proofs/frazil-large-resets.md#5-a-known-source), static and classical, a known source that repeats no salt is borne if ML-KEM seeds, links and dealers draw soundly).
- Pair keys from a dealer trusted with each signing key, or from ML-KEM under authentic keys.

**The engine for large groups: terms of the bound.**

- For programs that meet its rules (those of Frazil, Serac and Yedoma for large groups do), beside the signer's bound, $`3Q_h^22^{-512} + (Q_h + Q_t)2^{-256} + Q_h2^{-248.8} + N_b2^{-190}`$ with bits, residues and one ring on fields of 256 bits, for $`Q_t`$ tests and $`N_b`$ joined batches, about $`2^{-121}`$ at $`2^{128}`$ calls and $`2^{64}`$ batches.
- A PRF term per key of an honest pair, per hidden key of a group in each set-up (failed and unused ones too, which only callers cap), and per party and batch (none on fresh bytes, two more if the PRF gives own key and note from 32 fresh bytes each).
- Up to $`N(N - 1)`$ terms of ML-KEM per run that makes pair keys, failed and unused ones too, which only callers cap.
- $`G`$ on the signer's bound with its key generation.
- Under Serac and Frazil, [AES streams](../proofs/serac-large-keys.md#2-serac-from-real-messages) add one term for each hidden key of each joined batch and a factor that is near 1 at $`2^{64}`$ batches, under a premise on the layout (a stream stays under $`2^{20}`$ blocks and $`2^{19}`$ strings for residues, and a refusal asks for one more string and block at most).
- Where a value opens with no mask, a lie shows the batch, with whole wires that it carries.

**The engine for large groups: evidence.**

- Proof for the engine, static and classical, also for its four further forms, among them the one that key generation with a link in Serac and Frazil uses, for eight other layouts and for [five forms](../proofs/seed-engine-large-forms.md) that Yedoma uses, on a narrower class of programs (no note of their own, among other limits), which holds Yedoma's, one of them on sealed programs too, and never in one profile with the four further forms.
- Proofs for [adaptive corruption and quantum queries](../proofs/seed-engine-large-adaptive.md#1-results), signer by signer, with no ideal functionality and no dealer that falls, with pads from an oracle that is set, on streams from Keccak, with own streams and notes from fresh bytes if queries are quantum (not for [the specified engine](../proofs/frazil-large-quantum-specified.md#5-the-engine) under static corruption, where its simulator also serves quantum queries, nor with Frazil under adaptive corruption), under two more rules for programs with a link and one more each for [Serac and Yedoma](../proofs/large-others-adaptive.md#1-results), and with wider check rings or the test of form first (as printed the terms grow to $`2^{-76}`$ among 100 and $`2^{-31}`$ among 200 if adaptive).
- [A proof for the specification](../proofs/frazil-large-adaptive-specified.md#3-the-engine) carries the engine to adaptive corruption with classical queries on the printed check rings (all terms of the check then come to $`2^{-78}`$ among 100 and $`2^{-33}`$ among 200 on whole lists, at $`2^{128}`$ calls).
- Proof for [the codes](../proofs/large-lines.md) by which programs add numbers of several dealers, whose ranks are computed for two moduli at printed sizes.
- [Lean](../lean/LargeTables/Main.lean "LargeTables.Main.realizes") for a class of sealed programs (no owned wire, later input, open place or public reply to a kept place, among other limits) on a model, of which the specified engine is no instance, with one set-up, static corruption and classical calls.
- [Specified](../specs/large-engine.md) for sealed programs, with [a proof](../proofs/large-engine-as-specified.md) for each program that it admits under five duties of the caller (static, classical, four rings, under $`2^{-120.4}`$ beside ML-KEM at $`2^{128}`$ calls and $`2^{64}`$ batches, with the PRF as an oracle), and with wide wires for few signers under a test of form of their own, which [their static proof](../proofs/tables-large-alone.md#1-setting-keys-and-wide-wires) admits as a variant on points of eight bits, as specified, at the same error.
- [A crate](../code/large-engine/README.md) runs sealed programs among up to 200 holders (an ignored test runs a batch among 200; benchmarks go to 100).

**Ogive, three signers: corruption and premises.**

- 1 of $`N`$, also adaptive.
- Any three take part, on rows for $`N`$ from 3 to 13, and $`T = 2`$ or 3 of them approve.
- Any two parties hold the key, whenever they fall.
- Rime's key generation, with keys from seeds.
- One form and row per key.
- An approval serves only its description and party.
- One group per seed, which [the classical bound with no cloning](../proofs/ogive-committees.md#2-theorem-and-proof) does not need up to $`N = 5`$, if the seed serves Ogive and Rime's sets 1 and 2 alone, at the count of seeds on ML-DSA-87 and on $`Q_h2^{-256}`$.
- Marks of single use lie in memory, no state is copied or resumed, and no party repeats its fresh bytes, in key generation or at a toss.
- Honest code computes alike.

**Ogive, three signers: terms of the bound.**

- $`G`$.
- 2.0 to 2.7 bits at $`2^{-204}`$ on stock pieces and 1.6 to 2.1 on Gaussian ones, for at most $`2^{70}`$ prepared attempts per key, used or not, which no step counts.
- About $`2^{-125}`$ per key generation in the terms that no hash count drives, beside $`Q_h2^{-250}`$ for pools, $`Q_h2^{-254}`$ for coins and seals, and Rime's terms for ML-KEM, ML-DSA-87, KMAC and hidden keys.
- Up to $`2^{20}`$ trials per attempt in the reduction.
- A message counts once $`T - 1`$ honest parties approved one list on it, or $`T`$ if the corrupt party is no approver, and an approval gives at most one release.
- A factor $`N`$ if adaptive, on a premise on the count of key generations, with attempts counted in each pool on which two parties have sent their last message, for a message that fewer than $`T`$ parties approved, a corrupt one counted.
- [No more signatures on a message than opened lists](../proofs/ogive-notions.md#3-the-count), under MS65 as well, and no level at release or strong form.
- [A quantum bound](../proofs/ogive-quantum.md#2-the-theorems) at the same factors on the core, static or by the guess, with small terms per key generation of about $`2^{10.3}DQ_h2^{-256}`$ for three holders and $`2^{16}DQ_h2^{-256}`$ above, for queries in $`D \ge 2^{24}`$ layers and up to $`2^{100}`$ honest calls.

**Ogive, three signers: evidence.**

- Proof, as a change of the proof of Glaze on committees, on computed rows, up to $`N = 5`$ on [the score in integers](../proofs/ogive-integers.md#1-the-score) and above this on [a program for wider bounds](../proofs/glaze-committees-integers.md#3-what-it-serves).
- Also [on a grid for images](../proofs/ogive.md#5-a-grid-other-options-and-roads-that-lose), within 0.1 bit on six rows up to $`N = 5`$, with [draws in integers](../proofs/ogive-integers.md#2-draws-on-a-grid) whose constants are computed.
- Also [for the specified steps](../proofs/ogive-as-specified.md), and [under cloning of one signer on each pool, after the pool is made](../proofs/ogive-cloning.md#2-three-signers) (if no party repeats both strings of a toss, and the second strings of all honest signers but one are fresh), for up to $`2^{98}`$ further releases, classical or [quantum](../proofs/ogive-quantum.md#8-state-reset-or-cloning-and-no-corrupt-party) (above three holders with a term that grows with the releases on a pool).
- [Sketches](../proofs/ogive.md#5-a-grid-other-options-and-roads-that-lose) for a verdict with no pad (whose step on the integer program is open) and a centred row, these two static, with no copies and no printed row, on rows that must lose under 0.5 nat at $`2^{64}`$ or more attempts, at a Rényi order of 64 or more, and take stock pieces or the variances of a row of Rime with a rebalanced key (54.1 to 64.0 and 2.15 to 2.34).
- [Lean](../lean/Ogive/Main.lean), static, and adaptive on Unopened and, for $`T \ge 2`$, on Unapproved, with figures on the twelve rows up to $`N = 5`$, for an ideal key, ideal kits, ideal keys of parties, pairs and sets and typed oracles, under a premise on draws that the specified samplers meet on uniform bytes, with reductions that draw from exact laws and whose work and precision are not counted, which does not bound the releases for one approval.
- [Specified](../specs/ogive.md) and [built](../code/ogive/README.md) up to $`N = 5`$.

**Ogive, two pairs: corruption and premises.**

- 1 of $`N`$, also adaptive.
- Two teams of two or more parties each hold one piece, two parties of each team take part, and $`T \ge 2`$ of these four approve.
- Any two parties of different teams hold the key, whenever they fall.
- Key generation of Rime in turns.
- Three rounds or two, one form per key.
- An approval serves only its description and party.
- One group per seed, which [the classical bound with no cloning](../proofs/ogive-committees.md#2-theorem-and-proof) does not need up to $`N = 16`$, if the seed serves Ogive and Rime's sets 1 and 2 alone, at the count of seeds on ML-DSA-87 and on $`Q_h2^{-256}`$.
- Marks of single use lie in memory, no state is copied or resumed, and no party repeats its fresh bytes.
- Honest code computes alike.

**Ogive, two pairs: terms of the bound.**

- $`G`$.
- Rime's factor 1.51 and power 0.9996 on both problems, on its row for 2 of 2, for at most $`2^{64}K`$ opened attempts per key, approved or not, which no step counts, with $`K = 12`$ on stock pieces and 9 on Gaussian ones.
- $`Q_h2^{-253}`$ per key generation for coins, keys and chains, beside smaller terms and Rime's terms for ML-KEM, ML-DSA-87, KMAC and guessed secrets, which grow with $`N`$.
- A message counts once $`T - 1`$ honest parties approved one list on it, or $`T`$ if the corrupt party is no approver, and an approval gives at most one release.
- A factor $`N`$ if adaptive, on a premise on the count of key generations, for a message that fewer than $`T`$ parties approved, a corrupt one counted.
- [No more signatures on a message than opened lists](../proofs/ogive-notions.md#3-the-count), under MS65 as well.
- In two rounds alone, and for classical queries, [levels at release and the strong form](../proofs/ogive-notions.md#5-levels), at a further factor 2.7 or 3.5 on ST65, the strong form also with $`G`$ terms of MS65 and $`Q_h^22^{-385}`$ more.
- [A quantum bound](../proofs/ogive-quantum.md#2-the-theorems) for up to 16 holders at Rime's factor and power, static or by the guess, with small terms per key generation of about $`2^{8.3}DQ_h2^{-256}`$ among four, for queries in $`D \ge 2^{24}`$ layers and $`2^{90}`$ honest calls, beside $`2^{12}DQ_h^22^{-432}`$, which leads from $`Q_h = 2^{173}`$.

**Ogive, two pairs: evidence.**

- Proof, in three rounds and in two, on the lemmas of Rime and of Rime in turns, for Rime's printed rows only.
- Also [on a grid for images](../proofs/ogive.md#5-a-grid-other-options-and-roads-that-lose), on these rows alone, with [draws in integers](../proofs/ogive-integers.md#2-draws-on-a-grid) whose constants are computed, and not on the priced cells at the best widths.
- Also [for the specified steps](../proofs/ogive-as-specified.md), and [under cloning](../proofs/ogive-cloning.md#4-two-pairs) beside one sound party in the pair of the team with no cheater, at $`Q_hm2^{-255}`$ per key generation for $`m`$ link strings at an honest party of the other pair, the true one counted, and a factor $`N`$ to $`N + 2`$ if adaptive ([quantum](../proofs/ogive-quantum.md#8-state-reset-or-cloning-and-no-corrupt-party) if each such party takes one string).
- [Sketches](../proofs/ogive.md#5-a-grid-other-options-and-roads-that-lose) for groups of $`f + 1`$ beside $`f`$ cheaters, three pairs in two rounds and packed responses (where any two stores, also of one team, or a dealer of the set-up hold the key), these three static, with no copies and no printed row, on rows that must lose under 0.5 nat at $`2^{64}`$ or more attempts and take stock pieces or the variances of a row of Rime with a rebalanced key (54.1 to 64.0 and 2.15 to 2.34), while a centred row is open.
- [Lean](../lean/Ogive/Main.lean) for an ideal key, ideal keys of parties and pairs and typed oracles, under a premise on draws that the specified samplers meet on uniform bytes, with reductions that draw from exact laws and whose work and precision are not counted, which does not bound the releases for one approval.
- [Specified](../specs/ogive.md) and [built](../code/ogive/README.md) in both forms up to $`N = 16`$.

**Pingo's default form: corruption and premises.**

- $`f`$ among all $`N`$, static or adaptive, on sixteen rows with $`T = 2f + 1`$, up to 17 of 25, where all $`T`$ sign.
- Key generation by the printed rounds, with contributions under a pad, on one trusted list of long-term keys for one description, which the build tests on a digest of the description that the host keeps beside the seed (a restore to a state before its write voids the test).
- $`e`$ more parties may be cloned, reset or repeat bytes, if $`f + e \lt T`$ in each pool and $`f + e \lt N`$ in key generation, counted for good, and a verifier takes only the key that the group names on a trusted channel, since another certified record can hold a planted key.
- A later corruption of the last party that was not cloned gives the key if the clones last, and opens records if not.
- A party with a fault in any step of any process, or with two builds or platforms under one digest, counts as corrupt, and a build under a new digest forms pieces, noises and shares from the seeds as key generation did, refuses no rest that the key check passed there, and computes shifts, rotations, steering and the weights of points bit for bit as all other builds do.
- No verdict shows early.
- $`f + 1`$ stores of a set open its recorded pools, after which releases reveal the key as in the plain form, and $`f + 1`$ or $`f + 2`$ give the key on ten rows.

**Pingo's default form: terms of the bound.**

- $`G`$, or up to $`NG`$ when parties are cloned, and up to 0.74 bit more in the default form under adaptive corruption.
- At $`2^{-192}`$, 0.34 to 0.59 bit with cloned or reset parties (under 0.01 more in the default form, estimated, and under half a bit more if counts of tries show, as built, and committed nonces pass $`2^{72}`$ times the number of active signers).
- Under adaptive corruption a guess on all terms, 20.8 bits at 17 of 25, or none in the default form: 0.39 to 0.86 bit at up to $`2^{60}`$ unspent attempts, if no process is cloned and the parties' fresh bytes are uniform and unseen (or, [at up to 2<sup>104</sup> classical calls](../proofs/pingo-default-quantum.md#1-games-and-theorems), known or chosen, if no party repeats those that name a pool or start a run), or 0.61 to 1.08 with cloning (up to 0.42 more once committed nonces pass $`2^{72}`$ times the number of active signers), and at 17 of 25 another 15.3 if 16 parties are cloned in key generation (20.3 if all but one are, those that are corrupted later among them), both beside a factor for failed key checks.
- [Any count](../proofs/hash-query-cap.md#4-pingo) of classical calls, at most $`2^{64}`$ starts of a pool and, per key, $`2^{62}`$ pools, $`2^{72}`$ prepared attempts, $`2^{64}`$ blocks and $`2^{80}`$ committed nonces, which cloning raises and no code counts.
- Per key generation about $`Q_h2^{-250.6} + 3Q_h^22^{-512}`$ and $`2^{-90.5}`$ ($`2^{-89.7}`$ under adaptive corruption and $`2^{-84}`$ under both), all times those factors under adaptive corruption with no guess.
- Once about $`NQ_h2^{-256} + Q_h^22^{-510}`$, $`N`$ terms of ML-DSA-87 and $`GN^2`$ of ML-KEM-1024.
- A message counts once all members of a set that were not corrupted approved.
- [A strong form](../proofs/pingo-strong.md) with MS65, at no loss if all attempts in reach of the test are excused (for quantum queries all attempts of a block), and at a factor $`2.72(Q_s + 1)`$ for $`Q_s`$ blocks, 65.4 bits at the cap, if only releases are (on MLWE too where nothing is guessed).

**Pingo's default form: evidence.**

- Proof on its rows, classical, as changes of Pingo's proof, on computed constants: [the bound form with cloned or reset parties](../proofs/resets-glaze.md#12-the-game-and-the-theorem), the default form, on masked sums that nothing tests, [with cloned or reset parties](../proofs/glaze-bound-late.md#2-the-full-form-under-copies) and [under adaptive corruption](../proofs/glaze-bound-late.md#3-the-full-form-under-falls), and [both together](../proofs/resets-lift-glaze.md#2-pingo-under-copies-and-falls).
- Proof too for [quantum queries](../proofs/resets-lift-glaze.md#1-pingo-against-quantum-queries), with solvers that hold a database and oracle terms near $`2^{-56}`$, or under adaptive corruption $`2^{-55}`$ in the default form ($`2^{-44}`$ with ML-KEM priced; [also with no database](../proofs/pingo-default-quantum.md), for a factor on the core of 3 to 23 bits on ramp rows, 6.1 at 17 of 25) and $`2^{-35}`$ by the guess, at 17 of 25, one key generation, no cloning and $`2^{128}`$ queries in $`2^{64}`$ layers, under a cap of $`2^{104}`$ on classical and honest calls, toward which the calls of clones count (one term grows with the parcels that clones take on one name, which no code counts).
- The factor for failed key checks is [proved](../proofs/pingo-check-factor.md#1-the-theorem) on a ramp, at up to 0.02 bit, and [sampled](../proofs/pingo-adaptive-keys.md#7-the-rows) on the other rows, where a coarse bound gives up to 4.5 bits if 2% of keys fail.
- The bound form and the default form are specified and [built](../code/glaze/shared/README.md), on ramp keys at the printed rows.
- The build shows counts of tries, which [all these proofs bear](../proofs/pingo-counts.md), where the rejected tries of the identity signer add about $`3NQ_h2^{-256}`$ once, and about a bit to the quantum terms above ($`2^{-54.8}`$ static, $`2^{-54.3}`$ adaptive), and [a proof](../proofs/pingo-code-forms.md) covers its layouts of the private programs and its floating-point proposals.
- No bound in Lean, which has [a refinement proof of a party's calls in the default form](../lean/ties/Refine/Pingo/Bound.lean) against a reading of the specification, with no game and under premises that it does not prove, among them that each queue of the rounding ends within $`2^{56}`$ turns on all seeds ([bound](../lean/BOUNDS.md#s38)), also for the nonce of this form ([bound](../lean/BOUNDS.md#s39)).

**Pingo for helpers and larger groups: corruption and premises.**

- $`f`$ among all $`N`$, with $`T = 2f + 1`$.
- Twenty rows on seeds, from 2 corrupt of 5 to 8 of 17 or 25, on a ramp, on teams, on one piece for each holder, or on pairs and a triangle (on stock pieces up to 6 of 13).
- Pingo's sixteen rows, on their own keys.
- Two rows with dealt masks at 12 of 25, on one piece for each holder and seeds for groups of $`a + 1`$, for $`a`$ from 1 to 12.
- All $`T`$ signers of a ready pool (on teams, a member of each team among them) take part in each signature, and a number from $`f + 1`$ to $`N`$, fixed with the key, approve.
- The $`f + 1`$ stores that keep the locks of a block sign at once with no honest approval, also where they lack the key, if at most $`N - T' + f + 1`$ must approve, for $`T'`$ active signers ($`T - T' + f + 1`$ under a bar on approvals from outside; [played](../code/experiments/attacks-pingo/tests/helped_online.rs) on two rows).
- Whenever stores leak, the key follows from any $`f + 1`$ on seeds where $`N = 2f + 1`$, one in each team, any $`25 - a`$ on dealt masks or, on Pingo's keys, as many as its row says.
- Stores beyond $`f`$ can narrow it on the way, and $`f + 1`$ of a set open its recorded pools, which shows the key to stores of active signers after at most about 800 to 3,900 recorded releases on teams ([estimated](../code/calc/security/pingo-one-store-more.py); 354 on six teams among 25 from five such stores, [measured](../code/experiments/attacks-pingo/tests/helped_online.rs), an upper bound) and 19,000 to 24,000 on dealt masks ([estimated](../code/calc/security/pingo-one-store-more.py)), and on Pingo's keys as its row says.
- A key serves this protocol alone.
- No state reset or cloning and no repeated bytes.
- Time shows no secret, except the values that the specifications open [on the twenty sets on seeds](../proofs/pingo-helpers-as-specified.md#1-the-theorem) and, for $`a`$ up to 6, [on dealt masks](../proofs/pingo-dealt-as-specified.md#1-the-theorem).
- One description, on one trusted list of the parties' long-term keys, which serve nothing else, except that, for forgery, in the specified forms (the twenty rows on seeds, and dealt masks for $`a`$ up to 6) their seeds may [serve further descriptions](../proofs/pingo-helpers-committees.md) with helpers or of Pingo's three forms, also of the adversary, if approvals name the description and hosts bind each description to one group (then $`G`$ sums caps on the runs on protected descriptions over rows and levels, ML-DSA-87 counts for each seed and ML-KEM-1024 up to $`24G`$ times for each seed).

**Pingo for helpers and larger groups: terms of the bound.**

- $`G`$.
- At $`2^{-192}`$, 0.44 to 0.64 bit on the twenty rows (0.46 to 0.60 on stock pieces), 0.34 to 0.59 on Pingo's rows, and 0.35 and 0.39 on dealt masks, for [any count](../proofs/hash-query-cap.md#4-pingo) of classical hash queries (with $`Q_h^82^{-1807}`$ more on dealt masks), at most $`2^{64}`$ runs that start a pool and, per key, $`2^{62}`$ pools, $`2^{72}`$ prepared attempts and $`2^{64}`$ blocks proved or answered, which no code counts and which cover about $`2^{63}`$ signatures on the fastest schedules.
- Per key generation, the engine for the coins included and with no set-up of group keys, at most $`Q_h2^{-250.6} + Q_h^22^{-512} + 2^{-90.5}`$ on seeds and about $`Q_h2^{-222.8} + 3Q_h^22^{-512} + 2^{-90.1}`$ on dealt masks.
- Once about $`Q_h^22^{-510} + 2^{-129}`$, $`N`$ terms of ML-DSA-87 and $`GN^2`$ of ML-KEM-1024, and as specified, on seeds and on dealt masks, under $`Q_h2^{-249.7} + 2^{-220}`$ more, at up to 25 holders and $`2^{10}`$ runs of key generation at each, led by [the rejected tries of the identity signer](../proofs/signer-tries.md#2-the-theorem), with ML-DSA-87 read at $`10^7`$ more signatures and the time of a solver.
- No premise beyond Pingo's.
- Where key generation opens masked sums, one cheater can spoil a key at its birth or keep a veto on it.
- A message counts once all honest approvers of a request approved, which can be one, and an approval from outside the set names key and message alone and can serve many requests, unless the description bars such approvals.
- [Adaptive](../proofs/pingo-helpers-notions.md#2-adaptive-corruption) by a guess, all terms times $`\binom{N}{f}`$ against too few approvals (3.3 to 22.3 bits) or the sum over sizes for this count (4.0 to 24).
- [A strong form](../proofs/pingo-helpers-notions.md#3-strong-unforgeability) with MS65, at no loss if opened attempts are excused (with gates from all idle signers, only those in reach of the test) and at a factor $`2.72(Q_s + 1)`$ for $`Q_s`$ blocks if only releases are.
- Quantum queries, for forgery, the guess and three readings of the strong form, on the specified forms only ($`a`$ up to 6), for at most $`2^{104}`$ classical and honest calls, at the same loss if solvers hold a database and with none at 2.3 to 37.7 bits [on seeds](../proofs/pingo-helpers-quantum.md), beside terms under $`680\,DQ2^{-256}`$ at $`G = 1`$, and at 3.0 bits [on dealt masks](../proofs/pingo-dealt-quantum.md#1-the-theorem), beside about $`4DQ \cdot 5^{-96}`$.

**Pingo for helpers and larger groups: evidence.**

- Proof, static and classical, as a change of Pingo's games, with key generation, the engine for the coins and the integer programs, on computed constants, also with gates from all idle signers or a bar on approvals from outside.
- [One lemma on keys](../proofs/glaze-helpers-whole.md#2-the-lemma-on-keys) serves all rows but Pingo's own, and key generation on teams and on pairs and a triangle follows by its steps, which on stock pieces read only the tests on the lists (at most $`g`$ holders of a piece among them), one carrier for each piece and $`2 \le g \le N - f`$<sup>[proof](../proofs/glaze-helpers-whole.md#2-the-lemma-on-keys)</sup>
- Dealt masks take [an engine](../proofs/pingo-wider-check.md#32-the-coin-on-dealt-bits) and [programs](../proofs/pingo-wider-check.md#36-the-programs) of their own.
- The bound form, several descriptions in the strong form or outside the specified forms, repair or move of a store, seeds on a covering, the form with readers, a centred row and dealt masks at other sizes are not covered.
- The twenty rows on seeds are [specified](../specs/glaze-helped.md), with [a proof for this form](../proofs/pingo-helpers-as-specified.md), and [built](../code/glaze/helped/README.md), and so are [dealt masks](../specs/glaze-helped-dealt.md) at 12 corrupt of 25, for $`a`$ up to 6, with [a proof for the specified form](../proofs/pingo-dealt-as-specified.md), and for its code under named premises, one of them on four parts that have no refinement proof, while Pingo's own rows are not.


