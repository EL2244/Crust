# Frazil for outside signers

This page combines [Frazil](frazil.md) with the two-group setting of [Serac for outside signers](outside-serac.md), and assumes both. A committee of $`M`$ helpers, at most $`h`$ of them corrupt, prepares signing attempts in advance and then goes offline. Any $`T`$ of $`N`$ outside parties, the *holders*, then sign for an unmodified ML-DSA-65 key with up to $`T - 1`$ of the signers corrupt. Each signer sends 4 to 6 kB in about six rounds with up to eight corrupt helpers ([7 kB with twelve](../../proofs/outside-tables.md#6-what-it-costs)), or about 3 kB more in five rounds. Security reduces to key-only forgery against ML-DSA-65.

Frazil has a group prepare its signing *attempts* while the message is still unknown. An attempt pairs one nonce with one challenge. Frazil opens the commitment to each nonce before the message arrives. After the message, it tests the attempts in order, linked in a chain so that signing stops at the first one to pass. In Serac for outside signers, which has the same two groups of parties, the commitment stays hidden, so the bulk of what a signer sends there is the commitment's low part. The design here takes Serac's two groups and Frazil's open commitment. An open commitment leaves no hidden low part to send, and a signer sends hardly more than one response.

The helpers prepare a *batch* of attempts and transfer it to the holders as streams expanded from *pair keys*: as in Serac, each helper shares such a key with each holder. A set of signers that starts from an empty state needs one batch, and nothing that a batch hands over returns to the helpers. During signing the helpers are therefore offline, and they see neither the message nor its digests.

Frazil's chain of attempts needs rebuilding. For each attempt, a Frazil signer knows an accept seed and a reject seed, and it uses them to move to the next attempt only after a rejection. Here those secrets would belong to helpers who have already gone offline. Instead, the signers walk the chain with *tokens*. A token is a secret known to a helper and held by the signers in shares, and it is released only when a check on the attempt evaluates to zero. The [coordinator](../../terms.md#coordinator) forwards the released tokens to each signer, and a signer moves along the chain using only what it receives.

| | Frazil for outside signers |
|-|-|
| Setting | any $`T`$ of $`N`$ holders, named before the batch; corrupt: $`T - 1`$ signers, the coordinator, and $`h \lt M/2`$ of $`M \le 25`$ helpers; static or [adaptive](../../proofs/outside-tables-adaptive-specified.md) corruption |
| Verifier | unmodified ML-DSA-65, one long-term key, $`\mathbf{t}_0`$ public |
| Signature; mechanism | [key-only forgery](../../proofs/key-only.md#1-games) of ML-DSA-65, with the signature's hash $`H`$ programmed; ML-KEM under authentic keys, hashes as random oracles, one of them observed and programmed; all of these are the standards themselves |
| Rounds | [4.8 to 7.5](../../code/calc/variants/outside_tables_costs.py) after the message; before it, [64 to 73](../../benchmarks/designs/outside-tables.md) among helpers for a batch (17 to 26 with [short circuits](../../proofs/frazil.md#7-short-circuits-serac-in-blocks-and-what-dropped-rules-give-away)), with one fresh salt from each signer |
| Bytes | 5.9 kB from a signer, 21 kB from a helper, in 6.4 rounds; 17 signers, 16 of them corrupt, and 8 of 25 helpers corrupt ([estimated](../../code/calc/variants/outside_tables_costs.py)) |
| On misbehaviour | abort, with no cheater identified |
| State | a signer keeps pair keys on disk and a pool in memory; helpers keep seeds and shares |

For static corruption and classical queries, the security proof is a pen-and-paper proof over the real protocol messages. It draws on lemmas from the proofs of Frazil and of Serac for outside signers.

For a single dealt key, [Lean](../../proofs/outside-tables.md#5-the-theorem) verifies the theorem on a model of the [engine](../../terms.md#engine), the parties' joint computation of the preprocessing, with ideal setup, pair keys, check keys (the checks' long-lived keys), digests and signer salts. The engine as specified is not an instance of this model. The theorem is [a single bound](../../lean/OutsideTables/Work/Main.lean "OutsideTables.Work.Main.inWork") under classical queries, which ends at ML-DSA-65's lattice problems, with the remaining terms small for up to $`2^{208}`$ queries of each kind. The reduction's own work is left out of the count, and it overtakes the cost of the lattice problems [much earlier](../../proofs/outside-tables.md#5-the-theorem): by $`2^{154}`$ queries of each kind at the latest for 13 helpers with 4 corrupt, and close to $`2^{132}`$ for 25 with 12 corrupt. Past that point the bound provides no security level.

The [code](../../code/outside-tables/README.md) implements a [specification](../../specs/outside-tables.md#6-beside-the-proof) that is itself proved: [static](../../proofs/frazil-variants-as-specified.md#1-the-theorem), [adaptive](../../proofs/outside-tables-adaptive-specified.md) and, for one profile, [quantum](../../proofs/outside-tables-quantum-specified.md) with Keccak-expanded streams, and classical [with AES-expanded streams](../../proofs/outside-tables-streams.md). The costs are tallied from the protocol and compared with measured runs.

## Preprocessing

A batch here makes what a Frazil batch makes: nonces, each of them one attempt, and *kits*. A kit is the one-time material that the signers use up in testing one attempt. In Frazil, the parties that contribute noise are picked coefficient by coefficient. Here an attempt gets all of its noise from a set of *makers*, made up of $`h + 1`$ or more helpers. To the coordinator each maker sends the top digits of its terms of the commitment and its part of the nonce, the latter under a pad that is described below. In addition, the helpers commit to seeds, and a shared *coin* opened from them later on fixes the challenges. Any set of signers has a *pool*: the attempts, kits and coins that it holds.

Exactly $`h + 1`$ of an attempt's makers are its *keepers*, enough to guarantee at least one honest keeper. Frazil takes its keepers from the signers, but here they are helpers. For each attempt a keeper knows three tokens. Tokens are released by conditional release, the method of Serac for outside signers. The signers never open a bare token. Instead they open the token plus a secret multiple of a shared [*check value*](outside-serac.md), a quantity that vanishes if the claim it checks is true. A zero check value reveals the token, and any other leaves it hidden. The three tokens depend on the attempt's *masked value*, a quantity, hidden by a one-time mask, that determines the attempt's verdict:

- the first token is released on a correct report of the masked value;
- the *accept token* is released when the attempt passes;
- the *reject token* is released when the attempt is rejected.

The verdict itself is never opened. It is conveyed by which token gets released.

The makers deposit the wide part $`\mathbf{y}`$ of the nonce with the coordinator, covered by two masks. The one-time mask $`\mathbf{r}`$ is built as a sum of streams that keepers share with signers. Each keeper contributes one term to the pad $`\mathbf{p}`$, a hash of the keeper's first token and accept token, and these terms add up to the pad. After the message, a signer adds its part of $`\mathbf{r}`$ to its share of $`c\mathbf{s}_1`$. The coordinator's public correction for $`\mathbf{s}_1`$ completes these shares, and when they are summed the mask cancels:

```math
\underbrace{\mathbf{y} - \mathbf{r} - \mathbf{p}}_{\text{left by the makers}} + \underbrace{c\mathbf{s}_1 + \mathbf{r}}_{\text{after the message}} = \mathbf{y} + c\mathbf{s}_1 - \mathbf{p} \pmod q .
```

This equals the response minus the pad, up to public shifts. The pad cannot be removed without the accept tokens, which leaves the response hidden unless the attempt passes.

## Signing

After the message, signing proceeds in five steps.

1. *List.* Each signer approves the message for one list of attempts, and every attempt on the list has a kit. From seeds to which $`h + 1`$ helpers committed earlier, the signers open the coin, and each goes on only if the opened seeds match these commitments. The coin shifts the commitment of every attempt and fixes its challenge.
2. *Mask.* An attempt's masked value is opened.
3. *Open.* The signers get this value and open its two check values, each under a one-time mask. The first checks, under a long-term key, that the value was reported correctly. The second holds the hidden verdict. On a pass it is zero, and on a rejection it is zero after a shift by its key.
4. *Answer.* The signers open every token with a secret multiple of its check value added. A pass releases the accept tokens, and a rejection the reject tokens. A false report of the value releases neither: both stay masked, as they do in Serac for outside signers, and the list stalls.
5. *Respond.* When a signer has answered an attempt, it sends its share of $`c\mathbf{s}_1`$ for that attempt under its part of the mask.

Steps 2 to 4 are run on the attempts one by one. Mask and Open may move ahead of the answers, saving rounds but using up more kits.

### Chaining attempts

The coin settles the challenges of all listed attempts together, including any that the list never reaches. Reuse of such an attempt under a new coin is allowed only if the old challenge can no longer be used to test it. A signer in Frazil encrypts its next message under its own reject seed. It can go on only after a rejection, and no chain can run past a pass.

As the signers in this design know no tokens, the keepers commit to their accept and reject tokens up front. The coordinator passes on to each signer the tokens that were released, and the signer tests them against the commitments of all keepers and closes the list if one does not match. Two rules make up the chain:

- a signer answers the next attempt only once the reject tokens of the attempt before it have passed this test;
- it frees the attempts that remain for use in a different list only once the accept tokens of an attempt that it has answered have passed this test.

An illustration: a list holds three attempts, of which the first is rejected and the second passes. The answers to the first release its reject tokens. The signers get these and go on to answer the second attempt. Its accept tokens reveal the response, and when they reach the signers, the third attempt can go to a later list. No signer can answer the third on this list, because the reject token of an honest keeper for the second is never released.

## Security

The proof shows that these messages realise ideal steps similar to those in Frazil, which open the commitment, the coin, the masked value, the verdict and, on a pass, the response. From there the game hops used for Frazil apply with three changes ([proof](../../proofs/outside-tables.md#5-the-theorem)).

The loss is the one in Frazil, counted over all attempts that the helpers hand over, whether a signer ever approves them or not. Across $`2^{65}`$ such attempts it stays short of one bit. The bound is also multiplied by the number of key generations, failed ones included, and each key adds $`2^{-94}`$. Assuming no attempt is wasted, $`2^{65}`$ attempts amount to some $`2^{64}`$ signatures, or to $`2^{61}`$ to $`2^{63}`$ once batches are capped as specified. The reduction programs the signature's hash $`H`$ and ends at key-only forgery, and [a further step](../../proofs/key-only.md#3-the-theorem), with terms of its own, leads to the standard's own game.

## Costs

A response comes to 3,680 bytes. An answer (step 4) carries some 100 bytes for each of the $`h + 1`$ keepers, and so a signer's traffic climbs with the number of corrupt helpers. Only MACs and salts make the traffic depend on the number of signers.

Two schedules appear in Table 1. The first masks and opens two attempts at a time and lasts 6.4 rounds. With one at a time it would last 7.4. The second, a pipeline, lasts 4.9 rounds. As it sends each answer it also masks and opens later attempts, and it sends a response early, before the verdict is known.

| Signer; helper, kB | 3 helpers, 1 corrupt | 13, 4 corrupt | 25, 8 corrupt | Rounds | Signature assumption |
|-|-|-|-|-|-|
| basic schedule | 4.4; 128 | 5.1; 31 | 5.9; 21 | 6.4 | the standards |
| pipeline with early responses | 7.1; 134 | 7.8; 32 | 8.7; 22 | 4.9 | the standards |

**Table 1.** Bytes sent per signature after the first (the first signature of a set costs more), with 17 holders signing and 16 of them corrupt. The columns vary the committee: $`M`$ helpers, $`h`$ of them corrupt. A helper's figure is the mean over helpers ([estimated](../../code/calc/variants/outside_tables_costs.py)). The columns for 13 and 25 helpers use [slots](../../proofs/seed-engine-packed.md), a packed layout of the seeds kept for all sets of $`h`$ helpers.

On the receiving side a signer gets 6 to 10 kB and a helper about 95 kB ([estimated](../../code/calc/variants/outside_tables_costs.py)). In runs of the first schedule with 17 of 25 holders, a signer and a helper sent these amounts ([measured](../../benchmarks/designs/outside-tables.md)):

- 4 of 13 helpers corrupt: 5.0 and 31 kB over 6.3 rounds;
- 8 of 25: 5.8 and 19 kB over 6.3 rounds, from one batch; at the computed pass rate the helper's measured 19 kB scales to 21 kB;
- 1 of 3: 4.3 and 128 kB over 6.2 rounds.

For runs with up to 25 helpers, the bytes per attempt [agree with the count to within 2%](../../proofs/outside-tables.md#6-what-it-costs).

If the first check is allowed to open with the masked value, and each keeper is given a fixed offset between its accept and reject tokens, the step Open falls away and one round is saved ([sketch](../../proofs/outside-tables.md#6-what-it-costs)). The theorem does not cover this form.

### Comparison with related designs

The same committee could instead be online throughout, running Frazil itself and tallying the holders' approvals. That arrangement involves fewer rounds, and this design's [approval check](../../proofs/outside-servers-steps.md#1-servers-behind-a-gate) transfers to it with modifications. The sole benefit of offline helpers is that they are not online during signing and never see the message or any of its digests.

Under the first schedule, each signer sends roughly half of what it sends in Serac for outside signers. A variant of [sealed attempts on helpers](sealed-scalar.md#outside-helpers-that-hold-no-key-between-batches), sketched only in outline, leaves helpers with no share of the key between batches. As a result, its signers load the key for every batch. For committees of at most 25 helpers, the first schedule of this design also puts less load on each helper than Serac for outside signers does, at every committee size, whenever seven or more helpers are corrupt and slots are used, or nine or more are corrupt and seeds are used without slots. For certain sizes the crossover is reached sooner. With $`3h + 1`$ helpers and slots, it holds from 13 helpers with 4 corrupt upward. With $`2h + 1`$ helpers and seeds, it holds from 17 helpers with 8 corrupt upward. At these sizes with fewer corrupt helpers, the lightest schedule of Serac for outside signers puts less load on each helper. The exception is 10 helpers with 3 corrupt, where the two are roughly equal ([estimated](../../code/calc/variants/outside_tables_crossing.py)).

## Limitations

- Any $`h + 1`$ helpers between them hold the key. The same is true of the stored states of any $`T`$ holders, read at any moment while they keep pair keys, a running signer or the seed of their ML-KEM key, even after those holders have left. For keys generated as specified, reading a holder is harmless if it has ended its signers and open runs, has erased its pair keys and its ML-KEM seed, and runs on a machine with no other role in this run. This is conditional on premises about erasure, about fresh draws after the read and about the channels for keys and approvals, as in [the mobile game](../../proofs/adaptive-mobile.md#2-the-model) (treating AES as an ideal cipher). One committee of helpers may work for several groups of holders, adversarial groups among them, under duties of hosts and callers about seeds, stored forms, approvals and caps, duties that no step of the protocol checks ([proof](../../proofs/outside-tables-second-committees.md#1-the-game-and-the-theorem)). The holders form a fixed set, and refresh is not supported.
- As commitments are public, security hinges on the coin and on the records that signers keep in memory. If a signer is cloned or reset, $`T - 1`$ corrupt signers learn the key. If a helper is cloned or reset, $`h`$ corrupt helpers can learn it, even with no message at all. The two attacks were measured, for [signers](../../code/experiments/attacks-frazil/tests/outside_signers.rs) and for [helpers](../../code/experiments/attacks-frazil/tests/outside_helpers.rs). The forgery bound is valid if clones, resets and repeated salts spare one honest signer in each approved set and spare the runs that create pair keys at honest holders, and if any helpers they affect count toward the $`h`$. The bound also withstands known bytes that never repeat, and restored disks, provided that the ML-KEM keys, the link and store keys, and the salts of key generation come from unseen bytes, and that counts and admissions are kept off the disk, where no restart or restore sets them back ([proof](../../proofs/outside-tables-resets.md#1-the-game-and-the-theorem), for the specified form: static corruption, classical queries, streams expanded by Keccak).
- Each approval is for one list, and if $`T - 1`$ signers are corrupt, one honest approval is enough for a signature. This means that one approval at each honest holder can make $`N - T + 1`$ signatures on one message possible, unless the hosts of the holders fix one set of signers for the message, each from what it knows itself. A signer has no way to check a report claiming that a signature lacked the required format, so each new approval can permit one more signature.
- Each pool is dedicated to one set of signers. One cheater or one restart is enough to waste a batch, restarting one signer throws the pool away, and a stalled list uses up its attempts. Each batch involves all helpers, so losing one helper for good ends the key once the pools are empty. For a helper, a batch of 36 attempts means 0.4 to 2.8 MB sent ([estimated](../../code/calc/variants/outside_tables_more_costs.py)). With 25 helpers of which 8 were corrupt, a helper spent 6.1 core-minutes of computation on such a batch ([measured](../../benchmarks/designs/outside-tables.md)), compared with 14 from [counting operations](../../code/calc/variants/outside_tables_more_costs.py) (55 with 12 corrupt).
- Keeping seeds for all sets of helpers limits the design to 25 helpers. Setup and computation are the same as [Frazil's](frazil.md#limits). Measurements of the computation use streams expanded by AES, and for these [the bound](../../proofs/outside-tables-streams.md#1-the-theorems) pays for a search among $`2^{59}`$ keys of the cipher at the specified cap on batches for one signing key, and among $`\binom{M}{h}`$ times as many under adaptive corruption. For 200 helpers or fewer there is an idea, [a variant on pair keys](../across/large-few-signers.md).
- The proof covers static corruption and classical queries and reuses lemmas from the proofs of Frazil and of Serac for outside signers. It excludes strong unforgeability and [AES-expanded streams](../../proofs/frazil-variants-as-specified.md#9-limits), which are the streams on which the computation costs are based. Separate proofs cover the form as specified: [adaptive corruption](../../proofs/outside-tables-adaptive-specified.md), [AES-expanded streams](../../proofs/outside-tables-streams.md) under classical queries and, for one profile, [quantum queries](../../proofs/outside-tables-quantum-specified.md) with Keccak-expanded streams. A [refinement proof](../../lean/ties/Refine/OutsideTables/Statement.lean) relates the code to one interpretation of the specification. Because it plays no security game on the code, it transfers no forgery bound to the code. Batches and key generation enter it only via the return values of the calls to the engine and to Frazil. It also relies on assumptions about the streams that have not been proved for the hashes, and a random oracle violates one of these assumptions. The code it reads is in [forms kept for the translation](../../lean/TIES.md#forms-read-for-the-translation), built without the processor's carry-less multiplication, which is [not the default build](../../lean/TIES.md#frazil-for-outside-signers). All honest implementations must compute identically. A correct guess of a check's key disables that check for the rest of the signing key's lifetime.

Separate files cover the [specification](../../specs/outside-tables.md), the [code](../../code/outside-tables/README.md), and the [protocol, proof, costs and credits](../../proofs/outside-tables.md).
