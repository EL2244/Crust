# Identifying cheaters in Graupel

In [Graupel](graupel.md), one corrupt party can cause every attempt to fail and still go unidentified. The extension below gives an honest coordinator a way to identify cheaters without a share ever being opened. Each party commits in advance to anything it may later need to justify, and only after an attempt fails is it asked to justify its messages. That request is a *dispute*. During a dispute, each signer proves its messages consistent with its commitments while opening nothing. A dispute needs extra rounds and a proof system, but only a failed attempt triggers one. In honest runs, signing costs roughly what it does in Graupel.

## Background: Graupel

Graupel prepares attempts in batches while the message is still unknown. The parties all compute the same ciphertexts from a public *table*; one *opening key* decrypts them. Each party holds a share of the opening key, so the message a party sends is, in effect, a *decryption share*.

An online attempt proceeds in three steps.

1. **Report.** Each party sends its share of a masked scalar $`v`$. The coordinator adds up the shares; the sum it announces is its *report*. A corrupt coordinator could announce a false one.
2. **Response.** Each signer sends its share of the response, masked by that signer's secret *unlock string*.
3. **Lock.** Each signer sends its share of the [lock](graupel-lock.md), which is a vector of coordinates. If the report was true and the attempt passed the rejection test, the lock *opens*: its sums lie on a grid, and each coordinate encodes a *symbol* made of a few bits of the unlock strings. From the symbols the coordinator reassembles the strings and unmasks the response. If either condition fails, the sums of the lock look uniform and the strings stay hidden.

Every share that is sent also carries two terms, both distinct from the unlock string:

- *noise*, added to each decryption share so that the party's share of the key stays hidden;
- a *pad*, a sum of [pairwise masks](../test-split/rime.md), one for each partner, which cancel out when all signers' messages are added.

Each message is thus the sum of a share, noise and a pad. Identification has to test these three terms separately, and may open none of them.

## Why retrying with other signer sets is insufficient

[ROAST](https://eprint.iacr.org/2022/550) makes FROST robust. Its coordinator checks each partial signature, sets aside any signer that sent an invalid one, and retries with another signer set. Graupel messages cannot be checked this way:

- around half of all honest attempts fail the rejection test, so a failure proves nothing;
- any small deviation can be put down to noise chosen at the last moment;
- the noise, which hides the share, cannot be opened.

Among $`N`$ parties of which $`N - T`$ cheat, exactly one signer set of size $`T`$ is free of cheaters. Unable to assign blame, a coordinator needs $`(\binom{N}{T} + 1)/2`$ runs on average to reach that set. At a threshold of 17 out of 25, that comes to around 540,000.

The coordinator thus needs two tools: one to tell a spoiled attempt from an honest rejection, and a second that then finds the party responsible. Both are built in the next two sections.

## Distinguishing rejections from misbehaviour

We add a *second lock*, 24 coordinates long, that carries no string. Opening here means that all its sums are near zero, and this happens when the report was true and the test rejected. In any other case its sums appear uniform. The second lock takes noise of its own: on the same secrets, one noise under both locks [gives a cheater the lock's secret](../../code/calc/security/attacks-graupel-reverse-lock.py).

If the report and the shares are true, precisely one lock of the two opens: the first when the attempt passes, the second when it is rejected. The coordinator puts each attempt in one of three classes:

- *signed*: the strings, as first read from the first lock, unmask a valid signature;
- *rejected*: the second lock opens;
- *missed*: neither of these happens.

Of these, misses are the sole suspect outcome. An honest attempt may miss on occasion, in most cases when its hints do not fit the signature.

A cheater has only a small chance of making an attempt that should have signed appear rejected. For an attempt of that kind the second lock is closed. Its coordinates are reduced mod $`2^{11}`$ and the honest sum on each of them is uniform, which leaves a cheater that cannot read that sum no means of aiming at zero. A faked rejection would need all 24 sums to end up within 400 of zero, which happens with probability $`(801/2048)^{24} \approx 2^{-32.5}`$.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/graupel-two-locks-dark.svg">
  <img src="../../figures/graupel-two-locks.svg" width="640" alt="Three cases of an attempt, and what the coordinator sees in the two locks. On a true report and an accepted attempt the first lock's values sit on the grid of symbols and the second lock is uniform. On a true report and a rejected attempt the first lock is uniform and all 24 values of the second lie near zero. On a false report or a spoiled share of the lock both are uniform, and a dispute may follow.">
</picture>

Figure 1: when report and shares are true, one lock opens and the other stays closed. Each point is a sum mod $`2^{11}`$, [drawn](../../figures/src/graupel-two-locks.fig.mjs) with normal noise at the width of 17 signers.

## Commitments made before signing

Now that only misses are suspect, a cheater still has two ways to explain a miss: the noise it chose, or a claim to hold a different key share. Both are settled before the attempt.

**Noise.** In the opening round of a batch, each party fixes the noise of all the values it will send during the batch, along with its unlock strings, and sends one hash over these *noise pools*. The sums of squares in a pool are held to public bounds.

Bounds by themselves do not suffice. The noise of each cheater can be short even as all cheaters put their largest values on a common coordinate. Against this, a coin that is revealed only after the hashes shuffles each pool with a signed permutation. Honest draws, being identically distributed and symmetric, keep their distribution under the shuffle. We have no proof that the shuffle prevents this stacking.

**Key shares.** Shares are fixed through a *registration*, which is run whenever shares are stored. The owner of a share publishes a *share commitment*, a hash of fresh ring-LWE samples on that share. These samples are derived from a secret *commitment key*, which the owner guards as carefully as the share, because for anyone holding this key the parts of the samples that disputes open are exact equations on the share, and several disputes are enough to expose the share. This is also why a party rejects a stored key that reads as all zeros. The uniform halves of the samples, and the vectors under which a party commits to its blinding terms (below), are hashed from the registration, the party's number and a party-specific seed, so that no two parties share any of them. If $`T - 1`$ shares are corrupt, every honest share is a known multiple of the opening key plus a known term. Consequently, once disputes have opened samples of two honest shares under the same half, those samples [reveal the opening key](../../code/calc/variants/adaptive_graupel_inputs.py), unless the two multiples are in a ratio of small integers. Parts of these samples become public later, in a dispute.

Registration tests the shares against the opening key too. The table contains three encryptions of zero. Each party applies its share to a random combination of them, hidden by a blinding term, and the results must interpolate to a small value, just as they do under the true key. The combination is hashed from the list of all commitments, and parties confirm by pairwise tags that they hold one list before they answer. A tag names its sender and receiver, and in a run a party tags one list and answers once. With $`T - 1`$ cheaters, two honest answers on different combinations give exact equations on the opening key. A party also tests its table first, since an answer on false encryptions of zero gives exact equations on the share. A registration in progress is never copied or resumed, since two answers under one blinding term do the same.

The commitments play no part in this test, which lets a cheater pass it while committed to a different share. A dispute catches this: there, a party must link its commitment to the answer it gave in this test.

Each sharing brings one registration: five rounds and an acknowledgement among all $`N`$ parties. A party joins a run only with its operator's approval, records the run's identifier durably before its first message and refuses one that it has recorded. Every run adds samples to the assumption, so operators approve few. No round is added to signing. The coordinator does pause for a fixed time after the final round, so that the time spent classifying an attempt stays unobservable.

## The dispute

After a miss, the coordinator may hold a dispute with all signers of the attempt. Masked random sums test each part of a message (share, noise and pad) without opening any of them (Figure 2). The six rounds of a dispute use coins that the coordinator committed to in the first message of the batch. The coordinator shows each coin only once it holds every answer to the round before. A party checks each coin against that commitment, at the place of its own attempt, kind of dispute and round, since two honest partners on different coins would send sums of their common pad under one mask. It answers each step once for an attempt and in order. New coins on the same request would repeat its masks, and with $`T - 1`$ cheaters a second run [reveals the opening key](../../code/calc/variants/public_verdicts_inputs.py) on a toy.

**Round 1 (scope).** The dispute may probe a response only if the attempt actually passed, for a rejected response must stay masked. A miss can happen even though the first lock of the attempt opened, through a false share of the response from a signer or through a misread symbol. In such an attempt the coordinator can read each unlock string with only a few symbols in doubt, and it offers each party 16 candidates for its string. A party takes questions on its response only if it finds its own string among them, and finding it there shows that the attempt passed. If not, the dispute is confined to $`v`$ and the lock.

**Round 2 (linearization).** The Gaussian sampling of a share adds noise before it rounds. This makes a message share plus noise, rounded to an integer, plus pad. The parties send the top bits of what rounding removed. These bits make their messages linear in share, noise and pad, up to a small tolerance. A party answers only if the coordinator's hash of the attempt's view equals the one it forms from its own record, table and blocks. In this round it also commits to its masks for round 3, before the coin of that round is shown, since a mask chosen later would explain any false sum.

**Round 3 (projection).** For each vector that a party sent, 33 random bit vectors $`\varrho`$ come from a coin. Party $`i`$ masks and sends $`V_i`$, whose entries are the inner products of its share plus noise with these vectors. It also sends $`U_{ij}`$ for each partner $`j`$: the inner products of the portion of the pad that $`i`$ and $`j`$ share, hidden under a mask that the two derive from their pair key, the view and the kind of dispute, so that no two disputes share it.

**Rounds 4 to 6 (proof).** Using a hash-based zero-knowledge argument, each party proves that $`V_i`$ derives from its registered share and committed noise, and that its noise obeys its bounds.

The coordinator goes on to check three conditions.

- **Consistency.** Applied to the message itself, the same bit vectors give inner products that $`V_i`$ and the $`U_{ij}`$ must sum to. The masks either cancel in this sum or keep within its tolerance.
- **Proof.** The argument must pass verification.
- **Pads.** The check is $`U_{ij} = U_{ji}`$, a comparison of the two copies of a common pad that reveals no key.

One large false entry changes a random subset sum with probability 1/2, so it gets past all 33 vectors with probability $`2^{-33}`$.

A dispute over the response brings in a test on rounding. Two cheaters could use the pad they share to bias the rounding of $`\mathbf{w}`$, and the coordinator guards against this by testing whether a party's rounding is correlated with the rounding of the others.

A failed test or silence ends in one of three *verdicts*:

- a failed consistency check or proof *names* the party, the failure being proof that it deviated;
- unequal pad sums *mark* the pair, as either side may be at fault;
- silence or a failed rounding test *strikes* the party. A strike is no proof of deviation: an honest party can fail the rounding test.

Subsequent signer sets exclude named parties, parties barred by two strikes in disputes, and at least one member of each marked pair. Struck parties beyond these are excluded as far as there is room.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/graupel-dispute-dark.svg">
  <img src="../../figures/graupel-dispute.svg" width="640" alt="A dispute on one message of party i. The message is a share, noise and pads. Share and noise were committed before the attempt. Random bit vectors project each part to a masked sum. Three tests follow: the sums fit the message, a proof ties the first sum to the commitments, and partners give equal sums for their common pad. A failed fit or proof names party i, and unequal pad sums mark the pair.">
</picture>

Figure 2: in a dispute, the three parts of one message are projected onto random bit vectors, under masks that either cancel in the consistency check or keep within its tolerance. The parts are all tested, and none is opened. Silence does not appear.

## Security

The security of the design comes down to three claims. We sketch the argument for each.

### Honest parties are not blamed

An honest coordinator names no honest party and marks no honest pair. Each test recomputes something the party computed itself, from the same inputs, which is why it passes for every coin. The claim holds provided that both sides run the same code, nothing faults, and the committee, key, table and registration record are the true ones. Its other conditions are links that deliver each message unaltered, without replay and at the step it belongs to, under an identifier that is never reused, and honest parties that accept requests and replies on a batch only from the coordinator process that opened it.

### A passed dispute is meaningful

As in the previous claim, the coordinator is honest and the same conditions hold. If all signers pass, then, except with small probability, the sum of their messages of the disputed kind (each response minus the mask of the candidate that its signer matched) is within a tolerance of true decryption shares plus committed, bounded noise. That probability is chiefly the soundness error of the argument. From the first dispute a cheater passes onward, its share is bound to its registration.

### Disputes give a forger little

The setting is Graupel's: a correct evaluator, up to $`T - 1`$ corrupt parties fixed at the start and classical hash queries. The claim holds even against a corrupt coordinator that is free to run disputes whenever it likes. The argument treats each added step as part of the attacker. It begins with Graupel's game, extended by the second lock and by more guard bits on $`v`$, and adds to that game leaks of what disputes reveal:

- the remainders that rounding removes, sent in round 2;
- whole shares of $`\mathbf{w}`$ once opened;
- for each unlock string, the answer to one list of guesses, as in round 1;
- the samples each share commitment is built from, with the answer its owner gave in the registration test.

A wrapper around the attacker uses these leaks to simulate pools, proofs and disputes. Graupel's argument then runs with the leaks in its game: the statistical terms grow slightly, two LWE instances involve more samples, and the PRF term is counted twice.

One step is delicate. A masked sum toward the edges of its mask's range would reveal its secret, much as a short response does. That is why a party refuses to send such a sum, and every sum that is sent is uniform. It is rare for an honest party to have to refuse, and when it does it is struck.

### Adaptive corruption

A failing opener may be the fault of a partner in Graupel's [approval check](../../proofs/adaptive-graupel.md#2-the-obstacle-and-the-gate). The coordinator queries only the signers whose openers fail. Each such signer replies once per session with a hash of every value masking its opener, on its view and both numbers. If any hash disagrees with what the partner sent, the pair is marked. If all of them agree, the signer is named. The values themselves never leave the signer, since a coordinator holding them could open one nonce under two views and [choose the challenge](../../code/calc/variants/adaptive_graupel_inputs.py) before corrupting a signer.

Because the first claim holds for all coins, it holds for every party and pair that remains honest. The forgery argument incurs a larger loss. Like a verification share in FROST, a share commitment fixes its share. As a result, the two LWE terms for its samples lose a factor equal to the number of sets of fewer than $`T`$ parties, which comes to [24.9 bits](../../code/calc/security/adaptive-tools.py) at 17 of 25. Every committee commits under the same opening key, which makes these counts multiply after resharings. No attack is known to us. This loss would be avoided by a statistically hiding commitment, such as an Ajtai hash of the share's digits with wide randomness from the commitment key and matrices fixed in the build. We have only sketched that step.

### Key generation without a dealer

The same reasoning applies to [key generation without a dealer and resharing](graupel-keys.md), in which cheaters can alter honest shares. Each test checks a party's messages against that party's share, and so an honest holder is not named for having had a false share at registration. A passed dispute binds the signers, as before, to the one key that opens the table.

Two statements hold here only under one more premise. They are the statement that a message counts as signed only when its response is released, and the bound on faked rejections. The premise is a committee with $`T`$ honest parties that has stored its shares, which then determine the opening key. If there is no such committee, a message counts as signed from the moment its honest signers have sent the last round, and whether the bound on faked rejections holds is not known.

### Avoiding circular security

A variant of Graupel built on [a chain of keys](graupel-seed.md#assumptions-closer-to-ml-dsa) replaces circular security with ring-LWE, another studied problem (rung 4a). We conjecture that the claims above remain true for this variant, with a dealt key and a correct evaluator. In this variant, the table held by signers and coordinator is [six times larger](../../code/calc/graupel/acyclic_costs.py).

## Limitations

Cheaters are identified locally and only in part.

- A cheater that is about to be named can stop responding after any coin, so it receives a strike rather than being named. A severed link does the same.
- By sending a false pad followed by a pad sum that agrees with it, a cheater can always cause an honest partner to be marked along with itself.
- When $`N = T`$, a single mark ends signing. For any group size, a single cheater can block registration and remain unnamed.
- Links to the coordinator must be private. Otherwise a cheater able to read the lock messages of the other parties can disguise any spoiled attempt as a rejected one, and rejected attempts are never disputed.

### Restored copies

Graupel already forbids copying a batch, and committing early makes a copy more dangerous. If a party is restored from a copy before the last online round, the coordinator re-queries it with a different report, and it answers a second time with the same committed noise. With $`T - 1`$ cheaters, who know all its pads, the difference of the two lock messages provides exact equations on a secret of the lock. If an honest signer was not copied, the pads conceal both messages. Disputes on both views, however, reveal remainders of one noise under two centres, and subtracting these leaks bits of linear forms in the party's share.

### Retained state

Noise and unlock strings are retained for the lifetime of their batch. That lifetime ends when every attempt in the batch has been used, none is held for a dispute and no session is open, or when signers discard the batch at an age chosen by operators.

### Noise within the bounds

The argument bounds the noise without constraining its distribution. As a result, cheating that stays within the bounds is not punished. It increases how many good attempts are lost, and the effect grows with the number of cheaters. Such cheating can also keep a dispute off a false response. If a cheater moves one symbol far enough that the owner of that string matches none of its 16 candidates, the dispute covers only $`v`$ and the lock.

### Number of failing signer sets

Assume that every honest party answers on time and avoids strikes, and that the coordinator retains all of its verdicts and works with one signer set at a time. Denote by $`f`$ the number of cheaters.

- If $`2f \le N - T`$, both parties of every mark can be excluded. Every signer set that ends in a verdict therefore removes a cheater, and at most $`f`$ signer sets end in verdicts.
- With more cheaters than that, the coordinator can exclude just one of the two parties for some marks, possibly the honest one. The count then grows as $`f^2`$, up to $`\binom{f + 2}{2} - 1`$ when $`f = N - T`$. For 17 of 25, where $`f = 8`$, this is 44. For $`f = N - T \lt T`$, no deterministic rule for picking the next set does better. Lean proves [the count](../../lean/Graupel/IA/Count/Statement.lean#L106 "Graupel.IA.Count"), given sound verdicts, and [this lower bound](../../lean/Graupel/IA/Count/Statement.lean#L122 "Graupel.IA.Lower").

There is no bound on how many sets fail without a verdict, nor on the probability that the rounding test gives an honest party a strike.

### Verdicts are private

Verdicts persuade no one but the coordinator. The coordinator forgets them at a resharing, and at a restart too unless its caller restores them from a log. Signed answers might also convince third parties, provided that builds and layouts are identical and that the verifier has the true group key, table and registration record. This idea is unproven. Even then, a cheater can escape evidence by staying silent, or by disowning a message that the coordinator could have modified.

Mismatched builds can lead to an honest party being named or having its share revealed. Consider, for example, an upgrade that changes how the uniform halves of a share commitment's samples are read, at a host that does not test the commitment. The party regenerates its samples from the commitment key, so a single error ends up paired with two uniform halves. If disputes before and after the upgrade open the same part, taking the difference of the two openings yields exact equations on the share. So after a change of build a host forms each share commitment again, and unless the result equals the registered one it serves no batch on that share on this build, also after a restart, until the share is registered anew.

## Alternative: an MPC fallback

*Graupel with an MPC fallback* keeps Graupel as it is. Once failures occur, the coordinator moves over to unaided Moulin together with [its optional identification layer](moulin-unaided-identify.md). This layer replays failed preprocessing from seeds and settles later failures through proofs on committed shares. The layer has [limits](moulin-unaided-identify.md#limitations), and [a sketch with certificates](moulin-unaided-named.md) deals with two of them.

A single dealt signing key should be usable in both designs, with every party storing both kinds of share, provided the key passes the key tests of each. On Graupel's side, for static corruption and classical queries, a short sketch runs as follows. Every reduction in Graupel's games samples the signing key itself, which lets it also play the parties of unaided Moulin, and the Rényi bounds hold for each fixed key no matter what else reads it. Everything else is unresolved. Unaided Moulin has no dealer, and its security games alongside Graupel have not been written. Its identification layer obtains its record of shares from a key generation or a resharing, and no such procedure produces both kinds of share.

Measured by cost, the fallback does worse than disputes. Cheaters who spoil Graupel yet behave honestly in unaided Moulin are never named; if there are enough of them, every message incurs unaided Moulin's megabytes for the whole time they stay. Under disputes, a verdict requires the traffic of one dispute plus a batch (some disputes end without a verdict), and once a verdict is reached, signing drops back to kilobytes.

## Other approaches to identification

Within Graupel, cheaters can be found by [spare parties](graupel-spare.md), with no proof system.

[Majority Moulin](moulin-majority-identify.md) singles out cheaters by opening values that never touched the key and replaying them. In Graupel, by contrast, every decryption share involves the opening key, which means a party has to supply a proof at the points where majority Moulin opens. Hence disputes require a proof system.

Identifying cheaters is not limited to designs with FHE. [Glaze with proofs on demand](glaze-named.md), a sketch, is another design that requests its proofs of blame only after a failure; it relies on an outside board to name a party that goes silent afterwards.

Two more FHE-free ideas use coin tosses to force their random draws. Each works with ML-DSA-87's verifier and a narrower, dealt key, and their core relies on MLWE at other distributions or sizes (rung 3). Both aim to ensure that, assuming an outside board and an honest coordinator whose term does not end early, a session that fails after all parties have joined and approved ends in a name, in a debt recorded on the board, or in a failure rate close to the honest rate.

- [Rime with forced draws](../test-split/rime-forced.md) is a short-lived variant, sized for $`2^{44}`$ attempts per party.
- [Glaze on samples with names](glaze-lasting-forced.md) uses a dealt key and store, and it aims to hold down the rate of such failures only when there are at most eight cheaters.

All designs are compared on the page on [cheaters](../across/cheaters.md).

## Related work

The idea of proving only once a failure has happened is found in [Gür, Katz and Silde, 2024](https://eprint.iacr.org/2023/1318) (section 8) and in [Unmasking TRaccoon](https://eprint.iacr.org/2025/849). The latter names a cheater to every honest signer. It does so for a verifier specific to it and over a synchronous broadcast channel, at an estimated extra $`60 + 6.4T`$ kB per signer whenever signing fails.

[Baum et al., 2016](https://eprint.iacr.org/2016/997) commit in advance to key shares and to bounded decryption noise, and prove only after a failure (an early version, appendices D.1 and E.4). Our share commitment takes the form used by [Benhamouda et al., 2015](https://eprint.iacr.org/2014/889). [Olingo](https://eprint.iacr.org/2025/1789) uses proofs on decryption shares as well, under threshold BGV and for a dedicated verifier. [Dumbo-MPC](https://eprint.iacr.org/2024/1705) is another design that falls back from a cheap path to a robust one.

[Baum and Lyubashevsky](https://eprint.iacr.org/2017/759) introduced the test by random bit vectors used in round 3. The lemma with a mask comes from [Lyubashevsky, Nguyen and Seiler, 2021](https://eprint.iacr.org/2020/1448), in the formulation of [Lyubashevsky, Nguyen and Plançon, 2022](https://eprint.iacr.org/2022/284) (Lemma 2.7, with entries in $`\lbrace -1, 0, 1 \rbrace`$). The zero-knowledge argument is modelled on [Ligero](https://eprint.iacr.org/2022/1608) and depends on the proximity gap of [Ben-Sasson et al., 2020](https://eprint.iacr.org/2020/654).

In Unmasking TRaccoon, each of the two holders of a mask commits to it. The commitments are compared, and for a pair that differs the seeds are opened. [ACORN](https://eprint.iacr.org/2022/1461) (section 4.2) did the same for secure aggregation. The rounding test, which looks at how a party's noise correlates with the noise of the others, is found in [del Pino et al., 2025](https://eprint.iacr.org/2025/871) (section 2.6; a preprint since withdrawn in favour of [Hermine](https://eprint.iacr.org/2026/419)). Marked pairs are modelled on dispute control ([Beerliová-Trubíniová and Hirt, 2006](https://doi.org/10.1007/11681878_16)).
