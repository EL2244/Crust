# Identification by disclosure, helped Gyre and Nunatak under copied processes

Three results are needed by [shared state](../ideas/across/state.md), [the randomness of signers](../security/randomness.md) and [the attacks on copied processes](../security/randomness-other.md), and this file proves them in [the model of copies](../security/randomness.md#3-model). They are a bound on how much identification by disclosure can tolerate (section 2, applied to [tracked Moulin](../specs/moulin-tracked.md) in section 3), a transcript and hand-off for [helped Gyre](gyre-helped.md) that are safe under copies (section 4), and the key generation of [Nunatak](nunatak.md#3-key-generation) under copies (section 5).

A copied process consists of two machines that share one set of secrets. These machines are *twins*. The network can reply to each differently and subtract their answers. The variant of helped Gyre in section 4 makes an answer usable only on the one transcript that a good party has confirmed. Key generation in Nunatak does not rely on a good party, because after its name is fixed every value that a proof checks or a party opens has one true form.

*Words.* A *copy* is a clone of a running process, with its memory. A restart on an old draw also makes twins, and a restart on a fresh draw does not. A *host* is a party together with its caller.

## 1. The answer

A session lists $`m`$ parties, of which $`c`$ are corrupt and $`e`$ are honest and *hit*, that is, copied or restarted on an old draw. The others are *good*. "As printed" points to the design's own specification and proof, in which no process is copied.

1. *A bound.* Let parties open their seeds although $`k`$ parties of the session stay silent, and let an opened seed show the share beside the messages of a run that goes on. Then $`c + e \ge m - k`$ gives the shares of all hit parties, if one party is corrupt or the coordinator alone can start an opening. At $`m = T`$, the full $`T - 1`$ cheaters and one copy give the key in every design whose disclosure fixes a party's part of a nonce, or the mask of its share, that the run still spends (Theorem 1).<sup>[proof](#2-what-disclosure-cannot-bear)</sup>
2. *Helped Gyre* needs digests of dealt points and the number of groups in its transcript, sealed rounds, a name over the keys of key generation, and one of two rules for the hand-off. Within the printed bounds on corrupt parties and with signers that are named ahead, it then tolerates copies of all helpers but one and of all signers but one. With a larger quorum it tolerates a fixed number of copied helpers at the hand-off (Theorem 2, [section 4](#4-helped-gyre)).
3. *Nunatak's key generation* needs no good party. As specified, only one continuation of a run passes its checks, so copies of both honest parties reveal nothing (Theorem 3, [section 5](#5-nunataks-key-generation)).

All three results are set in a common game. Because corruption is static, a party corrupted later on must be classed as not good in every name that has a hit. Hashes behave as classical random oracles, and lasting seeds were drawn soundly. The adversary plays the network and every coordinator. It provides all later draws, copies processes between steps and launches processes from old disks, but honest memory is closed to it. An approval that is given to any process counts for its party. Each value of a transcript hash absorbs the one before it, so the values at which one process sends form a chain. When a theorem sets a budget, the game stops at the first step that breaks it, before that step's message goes out, and the adversary has not won. The game omits faults, unequal builds, timing on branches that never open, and quantum queries. Agreement is not among the guarantees: twins can store shares of distinct keys for one purpose, under distinct names.

Terms for encryption take the factor $`n_{\mathrm{enc}} = n_{\mathrm{key}}n_{\mathrm{use}}`$, where $`n_{\mathrm{key}}`$ counts the encryption keys between honest parties and $`n_{\mathrm{use}}`$ bounds the honest ciphertexts under one such key. Here a key exists before the run that uses it has a name, and copies or replays bring it into many runs. So our reductions guess both the key and the place of the ciphertext under it. Lasting and fresh keys are counted apart, and their products add.

## 2. What disclosure cannot bear

This section is a bound. It has no steps of its own, and so no table of inputs.

**The class.** A session of $`m`$ listed parties runs through a coordinator. Take a moment $`\theta`$ at which all messages of some round are in and the reply has not left. From $`\theta`$ the session can go two ways.

- *Use.* If all parties follow the protocol, the session goes on, and with chance $`p_u`$ each party $`i`$ sends its later messages $`u_i`$.
- *Opening beside $`k`$ silent parties.* Let up to $`k`$ parties fall silent at $`\theta`$, and let the reply hold a false message of one further party $`j`$. Then with chance at least $`p_o`$ each other party $`i`$ that follows the protocol sends a *disclosure* $`o_i`$ to the coordinator, which needs these values to name $`j`$.

Each chance is for all these parties at once, and both may depend on the state at $`\theta`$, which holds the random oracles. The two ways are tied by one of two conditions. Under (X) the coordinator's view with $`u_i`$ and $`o_i`$ gives the lasting share of $`i`$. Under the weaker (X′) this needs the states of all other parties of the session too. With no copies this tie is known: [Gennaro and Goldfeder, 2020](https://eprint.iacr.org/2020/540) (section 4.3) open a nonce share only while its signature share has not left, and [TALUS](https://arxiv.org/abs/2603.22109v5) (section 7.5) bars a blame step from opening a nonce after its response. Theorem 1 adds the copy.

**Theorem 1 (open or use).** Let $`c \ge 1`$ parties be corrupt, and let $`e`$ honest parties be copied once each. (a) Under (X), if $`c + e \ge m - k`$, the adversary gets the shares of all $`e`$ parties with chance at least $`\mathbb{E}[p_up_o]`$ over the state at $`\theta`$. (b) Under (X′) the same holds for $`c = m - 1`$ and $`e = 1`$, at any $`k \ge 0`$. If the coordinator alone can start an opening, (a) holds for $`c = 0`$ too.<sup>proof</sup>

*Proof.* Run honestly up to $`\theta`$, copy the $`e`$ processes and split the run into two [worlds](lower-bounds/copies.md#1-worlds-that-do-not-hear-each-other). The first holds the good parties and one process of each hit party, and all follow the protocol. The second holds the other process of each hit party. There the good parties are silent, and they number $`m - c - e \le k`$. A corrupt party plays $`j`$. The adversary plays its own parties in both worlds. By Lemmas 1 and 2 of that file the two worlds are independent given the state at $`\theta`$, and each has the distribution of a lone run. So it sees $`u_i`$ and $`o_i`$ for each hit $`i`$ with chance $`p_up_o`$. In (b) it also holds the states of all others. $`\square`$

The attack needs an approval only if the use does. It needs that honest processes share nothing but the network, so a counter or a log that survives copies lies outside the bound. In (b), at $`m = T`$, the share and the $`T - 1`$ corrupt shares give the key. Votes, echoes, seals and shares that are masked anew for each batch do not help there, since each rests on a peer and all peers are corrupt.

Condition (X′) is mild. It holds once the disclosure fixes a value that the use goes on to spend: the party's part of a nonce, at one approved message, or the mask of its share, at none. [Limits A and C](../security/randomness.md#5-limits-without-a-good-party) already lose the key in this setting, from two uses of a nonce, for nonces that are prepared ahead or made of free pieces. Theorem 1 also covers signers whose nonce is a checked function of the message, which escape both limits. Such a signer bears copies only if its disclosures miss (X′), as when it finds cheaters by proofs, opens only a key that it shares with the accused party, or discloses to a judge that is never corrupt.

## 3. Tracked Moulin

[Tracked Moulin](../specs/moulin-tracked.md) identifies cheaters by having parties open their seeds. One twin can open what the other is still using. As specified, the protocol satisfies (X) of [section 2](#2-what-disclosure-cannot-bear) with $`k = m - 1`$, and the coordinator alone can start an opening, with no party $`j`$: a party exits when the coordinator asks, its opened seed determines its mask, and the key step shows its share minus that mask. This puts the protocol under Theorem 1 (a) at $`c = 0`$, by which each session with one copy leaks the share of the hit party. Hits accumulate across sessions. Copies made one at a time deliver the key after $`T`$ sessions, even though no party is corrupt. The specification answers by making the caller responsible for ensuring that no process is copied.

A model with threshold 3 of 5 and sessions of three stages this attack: a copy exits while the run commits. It idealizes signatures, proofs and the checks of the engine, and it seals rounds, leaving the exit as the only event that shows the mask. When exits are made on request, three sessions with one copy apiece give up the key even with zero corrupt parties. A variant makes an exit wait for $`m - k`$ signed votes to end the run, one of them its own, and lets no process both vote and commit. Under that rule the key falls to one copy in a session plus two corrupt parties at three votes, or plus one at two votes, the case $`c + e = m - k`$, and the attack fails with one corrupt party fewer.<sup>[measured](../code/calc/security/resets-moulin-tracked.py)</sup> Votes stop this attack but leave the others standing: [the attacks](../security/randomness-other.md#tracked-moulin) describe how a copy also releases its share through the audit, the label of a response, a false sum in the engine and false keys. By Theorem 1 (b), when $`m = T`$ and there are $`T - 1`$ cheaters, one copy costs the group its key at any number of votes.

## 4. Helped Gyre

### 4.1 The variant

At most $`h`$ of the $`M`$ helpers are corrupt, and each sharing has $`\kappa`$ slots. A set $`H'`$ of senders passes groups of $`\kappa`$ attempts, under a label, to a set $`S`$ of $`T`$ signers. Each batch already runs on all helpers, its only draws are public nonces, and it discloses nothing. Two things are missing: a transcript that fixes a helper's state, and a cover on rounds that no echo guards. This variant drops the base's duties on fresh seeds, new tasks, one number of groups for a task, one process and a count that never goes back. Table H lists the tests.

**H1. A digest that fixes the state.** With each round of dealt points the coordinator sends all helpers $`M`$ digests, one for each helper of all points that this helper is handed, and the list enters the digest. $`\mathsf{rid}`$ also hashes the number of groups. With three helpers at $`h = 1`$ no point is handed, so the lists do not show this number. A helper that starts again on its old draw with fewer groups would then stand at the true digest, and the masks of its kept shows would be bits of a later nonce.

**H2. Seals.** A helper seals each of its messages that does not follow an echo on the digest that it reads, mirroring [the sealed form of the compiler](../security/randomness.md#4-compiler): at digest $`d`$, helper $`i`$ sends the coordinator, for each other helper $`j`$, a tag $`a_{i \to j} = F(K^{\mathrm{tag}}_{ij}, i, j, d)`$ of 32 bytes, and transmits its message plus the stream $`G(d, i, \kappa_i)`$ under the key $`\kappa_i = \bigoplus_j a_{j \to i}`$, the sum of the tags toward it, at a length fixed by the digest and without a check value. Both ends of a pair hold its tag key, which lets helper $`i`$ compute $`\kappa_i`$ itself, and the coordinator opens the seal after collecting all tags toward $`i`$. Tag keys $`K^{\mathrm{tag}}_{ij}`$ are 32 bytes long and are derived from the pair keys under a new label, or from the run keys in key generation. The input of this hash also holds both numbers, the lower first, and $`\mathsf{kid}`$, or the name in key generation, so that one call tests the keys of one pair. On the key alone it would test up to $`R_kM(M - 1)`$ hidden keys, which the term in $`6Q_o`$ of Theorem 2 does not cover. $`F`$ and $`G`$ each bear a unique label. In a signing batch, sealing covers the 13 rounds of the program (8 at $`\kappa = 1`$), the message with the check's dealings, and the kept shows of each fold. In key generation, sealed messages also include the points of $`\rho`$ and $`\mathbf{t}`$ with their MACs, and everything step 5 sends to holders. MACs that take only public inputs are sent as printed, as is the first dealing, with $`\mathsf{rid}`$ as its sole input.

**H3. The hand-off,** in one of two forms. The form and $`e_0`$ belong to the committee: the printed name and $`\mathsf{kid}`$ hash them with the shape, each party keeps them in the record of its key, and a user compares them with its own record. So the stored string and each report hold them after the shape. (a) The committee names a count $`e_0 \lt M - h`$, and all parties ask for $`2\lvert H'\rvert \gt M + h + e_0`$. (b) The first message of a signing batch names $`T`$ distinct holders $`S`$ with a nonce of each, $`\mathsf{rid}`$ hashes both, and the batch serves these only. No helper runs a signing batch without them. A signer keeps its nonce in memory over several takes, with a mark for each group that it has taken. [TALUS](https://arxiv.org/abs/2603.22109v5) (section 7.3 and Remark 1) also ties each prepared nonce to one set of $`T`$ signers ahead, so that an honest member of this set keeps it to one use, and it asks for a mark that no rollback undoes. Form (b) stores no mark: $`\mathsf{rid}`$ hashes the signers' nonces, so a restart on a new draw, which loses the marks, cannot take from the batch.

Neither the form nor $`e_0`$ is kept by the base's code, whether in its stored string or in its reports.

**H4. Key generation.** The key $`k_{ij}`$ of step 0 and its MAC also read the two ciphertexts behind this key. After step 0 each party, holders included, sends as its first nonce the digest of all keys and ciphertexts that it sent and received. The printed name, of the task and the committee, serves in step 0 only. From then on the name hashes the printed one and these nonces, and takes its place in the digest and in $`\mathsf{kid}`$ too. The lasting pair keys, the run keys, the lock keys $`K_i`$, the blinds and the private seeds $`s_j`$ all hash it. The second batch takes no nonce, and its name hashes the run's digest. The dealing of $`K_i`$ rides beside the first dealing of the first batch, and so does a MAC on the name from each party to each other, in its direction. A party keeps its fresh seed and the secrets of step 0 until it has formed these values, and then erases them. The hash of each later nonce, of a helper or a signer, also reads $`\mathsf{kid}`$.

**Table H.** The inputs of the variant, read by [the rule for such tables](../specs/definitions.md#descriptions-inputs-and-parameter-sets). The base is [the protocol](gyre-helped.md#2-the-protocol) with [its specification](../specs/gyre-helped.md), and each field has the length and range of section 11 there. The *shape* is that of the base, with the form and $`e_0`$. A refusal closes a run where the base says so, and the proof allows for each refused try, since a copy can try again. The last column names [one-line changes](../code/gyre-helped/tests/mutants.tsv) to the code of the base that drop the test and that its tests refuse.

| Step | What comes in | Read as | Source and test | Code |
|-|-|-|-|-|
| load, at a helper or holder | guard, role, number, $`\mathsf{kid}`$, list of parties | trusted | the host's record | |
| | the stored string | as the base | it holds the shape, with form and $`e_0`$ in range (the code has neither); each later step takes keys, sizes, levels, program, $`\rho`$, $`\mathbf{t}`$, form and $`e_0`$ from it | stored-seal, stored-kid, pin-shape, other-geometry |
| | count of nonces | free | an old disk brings an old count | |
| *Batch:* task | task | as the base | the caller's | batch-task |
| | number of groups, seed | free | from the caller; the number within the cap of the base | |
| | $`S`$; its nonces | picked; free | under (b) $`T`$ distinct holders of the key, with a nonce of each; no such field under (a) or in key generation | |
| | own nonce | formed | private seed, $`\mathsf{kid}`$, number, seed and task | |
| name | nonces of helpers | as the base | $`M`$; its own stands | own-nonce |
| | $`\mathsf{rid}`$ | formed | $`\mathsf{kid}`$, task, number of groups, the nonces, and under (b) $`S`$ with its nonces | rid-kid, rid-nonces |
| take a dealing | padded points | free | the counts that shape and number give, and for the check also the slots in the digest | value-range, padding |
| | 32 bytes beside the first dealing, and at the own place of an echo | free | dropped; no digest takes them | |
| | list of digests | tested; free | $`M`$; its own is that of the points as handed, in the order of the dealers; then the list enters the digest, before any point is read, and this names run and receiver | |
| | echo, before the check's dealings | as the base | on the digest before the list | echo-first |
| send a sealed message | none | formed | one message at a digest; $`\kappa_i`$ from the keys with all $`M - 1`$ other helpers; a tag names digest, sender and receiver; tags leave with the message, after all tests of the step | |
| a round; a fold | slots | free | they enter the digest; a void slot changes no length of a round of the program | round-digest |
| a coin; the last opening | echo | as the base | points leave after all $`M - 1`$ MACs on the own digest and stage | echo-dealt, echo-fold, echo-sealed |
| | lists | as the base | $`M`$; its own stands; fit; product; test of degree; they enter the digest | coin-own, coin-fit, last-own, last-product, degree-test |
| pass | echo | as the base | | echo-last, outputs-early |
| *Hand-off:* sender, signer | groups, $`S`$, level, $`H'`$ | as the base | all rules of the base, in both forms; under (a) the count with $`e_0`$ | groups-distinct, signer-count, signers-distinct, level, senders-majority |
| sender | $`\mathsf{kid}`$, $`\mathsf{rid}`$, $`\mathsf{pub}`$, marks | as the base | its own passed batch | sender-kid, group-spent |
| | $`S`$ and its nonces | formed under (b) | those that $`\mathsf{rid}`$ hashes; under (a) the nonces are free | |
| give a nonce | seed | free | hashed with the private seed, $`\mathsf{kid}`$, number and count; the raised count is stored first | |
| take | own nonce | picked | live in this process; struck now under (a) | nonce-live, nonce-struck |
| | nonces of the other signers; form of $`\mathsf{pub}`$ | free; as the base | they enter the label; tested before the strike | |
| | $`\mathsf{rid}`$, $`\mathsf{pub}`$, MAC | tested | the MACs of all of $`H'`$ on the label that it forms | take-mac, label-shown |
| | groups, under (b) | tested | none has a mark under this nonce and $`\mathsf{rid}`$; it marks them once the MAC holds, in the same act, and marks go only with their nonce | |
| *Signing:* rounds 1 to 3 | attempt, $`M'`$, replies | as the base | approval, stage, ranges, Test; pads on the own $`d_r`$ | approval, stage, chain-message, chain-reply, signer-test |
| *Key generation:* start | committee with form and $`e_0`$ | trusted; tested | from the caller; the bounds of the base, no key twice, and $`0 \le e_0 \lt M - h`$, with 0 under (b); the printed name hashes it | run-committee, level-bound |
| | lasting seed, own number | trusted; tested | from the caller; its key stands at this number | own-key |
| | task, fresh seed | free | from the caller; the task in the first message is equal | key-task |
| links | first ciphertexts, fresh keys | free | the input checks of FIPS 203; coins hash the peer's key | coins-peer |
| | second ciphertexts | tested | the MAC under $`k_{ij}`$, on the own name, keys and ciphertexts, before it decapsulates | link-mac, link-keys |
| name | nonces of all parties | tested; free | one for each party, in order; its own stands, also at a holder that is no helper | |
| | MACs on the name | tested | of all other parties, under the lasting pair keys, on sender and receiver; a helper tests them before it takes a dealing, and a holder that is no helper before it stores | |
| batches | names | formed | the first from the name and the helpers' nonces, the second from the name and the run's digest, each with its word | |
| | all else | as the base | with the rows on batches above; the list of the first also covers the points of each $`K_i`$ and blind | |
| test of form; $`\rho`$; $`\mathbf{t}`$ | coin, echo, lists, MACs | as the base | | form-own, level-lanes, seal-own, seal-mac, opened-fit |
| store, at a helper | echo on $`\mathsf{kid}`$ | as the base | tags for step 5 are made before the run keys are erased | kid-mac |
| store, at a holder in setting B | $`\rho`$, $`\mathbf{t}`$, digest, points | as the base | MACs of all $`M`$ helpers on the $`\mathsf{kid}`$ that it forms | hand-mac, holder-forms-kid |
| *A user* | reports of $`T`$ holders | as the base | the shape, with form and $`e_0`$ (which the code lacks), is that of its own record | |
| *The coordinator* | $`\mathsf{kid}`$ or the name, shape, task, number of groups | trusted | its own record; it forms each digest from all that it sent to all | |
| | tags, sealed messages; all else | free; as the base | it holds no key and names nobody | |

| Change | Bytes up | Bytes down | Other cost |
|-|-|-|-|
| H1 | none | $`64M`$ in each of two rounds of a batch | |
| H2 | $`32(M - 1)`$ in each of 19 rounds, at five folds | none | one stream for each round |
| H3 (a) | none | none | fewer silent helpers at the hand-off, where $`\kappa`$ is small |
| H3 (b) | 64 at a signer, earlier | $`64T`$ beside the task | the batch serves only $`S`$, and ends at a restart of a signer |
| H4 | 32 for each other party, and 64 at a holder that is no helper | 32 from each other party, and up to $`64(M + N)`$ | once for a key |

At $`M`$ = 13, 25 and 100, the extra traffic of a helper over a batch is 7.3, 14.6 and 60.2 kB out and 1.7, 3.2 and 12.8 kB in. No round is added. Wherever packing already requires many senders, form (a) adds no cost. With $`M = 25`$ and $`h = 8`$, and the key at its lowest level $`\kappa' = \kappa`$, the printed rule prescribes 17, 21 and 25 senders for $`\kappa`$ = 1, 3 and 5, a choice that tolerates 0, 8 and 16 copies, and 18 senders tolerate two copies at $`\kappa = 1`$.<sup>[computed](../code/calc/security/resets-moulin-tracked-numbers.py)</sup>

### 4.2 The claim

An honest helper is *good* for a batch, or for a key generation, while the digests at which its processes have sent form one chain. An honest signer in $`S`$ is good for a label while this holds for the digests $`d_r`$ of each attempt, that is of each slot of a group under this label, whatever messages and replies it meets. A round *closes* on $`d_r`$ once each honest signer has sent there, and a label is *used* once round 1 of one of its attempts closes.

The budget has three parts. Each name on which an honest helper has dealt has a good helper. Each label that an honest signer has taken has a good signer. Under (a), for each group at most $`h + e_0`$ helpers are corrupt or have sent it under two labels. Under (b), each batch has an honest signer in $`S`$ whose processes take no group under two labels. The budget is asked only of keys whose committee keeps its bounds, and under (b) only of batches from which an honest helper has sent. Under other committees $`\mathcal{B}`$ below runs the real code, on keys and seeds that hash the printed name of that committee.

A party that is not hit keeps its part. A new draw gives a new nonce, so by the test of its own nonce one process of a helper joins a name, and it takes each step once and marks each group that it sends. A signer takes only on a nonce that is live in its process, strikes it under (a) or marks the groups under (b), and answers each round once. A restart on a new draw holds no nonce of the batch. A key counts once all honest helpers have sent their points of $`\rho`$ on one digest, if its committee keeps its bounds as printed, and a message is signed once round 1 closes on it.

The *core* is the printed protocol after [step 1 of its proof](gyre-helped.md#5-proof). Keys of honest pairs and private seeds are uniform and new for each key generation, and the adversary names the keys of all other pairs. It picks each name of a run, batch or label, and a party joins a name once. A batch's digest takes in one further string at each of its two dealings, as the lists of H1 do. The first dealing does not wait for the points of $`K_i`$, which the printed proof needs only before the coin of the test of form. The core is defined in full [there](gyre-helped-resets.md#1-the-core), for short masks, one level for a key and no reuse of nonces. In the symbols of [the printed theorem](gyre-helped.md#4-the-theorem), with $`n`$ the count in its $`\varepsilon_c`$, its bound is $`R_k[\mathsf{Adv}^{\mathsf{stock}} + 3Q_s\mathsf{Adv}^{\mathsf{mask}} + \varepsilon_s] + (Q_b + 3R_k)n/q^{16} + (Q_o + Q_sT)/q^{11} + Q_o/q^{16}`$.<sup>[proof](gyre-helped-resets.md#2-the-bound-on-the-core)</sup>

**Theorem 2.** Take the four changes of section 4.1, the budget above and static corruption, and let long-term keys be shown at the start, their seeds serve this variant alone, and each key have one level. For each adversary there is a $`\mathcal{B}`$ against the core, with

```math
\mathsf{Adv} \le \mathsf{Adv}^{\mathrm{core}}(\mathcal{B}) + n_{\mathrm{enc}}\mathsf{Adv}^{\mathsf{KEM}} + \frac{6Q_o + n_{\mathrm{ct}}^2}{2^{256}} + \frac{n_{\mathrm{k}}^2/2 + n_{\mathrm{k}}n_{\mathrm{ct}}}{2^{249}} + \frac{Q_o^2}{2^{512}},
```

where $`Q_o`$ counts the oracle calls of anyone, each test of a MAC included, also by twins, $`n_{\mathrm{ct}}`$ the honest encapsulations on distinct coins, and $`n_{\mathrm{k}}`$ the ML-KEM keys that honest code makes on distinct draws. The core counts names, so $`R_k`$ and $`Q_b`$ count names of key generations and batches, and $`Q_s`$ counts each attempt once.<sup>[proof](gyre-helped-resets.md#3-the-variant)</sup> Copies that are made before a name open new names inside the budget, so no operator bounds $`R_k`$, and each doubling takes a bit. ML-KEM-1024 tolerates a factor of $`2^{58}`$, which $`n_{\mathrm{enc}}`$ passes near $`2^{18}`$ starts per party at 128 parties.<sup>[estimated](../security/margins.md#reserves)</sup> For $`N_p`$ parties with $`s`$ starts each, the network can show each of the $`N_ps`$ fresh keys at $`N_p - 1`$ places of each start, so $`n_{\mathrm{enc}}`$ is about $`N_p^3s^2`$. $`\mathsf{Adv}^{\mathsf{KEM}}`$ holds the failure rate $`2^{-174.8}`$, which at this factor is an [online error](../security/margins.md#online-errors) of $`2^{-116.8}`$.<sup>[computed](../code/calc/terms/moulin_strong.py)</sup>

The proof below is set in the game of section 1, which stops when the budget is broken. [Section 3 of the file on the core](gyre-helped-resets.md#3-the-variant) prices the stops and maps the moves of $`\mathcal{B}`$ onto those of the core. It also generalizes the bound to a budget that must hold for each key separately, in a game that continues after a break ([section 6](#6-limits)).

*Proof. Links.* Stop at a collision of digests or of honest ciphertexts on distinct coins, at two equal ML-KEM keys from distinct draws, at a fresh key met before it is shown, at a call that names a digest before the hash gives it, and at a call that holds a whole lasting seed $`(d, z)`$, with the hashes G and J of FIPS 203 among the oracles. Each distinct fresh seed then gives independent keys and coins. Replace the secret of each honest ciphertext to an honest key, with the decapsulation oracle for all others. A copy of such a ciphertext in another pair or run decapsulates to the new secret. A key $`k_{ij}`$ before the name hashes the secret of its holder's own ciphertext to the peer's authentic key, so it is hidden at every process, whatever ciphertext came in. Stop if a process accepts a MAC that no process of the honest peer made. So a process that passes step 0 holds, for each honest peer, the two fresh keys and ciphertexts of one draw at each end.

Its nonce fixes all that it holds, and keys that hash the name are uniform for each name. Two honest parties on one name may still have talked to different draws of each other. Then their keys are independent and both stop at the MAC on the name. Until then they have only dealt, and a dealing looks the same on either key. Stop at a call that holds a hidden key, or a tag or a sum of tags before it is out. These are the four terms of the printed step and two more. A call on a nonce names $`\mathsf{kid}`$ and a party, so it tests one private seed.

*One state.* By Table H each input of a helper comes from the key that $`\mathsf{kid}`$ fixes, or enters the name or the digest before the helper next sends. So twins at one digest send the same bytes. A signer's values follow from the label and its stored share. In setting B, where helpers hold no key, a holder may have stored several *versions* of its share, since corrupt helpers can send twins other points in step 5. Honest points are the same, and MACs fix $`\mathsf{kid}`$, $`\rho`$ and $`\mathbf{t}`$. So versions differ by a shift that the messages of corrupt helpers give.

*Helpers.* Call a digest full once all honest helpers have sent there. Full digests lie on the chain of a good helper, and an echo passes only at a full digest. $`\mathcal{B}`$ keeps one process of the core for each helper and name. It draws tags and the MACs between honest parties itself, as uniform strings in a table, and hands the core's processes the core's own MACs. Under the seals of H2 it sends uniform strings until a digest is full, and then feeds the reply to the core's processes and programs $`G`$ to their answers. At a digest that is not full some honest helper has sent no tag, so each honest seal stays shut; by the stop on tags and their sums, no programmed point was called before, and each process of the core gets each round once and in order. A message that follows an echo stands on the chain, so $`\mathcal{B}`$ feeds the process at once. All refusals read counts, fits, MACs, public values or the helper's own list, after an echo or beside MACs on the digest, so $`\mathcal{B}`$ decides them on every branch.

*Hand-off.* A sender's values are masked by the stream of an honest signer, so $`\mathcal{B}`$ sends uniform $`m_a`$ under any label. Two used labels share no group. Under (a) both were taken on the MACs of all their senders, who share more than $`h + e_0`$ helpers. Under (b) an honest sender tied each to the $`S`$ that $`\mathsf{rid}`$ hashes, so one signer took both. At the first use of a label $`\mathcal{B}`$ feeds it to the core's senders and signers and gets values $`y_a`$. It then moves the share of one honest signer in slot $`s`$ by $`\sum_a L_{s,a}(y_a - m_a)`$. This is exact, since it renames that signer's streams, which show nowhere else.

*Signing.* A round of an attempt closes on one digest, that of a good signer. $`\mathcal{B}`$ sends uniform values until then. At the closing it feeds all honest processes, and sets the last message so that the honest sum is the core's, plus the move above and the shifts of the versions that sent first. All three messages are linear in the shares, with factors that the digest fixes, and $`g_j`$ and $`K_j`$ are the same in all versions. So a twin at the same digest sends the first message plus a known term. Test reads public values. Pads between honest signers never show, so nothing is programmed.

*Free fields.* Seeds, counts, tasks, the number of groups and the nonces and digests of others enter names and digests only, and the core lets the adversary pick these. False points and slots are inputs that the core tolerates, and they reach it on one chain. A first ciphertext or fresh key from the network meets the MAC of step 0. Honest parties on one name hold one form and one $`e_0`$, so the budget is read on these. A set that breaks the rules on $`S`$ gets no hand-off, since each sender tests them. $`\square`$

### 4.3 What dropped rules give away

A *play* is one attack. On a model with $`h`$ corrupt helpers, in which the KEM, the first pass of links, the check and the rest of the circuit are ideal, each play gives the key in the cases of the third column and fails in those of the fourth. The first two plays need one approved message, the third none, and the plays on the hand-off two, with good signers.<sup>[measured](../code/calc/security/resets-gyre-helped.py)</sup>

| Play | $`(M, h, \kappa)`$ | Key recovered | Play fails |
|-|-|-|-|
| one copy on a false dealt point | (7, 2, 2), (25, 8, 5) | as printed; without H1; without H2 | H1 and H2 |
| 23 copies on false squares, with true dealings | the same | as printed; without H2 | H2 |
| key generation, one copy on another run key with a corrupt dealer | (5, 2, 1), (25, 8, 1) | H1 and H2 without H4 | H4 |
| one group under two labels | (7, 2, 1) | 5 senders, 1 copy; 6 senders, 3 copies | 5 senders, no copy; 6 senders, 1 or 2 copies |
| the same | (25, 8, 1) | 17 senders, 1 copy; 18 senders, 3 copies | 18 senders, 2 copies |
| the same, all five honest helpers copied after the check | (7, 2, 1) | signers named late | signers named ahead |

The count in (a) is exact by [Limit D](../security/randomness.md#5-limits-without-a-good-party). The good helper and the good signer are both needed, by cases B and A of [the attacks](../security/randomness-other.md#helped-gyre).

**The tests of Table H.** [A toy](../code/calc/variants/gyre_copies_inputs.py) plays the attacks of Table H′ over $`\mathbb{F}_q`$, with two rounds of signing, a check with a fold of 16 chunks, a last fold and the test of degree, and an ideal KEM. A nonce has twelve bits, and a response is the nonce plus a scalar times the key.

**Table H′.** What each dropped rule gives away, with no more hit parties than the budget tolerates, with at most $`h`$ corrupt helpers and $`T - 1`$ corrupt holders. In the plays on the shape that give the key, callers give parties another form or $`e_0`$ than the user's record holds, and the budget is read on this record.<sup>[measured](../code/calc/variants/gyre_copies_inputs.py)</sup> Not every rule or test has a row. All 67 plays fail under all rules, and each works with the rule of its row dropped. Copies are counted at the toy's sizes.

| Step | Rule dropped | What showed or passed | Copies |
|-|-|-|-|
| name | the number of groups in $`\mathsf{rid}`$ | the key among three helpers, and not among five | 1 |
| | the own nonce | the key | none |
| dealings | the own digest; the list in the digest | the key | 1 |
| | the same, on the check's dealing | a batch passes whose nonce has each bit at the weight 4,096, and one response on such a nonce gives $`\mathbf{s}_1`$ | $`M - 2h`$ (1 at $`M = 5`$, 3 at $`M = 7`$, with $`h = 2`$) |
| seals | on rounds; on folds; sender and receiver in a tag; tags of all helpers | the key | rounds 1 or 6; folds 4; sender and receiver 6; tags of all helpers 6 |
| digest | slots enter it; lists enter it | the key | 6; 4, or none |
| order | each step once; the echo before the last opening | the key | none; 39 |
| coins | the echo before the first coin; the echo after a fold | a false value; a nonce with each bit at the weight 4,096; both by tries on the toy's small coin | 1 |
| last opening | the own list; the fit; the product; the last echo | a false nonce with each bit at the weight 4,096, so that one response gives $`\mathbf{s}_1`$ | none |
| hand-off | the count of senders, with and without $`e_0`$; distinct senders; marks of spent groups; the senders' MAC at a signer (two slots among 11 helpers); a live nonce | the key | none |
| form (a) | $`e_0`$ in the count; $`e_0`$ from the key; $`T`$ distinct signers | the key | 1 |
| form (b) | no batch without $`S`$; $`S`$ in $`\mathsf{rid}`$; the test of $`S`$; the test of its nonces, after a restart of a signer; marks of taken groups | the key | 4 of 5 honest helpers |
| | $`T`$ distinct holders in $`S`$ | a batch with no honest signer | none |
| | the senders' MAC at a signer; marks after this MAC | a batch that never signs | none |
| signing | one answer; the approval | the key; a response | none |
| | message, and reply, in the pads | the key | 1 signer |
| links | the MAC on fresh keys | the key | none |
| | nonces in the name | the difference of two keys | a helper and a holder start twice |
| | nonces in the name and in the name of the first batch (both dropped); the own nonce | the key | 1 |
| | the MAC on the name; its direction | unequal pair keys at two holders | two holders start twice |
| shape | form and $`e_0`$ in the printed name | the key | all start twice; then 1 |
| | form and $`e_0`$ in the printed name and in $`\mathsf{kid}`$ (both dropped); in reports | the key | 1 |
| | $`e_0 \lt M - h`$ | a key that never signs | none |
| outputs, with nobody corrupt | the tests on $`\mathbf{t}`$; the MACs at a holder | a false $`\mathbf{t}`$; a false share | none |

The proofs also read the seals on the check's dealings, on $`\mathbf{t}`$ and on step 5, the echo before the check's dealings and the echo on $`\mathsf{kid}`$. They do not read two hashes that repeat what the name holds: the nonces in the name of the first batch, and form and $`e_0`$ in $`\mathsf{kid}`$. The attacks on coins try digests until the coin is a root of the error. They need coins in $`\mathbb{F}_q`$ and show no move on the printed coins.

## 5. Nunatak's key generation

### 5.1 The form

We take [section 7 of the specification](../specs/nunatak.md#7-key-generation-and-import). The dealer $`D`$ sends values $`\mathbf{o}^{(2)}`$ to the second signer $`E_2`$, and the signers $`E_1`$ and $`E_2`$ exchange $`\mathbf{d}_1`$ and $`\mathbf{d}_2`$. Proofs 0, 1 and 2 check these three messages, each before the two parties that did not send it. The specification has the two rules that [the attacks](../security/randomness-other.md#nunatak) ask for: the name $`\mathsf{sid}`$ hashes all keys and ciphertexts, and the tags of signer $`E_\epsilon`$ and the salt of its proof read a digest $`\delta_\epsilon`$ of its dealt values. All three proofs take their coins by Fiat-Shamir. Three more rules cost no byte and no round, and the specification has all three, and its seed also reads the roles and the party's number.

- **N1.** A party's seed hashes its draw with a lasting secret of its identity, so that a known source opens no pair key ([Theorems 5.1 and 5.2](nunatak-resets.md#5-key-generation) give IND-CPA for the specified form and treat the form with no list). It also hashes the three identity keys in the order of their numbers, each with its length, since $`\mathsf{sid}`$ does not name them. Round 1 takes the list that the seed hashed. Otherwise strangers can sign the old messages toward a twin on their own list. The twin then stores the share of an honest place under this list, and an approval for the strangers' key serves the true one. Played on the crate with the list dropped from the seed, or with another list in round 1, the twin keeps a share and its approval signs under the true key; as built, the run stops at a MAC.<sup>measured: [crate](../code/experiments/attacks-nunatak/tests/keygen_peers.rs), [variant](../code/experiments/attacks-nunatak/variants/list-in-seed.out), [toy](../code/calc/variants/nunatak_copies_inputs.py), [as built](../code/nunatak/tests/binding.rs)</sup>
- **N2.** The pair key $`K_J`$ is $`F(\mathsf{ss}_J; \mathsf{sid})`$ for the link's shared secret $`\mathsf{ss}_J`$, under a label of its own, so that a repeated seed does not tie two signing keys to one pair key.
- **N3.** The tag of a message that carries a verifier's last values, its *final*, also reads the chain of digests of that proof. The two verifiers then compare whole chains, where the test of the proof compares last points of 253 bits.

We drop two duties of the caller: that a seed is fresh under a clock that grows, and that no state is copied. A third duty is weakened. Rounds 0 and 1 stay authentic in this sense only: a message that a party accepts from an honest peer was sent by a process of that peer, in this round of some run of these three parties under the same numbers. The specification authenticates round 1 alone, over a digest of round 0. This gives the same sense to both rounds for a process that names a session, and before that a process has only encapsulated, on coins that hash the key.

**Table N.** The inputs of a party with its caller, read by [the rule for such tables](../specs/definitions.md#descriptions-inputs-and-parameter-sets). The base is section 7 of the specification. Numbers of rounds, senders and lengths follow from the own number and the roles. A refusal closes the run, and the proof allows for each refused try, since a copy can try again. The last column names tests of the code of the base, in [keygen.rs](../code/nunatak/tests/keygen.rs), [binding.rs](../code/nunatak/tests/binding.rs) and [store.rs](../code/nunatak/tests/store.rs), by their first words.

| Step | What comes in | Read as | Source and test | Code |
|-|-|-|-|-|
| start | lasting secret, own identity key | trusted | the store of the identity | |
| | three identity keys | trusted; tested | from the caller, with three distinct holders; none is empty and no two are equal | round one runs through |
| | number | formed | the place of the own key in the list | |
| | roles | free | a permutation of the three parties; they enter the run digest and $`\mathsf{sid}`$ | the digest reads the order |
| | draw, clock | free | they enter the seed and the fresh string | |
| round 1 | list | formed | the one that the seed hashed | a clone on a list; the own seed reads |
| | fresh strings | free | 32 bytes from each peer | |
| | encapsulation keys | as the base | the test of FIPS 203; coins hash the key | |
| | run digest | formed | roles, list, its own message from memory and the two that it took | the head and sid |
| | coins of the authentication | free | hashed with the signing key and the text, as in ML-DSA; or the MAC is a PRF | |
| round 2 | two messages of round 1 | tested | each whole, under the key at its sender's number; label, the sender's number and the run digest are those that it forms | the caller checks; a signature on the head; a head names; a digest over other |
| | ciphertexts | free | decapsulated after these tests | |
| | $`\mathsf{sid}`$, pair keys, values of seeds, $`\delta_1`$ and $`\delta_2`$ at $`D`$, the own $`\delta_\epsilon`$ | formed | its own messages come from memory; $`\delta_2`$ reads the dealing as taken | a copy that gets another |
| each later message | body | tested | the tag, under the key for pair, $`\mathsf{sid}`$, round and sender, on heads that it forms; the pad follows from the tag | a dealer that rewrites; a signer that rewrites; a round refuses |
| | each value in a body | tested | below $`q`$, so it has one form | an import refuses malformed (the reader of packed values) |
| round 3, at $`E_2`$; round 4, at $`E_1`$ | $`\delta_\epsilon`$ of the other signer | free | from the head of its first body, and kept for its later tags and its salt | a digest other than |
| | $`\mathbf{o}^{(2)}`$, $`\mathbf{d}_1`$, $`\mathbf{d}_2`$, levels | free | their proof tests them before an opening leaves | a consistent false statement (in [src/keygen.rs](../code/nunatak/src/keygen.rs)) |
| | digests and coins at a second verifier | formed | from the bytes that passed; the salt of proof 2 reads $`\delta_2`$ only | a false proof message |
| rounds 3 and 4, at a first verifier | six digests | free | they give its coins and the head of both finals | the same |
| rounds 4 and 5 | the other final | tested | the tag on the own chain; equal last points; the test of the proof; $`E_1`$ tests proof 0, and $`D`$ proof 1, before a final of proof 2 leaves | a false final; a verifier that sends; a false dealt value; a false d1 |
| round 5, at a signer | none | formed | openings of $`\rho`$ leave after both of its tests | |
| rounds 6 to 8 | value and keyed hash of the missing piece | tested | the hash under a key that the sender of the value lacks; $`D`$ opens nothing before it has taken $`\rho`$ | a false opening; a false hash |
| last delivery | echoes; piece hashes | tested | each echo on the own $`\mathsf{sid}`$, $`\rho`$, $`\mathbf{t}`$ and common piece; the two hashes are equal | a changed echo; a false seal |
| store | own records under $`\mathit{tr}`$ | as the base | no second share under a $`\mathit{tr}`$ from a generation; list, job and $`\mathsf{sid}`$ go under the authentication of the share, before a report leaves | |
| load | the stored share, with list, job and $`\mathsf{sid}`$ | as the base | under the caller's authentication | parts of another share (the digest only) |
| a reader of reports | three reports | as the base | each under the key at its number; list and job of its own record; one pk and one $`\mathsf{sid}`$ | |
| the relay | all messages | free | it holds no key and names nobody | |

### 5.2 The claim

Nunatak's batches and signing are treated in [the attacks](../security/randomness-other.md#nunatak); what this file covers and leaves aside for Nunatak is set out under Limits.

The argument repeats the one for [deterministic signers](../security/randomness.md#4-compiler). After $`\mathsf{sid}`$ is fixed, every value that a proof checks or a party opens has one true form, and no step that could expose a secret goes ahead until a proof shows its inputs to be true. A second branch is then left with two courses, rejoining the first or stopping, and everything it sends before that is hidden or fresh.

**Theorem 3.** Fix a list with at most one corrupt party, whose honest parties may also run on any other lists. Let the adversary supply their draws and copy them at will. Then the claims of the [printed Theorem 3](nunatak.md#3-key-generation) hold for the steps of the specification's section 7 with N1 to N3, for all names at once. A straight-line simulator takes one pair $`(\rho, \mathbf{t})`$ of a stock key for each name on which an honest process on this list opens a piece of $`\rho`$. All processes that store a share under such a name at the number of an honest party hold this list and two pieces of one sharing of that key, the same at all processes at one number. A process at the number of the corrupt party is outside this claim ([section 5.3](#53-what-must-not-change)). With $`Q \ge Q_p`$ oracle calls by anyone, $`Q_p`$ steps of honest processes and $`n_{\mathrm{enc}}`$ as in [section 1](#1-the-answer), the error is at most

```math
\mathsf{Adv}^{\mathsf{auth}} + n_{\mathrm{enc}}(\mathsf{Adv}^{\mathsf{cca}} + \delta_{\mathrm{KEM}}) + \frac{Q}{2^{240}} + \frac{32QQ_p}{2^{256}} + \frac{8Q^2}{2^{512}} .
```

Here $`\mathsf{Adv}^{\mathsf{auth}}`$ is the chance that the weakened duty fails. A bound for one key takes the number of these names as a factor. Each copy before round 2 can give a new name, so a caller's cap on stopped runs does not bound it.<sup>[proof](nunatak-resets.md#5-key-generation)</sup> ML-KEM-1024 tolerates $`n_{\mathrm{enc}}`$ up to $`2^{58}`$, which is about $`2^{27}`$ starts per party.<sup>[estimated](../security/margins.md#reserves)</sup> At this count the term in $`\delta_{\mathrm{KEM}} = 2^{-174.8}`$ is an [online error](../security/margins.md#online-errors) of $`2^{-116.8}`$. The term in $`QQ_p`$ uses up the reserve of a 256-bit key, in gates, near $`Q_p = 2^{65}`$. Since $`Q \ge Q_p`$, it is at least $`2^{-123}`$ at $`Q_p = 2^{64}`$, with no call by the adversary.<sup>[estimated](../code/calc/terms/moulin_strong.py)</sup>

The proof is [section 5 of the proofs under copies](nunatak-resets.md#5-key-generation), in four steps. First, the keys of honest pairs become uniform for each name, and an honest process refuses any tag, keyed hash or echo that no process of its honest peer made. Second, by N3 an honest verifier tests only a final that the other honest verifier made on the same chain, so a corrupt prover has one chance of $`2^{-240}`$ for each call of the chain. Third, once $`\mathsf{sid}`$ is fixed, each value that a corrupt party receives before the openings is a function of $`\mathsf{sid}`$, or is fresh for each dealing that it varies, so each mask of the printed proof covers one value. Last, a signer opens $`\rho`$ only after all its tests, so the simulator solves the hidden pieces from $`(\rho, \mathbf{t})`$.

### 5.3 What must not change

- *The name must hash the keys.* A twin with the same draw sends the same nonce, so nonces sent after the pair keys do not bind those keys. In plays where the name covered the fresh strings of round 0 but not the keys, two copies of the dealer put the key in the hands of a corrupt second signer. If that signer is the one sending the ciphertext on the link, one copy of the dealer sufficed, the signer choosing its ciphertext among 9 tries in one run and among 3 in another. If instead the dealer sends the ciphertext, the run digest covers the signer's key, and the first signer must also be copied.<sup>[measured](../code/calc/security/resets-nunatak-keygen.py)</sup>
- *The salt must read the dealing.* When the salt skipped the dealing, about 4,300 copies of the second signer handed the key to the dealer.<sup>[measured](../code/calc/security/resets-nunatak-keygen.py)</sup>
- *The coins must not be hidden ones.* Within a batch, a signer's proof draws its coins from the seed of the two verifiers. During key generation, a corrupt prover could learn such coins from one copy of the other signer and steer a second copy to a key offset by a chosen vector. In the play, both honest parties stored a key offset at all 2,816 places as chosen. Without a copy the play is refused, and it is refused under Fiat-Shamir as well.<sup>[measured](../code/calc/security/resets-nunatak-keygen.py)</sup>
- $`E_1`$ *must test proof 0 before its final of proof 2 leaves.* If it does not, the dealer drives copies of both signers onto new chains, and finals made under one mask become equations in the digits of piece $`C`$. At full size, running 885 copies of each signer next to the true run exposed the key when $`\mathbf{t}`$ was used, and 1,024 copies did so without it. Each final supplies eleven equations in 11,275 unknowns, and $`\mathbf{t}`$ adds 1,536 more. With the test in place, no final of $`E_1`$ in proof 2 leaves on a new chain.<sup>measured: [with t](../code/calc/security/resets-nunatak-keygen.py), [without](../code/calc/variants/nunatak_copies_full.py)</sup>
- *Proof 2 must read nothing from $`E_1`$.* If its coins depended on $`E_1`$, twins of $`E_2`$ would send differing levels under one stream, and the differences between them are equations in $`\mathbf{o}^{(2)}`$. At full size the key was obtained with 26 copies of the second signer. Under the rule, every copy repeats the levels of the true run.<sup>[measured](../code/calc/variants/nunatak_copies_full.py)</sup> A full-size play in which the salt of proof 2 reads $`\delta_1`$ reached the key with 21 copies of the second signer and $`\mathbf{t}`$.<sup>[measured](../code/calc/security/resets-nunatak-keygen.py)</sup> In the toy of Table N′ one copy already succeeds, because its sole level sends more values than its key holds.
- *A value must have one form.* Of the 11,264 dealt values, about eleven are below $`2^{23} - q`$, which keeps them within 23 bits after $`q`$ is added. Their number averages 11.0, is eleven or more with chance 0.54<sup>[computed](../code/calc/variants/nunatak_copies_full.py)</sup> and ten or more with chance 0.66.<sup>[computed](../code/calc/security/resets-nunatak-keygen.py)</sup> Proof 0 accepts each such form of the true dealing. If $`\delta_2`$ reads the bytes as received, every form sends both signers onto a new chain of proof 2, with the consequence described above. Eleven such values make 2,048 forms. At full size the key fell to 1,024 copies of each signer on other forms, and a dealer with fewer such values begins again.<sup>[measured](../code/calc/variants/nunatak_copies_full.py)</sup> In the play of [the other script](../code/calc/security/resets-nunatak-keygen.py), $`\mathbf{t}`$ is used as well, as in the item on proof 0, and there the key was reached with 885 forms. That play ran on a dealing with 13 such values. Forms double with each value, so 885 forms take ten values, which a dealing has with the chance 0.66 given above.<sup>[measured](../code/calc/security/resets-nunatak-keygen.py)</sup> The attack depends on both changes. The specified $`\delta_2`$ repacks the values, which by itself defeats it, and the range test alone defeats it too.

**The tests of Table N.** [A toy](../code/calc/variants/nunatak_copies_inputs.py) runs the attacks of Table N′ against a key of four values. Its proofs have one level over $`\mathbb{F}_q`$, and its KEM and signatures are ideal. Because its values travel in 24 bits, each has a second form, and its disk keeps one share for every $`\mathit{tr}`$. [A second script](../code/calc/variants/nunatak_copies_full.py) plays three of the moves at full size, with five levels over the field of $`q^{11}`$ elements and values in 23 bits. Neither script has a model of loads, reports, import or signing.

**Table N′.** What each dropped rule gives away, beside one corrupt party unless the row says otherwise.<sup>[measured](../code/calc/variants/nunatak_copies_inputs.py)</sup> Not every rule or test has a row.

| Step | Rule dropped | What showed or passed |
|-|-|-|
| start | the lasting secret, with nobody corrupt | the key |
| | the list in the seed; this list in round 1 | the share of an honest place, stored under strangers; also on the crate ([N1](#51-the-form)) |
| | the own key at the own number; distinct keys | an honest host stores the share of the cheater's place under the true list; two copies of a host store two shares, and one disk takes both only if the rule on a second share under one $`\mathit{tr}`$ is dropped too; a key that one identity holds whole |
| rounds 1 and 2 | the peer's key in the coins; keys and ciphertexts in $`\mathsf{sid}`$ | the key |
| | the authentication; its cover of the ciphertexts; the run digest | a party stored a key that the adversary knows |
| | roles in $`\mathsf{sid}`$; $`\mathsf{sid}`$ in the pair key | digits of the hidden piece; one pair key under two keys |
| messages | the tag; the order of rounds | a shifted key |
| | the tag in the pad; values below $`q`$, where $`\delta_2`$ reads the bytes as received | the key |
| proofs | the dealing in the salt; the salt of proof 2; the test of proof 0 at $`E_1`$; this test at $`E_2`$ | the key |
| | formed digests; the test of proof 1 at $`E_2`$; the test of proof 2 at $`E_1`$; both tests of proof 0, of proof 1 and of proof 2, with no copy; chain and last point together (4,096 chains for each verifier on the toy's coins of 23 bits, by a test of all $`2^{24}`$ pairs; about $`2^{126}`$ chains for each verifier on coins of 253 bits) | a shifted key |
| openings | the echo with the keyed hash of $`\rho`$, or with that of $`\mathbf{t}`$ | a false public key |
| | equal piece hashes | a false hash |
| store | no second share under one $`\mathit{tr}`$ | a host of the true list also stores the share of the cheater's place, so all three pieces |

The attack on chain and last point works only because the toy's field is small. Its gain is purely in hash calls, and it does not translate into an attack on the printed coins.

Even with all rules applied, one attack is still possible, as in [the limits of the base](../specs/nunatak.md#limits-1). The cheater can pass off as its own the messages of an honest party that runs on a list of strangers,<sup>[measured](../code/experiments/attacks-nunatak/tests/keygen_peers.rs)</sup> after which this party stores the share of the cheater's place, unless the disk it runs on already holds a share under this $`\mathit{tr}`$. A copy of an honest host of the true list, or an old disk, has no share under this $`\mathit{tr}`$ yet and also takes that share, so one identity holds all three pieces, as in row *store* of Table N′. When the play runs under the full set of rules, an outsider stores the share of the cheater's place, and a host of the true list that stores it first later refuses its own share.<sup>[measured](../code/calc/variants/nunatak_copies_inputs.py)</sup> The play shows no forgery. The base proves that none follows where each host runs one process per share and keeps each consent with its share.

## 6. Limits

- **Corruption is static.** A party that becomes corrupt later must be treated as not good in each name with a hit.
- **A budget spans the life of a name.** A repeat or a stored copy counts whenever it resumes. At $`m = T`$ with $`T - 1`$ cheaters, tracked Moulin as printed tolerates no copy, and by Theorem 1, neither does any design whose disclosures meet (X′). Helped Gyre's batches disclose nothing, which puts them outside this class.
- **Helped Gyre asks for a budget separately for each key.** A signing batch breaks the budget only once an honest process has passed the batch and no honest helper has kept one chain since its first dealing. Key generation enjoys no such relief: a key counts only while each name of its key generation on which an honest helper has dealt, the name of the second batch among them, has a good helper.<sup>[proof](gyre-helped-resets.md#3-the-variant)</sup>
- **Nunatak's batches and signing** behave as described in [the attacks](../security/randomness-other.md#nunatak). A copied signer loses the key when the other signer is corrupt, and when the other signer is good it reveals nothing ([Theorem 3.1](nunatak-resets.md#3-batches-and-signing-beside-a-good-signer)). This file says nothing about Nunatak's import, refresh or repair. Band opening, one key for all signers, and reuse in helped Gyre are also left aside.
- **No agreement.** Twins can store, under different names, shares of different keys for one purpose.
- **Left out:** faults, unequal builds, timing on branches that never open, and quantum queries.
- **Lean and the crates** follow helped Gyre's base, which assumes that no process is copied. Theorem 2 is a proof on paper, and the toy of Table H′ plays its rules with one version of each share.
