# Small bounds on chains

The pages on chains draw on five short results, proved below, about forgery from old states, key lifetimes on short paths, the cost of blame, restarts against silent restores, and links that heal after a break-in. Each comes with its model, its proof, and the designs that escape its bound by dropping one of the hypotheses.

The system has $`N`$ validators and tolerates $`f`$ faults; a quorum is $`T = N - f`$. Nothing on this page is specific to lattices.

**Runs.** A party has a memory, which a restart clears, and a disk. Each of its steps is taken on a message or on a local input, namely a request, fresh coins or a clock reading. The network may deliver a sent message at any later time, or hold it back. Theorems 1 and 4 rely on the following fact.

**Locality.** Consider steps taken only by the parties of a set $`A`$. The messages they send depend on their own states, their local inputs and the messages delivered to them. Hence the same steps can be taken, with the same effect, from any other state of the system in which $`A`$ has the same states and the same messages are at hand.

The [Lean statement](../lean/Consensus/Bounds/Statement.lean) of runs fixes every coin and names a bad run, built from the steps of given honest runs. The mere existence of a bad run would show nothing for real keys and digests, since some run guesses a key or hits a collision. The probability in Theorem 1 is argued in prose rather than in Lean. For Theorems 3 and 5, by contrast, the Lean statements concern probabilities.

## 1. The long-range bound

*Model.* A verifier reads a fixed anchor, a message and a certificate, and nothing else. At some time a set $`A`$ of sitting validators can run on with all others silent, alone or with successors that start from fresh coins, on local inputs that anyone can make, and ends with an accepted certificate on a message $`m`$ with chance $`p`$. Liveness beside $`f`$ silent validators gives this for any $`T`$ of them.

**Theorem 1.** An adversary that obtains, at any later time, the states that $`A`$ held then and the messages sent until then outputs an accepted certificate on $`m`$ with chance $`p`$. Its work is that of the honest run.<sup>proof; [Lean](../lean/Consensus/Bounds/Main.lean) for one run with all coins fixed</sup>

*Proof.* It runs the code of $`A`$ from the stolen states and of the successors from its own coins, and supplies requests and clock readings itself. By locality this is the run of the hypothesis. The verifier's inputs have the same distribution in both. $`\square`$

`longRangeForges` proves the theorem in Lean for one run, which the thief repeats event by event. The statement names this run because the model has no chance in it, and because, where the old keys come from coins that are free inputs, some run also forges with nothing stolen, by guessing these coins (`theft_counts` exhibits both on a toy). The theorem `longRange` establishes that, absent erasure, copies of a state survive any history. A state comprises memory and disk. An adversary that obtains only the disks corresponds to the case in which $`A`$ has just restarted.

The message $`m`$ can be a valid block conflicting with the true chain at any later height. Lists, proofs about lists, threshold BLS with resharing and a long-term threshold ML-DSA key all fall within the model, in each case while old states survive. The problem is known as costless simulation, or posterior corruption, and [Daian, Pass and Shi, 2019](https://eprint.iacr.org/2016/919) proved a lower bound of this kind for it.

| Hypothesis dropped | Design |
|-|-|
| the states can be obtained | erasure: [a key for each term](../ideas/chain/committees-and-clients.md#fresh-vote-keys-for-each-term), resharing under BLS. A [control](../lean/Consensus/Bounds/Witness/Controls.lean) shows that an input that is not free stops the thief, and so does erasure: outright in a toy whose key comes from no coin, and on a toy with $`n`$ keys, a run chosen from what is left, with no sight of the verifier's key, forges with chance at most its length over $`n`$ |
| inputs are free | a change of committee needs a signature from outside, and each term ends at a fixed height. Stolen states then forge only within their own term, and the outside signer needs another way round<sup>sketch</sup> |
| the anchor is fixed | a recent checkpoint |
| the verifier reads nothing else | a trusting period (a clock); checkpoints by users' keys [[Winkle](https://eprint.iacr.org/2019/1440)] or on another chain [[Tas et al., 2023](https://arxiv.org/abs/2207.08392)] |

## 2. Short paths need long-lived keys

*Model.* A client that trusts a key at time 0 accepts a message signed at time $`u`$ or later, on a path of $`j`$ keys: each signs the next public key, and the last signs the message. Key $`i`$ is *exposed* from $`\mathsf{born}_i`$, the first time at which some state determines its power to sign, to $`\mathsf{used}_i`$, the time at which it signs.

**Theorem 2.** Some key has $`\mathsf{used}_i - \mathsf{born}_i \ge u/j`$.<sup>[Lean](../lean/Consensus/Bounds/Main.lean)</sup>

*Proof.* The first key exists when it is trusted, so $`\mathsf{born}_1 \le 0`$. A public key is signed after it was drawn, so $`\mathsf{born}_{i+1} \le \mathsf{used}_i`$. And $`\mathsf{used}_j \ge u`$. The sum of the $`j`$ differences is then at least $`\mathsf{used}_j - \mathsf{born}_1 \ge u`$. $`\square`$

Equal lifetimes attain the bound. The forward links of [skipchains](../references.md#chainiac) illustrate the trade-off: their signers retain their keys until the links are made (sections 4.1 and 6). A key drawn one term ahead of its own and erased when its term ends lives for at most two terms. A path over $`u`$ terms therefore has at least $`u/2`$ links, compared with $`u`$ for the *walk*, in which [a client steps from each handover to the next](../ideas/chain/committees-and-clients.md#verifying-across-committee-changes). Forward-secure signatures do not escape the bound, because the state at registration determines every later key. Requiring a quorum of keys in each link makes no difference, since each key must exist when the preceding link names it.

A long-term key ([a group key](../ideas/chain/group-key-on-a-chain.md), or [members of the trusted committee who also attest a much later header](../ideas/chain/committees-and-clients.md#trusting-periods)) shortens the path and pays the lifetime that the bound asks for. A proof over the walk retains every link and reveals none of them. Bisection between servers [[Agrawal et al., 2023](https://eprint.iacr.org/2022/1642)] reads few links and requires one honest server.

## 3. Blame costs bits

*Model.* A certificate $`\mathsf{cert}`$ of at most $`L`$ bits shows that $`u`$ changes of committee were each signed by $`T`$ of $`N`$ validators, and can be made from the signatures of any $`T`$ in each. Blame matters once the bound of $`f`$ has failed, so the adversary may corrupt a whole quorum, and a quorum is free to seat any successor. A rule $`\mathsf{Blame}`$ reads $`\mathsf{cert}`$ and the public record of the true chain. If $`\mathsf{cert}`$ leaves the true chain first at change $`j`$, the rule names $`a`$ validators who signed the false change, and errs with chance at most $`\varepsilon`$. The forger shows nothing but $`\mathsf{cert}`$.

**Theorem 3.** If $`u\varepsilon \lt 1`$, then

```math
L \ge u \log_2 \frac{\binom{N}{a}}{\binom{T}{a}} - 1 + \log_2 (1 - u\varepsilon) .
```

*Proof.* Draw all keys and coins. Independently of them, draw signer sets $`S_1, \dots, S_u`$ of size $`T`$ uniformly, and let $`\mathsf{cert}`$ be made from a chain of $`u`$ changes signed by these sets. In world $`j`$ the true chain follows this chain below change $`j`$ and then goes another way, with all $`N`$ validators signing. There the adversary corrupts exactly $`S_j`$, takes the earlier signatures from the public record and runs all later committees itself, so $`\mathsf{cert}`$ is its output. Beside keys and coins, the record of world $`j`$ depends only on $`S_1, \dots, S_{j-1}`$. Validators outside $`S_j`$ are honest there, so the named set $`B_j`$ lies in $`S_j`$ with chance $`1 - \varepsilon`$, and this holds for all $`j`$ at once with chance $`1 - u\varepsilon`$. Now fix keys, coins and one value of $`\mathsf{cert}`$. Then $`B_j`$ is a function of the earlier sets, and lies in the uniform $`S_j`$ with chance $`\alpha = \binom{T}{a}/\binom{N}{a}`$, so all do with chance $`\alpha^u`$. There are fewer than $`2^{L+1}`$ values, so the average over keys and coins gives $`1 - u\varepsilon \le 2^{L+1}\alpha^u`$.<sup>[Lean](../lean/Consensus/Bounds/Main.lean)</sup> $`\square`$ Lean holds the count for fixed keys and coins, with the worlds as premises.

With $`T = 2f + 1`$ signers, the bound for naming $`f + 1`$ is roughly 6.4 bits per change at $`N = 25`$ and 25.3 bits at $`N = 100`$.<sup>[computed](../code/calc/chain/clients.py)</sup> Naming a single validator needs $`\log_2 (N/T)`$ bits, slightly below 0.6. Hence, in this model, no constant-size proof over all changes can assign blame. A related limit is proved by [Tas et al.](https://arxiv.org/abs/2207.08392) (Theorem 1). Without outside trust, a live chain cannot guarantee to slash those who fork it, because their stake may have been withdrawn already.

Three designs pay the bound or go round it:

- the walk includes a bitmap of $`N`$ bits for every change;
- a client requests the last few changes in the clear and accepts a proof for the rest;
- a data-availability rule forces the forger to publish its lists.

Beyond these three cases, a fourth way drops the premise that a quorum may seat any successor. Suppose a seat can pass only under its holder's signature and the proof verifies this. Then every later signer is corrupt, and a single bitmap of the last change names their seats. Validators are named this way only for seats that kept one holder on the true chain, because the bitmap does not reveal where the certificate departed from that chain.

## 4. Restarts and silent restores look alike

*Model.* $`N = 3f + 1`$, and delays have no known bound. A party that starts sees its disk, fresh coins, its clock and the network. A *restore* starts it from an older image of its disk, and nobody tells it. Final blocks hold only requests that some validator received. Fix $`j`$ from 1 to $`f + 1`$.

- *Live beside silence:* with any $`f`$ validators silent, a new request gets into a final block.
- *Live after restarts:* if $`j`$ validators are down for any time and restart from their current disks, while $`f + 1 - j`$ others stay silent, every height gets a final block.
- *Safe under restores:* with $`f`$ corrupt and $`j`$ restored validators, no height has two final blocks.

**Theorem 4.** No rule has all three properties. The run that forks takes the steps of the code in two honest runs, each once, and sends exactly their messages.<sup>[Lean](../lean/Consensus/Bounds/Main.lean)</sup>

*Proof.* Split the committee into $`R`$ of size $`j`$, $`Z`$ of size $`f + 1 - j`$, and $`C`$ and $`U`$ of size $`f`$. Call a span of time the *gap*.

*World 1.* All are honest. From the start of the gap on, $`Z`$ is silent. $`R`$ is down during the gap and then restarts. Nobody receives the request $`x`$. By the second property each height $`h`$ gets a final block $`Y_h`$, which does not hold $`x`$.

*World 2.* $`C`$ is corrupt and runs two copies of the honest code from its state at the start of the gap. Images of the disks of $`R`$ are taken then. During the gap the network cuts $`U`$ off from $`R`$ and $`Z`$. One copy of $`C`$ runs with $`R`$ and $`Z`$, which makes $`T`$ validators. They receive $`x`$, and by the first property finalize a block $`X`$ that holds it, at some height $`h`$, if the gap is long enough. The other copy runs with $`U`$, as in world 1. After the gap $`R`$ is restored from the images, $`Z`$ is cut off, and the second copy goes on with $`U`$ and $`R`$.

By locality $`U`$, the restored $`R`$ and the second copy of $`C`$ take the steps of world 1, with the same clock readings. So they finalize $`Y_h`$, and $`Y_h \ne X`$. $`\square`$

Because `restoreRun` builds world 2 from the two honest runs, it needs no forgery and no collision. `restore` rules out safety over all runs, which only a chain with ideal digests can have: if two blocks share a digest, [some run forks with no restore](../lean/Consensus/Bounds/Witness/Voter.lean).

Exact clocks are no help. Because the gap can fall within a single epoch, recording the last epoch on an external device fails to tell the two worlds apart. A [toy chain of four](../lean/Consensus/Bounds/Witness/Voter.lean) is live in both senses at $`j = 1`$, and safe alongside a single corrupt validator running copies of itself, when nothing is restored. One restore beside that validator forks it.

| What is given up | Design |
|-|-|
| safety under restores | [the model for lists of votes](simplex-lists.md#1-the-model) counts a key that votes twice in a view among the $`f`$ faulty ones. On Simplex, one restored member beside $`f`$ corrupt ones [forks the chain](../commonware/attacks/tests/votes_restores.rs) at 4 and 7 members<sup>measured</sup> |
| silence about the restore | the backup tool marks the image, and a marked node waits for a nonce of its own in a final block and votes from the next epoch |
| liveness after restarts | every start waits in this way. The chain then goes on while restarting and silent validators number at most $`f`$ together, so the count in Theorem 4 is tight.<sup>sketch</sup> For crash faults, quorums that grow with the number of restarted nodes are a relative [[Dinis, Druschel and Rodrigues, 2023](https://www.ndss-symposium.org/wp-content/uploads/2023-1-paper.pdf), Section III] |
| the disk as the only record | a record elsewhere that moves with every vote, such as a monotonic counter |
| $`N = 3f + 1`$ | at $`N = 3f + 1 + j`$ two quorums of $`N - f`$ share $`f + j + 1`$ validators, so $`j`$ restores are tolerated beside $`f`$ cheaters. This extends the count $`2u + r + 1`$ of [UpRight](https://www.cs.utexas.edu/~lorenzo/papers/clement-sosp09.pdf), which is stated for $`u \ge r`$, to $`u = f`$ faults for progress and $`r = f + j`$ for safety. A committee of 26 or 27 has one or two to spare<sup>sketch</sup> |

## 5. Links that heal

This section concerns a party whose long-term secret sits in a stateless module that answers calls. An intruder has read everything else the party holds and has used the module for a while. After that access ends, a peer should no longer accept the intruder. Theorem 5 gives the requirement this places on the handshake. In an honest run, the party must almost always make a call that the intruder could not have made beforehand. For three-message handshakes this determines the structure of the handshake, as the corollary states.

*Model.* Two parties run a handshake with no third party. A party's one lasting secret lies in a module that answers calls, such as signing or decapsulation, and never exports it. The module has no clock, counter or other state, so an answer depends on the call alone. An intruder has read all other state of one party $`V`$, and could call its module for a while. After that $`V`$ gets no new secret. The handshake *heals* with error $`\varepsilon`$ if a peer session that starts after the last such call accepts $`V`$, with no session of $`V`$, with chance at most $`\varepsilon`$. Honest runs are accepted with chance $`1 - \varepsilon_0`$.

**Theorem 5.** Let an efficient algorithm take $`V`$'s readable state, its coins for a session at a chosen time and access to the module, and list calls before the peer's session starts. Let $`\phi`$ be the chance that $`V`$, in the honest run, makes a call outside the list before it sends its last message. Then $`\phi \ge 1 - \varepsilon_0 - \varepsilon`$.<sup>proof; [Lean](../lean/Consensus/Bounds/Main.lean) for one challenge and one reply</sup>

*Proof.* The intruder draws the coins, makes the listed calls while it can, and keeps the answers. Later it runs $`V`$'s code against the peer, with the table for a module and the clock readings of that time. Unless such a call falls outside the list, the peer sees the honest run. So it accepts with chance at least $`1 - \varepsilon_0 - \phi`$, and no session of $`V`$ exists. $`\square`$

**Corollary.** In three messages, dialer first, with both sides authenticated, healing fixes the shape. The dialer uses its key after the second message, on a new value from the listener that could not be listed ahead, and before it sends the third. The listener uses its key between the first message and the second, on such a value from the dialer, since the dialer reads nothing later. So the listener works for a dialer that has shown nothing fresh. If the key itself was read, every call can be answered and nothing heals.

The corollary takes each side in turn as $`V`$, and is proved on paper only. The [handshake on peer links](../specs/pq-links.md#steps) has this shape, and [its proof](pq-links.md) shows that it heals. The theorem applies equally to static KEM keys, with a decapsulation in place of a signature.

There are three ways round the bound. A new key, delivered to peers out of band, heals every later handshake. So does a module that signs its own clock reading, provided the peer accepts only timestamps later than the start of its session. And the first message may sign an unpredictable public value, for example a recent block. Links then heal once that value has changed.

A fourth message attains the bound and relieves the listener of its work for strangers. The listener opens by sending 32 fresh bytes, drawn apart from the coins of its session. The dialer insists on exactly that length and signs these bytes, both names and its ephemeral key under a fourth label. The listener puts its key to use only after this signature verifies under the name that the dialer claims, over the listener's own name and over the bytes that it drew for this run. No label is a suffix of another, the identity key signs nothing else under the new one ([duty 2](../specs/pq-links.md#duties-of-the-caller) widened to include it), and the dialer's last message is signed as it was.<sup>sketch</sup>

Healing is the weak form of post-compromise security defined by [Cohn-Gordon, Cremers and Garratt, 2016](https://eprint.iacr.org/2016/221). A related notion is studied in [Canetti, Halevi and Herzberg, 2000](https://eprint.iacr.org/1998/012). There, parties that are repeatedly broken into regain authenticated links with help from the other parties, through proactive key refresh.
