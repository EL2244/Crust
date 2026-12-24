# A group key beside consensus: figures

Gathered here are the figures behind the notes [A group key beside consensus](../ideas/chain/group-key-on-a-chain.md) and [A lasting key on every block](../ideas/chain/every-block-keys.md). They cover the traffic that a signer adds to a validator, the data a client must read to check a block, and the gain to an attacker who exposes parties. $`N`$ denotes the number of validators, with $`f = \lfloor (N-1)/3 \rfloor`$ and $`T = N - f`$. Whenever figures come in threes, they refer to $`N = 25; 37; 64`$, for which $`T = 17; 25; 43`$ and $`f + 1 = 9; 13; 22`$. Throughout, a kB means 1,000 bytes.

## Freshet's traffic

The figure on [Freshet's page](../ideas/chain/freshet.md#costs) is derived from [the scheme's runs on the chain](commonware.md#freshet). Each of 25 validators sends 262.4 kB per block when lists are given on request, and 225.4 kB when Freshet is used. Counting the 9.4 kB of preparation brings the Freshet figure to the 235 kB stated on that page. Around 1 kB more is a validator's share of the 24 kB that the dealing's coordinator sends, leaving Freshet's saving per block at about 27 kB.

## Signing sessions started before finality

A signer has the option of starting its sessions before a block is final, and this shrinks the signing work left over once the block is final. To put numbers on this, look at [the tied form](../specs/group-key.md#2-tied-pools) at 17 of 25. There an attempt passes the rejection test with probability 0.63.<sup>[computed](../code/calc/chain/early_sessions.py)</sup> For $`K`$ parallel attempts the probability that all of them fail for a block is $`0.37^K`$, giving 37%, 14% and 5% for $`K = 1, 2, 3`$.

An early start comes with a weaker security bound. Counting a message as signed at the last round raises one term of the bound 3.9-fold for tracked Moulin and 2.85-fold for the tied form. For these factors, see the proofs of [tracked Moulin](../proofs/moulin-tracked.md#2-signing-with-ideal-preprocessing) and of [the forms](../proofs/group-key.md#1-the-forms).

## Data read by a client

The table lists, in kB, what a client must read to check a block, worked out from the formats of `commonware/core` ([clients.out](../code/calc/chain/clients.out)). A header with one signature occupies 3.5 kB (`python3 code/calc/chain/sizes.py group`). For the Nilas column, $`f + 1`$ validators vouch for each key with their ML-DSA-65 signatures.

| | Lists | Nilas, vouched | One key, each block | BLS |
|-|-|-|-|-|
| first read | 107; 157; 271 | 86; 123; 207 | 3.5 | 0.13 |
| later read of the newest block | 56; 83; 143 | 3.5 | 3.5 | 0.13 |

After one member changes, a reader of lists reads 58; 85; 144. A Nilas reader that comes across a new key reads 35; 49; 78.

## Savings for followers

With Nilas, a follower reading every block reads 53; 79; 139 kB less (the computation is in [sizes.out](../code/calc/chain/sizes.out), rows group-saving). A reader who checks once a day finds a new key at each check.

## Exposure and false chains

An *exposed* party is one that is corrupt or whose memory or disk is read. For each design, the table shows how many exposed parties put the key in the attacker's hands, and what a false chain brings the attacker. Each count is a consequence of the degree of the corresponding sharing. Those for threshold BLS come from the documentation of Commonware's resharing, in the section "Share Reveals". [The proofs](../proofs/group-key.md) offer sketches for lists, threshold BLS and sparse signing.

| Design | Exposed parties that give the key | A false chain gives | Old committees count | Secret state |
|-|-|-|-|-|
| lists ([sketch](../proofs/group-key.md)) | no key; 17; 25; 43 vote keys make a block | false headers | until the client has passed them, or their keys are erased | a vote key |
| threshold BLS | 17; 25; 43 shares, less up to $`f`$ revealed on late links | not weighed here | until shares are erased, but vote and link keys count in each committee | a share on disk |
| Gyre's engine, sparse ([sketch](../proofs/group-key.md)) | 9; 13; 22 memories of one session, or disks of a serving committee, or disks of a past one once $`f`$ shares were revealed | two signed blocks and no key, if committees are approved apart from the chain | for good | a seed on a disk that is never written again |
| Nilas, $`f + 1`$ signers ([specification](../specs/nilas.md)) | 9; 13; 22 memories give that key for its range | false headers | on vouches, until $`2f + 1`$ keys are erased | none beside the vote key |

## Further techniques

### Coordinator selection by height

Coordinators are assigned by height. Nilas assigns one coordinator to each height. Alternatives give one to each window of heights, or rank several coordinators who take over in sequence. Elections are unnecessary, and among any $`f + 1`$ turns at least one is honest. A fixed list of coordinators is a poorer choice, since it depends on at least one validator on the list staying honest and online for the lifetime of the key.

### Rate limits on the local clock

A corrupt coordinator can start runs purely to waste them. To contain this, each party has an allowance for every coordinator, refilled as time passes on the party's clock. The allowance also bounds the number of keys or attempts that a party joins, which is the count that security bounds take. After outages the budget makes itself felt.

### Choosing where to resume

Parties report their lowest unsigned height, and a record is set to the $`(f+1)`$-th lowest of $`2f + 1`$ reports. Since at most $`f`$ reports are false, the chosen value is bracketed by two honest reports, so cheaters cannot skip a block, and cannot hold the signer far back.

### Key generation after launch

Finality is independent of the group key, so the chain can launch first and order the key-generation ceremony later. The first valid report in a block selects the run, and the seed of the matrix is not opened before then. Were the seed opened sooner, the bound would take as a factor the number of runs whose seed opened ([Theorem 3 of the sketches](../proofs/group-key.md#1-the-forms)).

### Resharing on the chain

Commonware's resharing flow (deal, acknowledge, post a log, reveal, select) carries over with lattice commitments and proofs, as [step 4 of the tied form](../specs/group-key.md#2-tied-pools) specifies. Resharing in the other designs happens off the chain.

### Joining from a signed last block

A joining node can bootstrap from one signature under the group key and a short state digest that voters recompute. Done this way, the node's safety depends on the key's threshold of $`f + 1`$.

### Nonce openings carried in votes

This variant attaches to every vote one opening of the nonces dealt for its view, so that in a view without faults each validator has a signature one delay after finality. It fails on three counts. When $`f`$ cheaters are present, one forged vote is enough for them to learn the key. Nullifying a view burns the nonces tied to it, and an attacker can force nullification without blame falling on anyone. Two forms of the dealing leak the key, each for want of one rule ([the attacks](../proofs/aimed-check-riding-openings.md#2-openings-that-ride-on-the-votes)).
