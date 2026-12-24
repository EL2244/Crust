# Majority Moulin for changing committees

One ML-DSA key can outlive the committees of a chain's validators if each committee reshares it to the next, with majority Moulin as the signer. What follows explains how, and what new risks come with it. It picks up where [majority Moulin](../test-hidden/moulin-majority.md) and [a group key beside consensus](group-key-on-a-chain.md) leave off.

With threshold BLS, a chain's public key never changes for as long as the chain exists. A light client that has fallen a hundred validator changes behind reads a block header and checks its signature under that key. Under [lists of standard votes](vote-lists.md) (votes that FIPS 204 verifies as it stands), the client cannot avoid fetching every committee in between. A threshold ML-DSA signer running next to consensus can bring back the constant key. For that to work, the key must travel from each committee of validators to the next. The old committee reshares it to the new one, much as the [Internet Computer](https://eprint.iacr.org/2022/087) (section 8.1) does with a BLS key.

Trouble arises when a new party misses the resharing. Our answer is to deal each new party a full row of a symmetric bivariate polynomial. Every peer then has one evaluation of a late party's row and can forward it without anyone else's help. A handful of such evaluations determine the row.

In all that follows, a committee consists of $`N = 3f + 1`$ validators, at most $`f`$ of them corrupt. This bound has to hold in every committee that the genesis block or the last block of an epoch names, whether or not it receives the key. A quorum has $`T = 2f + 1`$ members, and shares have degree $`f`$. For 25 validators, $`f = 8`$ and $`T = 17`$. Primed symbols refer to the new committee, so $`f'`$ is its $`f`$.

## Signing alongside consensus

The chain's blocks are grouped into epochs. A committee votes for one epoch, and voting here means that its validators run consensus. Every epoch ends in a block that names the committee after next. On each validator, a signer runs next to the node. The key signs exclusively at designated heights: the last block of each epoch and, as an option, each multiple of a fixed step. A party approves a message only if it holds that block as final at a designated height. It approves a resharing if the new committee is named in a final block. At launch several keys can be generated, so the first operators must [agree once on the one that signs](../../specs/moulin-majority-ahead.md#8-launch-leaving-and-clients).

Signing is done with [packed Moulin](../test-hidden/moulin-packed.md), which is majority Moulin with the parties beyond the quorum enlisted to send fewer bytes. An attempt is one nonce tried with one challenge. With ML-DSA rejecting most attempts, the parties preprocess a batch of attempts before the block is final. Only the signer set that a batch was prepared for can use it, and so the batch can be used until the voters change.

The signer never holds up the node and writes nothing to the chain. From a validator, the chain receives nothing except fresh public keys for each committee the validator joins: an ML-KEM key and a key that authenticates its links. Key generation, resharing and repair encrypt their messages to the ML-KEM keys. Committees turn over by block height, but the signer moves only as messages arrive, so an epoch must run longer than any delay that corrupt parties can cause.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/moulin-majority-epochs-dark.svg">
  <img src="../../figures/moulin-majority-epochs.svg" width="640" alt="Two epochs. Consensus finalizes blocks. Committee A reshares the key to committee B and erases at its last block. B repairs a late party and signs this block under the same key.">
</picture>

Figure 1. Signing and resharing run next to consensus. One full epoch is available for the resharing, since the last block of each epoch names the committee after next. At a last block where the voters change, the old committee erases if the new one holds the key, and the new committee signs in the old one's stead.

## A lower bound for late parties

The old committee cannot wait for every new party, as $`f`$ of them may never respond, and $`f`$ honest new parties can accordingly miss the resharing. [A lower bound](../walls/handover.md) captures what this implies. It assumes four things:

- delays are unbounded and the old parties stop;
- late parties start empty and have received nothing private;
- signatures by the late parties can be simulated without the verifier noticing, as is proved for hedged ML-DSA under [conditions](../walls/handover.md#premise-5-and-hedged-ml-dsa-signatures);
- any $`N - f`$ new parties can sign.

Under these hypotheses, $`N - 2f`$ new parties can impersonate the late ones and forge. For 25 validators this number is 9, and a quorum is 17.

Encrypting each share to its recipient's long-term key sidesteps the bound, since late parties then do receive something private. That in turn requires everyone to be able to check the ciphertexts, and we do not know of an efficient proof of correct encryption for ML-KEM. Majority Moulin would gain nothing from this either way. There $`f + 1 = N - 2f`$, so the forgers of the bound already hold enough shares to determine the key. We accept the bound and reuse the mechanism of its attack for repair. Peers send a late party the values it should have received, and it checks each one against hashes.

## Resharing with a symmetric bivariate mask

With ordinary Shamir shares, peers can help a late party only through a joint computation, because $`f + 1`$ shares sent to it would let it reconstruct the key. Rows of a symmetric polynomial get around that.

A bivariate polynomial is symmetric when $`M(X, Y) = M(Y, X)`$, and party $`j`$'s row is the univariate polynomial $`M(j, Y)`$. In this construction $`M`$ is a random mask, independent of the key, and the old committee deals it in two dealings. The first hands each new party $`j`$ its row. In the second, the old parties get ordinary shares (points) of a univariate polynomial $`m`$ satisfying $`m(0) = M(0, 0)`$. Each old party opens its share of the key coefficient $`s`$ minus its point of $`m`$, and these openings determine the public offset $`s - m(0)`$. Since $`m(0)`$ is unknown to all, the offset reveals nothing. Party $`j`$ obtains its new share by adding $`M(j, 0)`$ to the offset. The technique is the share transfer in section 4 of [Yurek, Xiang, Xia and Miller, 2023](https://eprint.iacr.org/2022/971). It is also the coupled sharings in section 3.2.1 of [Goyal et al., 2022](https://eprint.iacr.org/2020/504).

A small instance has four new parties, so that $`f' = 1`$, and a key coefficient $`s = 3`$. Between them, the old parties deal the random symmetric polynomial $`M(X, Y) = 7 + 2X + 2Y + 3XY`$, and each new party $`j`$ is sent its row. The old parties' points of $`m`$ encode $`m(0) = M(0, 0) = 7`$, and the offset comes out as $`3 - 7 = -4`$. The new shares are $`5, 7, 9, 11`$, all on the line $`3 + 2X`$. At 0 this line equals 3, the key coefficient.

Say party 4 misses the resharing. From their rows, parties 1 and 2 read off $`M(1, 4) = 29`$ and $`M(2, 4) = 43`$. Symmetry means these numbers are equally the values of row 4 at 1 and 2. The line through them is $`15 + 14Y`$. Party 4 reads off $`M(4, 0) = 15`$ and adds the offset to arrive at its share $`15 - 4 = 11`$.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/moulin-majority-rows-dark.svg">
  <img src="../../figures/moulin-majority-rows.svg" width="640" alt="A table of a symmetric polynomial for four new parties. Parties 1 and 2 send their cells 29 and 43 to party 4, which missed the resharing, and the line through them gives its row.">
</picture>

Figure 2. With $`M(j, 4) = M(4, j)`$ from symmetry, each party that received its row holds an evaluation of row 4, and any $`f' + 1`$ correct evaluations reconstruct that row.

[*hbACSS*](https://eprint.iacr.org/2021/159) and [*Bingo*](https://eprint.iacr.org/2022/1759) repair shares from rows of a symmetric polynomial. [*CHURP*](https://eprint.iacr.org/2019/017) moves keys between committees. All three use commitments based on discrete logarithms or pairings. Our commitments are hashes, for which no homomorphism is needed, and [Backes, Kate and Patra, 2011](https://eprint.iacr.org/2011/281) made that choice too.

## Verifying the dealt rows

Corrupt dealers may send inconsistent rows. Each new party guards against this by first publishing a salted hash of every evaluation of its row, those at absent parties included. A shared coin is opened only after that.

A stored share comprises many values, some modulo the large prime $`P`$ of Moulin's computation and some modulo ML-DSA's $`q`$, and each value has an $`M`$ and an $`m`$ specific to it. Modulus by modulus, the coin selects one random linear combination of all of them, blinded by one more value dealt the same way. The combined polynomials are written $`\hat{M}`$ and $`\hat{m}`$. The new parties publish their combined rows, and the old parties publish their combined points of $`m`$. All parties verify three conditions:

- the old parties' combined points of $`\hat{m}`$ are consistent with degree $`f`$;
- the combined rows agree pairwise, $`\hat{M}(j, u) = \hat{M}(u, j)`$;
- the combined rows match $`\hat{m}`$ at 0.

Tags next assure the old parties that all saw the same lists. The approach of hashing the dealt values and testing one combination follows [Atapoor et al., 2023](https://eprint.iacr.org/2023/992) and [Baghery, 2023](https://eprint.iacr.org/2023/1669), and, with an opened coin, [Shoup and Smart, 2024](https://eprint.iacr.org/2023/536).

The commit point comes here. A failure up to this point can be [opened and replayed](../test-hidden/moulin-majority-identify.md), as no share of the key is used before it. Past the commit point the offset is opened, and a new party stores its row when $`T`$ old parties have confirmed. With the row it keeps a public record of the run, listing the evaluation hashes, the coins, the combined rows and the offset.

## Repair

Repair works without a coordinator. A late party adopts the record whose hash is reported by $`f' + 1`$ peers, and requests from its peers their evaluations of its row. It verifies the evaluations one at a time, against their hashes and against the combined rows, and reconstructs its row from $`f' + 1`$ that pass. A corrupt party that asks for repair learns its row and no more. [The adaptive proof](../../proofs/adaptive-moulin-majority-ahead.md#7-storing-and-repair) shows this.

## Per-run pairwise keys and identification of cheaters

In Majority Moulin, messages between parties are authenticated by tags under pairwise keys. Such keys cannot be stored with the share, for a party that missed the resharing never agreed them with its peers. Keys are set up afresh in each run.

Per-run keys also help to identify cheaters. If keys were stored, a corrupt party could send a false tag to one peer partway through a batch. That batch would be lost, and the coordinator would learn only a dispute pair: two parties, one of them a cheater, and no way to tell which.

In this design each run opens with fresh ML-KEM ciphertexts under the keys that the peers listed on the chain, accompanied by hashes of the derived keys. The coordinator chooses the signer set only after the parties have reported whose hashes failed. It excludes a minimum vertex cover of the dispute pairs, the fewest parties that between them include at least one member of every pair. Section 4 of an earlier version of [Brandt et al., 2020](https://eprint.iacr.org/2020/153) excludes such a cover to identify a cheater. Afterwards a dispute singles out one party, because the hashes bind both ends to their key. The party complaining about a tag discloses the key, and the coordinator verifies it against its hash before verifying the tag.

With this, nearly every failed batch removes a party, for as long as one honest coordinator keeps its findings. An honest party that refuses a run is handled as late. Findings are reset at every change of coordinator or committee and at every restart. On a chain, cheaters who show each signature only to some parties can make honest parties refuse at every due height, and failed batches may then go on without end. Per-run keys lengthen the protocol by one round. Corrupt parties can also push honest parties out of a batch at no cost, until packed Moulin runs short of spare parties.

## Disputes in a resharing

Dispute pairs help less when two committees are involved and each contains corrupt parties. New cheaters enter disputes with honest old parties, and old cheaters with honest new ones, leaving the coordinator unable to tell which vertex cover contains no honest party. Once it excludes an honest old party, there are too few honest shares to decode past a later false value. [A search](../../code/calc/moulin/majority-sets.py) finds a move from 4 parties to 7, and one from 7 to 7, in which a false share from then on identifies no one. The cheaters can therefore repeat the run without limit while the coordinator chooses the same cover.

Accordingly, a dispute in key generation and resharing ends the run before any key is put to use, and the parties all publish their encapsulation randomness, the 32 bytes from which ML-KEM builds a ciphertext. The coordinator repeats the encapsulation. A mismatch points to the sender and a match to the party that complained, in much the way that [Gennaro and Goldfeder, 2020](https://eprint.iacr.org/2020/540), section 4.3, resolve aborts in threshold ECDSA.

## Coordinator rotation and rate limits

The block height also decides who acts as coordinator. For any job, be it a scheduled signature or a resharing, the epoch number determines an ordering of $`f + 1`$ parties, enough that at least one is honest. Each may start a fixed number of blocks after the one before it. [*ROAST*](https://eprint.iacr.org/2022/550) (section 4.4) spaces its coordinators out in the same manner, and [Internet Computer Consensus](https://eprint.iacr.org/2021/632) (section 3.5) holds back proposers by rank.

To keep a corrupt coordinator from starting runs over and over, each party also imposes a rate limit. Going by its local clock, it admits at most one resharing or one batch of attempts in each period, counted separately for each coordinator and each job.

## Security

The reduction is the one for [majority Moulin](../../proofs/moulin-majority.md). $`M(0, 0)`$ masks the offset, and the $`f`$ points of $`m`$ and $`f'`$ rows of $`M`$ that corrupt parties can hold do not disturb its uniformity. Resharing and repair therefore add no lattice assumption.

They do add ML-KEM, and the dispute rule comes with two side effects. The first is false blame. A sender that finds randomness on which an honest decapsulation fails can use it to frame the receiver, something IND-CCA security does not rule out. The second is a guessing loss. A dishonest coordinator can get ciphertexts between honest parties opened whenever it wishes, which forces a reduction to ML-KEM to guess one that stays closed. The loss in [the bound](../../proofs/adaptive-moulin-majority-ahead.md#13-the-theorems) rises with the number of runs and of ciphertexts, first against quantum attackers. Corrupt coordinators drive both numbers up, and the rate limit caps only how fast they do so.

None of the three variants below removes both side effects, and the last is never used together with the other two. In the first, signed disputes, a ciphertext is opened only if its receiver signs a complaint under an ML-DSA-87 key. The guessing loss disappears, and secrecy now also hinges on these signatures. The second adds to signed disputes one ciphertext kept for each pair of parties. This also stops coordinators from inflating the number of ciphertexts, but the secret of each such ciphertext is held in memory for the committee's lifetime, and if an honest party signs a dispute because of a fault, that one dispute can let $`f`$ cheaters learn the key. A party keeps each secret for one committee and index of the receiver, never by ML-KEM key. Otherwise a cheater can list an honest party's key, dispute its own ciphertext and open an evaluation between two honest parties. [The specification](../../specs/moulin-majority-ahead.md#10-coins-between-honest-parties-need-never-open) gives the rules of both variants, and [the adaptive proof](../../proofs/adaptive-moulin-majority-ahead.md#11-signed-key-runs-and-kept-encapsulations) covers them.

The third gives each run a signed ML-KEM key whose seed is opened in a dispute. This removes false blame, because the coordinator rebuilds key and ciphertext from the opened seed and randomness and can therefore recognise a failed decapsulation. The guessing loss is unaffected, and secrecy additionally depends on the signatures. Secrecy for this variant is not proved. The construction follows [proactive sharing](https://doi.org/10.1007/3-540-44750-4_27) (section 6) and the signed ephemeral KEM key with forward secrecy as stated in section 1.1 of [Han et al., 2021](https://eprint.iacr.org/2021/863). The design has a pitfall. Opening the seed also reveals the keys of the tags that the party sends, so a dishonest coordinator could provoke a dispute and afterwards send tagged messages in that party's name. Seeds are therefore opened only after every listed party has signed a statement that the run failed. After signing it, a party takes on no task in that run. Conversely, a party that has taken a task does not sign the statement. Both the key and the statement are signed for the run and for the party's place in it. [The steps](../../proofs/moulin-majority-sketches.md#keys-for-one-run) list these rules alongside the attacks they block.

## Comparison

However many committees have passed, the light client reads one header and one signature. A block above the last signed height still needs a list of votes, and nothing shows that a signed header is the newest. In return the design has two drawbacks that [lists of votes](vote-lists.md) lack: a shared secret that can leak, and a bound that weakens with use.

[Gyre on last blocks](group-key-on-a-chain.md#three-families-of-signers) is a robust signer that runs on the engine of [Gyre on a log](../test-opened/gyre-async.md) and can do the same job. This design does worse than Gyre on last blocks when a committee is replaced outright and the newcomers include corrupt parties. Coordinators do not learn from each other, so up to $`f + 1`$ of them may each have to identify the cheaters from scratch.

## Limits

- Old shares do not expire. Any $`f + 1`$ stored shares from any committee that ever held the key are enough to recover it. With 25 validators and $`f = 8`$, that is 9 disks. As a result, the smallest committee permanently caps security. The same holds for $`f + 1`$ of that committee's ML-KEM decapsulation keys, including backups, since they open recorded repairs as well as new ones. Parties also claim their shares under these keys. An attacker holding $`T`$ of them from a committee that once voted, together with the keys authenticating those parties' links, can plant a false sharing, whereupon the genuine holders erase theirs under the rule below. For a committee that has not yet received the key, the keys of $`f + 1`$ parties are enough while its honest parties are repairing.<sup>[sketch](../../specs/moulin-majority-ahead.md#9-what-the-chain-takes)</sup>
- Secrecy requires finality. Should $`f + 1`$ honest parties of an old committee follow a false chain, that chain can install corrupt parties as the next committee, and with $`f`$ cheaters a resharing transfers the key to them. One misled new party, with $`f'`$ silent cheaters, blocks each resharing. Ending the key also requires less. A single honest holder that accepts a false last block as final erases its share and keys under the rule below. If no other committee holds the key at that point, $`f`$ cheaters going silent leave $`T - 1`$ holders, and from then on the key can neither sign nor move.<sup>[sketch](../../specs/moulin-majority-ahead.md#9-what-the-chain-takes)</sup>
- Mixing implementation versions can leak the key. Two implementations that disagree, on a rare input, in one coefficient of the challenge in the last product [leak the shares](../../proofs/moulin-majority-sketches.md#faults-and-unequal-implementations) of the smaller group of signers. One such share lets $`f`$ cheaters compute the key, and in a sharing without cheaters, $`f + 1`$ such shares over its lifetime are enough to reconstruct it. Putting a digest of the implementation into each run rejects mixed runs, but it forces $`T`$ signers to switch in step. The digest also lets through faults, and the same program behaving differently on two machines.
- Repeated randomness and cloned state. A party that restarts drops any run it was in: where each run has a signed ML-KEM key, a resumed run gives $`f`$ cheaters the key. With one repeated random source or one copied process, $`f`$ cheaters can obtain the key. This variant cannot adopt majority Moulin's [sealed layer](../test-hidden/moulin-majority.md#limits): its disputes open keys and encapsulation randomness. One row written by an outsider onto an honest party's disk has the same effect, as no test tells it apart from a correct row.
- The bound on message bytes increases with the number of key generations and resharings, and nothing keeps count of them. The rate limit caps only the rate, and one admitted invitation can start $`f + 1`$ resharings. While a resharing is pending, 33 cheaters among 100 validators can so start [1,122 resharings in each period](../../proofs/moulin-majority-sketches.md#limits-on-a-chain) of the rate limit.
- Liveness. If the chain does not reject duplicate listings, a corrupt party that lists a copy of another party's ML-KEM key blocks every resharing undetected, and in the first committee it blocks key generation. Corrupt parties are also able to [delay each resharing](../../proofs/moulin-majority-sketches.md#limits-on-a-chain) by one epoch. A validator that misses the deadline for listing keys never repairs in that committee. With one such validator, $`f`$ cheaters who take part in the resharing and go silent after the old committee has erased leave $`T - 1`$ holders, and the key can never again sign or move.<sup>[sketch](../../specs/moulin-majority-ahead.md#9-what-the-chain-takes)</sup>

Erasure mitigates the first two limits. Each resharing uses a fresh mask, as in proactive sharing. So $`f`$ old shares and $`f'`$ new rows together [show nothing of the key](../../proofs/moulin-majority-sketches.md#limits-on-a-chain), as long as the recorded deals stay closed. A party erases its share, together with the ML-KEM key that would open recorded traffic, when $`T`$ parties of a committee that has voted since the old committee's last vote claim the key, and not before. This rule needs that a committee which has voted and been replaced never counts as voters again, and that a party misses no last block that changed the voters. Otherwise two committees can each erase on the claims of the other, and [the key is lost](../../proofs/adaptive-moulin-majority-ahead.md#12-five-rules). Erasure helps only if this information reaches each party in time. A committee that is named in a last block but never votes holds on to its shares and keys permanently. Erasure also reduces protection against loss. $`T`$ claims establish no more than $`f + 1`$ honest holders, the least number that can reconstruct the key, so losing one more disk before the repairs finish loses the key. A host that takes part in two chains has to [keep its keys apart by chain](../../specs/moulin-majority-ahead.md#8-launch-leaving-and-clients), and no run checks this. If it does not, a second chain listing these keys can stall the key or cause the host to erase them. The page on [old shares](../across/old-shares.md) covers this further.
