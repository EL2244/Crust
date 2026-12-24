# The example deployment and service

`tfaest` is one way to meet the [requirements on a deployment](../README.md#deployment-requirements), and none of the protocols presupposes the choices described here. Those choices decide how each presignature is limited to one message, which components must be trusted in consequence, and what effect failures have on signing.

Operators can either run the commands manually or start the example service. Within the service, `tfaest serve` operates a key holder as a server and `tfaest coordinate` operates the coordinator. The coordinator keeps the pool full by generating batches in the background, accepts messages from clients and collects the signers' replies. The service includes no consensus protocol. Parties talk to each other over [`tf-tcp`](protocols/channels.md) with a pre-shared key for each pair, and two of them connect only if their lists of `members`, their settings and their source checksums match. `tfaest help` prints the commands and settings.

## Single use

A rule common to all signers, combined with a durable record at each signer, enforces single use.

### Rules against reuse

The `reuse-rule` setting names which of the [three rules](protocols/threshold.md#single-use) applies, and there is no default. Under `overlap`, quorums are so large that any two of them have `t` signers in common, at least one of whom is honest. With `allot`, each presignature is reserved for one fixed quorum. When `external` is chosen, the deployment gives each presignature its message by some other means, such as a trusted external log. `tfaest sign` runs no policy program, and this rule checks only the size of the quorum, so each operator must first check that the presignature is assigned to this message for good. `tfaest list` can show presignatures that a quorum without this party has used. The number of parties that need to be online depends on the rule.

| Step | Parties online | 2-of-3 | 3-of-5 |
| --- | --- | --- | --- |
| Batch generation | the whole committee (at least `2t - 1` members) | 3 | 5 |
| Sign, `reuse-rule = overlap` | any `ceil((n + t) / 2)` | 3 | 4 |
| Sign, `reuse-rule = allot` | any `t`, drawing on their part of the pool | 2, with a third of it | 3, with a tenth of it |
| Sign, `reuse-rule = external` | any `t` | 2 | 3 |

Parties whose values differ decline to connect, because a mixture of rules can expose the key. The presignatures are the same under every rule, but `tfaest presign` requires the setting anyway so that it can make this comparison. Signing connects only a quorum, and two quorums whose shared signers are all corrupt would never find out that their rules differ. A later change at some parties can go undetected for the same reason. To change the rule, all parties stop signing and discard every presignature that anyone has tried to use. A store keeps no list of erased names, so a presignature counts as tried unless every member of its signer set still shows it in `tfaest list`. Discarding all presignatures avoids this check.

### Records

A signer keeps a secret of 111 bytes for every presignature and, before it consents, records the message digest with that secret. `FileStore` is one locked file of checksummed slots of 512 bytes, and it must be kept on a local file system where locking works. It puts the record in the same slot as the secret and waits for `fdatasync`. The store erases a damaged slot, rejects every operation after a write has failed, and turns away a forked process. It cannot tell whether it has been restored from an older copy, and in this sense any copy that is missing even one record is already an older copy. The server must therefore be stopped before its store is moved or copied. A store that finds another file in its place stops working, but it notices only at a write, which can be too late, and all presignatures in that file must then be discarded.

### Erasure and storage

After a presignature is spent, its secret is still a share of the key and has to be erased. `tfaest sign` erases it after the signature has been obtained, signers outside the quorum must run `tfaest discard`, and within the service the coordinator has a party that is up erase it within about a quarter of `timeout-ms` after the request ends. A party that was down keeps the secret until a sweep finds it; the sweep runs about once a minute and waits for the batches and requests under way. Deleting the store's file does not overwrite it, so all its presignatures must be discarded first. When it opens the file, a `tfaest` built from different source code erases every secret, which means that a group that upgrades must presign again before it can sign. Overwriting does not extend to flash remapping, copy-on-write storage, snapshots, backups or swap. The store must therefore be excluded from backups and snapshots, and backups of an old share must be erased once a resharing is confirmed.

It is fine to keep the public parts of presignatures on untrusted storage, which is mounted at `DIR/presignatures` in a party's directory or at `HUB/stock` in the coordinator's. The exception is `HUB/stock` under `external` without a log, which must be trusted. In both directories `tfaest` writes only new files, and never through a link. `HUB/stock` should be deleted after a resharing or an upgrade, both of which erase the secrets that the parties keep for their presignatures; otherwise requests fail until the older presignatures are used up.

## Trust assumptions

### Policy programs

The policy programs control which messages are signed.

Before it consents in round 1, each party runs its `--policy` program, with the message on standard input and three arguments: the presignature's name, the quorum, and the digest in hexadecimal. The program consents only if the first line it prints is `consent DIGEST` and it exits with status 0, and it should print nothing else.

Under every rule `t` consents suffice, so `t - 1` corrupt parties need the agreement of only one honest policy. The larger quorums of `overlap` do not raise this number, because the coordinator can order presignatures for a signer set of only `t` members.

Because it can repeat a refused request any number of times, the coordinator will find a wrong decision even if the policy gives one only during a short window. To guard against this, a program should print nothing until every check has completed, and a new version should be installed by renaming it over the old file, never by editing the old file in place. A party ignores the consent if the program's own file changed during the run, but it does not watch the files that the program reads or calls. Consent never expires, and a coordinator may report a failure while it holds the signature. Under `--policy sign-everything`, whoever controls the coordinator gets any message signed, and so does anyone who can open the coordinator's socket, given that clients are not authenticated.

### The coordinator

The trust placed in the coordinator varies with the rule.

Under `overlap` and `allot` the signers enforce the rule themselves. Beyond the above, a corrupt coordinator is limited to stopping the service, wasting the pool, and keeping used secrets from being erased. It chooses the committee, but each party picks the backend itself and refuses one that tolerates fewer than `t - 1` corruptions. A party accepts as its coordinator any holder of its `channel-coordinator.key`, which can have it erase any presignature; an honest coordinator has it erase all those that are not in its own pool, so a party's store serves one coordinator only.

Under `external` with a log, the policy programs can look up the presignature's name in the shared log. The log must assign each name to one digest atomically and never reassign it, even if the request then fails. A program consents only after the log has durably assigned the name to the digest that the program was given; finding no entry is not enough. Every honest party must perform the lookup, and the log must withstand the coordinator and `t - 1` parties. It has to compare digests, because two messages that agree after parsing may be different messages. It must not be cleared while some party, present or absent, holds a presignature that it lists.

Under `external` without a log, the coordinator and `HUB/stock` are trusted with the key. An honest coordinator durably removes each presignature from the pool before using it. A corrupt one can obtain the key from two approved messages and `2t - n` corrupt parties (one in 2-of-3 or 3-of-5, and none if `n >= 2t`). Restoring its directory from a backup, or running a copy of it, is equivalent to corrupting it.

The key can be lost in this way without any adversary. If the coordinator shares a host with one party (and with the log, if there is one), then for `n >= 2t - 1` restoring that host can be sufficient: the coordinator tries a used presignature on other quorums until one of them signs, and the two signatures reveal the key. Under `overlap` and `allot`, and under `external` once the log or the trusted coordinator has been rolled back or corrupted, restores of different parties accumulate for as long as their presignatures exist.

No presignature may therefore outlive a restore. Before anything is restored, all servers are stopped and nobody signs. After the restore, and before any of them starts again, every party runs `tfaest discard --presignature all`, the parties that were not restored included, and `HUB/stock` is deleted.

## Failures

If a response is missing or the resulting signature is invalid, the coordinator moves on to another quorum and, for one minute, avoids any party that may be at fault. Outside `allot`, a retry uses the same presignature. A crashed party adds at most one failed attempt to a request; a frozen party adds one `timeout-ms` on top of that. A party that is slow but answers in time is not avoided. There is no way to trace a wrong response to its sender, so a corrupt party sending one is identified by elimination, at up to two round trips per attempt, and has to be identified again every minute. Such parties can make a request fail, because a request is abandoned after at most `2n` attempts. 2-of-3 under `overlap` has no second quorum: any failure halts signing.

Presignatures are used up by refused requests (one per request, or under `allot` one per attempt) and by requests that fail because more than roughly 250 are outstanding at once. While any committee member is down, no batch is generated. A failed batch does not reveal which party is responsible. `allot` gives each quorum its own part of the pool, yet only the total size triggers batch generation: a party that presigns but does not sign exhausts the other parties' part, after which two in three requests fail in 2-of-3. A corrupt party can also [steer the names](protocols/threshold.md#single-use) of presignatures to keep this part empty. Anyone who can reach a party's port can [block its new connections](protocols/channels.md#assumptions).

## Resharing

[Resharing](protocols/resharing.md) gives the key new shares; its benefit hinges on the erasure that comes after.

`tfaest reshare` needs a fresh directory at every participant. It first locks the old store, so that no other process signs, presigns or confirms with the old share, and it overwrites nothing until all new holders have confirmed their shares in [step 5](protocols/resharing.md#protocol). It then overwrites the old share and store with zeros and erases the old channel keys. After a crash or an error nothing may be deleted, since other parties may already have erased their old shares. In that case, or for an old holder that was absent, all new holders run `tfaest confirm` together with the old holders that have yet to erase, each of which names its old directory under `--old-homes`; this repeats step 5 and completes the erasure. After a disk error the machine must be restarted first, because a second flush can succeed although the share never reached the disk. If `tfaest confirm` fails too, the key has to be reshared again into fresh directories, from the shares of this attempt if any party has erased its old share and otherwise from the old shares, and each party lists its other directory under `--also-erase` if that directory holds a share.

A corrupt holder can confirm to some parties and later claim to hold nothing, so the shares of an abandoned attempt must be kept until a later sharing has been confirmed. They must then be erased. This falls to the operator, who lists those shares under `--also-erase` in the next attempt of `tfaest reshare`. If the operator skips this, an adversary can cause one attempt to fail, keep its own share from it, allow the next attempt to succeed, and later compromise other machines holding shares from the failed attempt. Shares left by a failed `tfaest import` must be erased too: the import is repeated in directories with fresh channel keys, and `tfaest confirm --old-homes` then erases them. Neither `reshare` nor `confirm` erases a directory it is not given. A guest's new directory has to be wiped by hand, as does a directory whose share is missing or damaged or whose store `tfaest` refuses as damaged.

Supplying the new directories with fresh channel keys, set up by other means, is also the operator's task. The only reuse `tfaest` can detect is a key found in a directory it has been told to erase, and it refuses such a key. A refresh in this deployment relies on ML-KEM, the source of the channels' forward secrecy.

## Measurements

    cargo build --profile measure -p tf-cli
    cargo build --profile measure -p tf-cli --example lying_party
    tools/service.py --protocol two-round,two-round-overlap,two-round-allot --network lan

In order, the three values of `--protocol` map to the rules `external` (with no log, meaning that the coordinator is trusted), `overlap` and `allot`. Every party, the coordinator included, is a process pinned to `--cores-per-party` cores of its own and sits behind a single [emulated](protocols/channels.md#emulation) uplink. Presigning threads run at lower priority.

The rate of batch generation is the number of presignatures that the coordinator writes per second, without `fsync`, while `--refills` sessions of size `--batch` run concurrently and no signing takes place. It is measured over complete sets of concurrent sessions (waves in [results.md](results.md)), after one such set for warm-up. "Sent each" is the traffic of the MPC; each party also sends the coordinator a copy of the data that the coordinator stores. CPU time and memory are those of the busiest party and do not include the coordinator.

Signing latency runs from the client's request on the local socket until the signature has been verified, with 32-byte messages signed one at a time under `sign-everything`, which starts no program. It includes two round trips, the parties' `fsync` (under `two-round` also the coordinator's), reading the presignature from the page cache, and Verify.

Latency is measured during batch generation at full rate (`refilling`), with no other load (`idle`), with one party killed (`one-down`), with as many parties killed as the quorum allows (`most-down`, run only if that is at least two), with one party frozen (`frozen`), and with one party sending wrong responses in round 1 or in round 2 (`liar-1`, `liar-2`). No failure is reported to the coordinator. The maximum shows the time needed to discover the failure; it is measured once and with random quorums, so it is not the worst case. The median shows the latency after discovery. Under `allot`, the pool is first made large enough that no quorum runs out.

The coordinator's connections are kept open. Each batch, however, opens new connections between the parties. The emulation does not delay their handshakes. On a real network they add a few round trips per party. The [limits](measurements.md#limits) of the other measurements carry over to these.
