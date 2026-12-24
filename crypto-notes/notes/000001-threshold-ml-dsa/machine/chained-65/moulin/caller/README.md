# Calling program and coordinator of chained Moulin

This folder holds two hand-written C programs; no theorem covers their C text. Terms and the duties D1 to D10 are those of [RULES.md](../../RULES.md).

The calling program `moulin` (moulin.c, system.c, system.h, glue.c, checks.c, sheet.h) runs the entries of the proved code for the parties on one machine. It manages files, randomness, clock, links and approvals; the duties for which it is trusted are listed [below](#duties). Its tests on namings, descriptions, files, frames, starts, requests and clocks, and all its hashes, are the entries of a second proved program, printed in [gen-caller](../gen-caller) and stated in [Caller/Stmt.lean](../../../shared/chained/lean/Caller/Stmt.lean). moulin.c reads files and frames into one array, the *sheet* (sheet.h), calls these entries and acts on the first byte of the reply. C code outside the proved entries covers the commands `report`, `retire` and `hash`, the search for foreign key files, the comparison with the bound hash in `show` and `report`, the slot and the lengths of a frame before it is read, the lengths of replies and stores, and byte 0 of a store before a report is written.

The coordinator `coord` (coord_tool.c, coord.c, coord\*.h) steers key generations, batches, online phases and resharings. It is untrusted: public data is all it sees, and the entry for Assemble, compiled or from the binary, produces its signatures.

This file documents both this folder and the folder [chained-44](../../../chained-44/moulin/caller), which holds the same two programs with different constants.

| | chained-65 | chained-44 |
|-|-|-|
| mark | `65 chained` | `44 chained` |
| public part of a stored share, bytes | 6,636 | 4,460 |
| secret part of a stored share, bytes | 25,280 | 21,056 |
| [store](../tests/stores.out) of a key run, MB | 1.6 to 3 (6.2 at $`N = 128`$, $`f = 1`$) | 1.5 to 2.6 (5.0) |
| [store](../tests/stores.out) of a batch, MB | 15 to 78 (22, 37, 69 at 100, 25, 5 parties) | 11 to 63 (18, 29, 54) |

In both, a batch has `K` = 32 nonces and a packing factor `KAPPA` of at least 2, and a phase lists 3 nonces. A key run is refused if $`N \lt 2f + 3`$ in the committee that receives shares, a start is refused beside a stored share of another length, and `committee` and `show` warn if $`N - f \lt T`$ or $`N \lt 3f + 3`$.

## Building

    make GEN=../gen OUT=DIR           # both programs on the printed C
    make -C ../binary OUT=DIR         # both programs on the proved binary for the processor at hand
    ./demo.sh DIR WORK                # key generation, test, resharing, test, retiring

The build by [the makefile in ../binary](../binary/Makefile) is the only one running the entries without trust in a compiler, including those of the calling program's tests, which have their own binaries. The rest of the calling program is compiled in both builds. `OUT` is an empty folder for each build, since make keeps what another tree left there, and `GEN` is the printed code of this tree. As a safeguard, `moulin` tests the size of the workspace at compile time. At startup it tests the sizes of a store and a hash of the entire binary, which differ between the two folders, and a hash of its tests, printed or binary, with the addresses of all entries in the binaries. Printed C of another program with the same sizes passes these tests. The coordinator needs `unsigned __int128` and OpenMP.

[demo.sh](demo.sh) runs a key generation and a resharing, each with its test signature (D9), and retires the old parties. It needs flock and Python's cryptography package with ML-DSA. For brevity it has one machine and one account and lets the coordinator start `serve`, which the rules below forbid in use.

## Commands of a party

    moulin make DIR NUMBER INDEX
    moulin committee NUMBER T F EK... > NUMBER.committee
    moulin show DIR NUMBER
    moulin hash KEY
    moulin serve DIR -|unix:PATH|tcp:HOST:PORT APPROVE
    moulin report DIR NUMBER
    moulin retire DIR OLD NEW {NAME ALL | from NUMBER | drop FILE}...

| File in DIR | Content |
|-|-|
| NUMBER.id | the secret, with encapsulation key, index, hash of the naming and mark |
| NUMBER.ek | the encapsulation key |
| NUMBER.text | the naming, put there by the operator before `make`: the lines `owner …`, `use …`, `family …`, `number NUMBER`, then sizes, key and operators in any form, below 32 KiB |
| NUMBER.committee | the description, put there by the operator |
| NUMBER.bound | the hash of the naming and description to which the number is bound |
| NUMBER.NAME.key | a stored share |
| NUMBER.NAME.report | a report: name, $`\mathsf{pk}`$ and the hashes of both descriptions |
| NUMBER.retired | written when `retire` begins to erase |
| period, lock | the time of the last start; the file that is locked, which is never removed |

**make** forms the keys of a party for the naming in DIR. **committee** writes a description from the encapsulation keys, refuses a key that is blank or out of range (D2), and warns if $`f`$ parties can stop all batches. **show** tests naming and description, binds the number to them, warns as `committee` does, and prints number, $`T`$, $`f`$, $`N`$, the hash and the mark, after the words `NO PARTY` if DIR has no secret for this number. **hash** prints the hash of $`\mathsf{pk}`$ in the public part of a stored share, and number, $`T`$, $`f`$, $`N`$ and name on the error output. **serve** answers the coordinator on up to 4 links, each with up to 8 processes in memory ([below](#running-serve)).

**report** prints a line for each key: kind (`keygen` or `join`), number, $`T`$, $`f`$, $`N`$, name, the hashes of $`\mathsf{pk}`$, of the whole report (`all`) and of both descriptions, and the mark. A file with no report gets a line that starts with `unreported`, and one whose report is damaged a line that starts with `FOREIGN`. The status is 2 if a line starts with `UNREAD`, `DAMAGED` (length or closing hash) or `OTHER` (whole, but not of this report or not of the index in the secret), or with `MISSING` for a report without its stored share. An operator does not tell a stored share as held (D9) if its line has one of these four words, `FOREIGN`, `pk -` or the ending `tmp`, and tells none as held unless `show` passes without `NO PARTY`, since `report` passes a damaged or missing secret. An unreported file is not tested for the index. None of these words is by itself a ground for `drop`. `report` is refused once `retire` has begun, and only status 0 of `retire` shows that it has ended.

**retire** tests that each stored share of party OLD stands in a report of a committee NEW above OLD, given by its name and the hash `all`, on descriptions bound in DIR. The old description of such a report is that of OLD, or that of the last pair `from NUMBER` before it. Then it overwrites and removes secret and stored shares. The pair `drop FILE` gives up a stored share by name, and the operator uses it in three cases only:

- for a damaged file of which no whole backup is left, none being destroyed for this purpose (a file that is unreadable, too long, or shorter with a closing hash that holds is not damaged: owner, mode and links are mended first, and otherwise [D9](#d9-test-and-erasure) below applies);
- for a key that D9 lets go toward another number than NEW, where nothing is tested;
- for an erasure that counts as a loss (D9).

The operator first removes the report of a file that is dropped. For an unreported file only D9 bars `drop`, and the program does not. With `drop` alone NEW may be OLD. Both numbers must be bound by `show`; otherwise the operator of a party without stored shares stops `serve` and shreds OLD.id and OLD.\*.tmp by hand.

## The mark

The mark names parameter set and form of the program, and is not the mark on stored shares of [majority Moulin's section 11](../../../../specs/moulin-majority.md#11-resharing). `make` writes it into the secret. `make`, `show`, `report`, `retire` and all starts refuse a party whose secret has another mark or none. A party with a damaged or unreadable secret can, but for processes under way, only report and retire (if the file opens for writing), under any mark. A party whose secret was removed is not made again, which is left to the operator.

The mark ends the lines of `show` and of key runs. It ends those of `report` if the report was written under it, and otherwise, or if the report is damaged, the line says `FOREIGN`. Each hash of a description in these lines, in reports and in `retire` is $`\mathsf{SHA3}(\text{mark}, \mathsf{SHA3}(\mathsf{SHA3}(\text{naming}), \mathsf{SHA3}(\text{description})))`$, with $`\mathsf{SHA3}`$ for SHA3-512, so that programs with different marks print different hashes ([marks.py](../tests/marks.py)). Public keys, descriptions, stored shares, approvals of messages and the proved program carry no mark. A stored share is tied to number and index only, so no file is moved to another party.

## Running serve

**Starting and stopping.** The operator, never the coordinator, fixes command line and environment of `serve`. Under ssh this takes `restrict` and a forced command, no forwarding, pty or AcceptEnv, and error output to a file, and links are not capped there. The operator runs no coordinator on the machine, and no coordinator or client under the account of `serve` or in DIR, since the coordinator sends any file named as MESSAGE and replaces any named as OUT, KEY or NEWKEY. No other account can write DIR or a folder above it. Only the coordinator may reach the link: a batch starts without approval, so whoever holds the four links stops the party. The error output must be open (not tested) and may not be the link.

Links end with their listener, which SIGTERM stops, and under `-` the starter ends them. This cuts batches and key runs, and an APPROVE that is cut runs on and may record a yes. A party has stopped, or has a new APPROVE, only when no earlier process `moulin` is left and the lock of DIR is free. The starter must not restart a stopped `serve`, runs it without a wrapper and lets links end by SIGTERM. SIGTERM ends the listener by the signal or, as process 1, with status 0 once its own links and approvals have ended. A `moulin` entered from outside, as by `docker exec`, is not awaited and can die unwiped.

**The command APPROVE.** It runs in DIR with the rights of `serve`, so it can read secret and stored shares, on bytes that coordinator and client pick. It therefore hashes or compares only. A parser of messages runs under an account that cannot read DIR, on its own copy and without any descriptor of APPROVE, through which it could move the offset or drop the lock. Further rules follow.

- APPROVE is one script by absolute path, not empty, without variables on its command line (systemd erases an unknown `${a}`, and `sh $X` with X empty runs the message).
- Its yes is exit status 0 of the whole command line. The last command decides and output is not read. curl, pipes, trailing commands, the negation of a command that dies and an `if` that takes no branch can end with 0 on a no, so a no is tried before use.
- It must read all its input from descriptor 0, a sealed file that is whole before the start. /dev/stdin starts at byte 0 again; it and mmap count as unread, and a seek to the end counts as read. Having read is no proof of having compared: buffered readers such as `grep -q`, awk with `exit` or readline can take all and decide on a part.
- It needs a time limit and `ulimit -v` around the whole command. It holds the lock of DIR until it ends, also if its link is cut, so it calls no `moulin` on DIR and leaves no process behind.
- No other account can write its scripts and records. These change whole, by rename and sync of file and folder, under flock on DIR/lock, which APPROVE already holds and the operator takes.

What it must compare is in [D2](#d2-committees) and [D8](#d8-approvals).

**Frames.** A request has a head of 26 bytes: entry (1 byte), slot (1), own and other order number (8 each), and the lengths of `inp` and of the message (4 each), all little-endian. Then follow `inp` (at most $`2^{28}`$ bytes) and the message (at most $`2^{24}`$). The entries are numbered `make` 0, `keygen`, `batch`, `leave`, `join`, `first`, `step`, `begin`, `phase`, `close`, `handed`, `free` 11, and 12 drops the process. A request for `make` calls nothing. The answer is the public reply, after its length in 4 bytes.

**Memory.** The stack needs 2 MB, of which `serve` takes 1.8 at the start of each link, and otherwise faults at once. Each process needs a store of the size in the table above ([stores.sh](../tests/stores.sh)). All memory is locked but the copy of the message for APPROVE, for which `ulimit -f` must allow 16 MiB. So `ulimit -l` must allow what is wanted and be finite. It binds each link apart, so links times limit must fit in memory, and under `-` the starter must cap the links. A hostile coordinator can make a party lock 285 MB a link (the largest frame) and 32 stores (8 on each of 4 links) without approval, and a kill for lack of memory wipes nothing.

| Variable | Read by | Meaning |
|-|-|-|
| `MOULIN_LIFE` | `serve` | lifetime of a process in seconds (3,600) |
| `MOULIN_IDLE` | `serve` | seconds after which a link without a process ends (60; 0: never) |
| `MOULIN_CLOCK` | `serve` | a PTP device for the period, in place of the system clock (D6) |
| `MOULIN_OUTSIDE` | `make`, `serve` | a character device whose bytes are mixed into those of the kernel (D1, D6) |
| `MOULIN_UNLOCKED` | `moulin` | if set, memory stays unlocked where the limit is too small; for tests only |
| `MOULIN_KEY`, `MOULIN_COMMITTEE`, `MOULIN_NAME`, `MOULIN_TEXT`, `MOULIN_SIGNERS`, `MOULIN_HASH`, `MOULIN_INDEX` | APPROVE | set by `serve` (D8) |
| `COORD_TRIES` | `coord sign` | further sets to try after a failed batch (0) |
| `OMP_NUM_THREADS` | `coord` | number of cores (all) |

## Duties

Each part says what the calling program meets and what it leaves to the operator.

### D1. Secrets

The 128 fresh bytes, once for each party, are met given the kernel, and are xored with bytes from `MOULIN_OUTSIDE` if it is set. The buffers of `make` and the workspace are wiped, and at the end the stack too (D7); only the wipe by whole calls of the binaries is proved. That no later state of the generator gives the bytes again rests on the kernel and is not tested. An existing or retired party is not made again (an emptied one is), and a party whose key stands in both descriptions starts no resharing. One mark for a party, fixed at `make`, is met.

The operator answers for saved seeds of the generator. It also sees to it that a build under this mark holds the printed code in ../gen and ../gen-caller (built in ../binary, also the binaries in ../binary/gen and ../binary/gen-caller) and the source in this folder. It bakes no party into a snapshot, and keeps, reads or resumes no snapshot that was taken between boot and `make`: its kernel may hand the same bytes to another program, and a coordinator publishes such bytes as [its salts](#the-coordinator). It never rewrites a secret for another mark or program, and keeps one mark for a DIR.

### D2. Committees

Namings and descriptions come from DIR. The program tests the own key at the own index, keys that are distinct, in range and not blank (`KeyOk` in [Caller/Base.lean](../../../shared/all/lean/Caller/Base.lean); `coord keygen` and `coord reshare` test this too), one naming and description for a number, the hash of the own naming against the secret, equal lines on owner, use and family in both namings of a resharing and, as the table above lists them, the size of the committee that receives the shares and the lengths of the party's stored shares. Descriptions have one form in both folders, so a party cannot see which program the others run.

For a key run APPROVE reads one line: `keygen`, `leave` or `join`, own and other number, name, the hashes of the own description, the other description and $`\mathsf{pk}`$, and the mark. Zeros stand where there is no value and for the own description in `leave`, and the name is `-` in `keygen`. APPROVE must compare the whole line and `MOULIN_TEXT`, spend its approval (one that stays unused is withdrawn), and compare hashes and mark with those heard from the operators, not with a line of the own program.

The operator approves a key run only after it has heard, in person and from all $`N`$ operators, the show line of the description that receives the shares (in `keygen` the own, in `leave` and `join` the new one), without `NO PARTY` and with the mark of this program. Each operator states the index given to `make`, which the line does not hold, and if the indices do not all differ the start stops. The hash in the line covers the naming. The program does not read sizes, key and operators in it, which the operators test by D2 of RULES.md. Any other answer, or none, stops the start. The name of a sharing also binds number, $`T`$, $`f`$, $`N`$ and the keys of its holders, and parties on different descriptions stop in round 3. This is a second guard and replaces no test, and the hash of the old description is the only guard of `join`. For `join`, name, $`\mathsf{pk}`$, mark and the hash of the old description (`own` in their lines) equal $`f + 1`$ reports of known operators of this old description, or what D9 allows in their place, with its $`f`$ as known before.

The following is left to the operator and not tested. Both committees keep their bounds. A new key comes from `keygen` only, and a resharing never changes the $`\mathsf{pk}`$ that users hold. A new committee takes the next number, and a number serves one $`\mathsf{pk}`$, so processes are ended before a further key run is approved. The report NUMBER.NAME.report is compared off the coordinator's path (`report` binds a description without the test of the own key). Users take $`\mathsf{pk}`$ from $`f + 1`$ equal reports of known operators of one description known before, heard after the signature on its test (D9).

### D3. Stored shares

This duty is met, given the file system. A file ends with its SHA3-512 and is written to a temporary name, synced and renamed without replacing, before the reply leaves. It is tested before each start. Leftovers NUMBER.\*.tmp of a cut are overwritten and removed at each start and by `retire`. The public part is cut from the own reply.

### D4. Stores

This duty is met: each start runs on fresh zero pages, later calls get the same arrays (the proved program tests neither), and the public array is read between calls only. Write access to DIR is left to the operator.

### D5. Calls

This duty is met by one thread, private copies of `inp` and `msg`, an own workspace and a flag `busy`. A signal (D7) or fault ends all processes of the link, replies are copied in the callback, and a failed send ends the link. A party where a call is cut and goes on, or whose store is copied in parts, counts among the $`f`$. A snapshot of the whole machine taken in a call is a call and a clone, and the machine counts among the $`f`$ once it is resumed (D8).

### D6. Clones and repeats

Stores are locked, wiped on fork, and never dumped, merged or saved. They are wiped after a report, an end or a drop, and after `MOULIN_LIFE` seconds, counted on the boot clock (also on a silent link) and, at each frame, on the clock of the period. They are also wiped at the next frame or approval after a suspend of 2 s or more (for certain from 4 s), or if the clock of the period has gained more than 1 s on the boot clock (for certain from 3 s; plus 0.1% of the age). A step of the clock or a paused machine can therefore end all batches, and SIGCONT ends them.

Source bytes come from the kernel, xored with SHA3-512 of 576 bytes of `MOULIN_OUTSIDE` if it is set. This is a character device, given by absolute path. Only its kind is tested, so /dev/zero and /dev/urandom pass. The operator answers for the device lying outside each snapshot, never repeating, and buffering at most 512 bytes inside the snapshot.

The period is the time in nanoseconds, of the PTP device `MOULIN_CLOCK` if it is set and otherwise of the system. A time not above the last one, which is durable, or a damaged file `period` starts nothing, and a time before the start ends the process. After a clock that ran ahead, the file `period` is removed only with all processes ended and at a time past every true start. The operator answers for this clock lying outside each snapshot, never being slow or set back and being set by no network; a failure is told, and the count by windows then no longer holds. A resumed snapshot brings the system clocks back with it. The test on the two clocks is only a guard: it needs `MOULIN_CLOCK`, and a twin within seconds, or a hypervisor or time daemon that moves the boot clock too, passes. The lifetime of the theorem is the longest `MOULIN_LIFE` of any party, with the drift of the clocks.

### D7. Secrecy

The program allows no core dump and no tracing. The operator answers for the rest: no hibernation, no reading of freed pages (a kill wipes nothing), and disks, snapshots, swap of the host system, and merging or compression of pages by a hypervisor.

At its end, at an error and at a signal or fault the program wipes stores, workspace, the stack that it has taken and the saved registers. SIGCHLD, SIGURG and SIGWINCH do nothing, after SIGSTOP it wipes only at SIGCONT, also past `MOULIN_LIFE`, and a signal waits while a file is written. Once the program may hold secrets, a signal ends it with status 2, and SIGILL, SIGTRAP, SIGABRT, SIGBUS, SIGFPE, SIGSEGV and SIGSYS end it with 128 plus the signal, without a message. A command shell shows the same number for an end without a wipe, and a listener shows none. [cuts.py](../tests/cuts.py) tests stacks and statuses.

Nothing is wiped at SIGKILL, at signals 32 and 33, by a filter that kills, or at a fault while a file is written. The rest is not wiped after a fault in the wipe, nor are registers and pages that the kernel, or a child before `exec`, holds. This duty binds after `retire` too (old blocks, buffers of backup tools; a reboot need not clear memory), and D7 of RULES.md covers later reads.

### D8. Approvals

The program forms $`M'`$ as the bytes 0, 0 and the message: pure ML-DSA, empty context, at most 16 MiB, and the empty message is refused. APPROVE reads the message and gets these variables.

| Variable | For a message | For a key run |
|-|-|-|
| `MOULIN_HASH` | SHA3-512 of the input of APPROVE | the same |
| `MOULIN_INDEX` | the own index | the same |
| `MOULIN_KEY` | SHA3-512 of $`\mathsf{pk}`$ | `run` |
| `MOULIN_COMMITTEE` | the order number | `run` |
| `MOULIN_NAME` | the name of the sharing | `run` |
| `MOULIN_TEXT` | the hash of the naming in the secret; APPROVE is asked only if NUMBER.text has it | the same |
| `MOULIN_SIGNERS` | the indices of the signers, separated by commas | `run` |

- APPROVE must test `MOULIN_KEY`, `MOULIN_COMMITTEE`, `MOULIN_NAME`, `MOULIN_TEXT` (against the copy of the naming on which the decision rests) and `MOULIN_SIGNERS`, and decides on all bytes of the message, by `MOULIN_HASH` or cmp. head, grep, tail and `wc -c` can say yes on a part, a second reader of descriptor 0 sees only the rest, and `$(..)` drops zeros.
- It decides by one record, which ties the bytes to key, committee, name, naming and signers and is opened once. An error or a missing record is a no. Spends and counts are kept by $`\mathsf{pk}`$, over all names, sets and parties of the operator, under one more flock if DIRs differ. A flock binds one machine only, so one record and lock over several machines is left to the operator.
- Whoever decides on content first tests that the bytes read hash to `MOULIN_HASH`, and records, counts or signs nothing else, since a pipe, a full disk or a time limit inside APPROVE can leave a prefix.
- It asks no person while a request waits. From a helper it takes only an answer that repeats all values and a random nonce drawn by this call, since after a time-out a late yes would meet the next request, on another message.
- It takes an answer from outside the machine only if an approval device of this operator alone has signed it there, by a scheme with no coins and no state, over the yes, a nonce of 32 random bytes drawn by this call of APPROVE, and all seven variables. A clone of the machine can repeat the nonce, so a resumed machine still counts among the $`f`$, and a bare yes on a safe channel, being tied to no request, can be replayed to a clone of the machine.

An approval holds for its record, for any number of calls of `begin`. An answered `begin` counts as a signature for ever, whatever the coordinator reports. APPROVE sees no answer, so its yes counts: the party answers until the lifetime ends, and the last messages can be assembled at any time.

### D9. Test and erasure

A message that starts with "test of sharing" reaches APPROVE only if it is the test line of the stored share of the batch and of the naming in the secret, and the party has its report. Under any other calling program APPROVE must make this test.

The program sees no signature and counts no reports. The operator runs `moulin retire` only after a stock verifier has accepted the test of the new sharing, on the line formed at this party and under a $`\mathsf{pk}`$ whose hash (`moulin hash`) is the one that `report` prints for the own stored share, after $`f' + 1`$ equal reports of this name have been heard with the mark of this program, and when the other conditions of D9 hold. A party that is late or was passed over binds both descriptions by `show` and names the old one by `from`.

`retire` tests only the stored shares that stand in DIR, and ends the party, so all its keys must have passed to NEW or be dropped as D9 allows. In a first run it stops before it changes anything if a report lacks its stored share or a file does not open for writing (with another calling program the operator tests this first). Owner, mode and links are then mended, and no file is replaced. A report leaves DIR only once D9, tested by hand, lets the whole party erase, and then the following holds.

- A missing file, sought first on all media, is neither seen nor overwritten (D7), and any NAME and ALL pass for it.
- A file that stays unread or has another length is dropped, and its key counts among the keys for which D9 is tested.
- A file that does not open is overwritten by hand, with the target of a link if that is a file of this party, before its name is removed.

`report` tests stored shares in DIR on lines with the mark only, and does not test the secret, and `show` passes without the secret (`NO PARTY`). So before an operator says that secret and stored share are held, or destroys an older backup, SHA3-512 of all but the last 64 bytes of each file is compared with these 64 bytes. A report is written by `serve` only and is never copied into DIR from elsewhere, and a party whose report is put back from the own backup counts among the $`f`$ (D3).

`serve` is stopped before `retire`, and otherwise processes end at the next frame. After erasing, `retire` ends with status 2, as at a refusal, if files `NUMBER.id*` or `NUMBER.*.key*` are left. Other names, folders and backups are left to the operator. A `retire` that was cut or failed while erasing (status 2, and NUMBER.retired stands) is run again with the same arguments, which are noted before, since `report` lists nothing then. It tests whole files again. Damaged and missing files and those of another length pass untested, and unread ones stop it until they are mended or, as D9 allows, dropped. A report written since for a dropped file, if `serve` was not stopped, stops it too, and D9 is then tested again before this report leaves DIR. Files that `report` lists as `unreported` (a run cut before its last reply) or `FOREIGN` (it may be reported) are shares of the key too and count as such. Disks may keep old blocks.

### D10. Code

Before each call the function `steady` sets MXCSR to 0x1FBF, followed by `lfence`, or sets DIT where the kernel reports it, followed by `dsb nsh` and `isb`. On Intel's cores, apart from models 0x55 (Skylake-SP to Cooper Lake) and 0x8f (Sapphire Rapids), its first call also asks the kernel to disable speculative store bypass (SSBD). It goes on in silence if the kernel refuses, so the operator checks `Speculation_Store_Bypass` in `/proc/PID/status`. It goes by what CPUID reports: where a hypervisor names another model or moves the guest, the operator starts the program under SSBD, which survives `exec`. The coordinator sets no mode. DOITM on recent Intel cores is left to the operator, as are builds of the printed Rust in chained-44 ([D10 of RULES.md](../../RULES.md#d10-code)). The absence of faults is a premise. [The tests](../tests/README.md) cover timing, and [section 4 of RULES.md](../../RULES.md#the-stack-in-printed-code) the wipe of the stack in printed code.

## The coordinator

    coord keygen COMMITTEE KEY INDEX=LINK...
    coord sign KEY {MESSAGE OUT | - -} K KAPPA W COUNT INDEX=LINK...
    coord reshare KEY NEWCOMMITTEE NEWKEY M INDEX=LINK...

A LINK is `unix:PATH`, `tcp:HOST:PORT` or a command that speaks on its standard input and output. `keygen` takes the links of all parties, and `reshare` those of M old parties and then of all new ones. Files that the coordinator writes have relative paths. `keygen` makes up to eight tries if a run fails in round 11 or 28 and has left no stored share, and each try needs new approvals (D2).

**KEY** is the public part of a stored share, its first 6,636 bytes (4,460 in chained-44), which the coordinator writes after a key run. For another coordinator or a verifier an operator cuts it from the own file (`head -c`; `moulin hash` tests the length), and never hands out a file `*.key`, `*.id*` or `*.tmp`. $`\mathsf{pk}`$ stands in KEY, and in NUMBER.NAME.report, from byte 64. Users take $`\mathsf{pk}`$ only as D2 of RULES.md says.

**Signing.** Each call of `sign` makes one batch of K nonces, with packing factor KAPPA and W signers. Given MESSAGE and OUT, it signs MESSAGE COUNT times (at most 32), and ends with status 1 if fewer signatures come. OUT is written with each signature, so an older file stays if none comes.

Given `- -`, it reads lines "MESSAGE OUT" from its standard input, where OUT is a new name in the current folder, on a local disk. It signs each message once and answers `signed`, `unsigned` or `unread`, with OUT. It goes on until the input ends or COUNT are signed (status 0, or 3 if a line was not signed), the batch is spent or a phase fails (1), or a link or file fails (2, and OUT is then tested by a verifier). Later lines stay unread, and the batch lives for `MOULIN_LIFE`. Only the answer `unread`, of an honest coordinator, means that no signer was asked for this line. An OUT that exists, also from an earlier signature, gives this answer too, a malformed line shows OUT as `-`, and a killed coordinator leaves its line unanswered. In every other case the message counts as signed (D8). A signer that has ended looks like a refusal, and a refusal spends a phase number and, if another signer has begun, its nonces.

In each phase the coordinator lists the three least unused nonce items, and it sends `free` before the next request.

**Salts and audit.** The coordinator sends bytes of the kernel's generator as salts, so it must not run on the machine of a party (left to the operator, not tested). The salts have no hedge, and if they repeat, cheaters can dodge the audit or fail it unnamed; [majority Moulin's section 9](../../../../specs/moulin-majority.md#9-identification) advises a hedge. The coordinator audits each batch, and keeps all replies of a batch until the commit point.

**Findings.** After a failed batch it prints cheaters, pairs in dispute and silent parties, from complaints, handed tags and a replay of the disclosures ([SPEC.md](../SPEC.md), section 9). An index stands for the party or its link, so links must be authenticated before a finding is used. Findings serve only the operator of an honest coordinator of this tree, while no store is cloned or rolled back (otherwise honest parties can be left out as cheaters), and on a KEY whose line of `moulin hash` equals $`f + 1`$ reports. The vector $`\mathbf{t}`$ is not in this line, and a false $`\mathbf{t}`$ makes all parties look silent. A false coordinator prints any name, so operators of parties act on none. A pair may hold an honest party, and silence proves no fault: the coordinator has no time limit, and a slow party lets processes and links of others expire, so that one party can end the coordinator unnamed. With `COORD_TRIES` it goes on with a new set among its links (the same set after no finding), so the signers can change.

It reads the answers to the last reply. A complaint or another string ends the batch with a finding, and a key run without all reports ends with status 3, where a party without a report may be a victim. If the last round or a link fails, a key run ends with status 1 or 2 or by a signal, without a new KEY, though stored shares may stand.

Online phases and key runs are not judged and name nobody. A false term looks like a rejection, keeps the encrypted response of an honest signer from opening, or ends that signer at `free`. The coordinator has neither the suspects nor the widened sets of [majority Moulin's section 10](../../../../specs/moulin-majority.md#10-choosing-the-next-set), and a failed link ends it.

## Limits

**Files.** A number that is bound to a false description is given up, never a party with a stored share. In chained-65 and chained-44 a stored share whose length cannot be looked up stops no start. Approvals that are not spent let the coordinator fill the disk with stored shares. A missing file `period` passes, while a symbolic link, or an error in looking up this file, a secret (not in `report`), a report or a file NUMBER.retired or NUMBER.bound, stops the program or the start. The start of a batch needs no approval and writes `period`, so one frame while the clock is ahead stops the party until that time. Scripts and records of approvals come back with a restored DIR or snapshot; the party then counts among the $`f`$ (D8), and the operator also withdraws all approvals before `serve` runs.

**Processes and links.** An expired process can end the link during the call of another. Children that `serve` did not fork lower its count of links. As process 1 it counts each orphan that it reaps, such as an APPROVE whose link was cut, as a link, so the limit of four grows, and a stopped link holds up the end until a kill. The freezer of containers is not seen, and the end of their first process kills links without a wipe. Signals that the starter ignores end links too, so the error output of `serve` is no terminal.

**Memory and wipes.** A hard `ulimit -t` or a filter on `memfd_create` kills without a wipe (D7). Each approval leaves some memory on its link, the copy of the message is executable, and `ulimit -l` does not bind root (all read from the code). A command whose output blocks holds the lock of DIR with the stack not yet wiped. moulin.c is built with `-O2`; at `-O0` the handler leaves part of its stack.

**The coordinator.** Long answers can crash it. It stops at a refused `begin` (but with `- -`), tests no Fit before replies 1 and 2 of a phase, waits for the empty answers to `free`, and stops at a failed phase without a notice to the signers or a new batch.

**The demo.** Its APPROVE has a relative path and no limits, and its file `allowed` must hold no blank line, since a `cat` that dies matches it.

**Not tested.** Mode and file system of DIR, tcp links, power cuts, and `serve` as process 1.
