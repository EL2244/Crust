# Calling program and coordinator in C

The two programs for Linux in this folder run Moulin on a quorum: `moulin`, the calling program of one party, and `coord`, the coordinator. The folder of the same name in [quorum-87](../../../quorum-87/moulin/caller) offers the same programs, sized for ML-DSA-87, and this page describes both. No theorem covers the C code of this folder.

`moulin` (`moulin.c`, `system.c`, `system.h`, `glue.c`, `checks.c`, `sheet.h`) produces the keys of a party, maintains its files and calls the entries of the proved program at the request of a coordinator. It is trusted to fulfil the duties in [the section on duties](#duties), which are numbered as in [RULES.md](../../RULES.md). The rules that this page adds are binding in the same way. It never calls the entry `hear`, so no dispute opens a pairwise key.

Its tests on namings, descriptions, files, frames, starts, requests and clocks, and all its hashes and tags, are the entries of a second proved program, printed in [gen-caller](../gen-caller) and stated in [Caller/Stmt.lean](../../../shared/quorum/lean/Caller/Stmt.lean). `moulin.c` reads files and frames into one array, the *sheet* (`sheet.h`), calls these entries and acts on the first byte of the reply. These parts are in plain C:

- the commands `report`, `retire`, `hash` and `public`, the search for foreign key files and the choice of the files that carry the mark;
- the ranges of sizes in `committee`, number and index in `make`, and the comparison with the bound hash in `show` and `report`;
- the slot and the lengths of a frame before it is read, the lengths of replies and stores, and byte 0 of a store before a report is written.

`coord` (`coord_tool.c`, `coord.c`, `coord*.h`, `judge.h`, `hash.h`, `core.c`, `batchcoord.c`) handles public data only and is trusted only for progress and findings. Its online phases, and Assemble with them, run the proved program in [gen-phase](../gen-phase), called from `coord_phase.h`. The record of a batch (run identifier, transcript hashes and commitments, but not the public parts of the nonces) and the test behind each name in a batch run the proved program in [gen-batch](../gen-batch), called from `coord_judge.h`. The file `coord_hear.h` is also home to the code around the coordinator's entries for disputes, which the library tests call and `coord` does not. [COORDINATOR.md](../COORDINATOR.md) lays down the rules of an honest coordinator.

We use the notation of [the specification](../../../../specs/moulin-quorum.md). The command line and the output write `b` or `B` for the overlap $`n_\cap`$. A batch of `coord` has no helpers, so $`m`$ equals the number of its holders, and $`N_0 = \max(T, 2f + 1)`$. $`\mathsf{SHA3}`$ is SHA3-512 throughout (the $`H`$ of [SPEC.md](../SPEC.md) is another function), and printed hashes are in lower-case hexadecimal.

| | ML-DSA-65 | ML-DSA-87 |
|-|-|-|
| encapsulation key | ML-KEM-768, 1,184 bytes | ML-KEM-1024, 1,568 bytes |
| public part of a stored share | 6,637 bytes | 8,813 bytes |
| signature | 3,309 bytes | 4,627 bytes |
| stack of the printed C and Rust | 2.4 MB | 3.1 MB |
| stack that `serve` takes for each link | 2.9 MB | 3.6 MB |
| store of a key run | 1.6 to 6.7 MB | 1.9 to 8.3 MB |
| store of a batch | 15 to 134 MB | 19 to 177 MB |
| stores at $`\kappa = 1`$ within the default `MOULIN_ROOM` | four or five | three |
| frame, message and reply; stack, workspace and arrays | up to 76 MB; 10 MB | up to 79 MB; 12 MB |
| bytes on the link of `coord` in one round at $`N = 128`$; with `COORD_KAPPA=1` ([computed](../../../../code/calc/moulin/quorum-sizes.py)) | up to 1.4 GB; 1.8 GB | up to 1.8 GB; 2.4 GB |
| memory of `coord` at 128 parties and $`\kappa = 1`$: up to the commit point, with buffers; after it at $`f = 1`$ ([computed](../../../../code/calc/moulin/quorum-sizes.py)) | up to 10 GB; 4 GB | up to 13 GB; 5.4 GB |

## Building

`make OUT=DIR` in this folder builds both programs on the C that is printed from the proved programs. `make OUT=DIR` in [binary](../binary/Makefile) links them to the proved binaries for the processor at hand, x86-64 or AArch64. Only the second build runs the entries without trust in a compiler. This also applies to the calling program's tests, which have separate binaries; the rest of the calling program is compiled in both builds. `OUT` must be an empty folder for each build, since `make` keeps what another tree left there, and `GEN` must be the printed code of this tree.

Both programs guard against objects of another build. `moulin` tests the size of the workspace when it is compiled. When it starts, it compares with constants of this tree the sizes of two stores, 8 bytes of a hash of the printed C (computed by the build) and, when linked to a binary, 8 bytes of a hash of the binary and the addresses of the entries. It does the same for its tests. `coord` tests its three printed programs or binaries alike, without addresses. These guards do not cover compiler flags, headers or Rust.

`coord` needs `unsigned __int128`, `/proc` and, on the printed C, a finite `ulimit -s` of 4 MB (take 8, also for `OMP_STACKSIZE`). Otherwise it does not start.

`demo.sh BUILD WORK` runs a key generation at 3 of 4 with overlap 2, the test of this sharing (D9) in a stream with one holder silent, a resharing to 2 of 4, its test, and the retiring of the old parties. It needs `flock`, Python 3 with the package `cryptography` for ML-DSA, and a large `ulimit -l` or `MOULIN_UNLOCKED=1`. For brevity it lets the coordinator start `serve`, which a deployment must not do. [The tests](../tests/README.md) give the results on both processors.

## Commands of the calling program

```
moulin make DIR NUMBER INDEX
moulin link DIR NUMBER COORD
moulin committee NUMBER T F B EK... > NUMBER.committee
moulin show DIR NUMBER
moulin public DIR FILE > KEY
moulin hash KEY
moulin serve DIR NUMBER COORD -|unix:PATH|tcp:HOST:PORT APPROVE
moulin report DIR NUMBER
moulin retire DIR OLD NEW [from NUMBER] NAME ALL... [drop FILE]...
```

`DIR` is the folder of the operator's parties, `NUMBER` an order number and `COORD` the name of a coordinator (1 to 16 lower-case letters). `DIR` holds the following files.

| File | Content |
|-|-|
| `NUMBER.text` | the naming of the committee, put there by the operator |
| `NUMBER.committee` | the description of the committee, put there by the operator |
| `NUMBER.id`, `NUMBER.ek` | the secret, with index, hash of the naming and mark; the encapsulation key |
| `NUMBER.COORD.link` | the link key toward one coordinator |
| `NUMBER.bound` | the hash of description and naming to which the number is bound |
| `NUMBER.NAME.key` | the stored share of the sharing `NAME` |
| `NUMBER.NAME.report` | the report: name, $`\mathsf{pk}`$ from byte 64, and the hashes of both descriptions |
| `NUMBER.retired` | written when `retire` begins to erase |
| `period` | the last period |
| `lock`, `NUMBER.served` | locks, never removed |

Files `*.key` and `*.id` never leave `DIR`, except for the backup.

### make, link, committee

`make` forms the keys of the party at `INDEX` for the naming `DIR/NUMBER.text`. It prints the hash of the naming, the index and its operator on the error output. `link` draws the link key of this party toward one coordinator, whose operator takes a copy in person (D11). `committee` writes a description from the encapsulation keys in order of index, and refuses a key that is blank or out of range (D2). It warns if $`f`$ parties can stop all batches ($`N - f \lt N_0`$) or if the overlap is below $`N_0`$.

### show, public, hash

`show` tests description and naming and binds them to the number for good. Copies that arrive later are therefore tried first, each in an empty folder, until the hash is the one that was heard. It prints number, $`T`$, $`f`$, $`N`$, overlap, the hash of description and naming, and the mark, after the words `NO PARTY` if `DIR` has no party of this number. On the error output it prints what `make` prints, and warns as `committee` does.

`public` writes the public part of the stored share `FILE`, for another coordinator or a verifier; the output is written outside `DIR`. `hash` prints $`\mathsf{SHA3}(\mathsf{pk})`$ for such a public part, with head and name on the error output.

### serve

`serve` is one listener for one party and one coordinator, with up to 4 links and up to 8 processes in memory on each link. With `-` it serves one link on its standard input and output. A link ends after 5 s without a first frame and, if it has no process, after `MOULIN_IDLE` seconds of silence. An answer that is not read holds the link for `MOULIN_LIFE` seconds. [The section on serve](#running-serve) gives the rules for its operator.

### report

`report` prints one line for each stored share: kind (`keygen` or `join`), number, $`T`$, $`f`$, $`N`$, overlap, name, and the hashes of $`\mathsf{pk}`$ (`pk`), of the report (`all`, its closing hash), of both descriptions (`own`, `old`) and of the naming (`text`), then the mark. The following words qualify a line.

| Word | Meaning |
|-|-|
| `UNREAD` | the stored share cannot be read |
| `DAMAGED` | its kind, length or closing hash is false; a whole file of another mark, or of none, reads so too |
| `OTHER` | it is whole, but not that of this report or not of the index in the secret |
| `unreported` | a stored share with no report |
| `FOREIGN` | the report is damaged, or was not written under this mark, description and naming |
| `MISSING` | a report without its stored share |
| `pk -` | the stored share of an `unreported` or `FOREIGN` line is not whole, or not of the index in the secret |

The first three words stand only before lines that end with the mark. The status is 2 with `UNREAD`, `DAMAGED`, `OTHER` or `MISSING`, none of which alone is a ground for `drop`, and also without stored shares, at a refusal, at a signal or if output is lost. It is 0 beside `unreported`, `FOREIGN` and `pk -`. Once `retire` has begun, `report` lists nothing and has status 2, and only status 0 of `retire` shows its end.

### retire

`retire` tests that each stored share of party `OLD` has passed to the committee `NEW` or is given up, then overwrites and removes secret, stored shares and link keys. A share has passed if its key stands in a report of `NEW`, with `NEW` above `OLD`, on descriptions that are bound here. Each report is given as a pair `NAME ALL`. The old committee of the report is `OLD`, or that of the last pair `from NUMBER` before `NAME`.

The pair `drop FILE` gives up a stored share by name. The operator uses it in three cases only:

- the file is damaged, there is no whole backup and no program of another mark reads it (a file that is unreadable or too long is not damaged; owner, mode, links and length are mended first);
- D9 lets the key go toward another number than `NEW` (nothing is tested);
- the erasure counts as a loss under D9.

A file with a report is refused (a damaged or foreign file only under the name of its report), so the operator first moves the report out of `DIR`, and moves it back at a refusal. For an unreported file only D9 bars `drop`, and the program does not. With `drop` alone, `NEW` may be `OLD`. Both numbers must be bound by `show`. If they are not and the party has no stored share, the operator stops `serve` and shreds `OLD.id`, `OLD.*.link` and `OLD.*.tmp` by hand. [D9](#d9-test-and-erasure) gives the conditions for running the command.

## The naming

The file `NUMBER.text` holds the naming of [D2](../../RULES.md#d2), in the following lines. `demo.sh` writes two examples.

| Line | Content |
|-|-|
| `owner WORDS`, `use WORDS`, `family WORDS` | owner, use and name of the family |
| `sizes T f N b, T f N b, ...` | $`k \le 16`$ groups of sizes, counted from 0; number $`d`$ takes group $`d \bmod k`$ |
| `number D` | the order number |
| `key -` or `key HASH` | a new key, or $`\mathsf{SHA3}(\mathsf{pk})`$ as `moulin hash` prints it |
| `INDEX OPERATOR` | one line for each index from 0 to $`N - 1`$, no two operators equal |

The first four lines are the fixed fields of the family. Lines are printable ASCII with single spaces, have at most 400 bytes (lines of operators 100) and end with a line feed. The hash of the naming is $`\mathsf{SHA3}`$ of the file. `make` and key runs take a new number only up to the time of D6 in seconds, so that higher numbers are left; the operator answers for the true time.

Each command or call that reads a description tests form, number and sizes of its naming and, for the party that it serves, the hash in the secret. Key generation needs `key -`. `leave` and `join` need $`\mathsf{SHA3}(\mathsf{pk})`$ in the new naming, no other key in the old one, and the same fixed fields in both. Each approval needs the naming whose hash is in the secret. Refusals name no line. Starts and rounds of batches, `assist` (except on the test of a sharing), `link`, `retire` and the coordinator read no naming. Namings and descriptions hold no secret and are kept for good. Whatever reads a lost one stops until an equal copy, from anyone, is put back, which does not count as putting back a backup under D6.

## The mark

The mark is the constant `MARK` in `system.h`: `65 quorum.` or `87 quorum.`, followed by 16 hexadecimal digits of SHA-256 of `gen/c/prog.c` and `gen/c/prog.h`. It names the parameter set, the protocol and the printed program, and not the binaries (compare sections 2 and 12 of [majority Moulin's specification](../../../../specs/moulin-majority.md); it is not the mark of its section 11).

`make` writes the mark into the secret. `make`, `link`, `show`, `serve`, `report` and `retire` refuse a party whose secret has another mark or none. A party with a damaged or unreadable secret can only report and retire (if the file opens for writing), under any mark. A party whose secret was removed is not made again. The program tests this beside the party's files `bound`, `served`, `key`, `link` or `report`, and otherwise the operator answers for it. Programs of other folders or builds stay off this `DIR`, and this one stays off theirs. [D1](../../RULES.md#d1) says when a corrected calling program may take over. No party of another mark carries over, and a program that reads no mark can erase or remake marked parties.

The mark ends the lines of `show` and of approvals of key runs, and those of `report` if the report was written under it, on this description and naming. Each hash of a description in these lines, in reports and in `retire` is $`\mathsf{SHA3}(\text{mark}, \mathsf{SHA3}(\mathsf{SHA3}(\text{naming}), \mathsf{SHA3}(\text{description})))`$ (tested in [marks.py](../tests/marks.py) and [approvers.py](../tests/approvers.py)). The closing hashes of stored shares and link keys cover the mark too, against slips and not against a deliberate conversion.

Heads hold the byte $`192 + f`$ and have a twelfth byte, and keys and stored shares have other lengths at the other parameter sets. The programs of the other parameter set and of chained Moulin and this one therefore refuse each other's descriptions and stored shares (tested in [foreign.py](../tests/foreign.py)). An edited head, another mark or another printed program with these heads passes the proved program. Keys from `make` have one form in all programs with the same ML-KEM, so only the mark ties a party to this one. Public keys, descriptions, public parts, approvals of messages and the proved program carry no mark. A stored share is tied to mark, number and index only, and not to the naming, so no such file is moved to another party or rewritten.

## Running serve

### Environment

| Variable | Default | Meaning |
|-|-|-|
| `MOULIN_LIFE` | 3,600 | lifetime of a process, in seconds |
| `MOULIN_IDLE` | 60 | seconds of silence after which a link with no process ends; at least 30 for `coord`; 0 means never |
| `MOULIN_ROOM` | 600 | MiB of stores beyond which a link declines starts |
| `MOULIN_PACE` | 1,000 | microseconds of rest after a call that changes nothing |
| `MOULIN_CLOCK` | unset | PTP device that gives the period (D6) |
| `MOULIN_OUTSIDE` | unset | character device, by absolute path, whose bytes are mixed into those of `make`, `link` and each start (D1, D6) |
| `MOULIN_UNLOCKED` | unset | with any value, runs with unlocked memory if the limit is short, without a message; for tests only, since secrets can then reach swap (D7) |

`make`, `link` and `serve` say on the error output if `MOULIN_CLOCK` or `MOULIN_OUTSIDE` is not set.

### Starting and stopping

- The operator of the party, never the coordinator, fixes command line and environment of `serve`. Under ssh this takes `restrict`, a forced command under `env -i` and error output to a file, and the starter must cap the links.
- Only this coordinator may reach the listener, since whoever can dial it can hold its four links. The coordinator and clients never run in `DIR` or under the account of `serve`. A unix socket is opened to the coordinator by its group.
- No other account can write `DIR` or a folder above it.
- The error output is open, is not the link, and lies off the disk of `DIR` or is capped, since dials can fill it.
- Links end with their listener, which SIGTERM stops; under `-` the starter ends them. This cuts batches and key runs, and an `APPROVE` that is cut runs on and may record a yes.
- The starter must not restart a stopped `serve`, runs it without a wrapper and lets links end by SIGTERM. The signal ends the listener, or, if it is process 1, ends it with status 0 once links and approvals have ended.
- A party has stopped, or has a new `APPROVE`, only when no earlier process `moulin` is left and the lock of `DIR` is free.

### The approval command

`serve` runs `APPROVE` in `DIR` for each approval and each poll, with the message (or the line of a key run, D2) on descriptor 0 and eight variables in its environment.

| Variable | Value |
|-|-|
| `MOULIN_ASK` | `begin`, `poll`, `assist` or `run` |
| `MOULIN_KEY` | $`\mathsf{SHA3}(\mathsf{pk})`$ |
| `MOULIN_COMMITTEE`, `MOULIN_INDEX` | order number and index of the party |
| `MOULIN_NAME` | name of the sharing |
| `MOULIN_TEXT` | hash of the naming in the secret |
| `MOULIN_SIGNERS` | the set $`A`$ in decimal, with commas; `-` at a poll that names none |
| `MOULIN_HASH` | $`\mathsf{SHA3}`$ of the input |

For a key run all but `MOULIN_HASH`, `MOULIN_INDEX` and `MOULIN_TEXT` have the value `run`. [D8](#d8-approvals) says how the command decides. The following rules concern how it runs.

- Its yes is exit status 0 of the whole command line. The last command decides, and output is not read. `curl`, pipes, trailing commands, the negation of a command that dies and an `if` that takes no branch can all end with 0 on a no. A no is tried for each value before use.
- `APPROVE` may not be empty. It is one script, named by absolute path, with no variables on its command line: unit files and quotes can empty the `MOULIN_` values, systemd erases an unknown `${a}`, and `sh $X` with `X` empty runs the message.
- It has the rights of `serve` and gets hostile bytes at each poll. It compares hashes, or parses under an account that cannot read `DIR`, on its own copy and without the descriptors of `APPROVE`, with which the parser could move the offset or drop the lock.
- It must read all its input from descriptor 0. The input is a sealed file in memory that is not locked and is whole before the start, so `ulimit -f` must allow 16 MiB. There is one reader only, and a second one sees only the rest. `/dev/stdin` starts at byte 0 again (in `awk` it gives only the rest). It and `mmap` count as unread, and a seek to the end counts as read.
- Having read is no proof of having compared. Buffered readers such as `grep -q`, `awk` with `exit` or `readline` can take all bytes and decide on a part.
- It needs `ulimit -v` and a time limit around the whole command, below `COORD_WAIT` divided by one more than the number of listeners on `DIR`. A time-out is a no.
- It holds the lock of `DIR` until it ends, also if its link is cut, so it calls no `moulin` on `DIR` and leaves no process behind. Starts, with their read of `MOULIN_OUTSIDE`, and approvals for all coordinators of `DIR` wait for each other, one for each coordinator, and in turn for two listeners.
- No other account can write its scripts and records. These, like namings, change whole, by rename and sync of file and folder, under `flock` on `DIR/lock`. `APPROVE` holds this lock already, and the operator takes it.

### Memory

The stack limit must be 4 MiB. At the start of each link `serve` takes the stack of the printed code and 0.5 MB more, also when linked to a binary, and `make` takes 128 kB. A limit that is too short for stack and workspace ends the command or link with a message before it holds secrets. The printed C and Rust need more stack than threads of Rust have by default.

Stores are largest at $`\kappa = 1`$, which the coordinator picks or absent parties can force. With the default `MOULIN_ROOM` a link takes up to 720 MB and a listener 2.9 GB. All memory but the copy of the message for `APPROVE` is locked, so `ulimit -l` must be finite and allow what is wanted: 16 MB for `make`, `link`, `show`, `report`, `public` and `retire`, and up to 720 MB for each link of `serve`, or else a start can die after its approval is spent. The limit does not bind root, so `serve` runs under an account of its own. The machine must hold four such links for each listener, since a kill for lack of memory wipes nothing.

## Links

Write $`\mathsf{HMAC}`$ for HMAC-SHA3-512 under the link key. Link keys and tags have 64 bytes, and integers are little-endian. Links authenticate and hide nothing.

Party and coordinator first send nonces of 32 bytes each, cut from $`\mathsf{HMAC}(3 \text{ or } 2, \text{time}, 64 \text{ bytes of the kernel})`$, with 3 at the party. Let $`\mathsf{who}`$ be the nonce of the coordinator, that of the party, the order number (8 bytes) and the index (1 byte).

A *frame* holds the entry (1 byte), a slot (1 byte), 16 bytes, two lengths (4 bytes each), the strings `inp` and `msg`, and the tag $`\mathsf{HMAC}(0, \text{mark}, \mathsf{who}, \text{count}, g)`$. Here $`g`$ is 64 bytes of SHAKE256 of all before the tag, and the count of the frame has 8 bytes. The 16 bytes are the other order number in a start, and later the first bytes of the tag of the start, which name the store.

An *answer* holds a length (4 bytes), one byte, the public reply and the tag $`\mathsf{HMAC}(1, \mathsf{who}, \mathsf{th})`$, after $`\mathsf{th} \leftarrow \mathsf{SHA3}(\mathsf{th}, g, g')`$ with $`g'`$ 64 bytes of SHAKE256 of all before the tag. The byte is 0 if the call was taken. A declined call has no reply, and the byte is 1 for a request (entry 7) on a live store and 2 otherwise.

| Entry | Call | `msg` |
|-|-|-|
| 1 to 4 | `keygen`, `batch`, `leave`, `join` | for `batch` and `leave`, $`\mathsf{SHA3}`$ of `KEY` without its last byte |
| 5, 6 | `first`, `step` | empty |
| 7 | `begin` or `assist`, by the own bit of $`A`$ | $`\mathsf{SHA3}(M')`$, then the message |
| 8 to 11 | `phase`, `close`, `handed`, `free` | empty |
| 14 | drop the store of the slot | |
| 15 | poll; `inp` is the name, $`A`$ and the hash of `KEY` as above | as for 7 |
| 16 | ping, empty in the first frame and on idle links, or on a name | on a name, the hash of `KEY` as above |

For entries 1 to 11, `inp` is as in [SPEC.md](../SPEC.md). All other entries are declined, among them 0 (`make`), 12 (`assist` by number) and 13 (`hear`).

## Duties

For each duty of [RULES.md](../../RULES.md), this section says what `moulin` does and what is left to the operator.

### D1: secrets

`make` takes 128 bytes from the kernel, XORed with bytes from `MOULIN_OUTSIDE` if it is set. That the kernel's generator has a strength of 256 bits, and that no later state of it gives the bytes again, is not tested. The buffers of `make` and the workspace are wiped, and at the end the stack too (D7); only the wipe by whole calls of the binaries is proved. An existing or retired party is not made again, and a party whose key stands in both descriptions starts no resharing. The mark guards against slips in the rule that a party serves one program.

The operator answers for saved seeds of the generator, for the build, with the tests in gen-caller, and for one machine code ([linked.py](../binary/check/linked.py), on both binaries). The operator bakes no party into a snapshot, and resumes, reads or keeps no snapshot that was taken between boot and `make` or `link`, since it holds the state of the generator, which can give the same bytes again. A secret is never rewritten for another mark, naming or program, and a `DIR` serves one mark and one family.

### D2: namings, descriptions, approvals of key runs, reports

Namings and descriptions come from `DIR`. The program makes the tests on namings given above and tests that the own key stands at the own index, that keys are distinct, in range and not blank (`KeyOk` in [Caller/Base.lean](../../../shared/all/lean/Caller/Base.lean)), that a number has one description and one naming, and the ranges of $`T`$, $`f`$, $`N`$ and $`n_\cap`$. At starts it also tests that the party holds no stored share of another length, with a head byte from 64 to 191 or with a closing hash without the mark.

For a key run `APPROVE` reads one line, with single spaces and a line feed:

```
KIND NUMBER OTHER NAME OWN-HASH OTHER-HASH PK-HASH MARK
```

`KIND` is `keygen`, `leave` or `join`, the name is that of the old sharing, and the hashes are those of the own description, the other description and $`\mathsf{pk}`$. In `keygen` the other number is 0 from `coord` and the name is `-`. An absent hash, such as that of the own description in `leave`, is 128 zeros. `APPROVE` must compare the whole line, compare hashes and mark with those heard from the other operators and not with a line of the own program, and spend its approval. An approval that stays unused is withdrawn. One start frame spends it, so only the listener of one coordinator approves key runs.

The operator keeps the following rules.

- A key run is approved only after the line of `show` for the description that receives the shares (the own one in `keygen`, the new one in `leave` and `join`) has been heard in person from all $`N`$ operators of its naming. It is one line from all, without `NO PARTY` and with the mark of this program, each with the index that `show` tells and the naming gives. Sets $`A`$ are read with these indices. Any other answer, or none, stops the start.
- Namings are true in the sense of [D2](../../RULES.md#d2).
- The name of a sharing also binds number, $`T`$, $`f`$, $`N`$, $`n_\cap`$ and the keys of its holders, and parties on different descriptions stop in round 3. This is a second guard and replaces no test. Parties on different namings do not stop, and the hash of the old description is the only guard of `join` on its keys.
- For `join`, name, $`\mathsf{pk}`$, mark and the hash of the old description (`own` in their lines) equal $`f + 1`$ reports of operators known as those of this description, or what D9 allows in their place, with its $`f`$ as known before.
- Both committees keep their bounds.
- A new key comes from `keygen` only, and a resharing never changes the $`\mathsf{pk}`$ that users hold.
- A new committee takes the next unused number of its sizes. The fixed fields of the naming are set before the first `make` of the family, and the program does not compare tries of key generation.
- A number serves one $`\mathsf{pk}`$, so processes are ended before a further key run is approved (not tested for `keygen`).
- The line of `report` is compared off the coordinator's path. Users take $`\mathsf{pk}`$ likewise, from one description and under their naming, after the signature on its test (D9).

### D3: files

Given the file system, this duty is met. Secrets, stored shares, reports and link keys end with $`\mathsf{SHA3}`$ of all bytes before, hashed again with the mark for stored shares and link keys. They are written to a temporary file, synced and renamed without replacing, before the reply leaves, and are tested before each start and poll. Files `NUMBER.*.tmp` that a cut left are overwritten and removed at each start and by `retire`. The public part is cut from the own reply. Backups are the operator's.

### D4: stores

Each start runs on fresh zero pages, and later calls get the same arrays. The proved program tests byte 0 of the public array only. The public array is read between calls only. The operator gives `DIR` mode 700.

### D5: whole calls

Each link has one thread, private copies of `inp` and `msg`, its own workspace and a flag for a call in progress. A signal (D7) or a fault ends all processes of the link. Replies are copied in the callback. A failed send ends the link, and no reply is sent again. The table of entries does not hold `hear`, and no frame reaches `make`. A party where a call is cut and goes on, or whose store is copied in parts, counts among the $`f`$. A snapshot of the whole machine taken in a call is a call and a clone (D8 covers a resumed machine).

### D6: stores, source bytes, clones

Stores are locked, wiped on fork, and never dumped, merged or saved. They are wiped after a report, an end, a drop and `MOULIN_LIFE` seconds, counted on the boot clock (also on a silent link) and, at each frame, on the clock of the period. They are also wiped at the next frame or approval after a suspend of 2 s or more (for certain from 4 s), or if the clock of the period has gained more than 1 s on the boot clock (for certain from 3 s, plus 0.1% of the age). A step of the clock or a paused machine can therefore end all batches. SIGCONT ends them.

Source bytes come from the kernel, XORed with $`\mathsf{SHA3}`$ of 576 bytes of `MOULIN_OUTSIDE` if it is set. Only the kind of this device is tested, so `/dev/zero` and `/dev/urandom` pass. The operator answers for a device that lies outside each snapshot, never repeats and buffers at most 512 bytes in the snapshot.

The period is the time in nanoseconds, of the PTP device `MOULIN_CLOCK` if it is set (one for all listeners of `DIR`), or else of the system. A time that is not above the last one, which is kept durably, or a damaged file `period` starts nothing, and a time before the start ends the process. After a clock that ran ahead, the file `period` is removed only with all processes ended and at a time past every true start. The operator answers for a clock that lies outside each snapshot, is never slow or set back and is set by no network. [D6](../../RULES.md#d6) covers offsets and a failure of the clock, which is told and cancels the count by windows. A resumed snapshot brings the system clocks back with it. The test on the two clocks is a guard and no more: it needs `MOULIN_CLOCK`, and a clone within seconds passes, as does a hypervisor or time daemon that moves the boot clock too.

The lifetime in the theorems is the longest `MOULIN_LIFE` of any party, with the drift of the clocks. For progress the least one exceeds 21 times `COORD_SLOW` (29 times for key runs), plus the phases and the time of the coordinator. The defaults leave 1,080 s and 120 s for these. Otherwise one cheater ends each batch and is not named.

The count of clones is the operator's. Two kinds of party together stay below $`n_\cap`$ at each committee, old ones too, by its own $`n_\cap`$ and $`f`$. The first kind is those that ever count among the $`f`$, other than by D11: at most $`f`$ over all time, unknown and later cheaters too, each counted in all windows (D7). The second kind is those that are cloned, rolled back or started on repeated bytes, of which only $`n_\cap - 1 - f`$ are tolerated for certain. The count runs over the life of all keys of the family. With the clock it runs in each sliding window, where a clone or a start on old bytes counts from its taking until its processes have expired, and a clone until it is destroyed too.

- **At $`n_\cap = f + 1`$ no running machine of a party, with `moulin` stopped or not, is ever snapshotted, migrated live or rolled back.**
- **With this program, a machine that is resumed, or whose disk or `DIR` is put back with script, settings or records of `APPROVE`, counts among the $`f`$ at every overlap** (D8). The margin $`n_\cap - 1 - f`$ serves repeated bytes and clones without `APPROVE` only.
- A snapshot that was taken all the same is destroyed unread and never resumed. Otherwise the party counts as cloned, and among the $`f`$, also with the clock, if the snapshot is read, not known destroyed unread, or resumed (D8). This is told as D6 says.
- Beyond the bound only a new key on new parties helps: `make`, a new number, a new family and no resharing from the old parties. Users drop every $`\mathsf{pk}`$ of the old family, and no operator tells its reports again, although `report` still prints them.

A backup of `DIR`, or a copy of its disk taken with the machine off and without swap, is no clone of a process. The following rules hold for it.

- It is secret (D7) and kept by the operator alone. Backups of $`f + 1`$ parties in one hand are the key.
- It is made anew after each `make`, `link`, bound description, stored share, report and `retire`.
- Older backups are destroyed once the new one is tested: `diff -r` against `DIR` under the lock shows nothing, and for each own party that has not retired `show` and `report` print all lines of the older one (names, for unreported shares), none with `NO PARTY`, `UNREAD`, `DAMAGED`, `OTHER`, `FOREIGN`, `MISSING` or `pk -`.
- A disk, memory, secret, stored share or backup that is lost, or given away after it held secrets, and not known destroyed unread counts as read.
- Only the files of `DIR` are put back, in place of the lost party and beside whole files that the backup lacks, after a fresh boot, at a time past every start and without any approval. `serve` starts only once script and records of `APPROVE` are made anew from fresh decisions ([D8](../../RULES.md#d8) counts the lost record), and later descriptions are bound again under D2.

### D7: secrecy

The program turns off core dumps and tracing. The operator answers for hibernation (none), freed pages (not read, since a kill wipes nothing), disks, snapshots, streams of migration, crash dumps of the kernel, swap of the hypervisor, and merging or compression of pages by it.

The program wipes stores, workspace, the reply to the frame at hand, the stack that it has taken and the saved registers at its end, at an error (stack and reply once its message is written), at a fault and at a signal. The signals CHLD, URG and WINCH are excepted. After STOP the wipe comes only at CONT, also past `MOULIN_LIFE`, and a signal waits while a file is written. Once the program may hold secrets, a signal ends it without a message, with status 2, or with 128 plus the number of the signal for ILL, TRAP, ABRT, BUS, FPE, SEGV and SYS. A shell shows the same number for an end without a wipe, and a listener shows none. [cuts.py](../tests/cuts.py) tests stacks and statuses with the flags of the makefiles.

The following are not wiped: anything at KILL, at signals 32 and 33, under a filter that kills, or at a fault while a file is written; the rest after a fault in the wipe; general registers after a call of compiled code (vector registers are cleared before calls, at replies and at wipes); registers and pages that the kernel, or a child before `exec`, holds.

This duty binds after `retire` too, for old blocks and buffers of backup tools, and a reboot need not clear memory. A party that is read or taken later counts among the $`f`$ in all past sessions and windows.

### D8: approvals

The program forms $`M'`$ as the bytes 0, 0 and the message: pure ML-DSA with an empty context. The message has at most 16 MiB and is not empty, and $`M'`$ is never empty, as ML-DSA-87 needs. The program tests the hash of $`M'`$ and reads the own bit of $`A`$ in the copy that the proved program gets. `APPROVE` is asked only if `NUMBER.text` has the hash in the secret.

`APPROVE` keeps the following rules.

- It reads the message and decides on all its bytes, by `MOULIN_HASH` or `cmp`. A script that decides on content first tests that the bytes at hand have this hash, and shows, records or signs nothing else. `head` and `grep` decide on a part, and command substitution drops zero bytes.
- It decides by one record, which is opened once and ties the bytes to key, committee, name, naming and $`A`$, or says that each $`A`$ serves.
- It asks no person while a request waits. From a helper (of this operator alone, and off the machine signed or tagged as [D8](../../RULES.md#d8) says) it takes only an answer that repeats all eight `MOULIN_` values, since a late yes would meet the next request.
- It treats an error or a missing record as a no.
- It must test `MOULIN_KEY`, `MOULIN_COMMITTEE`, `MOULIN_NAME`, `MOULIN_TEXT` (against the copy of the naming on which the decision rests), `MOULIN_SIGNERS` (unless each $`A`$ serves) and `MOULIN_ASK`.

The value of `MOULIN_ASK` sets what a yes means.

- `begin`: the yes counts as a signature for ever, whatever the coordinator reports. A record that is spent on $`M'`$ goes on saying yes to the same key, committee, name, naming, $`A`$ and $`M'`$, since phases ask again. Spends and counts are kept by $`\mathsf{pk}`$, over all names, sets $`A`$ and parties of the operator, under one lock for all its folders, which the program does not provide. D8 covers lost records.
- `poll`: nothing is spent or recorded, and `MOULIN_SIGNERS` binds nothing.
- `assist`: asked for tests of D9 only, and decided as `begin`.
- `run`: a key run (D2).

Any $`T`$ parties of $`A`$ sign, so a longer list adds no approvals. Parties outside $`A`$ assist on all other messages unasked, so a party can forbid nothing, and $`T - f`$ honest approvals sign. `APPROVE`, its records and its channels come back with a snapshot, so a machine that is resumed or put back counts among the $`f`$ as D8 says. The program has no approval device outside the snapshot. How users and parties verify signatures is left to the operator.

### D9: test and erasure

A message that starts with "test of sharing" is taken only if it is the test line of the stored share of the batch and of the naming in the secret, the party has a report of this name on this naming and the description in `DIR`, and `APPROVE` says yes, outside $`A`$ too. The line is `test of sharing NUMBER NAME HASH` with a line feed, where `HASH` is that of the naming. Reports are tied to no party, so the operator never puts one from another party or a coordinator into `DIR`.

The operator runs `moulin retire` once a stock verifier has verified the test of the new sharing, on the line formed here and under a $`\mathsf{pk}`$ whose hash (`moulin hash`) is the one that `report` prints for the own stored share, the other conditions of [D9](../../RULES.md#d9) hold, and $`f' + 1`$ equal reports of this name have been heard, with the mark of this program. The program sees no signature and counts no reports. A party that is late or was passed over binds both descriptions, with their namings, by `show`, and names the old one by `from`. A party counts among those that hold the new sharing (condition (d) of D9) on a line of `show` without `NO PARTY` and a line of `report` for this name without `UNREAD`, `DAMAGED`, `OTHER`, `FOREIGN`, `MISSING` or `pk -`, both run now, with no file `NUMBER.retired`.

- `retire` ends the party, so all its keys must have passed to `NEW` or be dropped as D9 allows. `serve` is stopped first; otherwise processes end at the next frame.
- In a first run `retire` stops before it changes anything if a report lacks its stored share, a stored share cannot be read, or a file that it erases does not open for writing. Owner, mode and links are then mended. Only a stored share is put back from the backup: a missing one, or a damaged one in place.
- A stored share with a read error is first moved into a folder `DIR/aside`, comes back at a refusal if no whole copy took its place, and is shredded once `NUMBER.retired` stands.
- A report leaves `DIR` only for `retire`, on a ground for `drop` or if its stored share is lost (not renamed or unmounted) without a whole backup, and it is kept. Without its report a missing share is not seen.
- After erasing, `retire` ends with status 2, as at a refusal, if a link is still open or files `NUMBER.id*` or `NUMBER.*.key*` are left. Other names, folders and backups are the operator's.
- A `retire` that was cut or failed while erasing (`NUMBER.retired` stands) is run again with the same arguments. It tests whole files again, and damaged, too long and missing ones pass untested. Unread ones stop it until owner, mode and links are mended or, at a read error, a file that stood at the first run is shredded by hand. The program names neither file nor cause.
- Files that `report` lists as `unreported` (a run cut before its last reply) or `FOREIGN` (it may be reported) are shares of the key too and count as such, though a `FOREIGN` one does not count under condition (d). Disks may keep old blocks.

### D10: code, faults, timing

Before each call the function `steady` in `system.c` sets MXCSR to 0x1FBF, followed by `lfence`, or sets DIT, followed by `dsb nsh` and `isb`. It sets DIT if the kernel reports it and says nothing otherwise, so the operator checks this. On Intel cores other than models 0x55 (Skylake-SP to Cooper Lake) and 0x8f (Sapphire Rapids), its first call also asks the kernel to disable speculative store bypass (SSBD). If the kernel refuses it carries on silently, leaving the operator to check `Speculation_Store_Bypass` in `/proc/PID/status`. It relies on what CPUID reports: where a hypervisor names another model or moves the guest, the operator starts the program under SSBD, which survives `exec`. The coordinator sets no mode. DOITM on recent Intel cores is the operator's as well. The stack is taken before `make` and at the start of each link. Freedom from faults is a premise. [The tests](../tests/README.md) cover timing and name the builds on which the wipe of the stack in the printed code was measured.

### D11: links

This duty is met with one hash chain for each link, over all frames. A false tag, a gap or a cut ends the link and its stores, so the holder is late for these batches. Link keys are hashed from the sources of D1 and the time. A key serves one party and one coordinator, whose operator takes it in person from the operator at this number and index, as in D2. Both keep it secret (the memory of `coord` is not locked, so it may reach swap there) and replace it, by `rm` and `link`, if it was read. This ends each link at the next frame, and the coordinator drops `COORD_STATE`. Stores are cloned with their process only, since a store that is put back or moved alone can frame honest parties; the operator of the coordinator is told of such a store.

### D12 and D13: option, caps

D12 belongs to the option of disputes and does not apply. Under D13, links and memory are capped for each listener. Each link rests `MOULIN_PACE` microseconds after each call that is declined, has an empty reply or changes nothing, so a listener takes up to 4,000 such calls a second. Other calls on stores, and dials, are not paced. Room on the machine is the operator's.

## The coordinator

### Commands

```
coord keygen COMMITTEE KEY LINKS
coord sign KEY MESSAGE OUT ASKED COUNT LINKS
coord sign KEY - - ASKED COUNT LINKS
coord reshare KEY NEWCOMMITTEE NEWKEY M LINKS
```

`KEY` is the public part of a stored share, which `coord` writes after a key run; $`\mathsf{pk}`$ stands in it from byte 64. A link is `INDEX=LINKKEY=WHERE`, with rising indices, and `WHERE` is `unix:PATH`, `tcp:ADDRESS:PORT` with a numeric address, or a command. A bad path or port stops the program at the first dial, a bad address gives no link, and other prefixes run as commands. In `reshare` the `M` links to old parties come first. Files that `coord` writes have relative paths.

`ASKED` is the set $`A`$, such as `0,2`, or `-` for all parties that say yes at the poll. In the second case $`A`$ changes, and the records of `APPROVE` must let each $`A`$ serve. `sign` makes `COUNT` signatures on `MESSAGE`, at most 64, and writes `OUT` anew with each one, so an older file stays if none comes.

With `- -`, `sign` reads up to `COUNT` lines `MESSAGE OUT` from its input, with one space and a line feed at the end. `OUT` is new, is not a name of `COORD_STATE`, has at most 200 bytes and is left alone until its line is reported. A failed write ends the program. Each message is signed once, and line `N` is reported as `N signed OUT` or `N not signed: reason`. The status is 1 if a message is not signed, and parties may have approved it all the same (D8). The operator of the coordinator writes these lines, never a client, since any file named as `MESSAGE` goes to all parties.

| Variable | Default | Meaning |
|-|-|-|
| `COORD_WAIT` | 5,000 | deadline in ms for a poll and for each wave of a phase |
| `COORD_SLOW` | 120,000 | deadline in ms for each round of a run; must exceed `COORD_WAIT` |
| `COORD_GRACE` | 50 | grace period in ms |
| `COORD_KAPPA` | 64 | highest packing factor; a value below 1 is refused |
| `COORD_TRIES` | $`N - N_0 + 2`$ | further batches without a signature before `sign` gives up |
| `COORD_LIFE` | 1,800 | age in seconds, from its first round, at which a stream drops its batch |
| `COORD_STATE` | unset | file that keeps names, pairs and late parties across calls |

`coord` keeps one link to each party, hedges its salts with the link keys, audits each batch and runs on all cores (`OMP_NUM_THREADS`).

### Key runs

`keygen` and `reshare` refuse a description with a key that is blank or out of range. Key runs need all their parties and are not judged. `keygen` starts again after a failure in round 11 or 28 unless stored shares stand, up to eight times in all. The status is 0 if all parties report, 3 if a report is missing (the party may be a victim), and 1 if the run fails.

### Signing

`sign` polls, then runs one batch among all parties that answer and are not out, less a cover of the pairs, with the highest $`\kappa`$ up to `COORD_KAPPA`. It polls again before each phase, until $`n_{\mathrm{q}}`$ holders have answered and $`T + m - n_{\mathrm{q}}`$ approve, so that slow approvers stay out of $`A`$, or else until the last answer or the deadline. It lists the three least nonce items that a quorum for $`A`$ holds. In each step it waits for $`n_{\mathrm{q}}`$ answers, then as long again plus `COORD_GRACE`. Holders that have missed a step are awaited only if they are needed for the outcome. It prints parties that are named, late or have declined, and pairs. Late parties are left out unless they are more than $`N - N_0`$. A batch that gives a signature or a new pair costs no try.

A stream keeps its batch for the next lines until it is used up, stranded or, when a line is taken, older than `COORD_LIFE`. This age, with the phases of one message, stays below the least `MOULIN_LIFE`, and links that wait are cut when it is reached. Tries are counted for each message. A link that ends in a pause is absent at the next poll. Parties that were away join the next batch only, and those left out as late by the rules of return.

In a stream, if $`n_{\mathrm{q}}`$ holders answer and fewer than $`T`$ approve, `sign` asks the other parties that could still approve (absent holders thereby leave the batch). It skips the message without a finding if $`T`$ are not reached, and also if all links hold the batch and those of `ASKED` that say no leave fewer than $`n_{\mathrm{q}}`$. Otherwise the batch is stranded. Cheaters can therefore make each test of a sharing, and each message that needs their yes, cost $`f`$ phases or all tries, without being named.

A yes that is declined or withdrawn counts no more for this message, nor for lines of a stream that are taken within 2 `COORD_WAIT`, doubling each time (not under `ASKED`, in tests, or if approvals are lacking). If approvals are lacking, approvers that were left out as late return, those left out least often first. All parties of `ASKED`, also beyond $`T`$, must be in the batch, so each of them can stop it.

If a phase on reclaimed nonces fails without a finding, holders that lack them by lateness are left out. In the other cases (cut short, declined, not called) such items are spent and the batch stays, once. From then on reclaims wait for their deadline in this call of `coord`, holders that miss it are left out, and such a failure ends the batch.

### Pairs

`coord` forms pairs as in [Part C of its rules](../COORDINATOR.md#c-pairs) and calls `handed` on seals that stay shut. A pair among the holders ends the batch. A party in a pair with a party of `ASKED`, and not itself in `ASKED`, stays out. Cheaters can spoil a batch for each pair and, after each new pair, again for each of $`2^f`$ covers, without being named, so a call can end with no signature. The search for covers is bounded and misses some from $`f = 18`$, and the list holds 4,096 pairs at most. If no cover leaves $`N_0`$ parties, `sign` gives up on the message. [pairs.py](../tests/pairs.py) runs plays with false tags, terms and shares.

### Deadlines and sizes

`COORD_WAIT` must cover sending and hashing the message for all parties. It counts twice behind an open poll or request, and in a stream up to three times. `COORD_SLOW` must cover the largest round on the link of the coordinator (see the table at the top). Link, memory and `COORD_SLOW` are sized for the worst $`m`$ from $`N_0`$ to $`N`$, since absence, lateness and covers of pairs lower $`m`$, and $`\kappa`$ is 1 at $`m \le 2f + 2`$. Otherwise honest parties are left out or no batch ends. A link that misses a deadline rests 2 `COORD_WAIT`, doubling up to 256. Answers just inside the deadlines cost nothing, so a cheater can stretch a batch to 42 minutes, and each step of a phase with fewer than $`n_{\mathrm{q}}`$ calls to its deadline.

A wave of a phase counts as a deadline if no answer can still come in time, or if the wait is cut short. It is cut short when only reclaims at slow holders are open, and these holders are not late, even if they stay silent.

`coord` keeps all replies of a batch until the commit point, and a replay adds a store for each thread. A coordinator that runs out of memory names nobody.

### State and findings

The file `COORD_STATE` keeps names, pairs, late parties and the position in the search for covers, for one `KEY`. Without it two cheaters among seven can use up the tries of each call. One call of `coord` runs at a time on this file and on a listener. The file is read back without a test of the names. Its operator removes it when a link key changes or a party tells of a moved store (D11), which clears all findings.

Findings serve only the operator of an honest coordinator that computes without faults, under D11, with at most $`f`$ corrupt parties, within the count of D6 and on a `KEY` that the parties accept. Lateness proves nothing. A false coordinator prints any name, so parties act on none.

The theorems on the coordinator ([THEOREMS.md](../../THEOREMS.md)) cover the entries of its two proved programs. All else is unproved, the name on more than $`f`$ pairs included, and its duties are G1 to G7 of [RULES.md](../../RULES.md). In a batch, a name that the proved program does not confirm leads to a replay or to no finding.

### Rules that are not implemented

Of [COORDINATOR.md](../COORDINATOR.md), `coord` leaves out the following:

- batches in reserve, batches that outlast one call of the program or are built before a message asks for them, and phases side by side;
- a ping apart from the poll, the third answer to a poll, the refusal of $`M'`$ after more than $`f`$ declines, and declines kept over calls;
- the order of shut seals before false forms inside a seal;
- leaving out parties for absence at earlier polls, and approvers that return in vain;
- messages that wait, and repeats of the test of D9;
- reclaimed nonces first and on their conditions;
- a second request behind an open approval (where a timely holder is not called, $`f`$ cheaters can end a batch without being named);
- doubling waits for $`U`$ and $`A`$, returns after a wait, waits that fall again, and an $`A`$ cut to $`T`$ by the coordinator;
- Part D.

Of D11 and D13, the two programs leave out a hash of the descriptions in starts of key runs (these are not judged), resumed links, a new link that ends older ones (a TCP link to a dead peer ends after a minute), and a pace for requests that change a store.

## Limits

### Coordinator

- A holder that is silent in a phase that reclaims no nonce is not marked late.
- After the first failure behind a wait that was cut short, a cheater can take the reclaimed nonces of each batch, without being named, if a timely holder lacks some.
- A cheater that keeps its disclosure shut and sends false hashes of tags leaves pairs, and is named only on more than $`f`$ of them.
- When a wait is cut short, keys on their way count as held.
- Deadlines count from sending, so a party that needs over two thirds of `COORD_WAIT` for a call can be left out behind its own queue. Take `COORD_WAIT` above three times the slowest honest call.
- Once waits are no longer cut short, one cheater that answers just in time can hold each phase that reclaims nonces to its deadlines.
- In a stream, holders whose links end in a pause can be left out though honest (not if all links end), and `COORD_STATE` under another spelling passes as `OUT` before it exists.

### Files of a party

- `retire` sees stored shares under other names only after it has erased, misses copies of link keys, and stops at a reported share with a lasting read error and no backup. A repeated `retire`, or `drop`, shreds a whole stored share of another mark or length as damaged.
- `report` passes a stored share and report that were both renamed. No start takes them, so they do not count under condition (d) of D9, and `retire` stops until both have their names again.
- A stored share of another length or head, or with a closing hash without the mark, stops all starts of its party (the last kind also `retire`) until the operator moves it into `DIR/aside` and keeps it (D9; D6 covers putting it back).
- `report` beside a damaged secret, `report` and `show` beside a missing one, and `leave` and `join` for the other number bind description and naming without the tests of a party. The calls that read no naming do not see that a secret stands under another number. A number that is bound to a false description or naming is given up, but never a party with a stored share.
- A missing file `period` passes. The start of a batch needs no approval and writes this file, so one frame while the clock is ahead stops the party until that time.
- A symbolic link, folder or pipe as `period`, as the secret or as a file `retired` or `bound`, or an error in looking one up, ends the command that looks for it. `report` passes such a secret, without the test of the index. `retire` replaces a linked file `retired` and stops, in each run, at such a report.
- Approvals that are not spent let the coordinator fill the disk with stored shares. Records of approvals in `DIR` come back with a restored `DIR`.

### Processes

- The copy of the message for `APPROVE` is executable.
- A hard `ulimit -t` or a filter that kills wipes nothing.
- An expired process can end the link during the call of another.
- The freezer of containers is not seen, and the end of their first process kills links without a wipe. The exception is SIGTERM to `serve` as process 1, which sends it to all processes there, `APPROVE` too, and waits for its own children only, also if they ignore it.
- Children that `serve` did not fork (as process 1, each `APPROVE` that was cut) lower its count of links.

The tests do not cover mode and file system of `DIR`, links between machines, power cuts or locked links under an unprivileged account.
