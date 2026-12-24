# Rules for callers, operators and users of chained Moulin

Calling programs, operators, applications and users of a key must follow the rules in this file if a deployment of chained Moulin is to be a play of the games behind [the theorems](THEOREMS.md). The theorems take the rules as premises. The games assume most of what the rules ask, section 4 spells out the rest, and no theorem asserts that the rules are sufficient. [The specification](../../specs/moulin-quorum.md#12-duties) records the same duties more briefly, each under the same number. On any point where one of the two texts asks more than the other, that text binds. [The specification on bytes](moulin/SPEC.md) also binds. No rule is taken over from majority Moulin's specification. [The README of the calling program](moulin/caller/README.md#duties) indicates which duties its C code meets.

Two programs share this file, both on [the lighter layer](../../specs/moulin-lighter-layer.md). A clause that names no folder binds both.

| | chained-65 | [chained-44](../chained-44) |
|-|-|-|
| parameter set | ML-DSA-65 | ML-DSA-44 |
| mark in the secret (D1) | `65 chained` | `44 chained` |

In both, a committee that receives shares has $`N \ge 2f + 3`$ (D2), a batch needs $`\max(T, 2f + 3)`$ parties, D9 asks for consent if $`N'' - f'`$ is below $`\max(T', 2f' + 3)`$, and a list holds at most 3 nonces.

Terms have the meanings given in the specification. A *party* is an order number paired with an index, and the person or organisation that runs it on a *machine* is its *operator*. A party holds a *secret* (ML-KEM key and hedge) and *stored shares*, and both take the form of files in a folder DIR of the calling program. A *description* gives the sizes and the encapsulation keys of a committee, and the line that `moulin show` prints for it is its *show line*. A *process* is one run at one party. It resides in a *store*: a public array and a secret array in memory. A *clone* is a copy of a whole store. A *snapshot* is a state saved from a running machine. A party *counts among the* $`f`$ if it has to be treated as one of the at most $`f`$ corrupt parties of its committee. Primed sizes describe the new committee of a resharing.

## 1. Duties D1 to D10

### D1. Secrets

`make` runs once for each party, on 128 fresh secret bytes from a generator of 256 bits' strength, of which no raw byte leaves the calling program. The bytes never come from a snapshot and never serve two committees, and `make` does not run on a machine of which an earlier snapshot of this boot, or one with its saved seed, may resume or be read. These bytes give the secret. Nothing of them is kept outside the secret and the stores (copies of these fall under D3, D7 and [the counts](#counts), remains under D7), and no later state of the generator gives them again, also after an erasure (D9).

A party serves one program (parameter set and form), fixed at `make`. The calling program writes a mark and the hash of the naming (D2) into the secret, and shows or starts no party without this mark. A secret is never rewritten for another mark, naming or calling program, a DIR serves one mark, and the operator keeps one build for a party. A calling program that writes no mark stays alone on its DIR with the parties that it made, takes no key run (its keys cannot be reshared) and touches no other DIR. The secret is erased with its last stored share. Trial keys are destroyed, and a build that was replaced is destroyed once no party that it serves is left.

### D2. Committees

**Sources.** Descriptions and the starts `keygen`, `leave` and `join` come from the operator, never from the coordinator. The operator, never the coordinator, starts the calling program.

**Before an approval.** The operator hears, in person, order number, $`T`$, $`f`$, $`N`$, hash and mark of the description that receives the shares (in `keygen` the own, in `leave` and `join` the new one) from the operators at all $`N`$ of its indices, each with its index. If the indices do not all differ, it stops. What is read is the show line, without `NO PARTY` and with the mark of the program to be started. The start stops unless all $`N`$ operators whom the naming (below) names give this one line, the hash of the naming and their index in it, since an index that was not heard can be a further party of a cheater.

**Tests.** The own key stands at the own index, keys are distinct, no key has a coefficient of 3329 or more or an aligned block of 32 coefficients that are all 0 (anyone reads what is encapsulated to a blank key, and a key from key generation has such a block with probability under $`2^{-369}`$, computed for uniform coefficients and not proved), and an order number is never used with another description or naming. The program itself refuses a start that reads a key whose vector $`\hat{\mathbf{t}}`$ is 0 ([`blank_refused`](../shared/chained/lean/Moulin/Blank.lean)), and takes a key in which only some blocks are 0. The naming has the hash in the secret, and both namings of a resharing have the same fixed fields. The committee that receives the shares has $`N \ge 2f + 3`$. The operator answers for both committees being within their bound, and corrupt machines that stay count against $`f'`$.

**Approvals.** An approval names kind, order numbers, descriptions with their namings and, in `leave` and `join`, name and $`\mathsf{pk}`$. Its start spends it, and it is withdrawn if the run is given up. The hashes of descriptions in show lines, reports and approvals cover mark and naming. An approval compares hashes and mark with those heard from the operators, not with a line of the own calling program. A new party approves `join` only if name, $`\mathsf{pk}`$, mark and the hash of the old description equal $`f + 1`$ reports of known operators of this old description (or what D9 allows in their place), with its $`f`$ as known before.

**Reports.** A report is (name, $`\mathsf{pk}`$, hash of each description, mark). Equal names imply equal descriptions of the holders, so this hash is a second guard, while the hash of the old description stays the only guard of `join`. Operators compare the report off the coordinator's path. Users take $`\mathsf{pk}`$ from $`f + 1`$ equal reports of known operators of the one description that these report as their own, known before with its $`f`$, and hear them after the signature on its test (D9) has verified. A new key comes from `keygen` only, and a resharing never changes the $`\mathsf{pk}`$ that users hold.

**Order numbers.** A new committee takes the next number above all that were used for this key, in true namings or own approvals, and never one above the true time in seconds. Numbers are counted for one set of fixed fields of the naming (below), and a DIR serves one such set. No program tests this. A number serves one $`\mathsf{pk}`$: a party ends its processes before it approves a further key run, and once a run has left a stored share, another $`\mathsf{pk}`$ takes new parties (a key that is stuck would keep its parties from erasing the others).

**The naming.** Before `make`, one file for each order number gives the *fixed fields* (owner, use and a new name, the same for all numbers of the key), then number, $`T`$, $`f`$ and $`N`$ as in the show line, the key ("new", or the hash of $`\mathsf{pk}`$) and the operators by index. The sizes are a function of the order number, fixed before the first `make` of the family. The calling program reads the fixed fields and the number, and the operators test the rest. The operator keeps the naming with the party and its backups (an equal copy serves), keeps a ledger of namings, keys, numbers and descriptions off the machine, removes from DIR a naming and description that are given up, and makes, shows, starts and reports a party for this one naming only: `keygen` on "new", `leave` and `join` toward a naming with these fixed fields and this $`\mathsf{pk}`$. Each operator states the SHA3-512 of the naming, whole, with each show line, report or vouching (D9). A joining party and a user count none that lacks the hash of their copy, and users take $`\mathsf{pk}`$ for owner and use of this naming only. One operator, controller or machine behind several indices counts, if it is corrupted, for each.

**True namings.** A naming is *true* for a reader if it was chosen whole by the owner whom it names (a group: by its own rules) or, under fixed fields so chosen, by those whom the use lets choose, and if the reader takes each name on which it relies for the one meant (indices among the $`f`$ apart). A party that approves on a naming that is not true (in `keygen` the own, in `leave` the new one, in `join` both) counts among the $`f`$, as does each other party of its operator, and a user who takes $`\mathsf{pk}`$ under one has no claim. So does each party of an operator that takes a name on which it relies in D2 or D9 for another than the one meant (parties among the $`f`$ apart). "Known operator", and description and $`f`$ "as known before", mean known by a true naming. How a reader learns that a naming is true is outside these duties, and the word of a coordinator, an organiser or $`f`$ operators (those who choose apart) does not show it. The application (D8) decides, on resharings too, by owner and use in a copy of the naming that has the hash in the secret. How orders of the owner are told from others is outside these duties. An order is no yes in the sense of D8, and tests need none.

**Keys with no naming.** A key at whose key generation no naming was heard, and which left stored shares, gets none later: nothing binds its owner and use, and a cheater may hold indices that were not heard. The word of $`f`$ operators does not show that none was heard. Parties that approved so count among the $`f`$, yet keep secret, stored shares and all duties but those on the naming, and the key still signs. It gets no further key run and no new user, and this overrules the clauses on failed runs. Conditions (a) to (d) of D9 release none of its parties, and only the sentence of D9 on erasing sooner does. Its users move to a new key at once, since parties that stop can end such a key.

### D3. Stored shares

Stored shares and secrets end with a hash of all parts, are written durably before the reply leaves, never replace a file of another name, and are tested before each start, since the program takes a damaged secret part without a test. The public part is cut from the own reply, and the secret part goes to the own disk only. A copy falls under D7 and D9 too, and a party that is put back from one, also by a single file, counts among the $`f`$.

### D4. Stores

Public parts of stores and of stored shares may be read, and are never changed. Those of stores are read between calls only, and by others than the calling program only after the write of D5. **Each start gets a store of zeros, both parts whole,** and later calls get the same arrays and lengths. The program tests neither zeros nor later lengths, an end wipes the secret part only, and a refused start ends no earlier process. The printed `prog.h` and `lib.rs` do not say so. On a used public part old items can serve a nonce twice, which loses the key. On a used secret part an honest party can send false values and be named as a cheater. Other losses are not excluded. [stale.py](moulin/tests/stale.py) tests such starts.

### D5. Calls

Calls on a process run one at a time, on private copies of `inp` and `msg`. No byte leaves, also none from `reveal`, before the call returns and its stored share or report is written. A call that does not return ends the process (a flag is set before the entry and cleared after it). A store is never cloned or resumed in the middle of a call, since entries work in place and such a store is in no game. A lost reply is sent again from its saved public bytes, never by a second call or store. A snapshot of the whole machine that resumes the same call counts as the call and a clone, and under D8 among the $`f`$. One taken between the reading of the period and the draw is a further start, dated at the time that was read. `commit` reads nothing and returns 1, pointers given to `reply` hold until it returns, and callbacks call no entry.

### D6. Clones and repeats

Both parts of a store live in locked memory that is wiped on fork, are never saved, and are wiped when the process ends, at a resume and after a lifetime. Source bytes and period never repeat at a party. For `secureT`, period and lifetime come from a clock outside each snapshot that is never slow or set back and is set by no network. All parties count the same periods, up to offsets (argued, since the game has one clock), and the lifetime is the longest of all parties, with the drift.

### D7. Secrecy

Secrets, private inputs and the secret parts of replies and stores stay unread for ever, also after an erasure. A party that is ever read or corrupted counts among the $`f`$ from its `make` on, so in all past sessions and windows too, since the theorems are static. A machine that is read or corrupted counts at least for each party that it holds, backs up or decides for at or after the earliest time at which it can have been corrupted, and for each whose remains on it were not known destroyed before that time. Any $`f + 1`$ read or corrupt parties of a committee, also an old one, give the key, whatever $`T`$. Lost memory, and a disk or backup that leaves the hands of the operator (lost, returned, sold), counts as read unless it is known destroyed unread.

### D8. Approvals

Before `begin`, the application has approved all bytes of this $`M'`$, which the caller forms itself with first byte 0 or 1, for the key, the committee, the name of the sharing, the naming and the signers of this batch, in one record. It files no key for approvals by the rule for users, and refuses a pre-hash below the strength that FIPS 204 asks for. An answered `begin` counts as a signature for ever, whatever the coordinator reports. The calling program asks before the program tests the items, so a repeated request asks again.

An operator decides one approval at a time. A yes from outside the machine comes from an approval device of this operator alone, is signed, by a scheme with no coins and no state, over the yes, all that is approved (for key runs their line and the own naming) and a random nonce drawn by the party for this request, and is tested. A machine that holds a key that forms such a yes decides for the party.

A record that spends or counts approvals of messages is kept by $`\mathsf{pk}`$, over all names, sets of signers and parties of the operator, under one lock. Each such record, also one for key runs, is written durably before the yes and never comes back from a snapshot or backup. It binds two sets of signers only if $`2T - N \gt f`$, and never two committees that hold one key. A party that has ever lost this record counts among the $`f`$.

Users verify by ML-DSA.Verify or HashML-DSA.Verify on the message itself, with mode and context of their own choice, and never on an $`M'`$, $`\mu`$ or $`\mathit{tr}`$ from the sender.

In the game each `begin` at a clone is an approval. A machine that is resumed from a snapshot, or whose disk or DIR is put back with script, settings or records of the application, therefore counts among the $`f`$ with each party that it holds or decides for. A live migration and a return from hibernation are such resumes, and a suspend that writes no snapshot is not (D6). The one exception is an approval device outside the snapshot, which no game, analysis or code of these folders covers (section 4).

### D9. Test and erasure

**Test.** A sharing has *passed* once a signature under its $`\mathsf{pk}`$ verifies on the line `test of sharing NUMBER NAME TEXT`, with its own order number in decimal, and its own name and the SHA3-512 of its naming in lower-case hexadecimal. $`M'`$ is the bytes 0, 0, this line and a line feed, and each verifier forms it itself, on its own copy of the naming. No user of $`\mathsf{pk}`$ accepts a message with this start, in any context or hashed. A party approves one only if it is this line, in a batch on the stored share of this number and name, after its own report, which it then keeps. So $`T - f \gt f`$ honest parties have reported (if `secure` or one of its forms covers $`\mathsf{pk}`$) and can vouch, and parties that hold this stored share without a report sign and reshare with it. Counted reports alone show less: one cheater picks who reports, so that of $`f + 1`$ reports only one may be honest, and $`2f + 1`$ may be told to some parties only. Whoever sees the signature sends it on, off the coordinator's path.

**Erasure.** A party that has written a stored share ends its processes and erases secret and stored shares, with all copies and backups, when the following holds for all its keys, and not sooner.

- (a) A sharing with a higher order number has passed under the $`\mathsf{pk}`$ of the own stored share.
- (b) The operator knows the description of this sharing.
- (c) The operator has heard, off the coordinator's path and from the operators at $`f' + 1`$ indices of this description, equal reports of this number and name, with $`\mathsf{pk}`$, the own mark, the hash of this description and that of an old one, which need not be the own.
- (d) The count $`N''`$ allows it. Let $`N''`$ be the number of indices whose operators now say in person that they hold secret and stored share of this name, tested as in D3, and have not begun to erase. At $`N'' \lt T'`$ the party does not erase. If $`N'' - f' \lt \max(T', 2f' + 3)`$, or if the party has since approved a number above that one, its operator must also accept that the key can then end (section 4).

To know a description is to know its operators and its show line, which alone gives $`T'`$ and $`f'`$. An operator knows a description if it has approved `leave` of this $`\mathsf{pk}`$ toward it or has itself reported this name. It also knows one if, of one committee of this $`\mathsf{pk}`$ (the own, the old one of the own `join`, or one so known), the operators at more indices than the $`f`$ of that committee say in person, with equal lines, that they know it in one of these ways. An operator that has not itself heard the operators of the description for an approval that it gave (D2) uses one such group, knows only the operators whom all of the group name at equal indices, and counts each index once.

In doubt a party keeps secret and stored shares, with all duties, since no theorem needs their erasure. A party that erases sooner counts as lost. This is for a machine that is about to be corrupted, or for a key that all its users have let go and that none can still take from reports of any of its committees (how to know this is outside these duties), and never for a run that seems to have failed. A party with no stored share, whole, damaged or unreadable, on disk or in a backup, erases its secret, once its processes have ended, when its description is given up.

**Failure.** The coordinator or one cheater can withhold the test or the count, and another coordinator or set tries first. Then all keep stored shares, bounds and duties, also parties without a report and parties of a run that seems to have failed, since a held reply or signature can still come. $`T`$ old parties reshare again, to the description tried last, unless it was given up, or to the next number, which releases lower ones as above. If too few parties have a report on a $`\mathsf{pk}`$ that users hold, $`f + 1`$ known operators of the one old description (D2) who hold the stored share *vouch* for a `join` in place of reports, with name, $`\mathsf{pk}`$ and their show lines. The game asks only for a name that an honest party has written.

### D10. Code

All honest parties run the proved code, without faults and in time independent of secrets (the bounds are stated for program and binaries, and not for the printed C and Rust), and neither kernel nor hypervisor merges or compresses their pages. This takes the modes DIT on Arm and DOITM with MXCSR 0x1FBF on Intel, and the other premises and duties of section 3. Clones fall under D5 and D6, and a kill without a wipe under D7.

In chained-44 the printed Rust, which the calling program does not use, serves a party only if all of the following holds too.

- The target is x86-64, and the build is fresh, without wrappers of rustc, overflow checks, PGO or any LTO.
- Each call of rustc (`cargo -v` shows them) has optimisation level 2, `-C codegen-units=1` and `-C llvm-args=-x86-cmov-converter=false`, each last on its option.
- Static reading, taint, residue and [depth.sh](../chained-44/moulin/tests/ct/depth.sh) are clean on code equal to that linked. The leakage tools make a build of their own with these flags, `caller-rust`, and [the tests](../chained-44/moulin/tests/README.md) give the results.

[.cargo/config.toml](../chained-44/moulin/.cargo/config.toml) sets the two flags only for cargo started in or below moulin/, and yields to `RUSTFLAGS` and `CARGO_ENCODED_RUSTFLAGS`. Nothing pins it, [cmov.sh](../chained-44/moulin/tests/ct/cmov.sh) tests on a sample whether the second flag arrives, and products of builds stay outside the tree. Without the second flag key generation branches on a share, also at the level that Cargo.toml sets (cf. [Pornin, 2025](https://eprint.iacr.org/2025/435), section 2). Conditional moves on secrets remain.

### Counts

A party at which one of D1 to D5, D8, D10 or the rule on tests fails counts among the $`f`$, from its `make` on (D7).

Whole stores that are cloned between calls and not read, and source bytes of runs that repeat (D6), are tolerated while each session keeps one *good* party: an honest signer (in a key run: an honest party) that is not [forked](../../proofs/moulin-quorum.md#1-the-game) and never comes to count among the $`f`$. A party with such a clone or repeat is *hit*. The condition is certain to hold under either of two counts, and one count must serve all committees.

- At most $`T - 1 - f`$ parties of each committee, old ones too, are hit in all over the life of the keys of the family.
- For `secureT` and `secureTQ` only, and on the clock of D6, at most $`f`$ parties of each committee are hit in each sliding window as long as the longer of period and lifetime. This count holds only if the clock has not failed at any party or time. A clone counts from its taking and a start on repeated bytes from this start, also if found later, until its processes have expired and the clone is destroyed.

A snapshot of a machine, also one without a process, counts at least as a clone. Machines that are resumed or put back count among the $`f`$ (D3, D8).

The operator of a party that comes to count among the $`f`$ or in these counts, or whose clock has failed, tells this at once to operators and users, in person, and repeats it beside each later report or vouching. Cheaters can tell false counts: up to $`f`$ told parties prove nothing, yet may be true, silent cheaters add to them, and later operators and users can miss counts. No count allows an erasure (D9), and users decide. Beyond these counts or $`f`$, also by a later count, no resharing helps, only a new key on new parties: users drop each key of the family, and nobody reports it again or vouches for it.

## 2. Further clauses

These clauses are parts of the duties named. None loosens D1 to D10 or allows an erasure sooner than D9.

- (D1) `make` runs on no machine of which an earlier snapshot may resume or be read. Keys are not moved between programs or parameter sets. Each change that can alter a message (prime, circuits, selection, caps, window, weights, senders of shares) takes new kind bytes.
- (D2) An order number is never used with a second description, $`T`$, $`f`$ or $`N`$. A party tests that keys are distinct and have the length of a key. When show lines are heard, any other answer, no answer or a holder without its secret stops the start.
- (D3, D5) A stored share is durable before the reply leaves, and before the public array, which holds the reply, is made visible.
- (D3, D8) A machine that is resumed from a snapshot or restored, also by one file from a backup (an equal copy of the naming apart), counts among the $`f`$ with each party that it holds or decides for. The exception of D8 covers no secret or stored share that is put back.
- (D6, D7, D9) For each session to keep a good party ([counts](#counts)), source bytes do not repeat and clones take no call. Clones stay unread until they are destroyed.
- (D6) The calling program ends a process after the lifetime. Period and lifetime of the window are the longest at any party, with the drift. Offsets between the clocks of parties are constant.
- (D7, D10) The draw of a start and its secret $`\mathsf{sv}`$ never open. A call runs all its tests before it reveals one word, the verdict (go on, stop, complain), which is a function of the output of the party. Where the party is silent both on success and on failure (at the end of a batch, and at a place of the chain without its challenges), the verdict stays in the secret array and enters the next one. Values from streams under pair keys are read without rejection. The proved code does all this, and a party on a port or on the Python program in moulin/ref breaks D10.
- (D2, D10) Operators act on no finding. Findings serve an honest coordinator alone, without proof, on the public part of a stored share whose line of `moulin hash` equals $`f + 1`$ reports, and while no store is cloned or rolled back. The file itself holds the share and is never handed out. A named index stands for the party or its link, a named pair may hold an honest party, and silence proves nothing. What [the README of the calling program](moulin/caller/README.md) leaves to the operator binds too; for one, the coordinator runs on no machine of a party.
- (D7) The noise of the rounding of both parts of a nonce (audited pairs apart) stays secret and is erased, with all keys that open its traffic, also on machines that are reset or corrupted later. Secret, stored share or store give it together with the transcript, and the bound of the layer needs it hidden, with little margin. The calling program changes no live store for this: it ends the process and wipes both parts whole (D4, D6). On erasing secret and stored shares D9 prevails.
- (D1, D10) The lighter layer taken alone needs openings that are correct and equal for both challenges and for the choice between them, or else the key leaks. `secure` takes no such premise for the proved code, and changed code must keep this property.

## 3. Calls of the binaries

This section states, for the entries in [moulin.h](moulin/binary/gen/x64/moulin.h), the assumptions A2 to A5 and the rules R1 to R6 of [the proof on binaries](../../proofs/machine-code.md#8-assumed-trusted-and-owed-by-the-caller). All of [`Call.Ready`](../shared/all/lean/Processor/Call.lean) binds.

**Processor and system.** The processor runs the instructions of the binaries as [the model](../../../000015-processor-model/README.md) does, and unaligned access is allowed. Their time depends only on the leakage of the model, `pmullw` and 64-bit products of 32-bit values included. Vendors promise this only for listed instructions, in the modes DIT on Arm and DOITM with MXCSR 0x1FBF on Intel, which the binary does not set, and for `rol` not even there (cf. [Arranz Olmos et al., 2025](https://eprint.iacr.org/2025/759), section 4.2); `lea` is not compared with Intel's list. On Intel's cores, Skylake-SP, Cascade Lake and Sapphire Rapids apart, our caller asks the kernel for SSBD, and the operator checks that it is granted and that CPUID names the true core. Nothing leaks by transient execution, prefetch on data, elimination of stores, power or faults. There is no shadow stack, since a failed `commit` unwinds one frame; the object file lacks the mark for it, so the linker drops the feature for the whole calling program. The system is ELF, LP64, System V or AAPCS64 and little-endian, with no signed or tagged pointers, and code pages can be read.

**Layout and lengths.** Arrays, workspace, stack, the table `moulin_io` and the binary lie apart, and none changes during a call but by the call. The layout (addresses, `ctx`, kept registers) depends on no secret, and `ctx` and the registers that a function keeps hold no secret at the call. Coins and stores have the lengths of the specification, strings have at most $`2^{31}`$ bytes and each part of a store fewer. The entries for `make` and Assemble (`asm`) get empty stores. Starts get stores of zeros, both parts whole; this is not tested, and the key depends on it (D4). Later calls get the same arrays unchanged, with `priv` and `coins` empty. The binary tests no bound that the program does not test. It also holds thirteen entries that wipe the store, which have no global symbol and to which no instruction of the binary leads.

**Callbacks.** `commit`, `reveal` and `reply` have three different addresses, also if compiler or linker fold equal functions. They return or end the process, and take a time that reveals no secret. They read no secret but their arguments, change nothing in the arrays that they are given, and leave no secret in the word `ctx` or the kept registers (on AArch64 also x18 and all of v8 to v15). Their frames fit the stack that is wiped. `commit` reads nothing and returns 1, and no theorem covers another value. Pointers given to callbacks hold until these return. Callbacks call no entry, and leave DIT and all bits of MXCSR as they are.

**Whole calls.** A call runs whole and alone, and a process whose call was cut is wiped and ended. The memory of a call that is killed is gone. The public array is read between calls only, and the store is never copied. The secret array is zero in states 5 and 6 (after a report and after any other end), and the calling program wipes a process that it drops. Signals are blocked or end the process, or their frames fit the stack that is wiped. A signal that ends the process leaves no dump. No profiler or tracer samples registers or stack during a call.

**Registers that the code cannot name.** The calling program clears zmm16 to zmm31, the upper parts of ymm and zmm and the mask registers on x86-64, and x18, the upper halves of v8 to v15 and SVE state on AArch64. It does so after each call, also a cut one, and after copies of secrets, before blocked signals are let in and before it returns or forks. Where the handler of an open signal does not end the calling program, it then wipes the stack below again. In moulin/caller a handled signal wipes the stack and ends the process.

**Linking.** [moulin/binary/Makefile](moulin/binary/Makefile) links calling program and binary. It is run into an empty `OUT`, since make keeps objects of another tree. The calling program hashes secrets and stored shares with the entries of its proved tests. The rules on layout, callbacks, registers and whole calls also hold for these; their public store is the sheet, which the caller writes between calls.

## 4. What rules, tools and games leave open

### Corruption and names

Corruption is static, and committees with their sizes and corrupt sets are fixed before the keys. No theorem under these rules covers a choice of these during the play, and a party that is corrupted or read later counts among the $`f`$ in all past sessions and windows (D7).

The name of a sharing binds order number, $`T`$, $`f`$, $`N`$ and the keys of its holders (argued from the text of the program, since the game hands out true descriptions). It does not bind the old description of a resharing, and a false description given to all deceived parties passes, so D2 stays. Operators, owner and use are in no game or description. The calling program binds the naming to secret, lines, reports and test, and not to stored shares, so parties on two namings pass a key run if the operators are not heard as D2 asks. True namings, namesakes, groups and orders rest on people. An owner that cheats can pass a key of its own, those whom the fixed fields let order or choose can end or take the key, a naming once chosen stays true, a try that seemed failed can leave a second $`\mathsf{pk}`$, and one operator out of reach stops a key run.

The calling program takes any order number below $`2^{64}`$; the last one ends `retire`, and a large one, by D2, ends resharing. It makes an emptied party again beside its stored shares, and binds in `report` a description without the own key (read from the code).

### Clones, randomness and wipes

Compiled entries can leave values that depend on secrets in registers after a call. For C this puts no party among the $`f`$. For Rust, chained-44 has the clause in D10, and chained-65 has no analysis. The binaries wipe the free registers that their code can name.

Without a clock, clones and repeated bytes on one batch add up over its life, and the clock must lie outside each snapshot (D6). A session with no good party ends the claim for all keys of the family. With the clock it takes a window beyond the bound too, which on paper such a session brings, up to a guessed nonce. One can take one family for each key, and let the adversary run the committees that share no `make` and no resharing with it (argued). A refused call that is followed by an answered one can still fork two clones. Clones are tolerated for processes. A whole machine that is resumed or restored brings old approvals back and counts among the $`f`$ (D8), but for an approval device outside the snapshot, which no game or code of these folders has. Repeated bytes are tolerated in runs, within the bounds on clones, and not in `make`.

The wipes give no forward secrecy, and no game under these rules reads the secret part of a store. Run keys and the noise of the rounding can be rederived from secret, stored share or store together with the transcript. The noise, which the bound of the layer needs hidden, is therefore no more secret than the stored share while transcripts are kept. Spent nonces and a batch that failed in silence are not in [`Wiped`](lean/Moulin/Wiped.lean). Kits that a short list leaves idle and the sums of round 1 of a phase stay, and a batch with no item left keeps share and pair keys until it is dropped or expires. After the key is loaded the share of $`\mathbf{s}`$ modulo $`P`$ is also kept; dither seeds, run keys and scratch persist until the reply to the echo *committed*.

### Old committees, parties that stop, erasure

Old committees can still sign, and each committee must stay within $`f`$ for the life of the key, that is, while anyone holds $`\mathsf{pk}`$ or can take it by D2. A committee toward which a resharing was approved holds the key, reported or not, and must stay within $`f'`$. These bounds cover operators too, for as long as users, new parties or parties under D9 may hear them, also once parties are erased, a description is given up, no key was made or it has ended.

One corrupt or silent party stops a run, and parties that stop can end a key. A resharing needs $`T`$ old parties and all new ones, so one false party in each new description stops it. A batch needs $`\max(T, 2f + 3)`$ parties, and its signers, $`T`$ or more, are those of least index among them. Only $`N - f \ge T`$ tolerates $`f`$ parties that stop or are lost (by a resharing, if $`N - f \lt 2f + 3`$).

Parties that cheat only in phases, in key runs or, among $`2f + 1`$ signers, when the key is loaded are never named, so $`T`$ honest parties must be found by trial. At 17 of 25 this is up to $`\binom{25}{17}`$, 1.1 million, sets. Of these, 91% can only reshare, as signers are the least indices among 19 parties or more, leaving $`\binom{23}{17}`$ sets. The coordinator in moulin/caller neither judges phases nor widens sets. [Majority Moulin's](../../specs/moulin-majority.md#10-choosing-the-next-set) does both, and there at most 49 sets fail with a finding, under an honest coordinator that keeps its state and if no honest party is late, refuses or does not approve. The operator accepts this before an erasure.

Parties of a key generation that left stored shares and never passed have no rule to erase, nor have parties with such a share beside a live key, or parties that hear too few operators. Each erasure at 3 of 5, 17 of 25 and 67 of 100 ($`f = 1, 8, 33`$) needs the consent of D9. At $`N'' - f' \ge T'`$ this consent leaves the key able to reshare, and below it $`f'`$ parties can end the key at will. Silent cheaters force the consent unless $`N - 2f \ge \max(T, 2f + 3)`$.

No game erases or loses a secret or stored share, or cuts a call between its message and the write of its stored share. D9 adapts rules 2 and 3 of [majority Moulin's section 11](../../specs/moulin-majority.md#11-resharing) and binds in their place, and it does not follow from `secure` and `sure`. It rests on further premises: a call cut at that point reveals nothing (D3 to D5), and files that operators say they hold stay whole.

### Stores and phases

Stores that are not zero at a start are in no game, and the program does not test for them (D4). Keys that no key generation has reported at an honest party are outside the theorems, also if a resharing reports them. One flipped bit in a store can reveal a share (D10). `secure` alone holds for a program that refuses all calls. Function is in `refines`, in the theorems on honest runs (under the conditions that [THEOREMS.md](THEOREMS.md) states) and in the tests, and the rate at which phases sign is measured only.

All signers of a batch must answer in each round, and an online fault names a pair at most. The coordinator in moulin/caller judges no phase, and an encrypted response that does not open names nobody, since its sender may be the victim of a false term. A phase that the coordinator ends early spends up to three nonces. A false tag, entry or key ends the process of a signer with all its nonces. Hence a false term in the key of an honest signer ends it at `free`, and the batch with it (32 nonces), while the victim seems silent. Silence spends all nonces that are left.

The one-time keys of a phase must stay as secret as the share, for ever but for those of the one challenge that opens, since all encrypted responses are public. No theorem states that values opened in batches and phases are true.

### Other programs and changes

SHAKE256 also serves as the oracle for late shifts and for the streams under one-time keys, on inputs of 52 bytes that no internal function of FIPS 204 uses, and for the hash of a description (first byte 255, 3,564 bytes or more).

Keys of one program are in no game of another. In chained-44 tasks (15 to 17) and draws (15, 17, 18) have kind bytes of their own, the customization string is not that of ML-DSA-65 or ML-DSA-87, and stored shares of other parameter sets have other lengths. Public keys, descriptions, stored shares, approvals of $`M'`$ and the proved program bear no mark; keys from `make` take the same form in every program with ML-KEM-768, and descriptions match across both programs. Before a start, honest parties of two programs are kept apart by nothing but the calling program, whose C text is tested and has no proof, together with D1 and D2. A start on keys of another program at parties not counted among the $`f`$, also one that is stopped or runs on one side only, can put both families outside the theorems.

Any change of the prime, of circuits, of the selection of challenges, a cap, the window, the weights or the rule for encrypted responses needs new kind bytes. The count $`n`$ in the bounds is of moves, the typed model prices each move as a batch, and no code counts batches.

### The audit of the rounding

The audit binds little. Small errors pass. Parties test no row, so a false coordinator need not audit, and the chances below hold for an honest coordinator with fresh salts. With [eight of 40 pairs](moulin/SPEC.md#62-rounding-and-audit-rounds-3-and-4) audited, large errors in 1, 4 and 8 pairs pass with chance 0.80, 0.39 and 0.14; by trying salts a false coordinator can also pick the audited pairs. Such errors spoil signatures, and leave secrecy (in chained-44: unforgeability) as it is.

### The stack in printed code

The binaries wipe their own stack and workspace. The printed C needs around 1 MB of stack. Each printed entry ends by wiping a fixed depth of it, 1,024,305 bytes in `step`. Whether a build stays inside this depth depends on compiler and options: gcc with `-O3 -march=x86-64-v3` reaches beyond it in `step` of chained-65 and chained-44. [depth.sh](moulin/tests/ct/depth.sh) measures the reach. The builds and entries that the tests list as measured are the only ones known to be covered ([chained-65](moulin/tests/README.md), [chained-44](../chained-44/moulin/tests/README.md)).

### The coordinator, and rates of failure

No theorem covers the coordinator. It can stop any run, and its identification of cheaters in batches, guaranteed output and limits on time and memory are outside the proofs. The coordinator or one cheater can choose many bits of a signature, and there is no revocation toward verifiers.

The code ranks $`2^{13}`$ offsets, and as a result Assemble refuses some responses. A batch also ends if any of the random values squared to make bits is 0. The tests report measured rates ([chained-65](moulin/tests/README.md#rates), [chained-44](../chained-44/moulin/tests/README.md#rates)).

| | chained-65 | chained-44 |
|-|-|-|
| responses that Assemble refuses | 5 to 8% ([simulated](moulin/ref/hints.py): 5.4% at $`f = 1`$, 7.7% at $`f = 33`$) | 4 to 7% ([simulated](../chained-44/moulin/ref/hints.py): 3.6% at $`f = 1`$, 6.7% at $`f = 33`$) |
| batches ended by a zero value | one in 12,000 to 15,000 (computed) | one in 15,000 to 18,500 (computed) |
| key generations that fail the key test | about one in a hundred | about one in a hundred (simulated: 1.0%) |
| key generations with a wrap in the conversion at $`N = 128`$ | 4 in $`10^4`$ (computed) | 3 in $`10^4`$ (computed) |

In chained-44 a false conversion by corrupt parties, unless its changes cancel (the stored shares then meet `sure`), passes with a chance of up to about $`2^{-147}`$ in a key generation (the term $`g\,2^{-146}`$ in `sure`). It then spoils the stored shares and leaves unforgeability as it is.
