# Rules for Moulin on a quorum

This page states what calling programs, operators, applications and users must do when they run the programs of this folder (ML-DSA-65) and of [quorum-87](../quorum-87) (ML-DSA-87). The rules enter the theorems in [THEOREMS.md](THEOREMS.md) as premises, and no theorem claims that they are enough. [Section 12 of the specification](../../specs/moulin-quorum.md#12-duties) restates them compactly with the same numbering, D1 to D13 and G1 to G7. Both texts are obligatory, and this one is obligatory wherever it demands more.

Numbers refer to ML-DSA-65, and each one that differs for ML-DSA-87 is paired with the ML-DSA-87 value. Paths written in code type are relative to the moulin folder of the current parameter set. By *our caller* we mean the calling program `moulin` and by *our coordinator* the program `coord`, both in `caller/`; [their README](moulin/caller/README.md) goes through which rules they meet and which are left to the operator. Neither conducts disputes that open a pair key: the caller makes no call to the entry `hear`, and the coordinator keeps pairs of parties in dispute, as sections 8 and 10 of the specification describe. The binaries retain the entry, and a caller that would call it is subject to the further rules of [section 8](#8-callers-that-call-hear) below. An *argued* step is carried out on paper, and a claim *by reading* is supported by the text of definitions or code. Neither kind has a Lean proof.

## 1. Terms and sizes

Terms are those of [the specification](../../specs/moulin-quorum.md) and of [the proof](../../proofs/moulin-quorum.md#1-the-game), and names of theorems those of THEOREMS.md, under `Threshold.Moulin` (`Count.*` under `Threshold`).

| Term | Meaning |
|-|-|
| party | an order number of a committee with an index; it runs on a machine and has an operator, who is a person |
| description | the head (order number, $`T`$, $`f`$, $`N`$, $`n_\cap`$) and the $`N`$ encapsulation keys of a committee; the file NUMBER.committee of our caller |
| naming | the text that says who operates each index, and toward which key (D2); the file NUMBER.text |
| family | all tries toward one key, with their resharings |
| key run | a key generation or a resharing; it leaves a stored share under the name of the sharing |
| key file | the file that holds a stored share |
| process | one start, or a clone of one, with its store, in memory |
| holders | the $`m`$ parties that keep a batch; the holders of a name are the parties with its stored share |
| phase | the online phase of one request |
| item | the number of a nonce or of a phase; it serves once |
| $`A`$, $`U`$ | the holders asked to approve (they answer by `begin`, the others by `assist`), and those on whose tags message 1 opens |
| responsive | honest, taking each call in time and giving bytes on the request; a refusal in $`A`$, a missing item or a store that is not ready ends it |
| snapshot | a saved state of a running machine; a machine is *resumed* if it runs on from one, also in a live migration (a suspend that makes no copy of memory takes no snapshot, but ends the processes of the machine) |
| source bytes | the 64 fresh bytes of a start, which the period follows |
| mark | a string that names parameter set, protocol and printed C (D1) |
| word | the line that `moulin show` prints for a committee: sizes, the hash of description and naming, and the mark, after NO PARTY if the operator has no party there |
| DIR, APPROVE | the directory in which our caller keeps the files of its parties, and the command that it asks for approvals |
| named, left out as late | the coordinator's two findings on a party: certainly corrupt (or its link key was read), or missing an answer, which proves nothing |

A session *has no good party* if all its honest parties have joined it and all honest ones among some $`2n_{\mathrm{q}} - m`$ holders of a batch, or among all parties of a key run, have forked into diverging processes on equal coins (the proof calls such a session broken). A party that counts among the $`f`$ is treated as one of the at most $`f`$ corrupt parties of its committee.

| | Rule | 17 of 25, $`f = 8`$, $`m = 25`$ |
|-|-|-|
| $`f`$, $`T`$, $`N`$ | $`1 \le f \lt T`$, $`N_0 = \max(T, 2f + 1) \le N \le 128`$ | $`N_0 = 17`$ |
| overlap $`n_\cap`$, in the description | $`f \lt n_\cap \le N_0`$; advice in D2 | 17, 13, 9 |
| online in a phase | $`n_{\mathrm{q}} = \max(N_0, \lceil (m + n_\cap)/2 \rceil)`$ honest holders that hold the items, $`T`$ of them approving; the coordinator picks $`m \ge N_0`$ | 21, 19, 17 |
| holders that may be silent or, up to $`f`$ of them, false | $`m - n_{\mathrm{q}}`$ | 4, 6, 8 |
| cloned parties tolerated | $`n_\cap - 1 - f`$ in all over the life of the keys (repeated source bytes count), unread, with no approval brought back; with our caller, no whole machine (D6, D8) | 8, 4, 0 |
| parties that batches can leave out from the start | $`N - N_0`$; take $`N - f \ge N_0`$ (D2) | 8, with no margin |

## 2. Ways to lose the key

This list is a guide. Sections 3 to 6 and parts of section 7 bind, together with the rules in the README of our caller.

1. $`f + 1`$ parties are ever corrupt or read, old committees and backups included, or are made on a weak generator (D1, D6, D7).
2. Snapshots and repeated source bytes hit more than $`n_\cap - 1 - f`$ parties, also if the $`f`$ are corrupted years later. With our caller, a machine that is resumed or put back whole counts among the $`f`$ (D1, D6, D8).
3. Descriptions, reports, $`\mathsf{pk}`$ or approvals are taken from the coordinator, or a naming is false (D2, D8). Sizes chosen late are outside the theorems.
4. A byte is changed, a store is used twice, a call is cut, a fault occurs, a party runs other printed code or another binary, or one pair key leaks (D1, D3 to D5, D7, D10).
5. Shares are erased before D9 allows it (also on a test that was verified on untested values from the coordinator, D8), or fewer than $`\max(T, 2f + 1)`$ honest parties are left.

## 3. Rules for callers, operators and users

These rules bind the calling program, the machine, the operator, the application and the users of $`\mathsf{pk}`$. Many follow sections 1, 2, 6, 8, 9, 11, 12 and 15 of [majority Moulin's specification](../../specs/moulin-majority.md); none of its rules applies except as stated here or in section 12 of the specification. Users of $`\mathsf{pk}`$ have rules in D2, D6, D8 and D9.

**Counts.** A party at which one of D1 to D5, D8, D10 or the rule on the test (D9, "No user of $`\mathsf{pk}`$ …") fails counts among the $`f`$, from its `make` on. D6, D7, D9 and D11 state their own counts. So do five clauses: those on the link key and on the coordinator in D1, on sizes that are no function of the number in D2, and on users of $`\mathsf{pk}`$ in D2 and D8. Some clauses say that they have no count.

**Other binding parts.** The parts "Model", "Wipes", "Committees", "Faults", "Function and findings" and "Other programs" of section 7 bind as rules do: old committees stay within $`f`$, the weakest committee counts, nobody acts on the names that a coordinator gives, and no changed program serves a party. Section 4 binds too. Wherever these texts count corrupt parties, machines or cheaters, all corruptions count, past and later (output and findings have no theorem for a late corruption, and the counts of D11 are argued). In D8 and in the test of D9, honest means never among the $`f`$, where a count by D11 alone is left aside. Counts by windows need the clock of D6 at all parties, never failed, from the first start on.

**Tolerated events.** Whole stores that are cloned between calls and not read, and source bytes that repeat (D6), are tolerated while every session has a good party.

**Dependencies.** D3, D5 to D7, D9 and D10 also cover the requests that the caller answers from a key file, such as polls. The theorems on safety and on honest runs need neither D11 nor D13. Output with cheaters, pairs and findings need D11, which is ideal in the theorems on the coordinator. Only the cap of D13 slows attacks by faults or timing, and without D11 anyone who reaches a party can spend its items by `assist`.

<a id="d1"></a>

### D1. Secrets and builds

- `make` takes 128 fresh secret bytes from a generator with a strength of 256 bits, once for each party, never from a snapshot and never for two committees. The strength is not tested. Source bytes of runs need only not repeat (D6), and a link key from a weaker generator counts as read (D11).
- No raw byte of the generator ever leaves the caller. A snapshot taken between boot and `make` is destroyed unread and is never resumed, else the party counts among the $`f`$.
- These bytes give the secret. Nothing of them is kept outside the secret, its backup (D6) and stores (snapshots: D6; remains: D7; the encapsulation key and stored shares follow from them). No later state of the generator and no saved seed gives them again, also after an erasure (D9).
- A party serves one parameter set, protocol and build, fixed at `make`. The caller writes a mark and the hash of the naming (D2) into the secret, and shows or starts no party without this mark. The mark is `65 quorum.` (`87 quorum.`) followed by 16 hex digits, the first 8 bytes of SHA-256 of the printed files `gen/c/prog.c` and `gen/c/prog.h` (`MARK` in `caller/system.h`). A secret is never rewritten for another mark, naming or tool, and a DIR serves one mark and one family.
- Other calling programs (of other folders, of another source text of this one, or from elsewhere) never touch this DIR, nor does this caller touch theirs. Our caller tests the mark only at the party of the number that it is given, and a program that knows no marks can take, erase or remake marked parties.
- No party, key or stored share carries over from or to another parameter set, protocol, printed code or mark. Against slips, the closing hashes of key files and link keys cover the mark.
- The program of a party is built from `gen/` and `gen-caller/`, or from `binary/gen` and `binary/gen-caller`, in a fresh copy of the whole folder as published, with no changed or added file. It is built by `make OUT=BUILD` alone, in `caller/` or `binary/`, where BUILD is an empty folder outside the tree, under `env -i PATH=/usr/bin:/bin`, and with no prog.c, prog.h or moulin.h in the include folders of the system.
- For a build in `binary/`, the command `python3 binary/check/linked.py BUILD/moulin binary/gen/ARCH moulin`, run from the folder moulin with ARCH `x64` or `a64`, has ended with status 0, and so has the same command with `binary/gen-caller/ARCH checks`.
- At start, `moulin` and `coord` test 8 bytes of the hashes of their printed code (hashed by the build) or binaries against constants of their own tree. These are guards against slips, blind to flags, Rust, headers and forgers. The mark is blind to binaries too.
- Changed printed code or a changed binary takes a new mark (set manually for Rust and for binaries), new parties and a new $`\mathsf{pk}`$.
- A corrected calling program takes over parties only on equal printed code, binaries, mark, forms of files and list of entries (D5), with all processes ended. This is the one exception to the ban on other callers and on changed files. It holds for `caller/`, `gen-caller/` and `binary/gen-caller` but not for the Makefile, and linked.py stays. The operator obtains the corrected program, never from the coordinator, and trusts it as this one.
- A coordinator of another build cancels the claims on output and findings only.
- The secret is erased with its last stored share. Test keys are destroyed, a replaced calling program at once, and any other build once no party that it serves is left.

<a id="d2"></a>

### D2. Committees

#### Sources

- Descriptions and the approvals of `keygen`, `leave` and `join` come from the operator, never from the coordinator. The operator, never the coordinator, starts the caller and fixes its command line and environment.
- Operators keep the ledger that D2 of the specification names, off the machine.

#### The naming

- Before `make`, a naming for each order number (its form is in the README of our caller) gives the fixed fields (owner, use, a new name of the family, sizes), the number, the key (new, or the hash of $`\mathsf{pk}`$) and the operators by index. One person, organisation or machine behind several parties counts, if corrupted, for each of them.
- A naming is *true* for a reader if two things hold. It was chosen whole by the owner whom it names (a group: by its own rules) or, under fixed fields so chosen, by those whom the use lets choose. And the reader takes each name on which it relies for the one meant, parties among the $`f`$ apart.
- A party that approves on a naming that is not true (`keygen`: its own; `leave`: the new one; `join`: both) counts among the $`f`$, as does each other party of its operator, and a user who takes $`\mathsf{pk}`$ under one has no claim. So does each party of an operator that takes a name on which it relies in D2 or D9 for another than the one meant (parties among the $`f`$ apart). Below, a *known* operator of a committee, and its $`f`$ *as known before*, mean known by a true naming. How a reader learns this is outside these rules, and no tool tests it. A statement by a coordinator, an organiser or $`f`$ persons (those who choose apart) does not show it.
- Advice, with no count: the owner tells the hash of each naming in person; the use names keys that sign orders only, over kind, $`\mathsf{pk}`$ and the hash of $`M'`$ or naming; whoever asks for a word or report says as whom.
- The fixed fields are set before the first `make` of the family, once for all its numbers, and give $`T`$, $`f`$, $`N`$ and $`n_\cap`$ as a function of the order number alone. Numbers may be skipped to reach other sizes, and a naming or description that is given up uses its number. The count of corrupt sets in the adaptive bounds and the divisor of $`g`$ in the bounds counted by run range over all numbers, skipped ones too.
- A party that approves a run under other fixed fields (this is not tested between tries of key generation) counts among the $`f`$. Without such a function the family is outside all theorems, which is told as in D6.
- Advice, with no count: take $`n_\cap = N_0`$ unless D6 is met with less. At $`m = N`$ a lower overlap lowers $`n_{\mathrm{q}}`$ only down to $`n_\cap = 2N_0 - N`$, and below $`N_0`$ take $`N + n_\cap`$ even. Take $`N - f \ge N_0`$ for the committee that receives the shares, since below it the consent of D9 can lose the key.

#### Words and tests

- Before the approval, the operator hears the word for the description that receives the shares (`keygen`: its own; `leave` and `join`: the new one), in person, from all $`N`$ operators of its naming. The start stops unless all give one line, without NO PARTY and with the mark of the program to be started, each with the index of its party, which is the index in the naming. The sets $`A`$ are read with these indices.
- The caller tests that the own key stands at the own index, that keys are distinct and pass the test below, that the naming passes the tests in its README, and that a number was never used with another description or naming. The program tests the ranges of $`T`$, $`f`$, $`N`$ and $`n_\cap`$.
- Anyone reads what is encapsulated to an ML-KEM key whose vector $`\hat{\mathbf{t}}`$ is 0, as at an index that was left blank. The program refuses a start that reads such a key of another party (`blank_refused`, on binaries `On.blank_refused`), and takes a key that is 0 in part only. So the caller refuses a description before any call if one of its keys has a coefficient of 3329 or more, or an aligned block of 32 coefficients that are all 0. A key from key generation has such a block with probability under $`2^{-369}`$, from $`32 \cdot 3329^{-32}`$ for at most 32 blocks of uniform coefficients. This is not proved. Any other key whose secret is known counts among the $`f`$, and only the words heard above keep it out.
- The operator answers for both committees being within their bounds. Corrupt machines that stay count against $`f'`$.

#### Approvals and reports

- An approval names kind, numbers, descriptions and, in `leave` and `join`, name and $`\mathsf{pk}`$. It is spent by its start, and is withdrawn if the run is given up.
- The hashes of descriptions in words, reports and approvals cover mark and naming. An approval compares hashes and mark with those heard from the operators, not with a line of the own tool.
- A report holds the name, $`\mathsf{pk}`$, the hashes of each description and of the naming, and the mark. Equal names imply equal descriptions of the holders, so that for these the hash is a second guard. They do not imply equal namings, and the hash of the old description stays the only guard of `join` on its keys.
- A new party approves `join` only if name, $`\mathsf{pk}`$, mark and the hash of the old description equal $`f + 1`$ reports of known operators of this one old committee (or what D9 allows in their place), with its $`f`$ as known before.
- Operators compare reports off the coordinator's path. Users take $`\mathsf{pk}`$, for the owner, use and family of the naming only, from $`f + 1`$ equal reports that hold the hash of their copy of the naming. These come from known operators of the one description that they report as their own, with its $`f`$ as known before, and are heard after the signature on its test (D9) has verified.
- A new key comes from `keygen` only, and a resharing never changes the $`\mathsf{pk}`$ that users hold.

#### Order numbers

- A new committee takes the next unused number of its sizes, up to the true time in seconds, above all numbers of its family that the operator has approved or that $`f + 1`$ known operators of one committee (with its $`f`$) say they have approved. Claims above the time do not count, and all operators of the old committee are asked first.
- A number serves one $`\mathsf{pk}`$. A party ends its processes before it approves a further key run, and once a run has left a stored share, another $`\mathsf{pk}`$ takes new parties, since a key that is stuck would keep its parties from erasing the others.

<a id="d3"></a>

### D3. Stored shares

- Key files, reports and secrets end with a hash of all parts, are written durably before the reply leaves, never replace a file of another name, and are tested before each start. The program takes a damaged secret part without a test.
- `batch` and `leave` get both parts of the stored share from this tested file, never from a request.
- The public part is cut from the own reply. The secret part goes to the own disk only, and to the backup of D6.

<a id="d4"></a>

### D4. Stores

- Public parts of stores and of stored shares may be read, and are never changed: one byte of a head can give the key. Public parts of stores are read between calls only, and by others than the caller only as D5 allows.
- Each start gets a store of zeros in both parts. The program tests byte 0 of the public part only, and on a used public part the key can be lost.
- Later calls get the same arrays with the same lengths, under the same build. The header of the printed C, prog.h, states neither this rule nor the one on zeros, and later calls do not test the build.

<a id="d5"></a>

### D5. Calls

- Calls on a process run one at a time, on private copies of `inp` and `msg`. No two calls share workspace or stack.
- The caller lists the entries that a request may call: never `make` or `hear`, key runs by D2, `begin` and `assist` by D8 and D9. Calls of `hear` need no approval, so only this refusal removes the risk of section 8, and only if all honest parties of all committees of a key refuse.
- No byte leaves before the call returns, and none of the reply, of `pub` or of a reveal before its key file or report is written (D3).
- A call that does not return ends the process: a flag is set before the entry and cleared after it.
- A store is never cloned or resumed in the middle of a call, since entries work in place and such a store is in no game.
- A lost reply is sent again from its saved public bytes (a copy that the caller keeps, since `pub` keeps no reply), never by a second call or store.
- A snapshot of the whole machine that resumes the same call counts as the call and a clone (D6, D8). One taken between the reading of the period and the draw is a further start, dated at the time that was read.
- The callback `commit` reads nothing and returns 1, pointers given to `reply` hold until it returns, and callbacks call no entry.

<a id="d6"></a>

### D6. Clones and repeats

- Both parts of a store live in locked memory that is wiped on fork. They are never saved, and are wiped when the process ends, at a resume and after a lifetime.
- Source bytes and period never repeat at a party.
- The coordinator picks $`m`$, so a committee tolerates for certain $`n_\cap - 1 - f`$ parties that are ever cloned, rolled back or started on repeated source bytes, in all over the life of the keys of its family. A rollback is tolerated for secrecy; a party that is put back behind its stored share is also lost, unless a backup has the share. On a machine with several parties, the $`n_\cap`$ and $`f`$ of each count.
- For `secureT` the count runs in each sliding window as long as the longer of period and lifetime. A clone or a start on repeated bytes counts from its taking until its processes have expired, and a clone also until it is destroyed.
- **With our caller, a machine that is resumed or put back whole counts among the $`f`$ at each overlap (D8). At $`n_\cap = f + 1`$ no running machine of a party is ever cloned or rolled back, and no party starts on repeated source bytes and period, also after a batch has ended.** Recorded replies replay a batch on old coins, and one item taken on two requests can give the key away. A log of items or approvals does not help.
- A snapshot that was taken all the same is destroyed unread and is never resumed. If it is resumed, the party counts as cloned, and among the $`f`$ where D8 says so, as with APPROVE on the machine. If it is read, or not known destroyed unread, the party counts among the $`f`$ (D7).
- The operator of a party tells each count of it (under all rules but D11; clones with the times of taking and expiry) at once to operators and users, in person, and again beside each later report or vouching. It tells in the same way a failure of the last rule of D6, offset and lifetime included, and then the count by windows no longer holds for the family, past windows too.
- Those who come later hear only the parties that they ask. Cheaters can tell false counts: counts on up to $`f`$ parties prove nothing, yet may be true. Users cannot test them, and decide whether to drop $`\mathsf{pk}`$.
- Beyond the bound only a new key on new parties helps, and no resharing. Users drop each $`\mathsf{pk}`$ of the family, and no operator reports it or vouches for it again.
- A backup of secret and files, or of a disk taken with the machine off and without swap or hibernation, is no clone (old stored shares load in the game; shares of one name at a party are equal, by reading), if all of the following hold.
  - The operator alone keeps it, under D7 and D9.
  - It is put back only in place of the lost party, once no other machine or disk can serve this party. A key file alone, for a first run of `moulin retire` that D9 allows, with `moulin serve` of this party stopped for good, is not put back in this sense.
  - It is put back after a fresh boot, with fresh source bytes, on a time past every start.
  - Neither the application nor its settings, and no approval or record of approvals, come from it (see the README of our caller). A link key that was read or replaced is made anew.
- At $`N = N_0`$ nothing but such a backup replaces a lost party.
- A lost disk, memory, secret, key file or backup counts as read (D7) unless it is known destroyed unread. On the same terms, so does one that has held secrets and leaves the hands of the operator.
- For `secureT`, period and lifetime come from a clock outside each snapshot that is never slow or set back and is set by no network. All parties count the same periods, up to known offsets, for which told times are corrected (argued, since the game has one clock), and the lifetime is the longest of all parties, with the drift.

<a id="d7"></a>

### D7. Secrecy

- Secrets, private inputs and the secret parts of replies and stores stay unread for ever, also after an erasure.
- A party that is ever read or corrupted counts among the $`f`$ from its `make` on, and so in all past sessions and windows too. For a machine this is at least each party that it holds, backs up or decides for at or after the earliest time at which it can have been corrupted, and each party whose remains on it were not known destroyed before that time.
- This count is that of the adaptive theorems. The static theorems, and with them quantum queries and the theorems on the coordinator, cover only sets fixed ahead. Only forgery has a form with a guess of the sets, in a narrower game, and it is trivial at large $`N`$.
- Any $`f + 1`$ read or corrupt parties of a committee, also an old one, give the key, whatever $`T`$.
- Pair keys are as secret as the share.

<a id="d8"></a>

### D8. Approvals

#### The caller

- The caller reads the own bit of $`A`$ (the second mask, bytes 16 to 31, by index) in the copy that the program gets, after a test of the length. If it is set, the caller calls `begin`, and only after the application has approved all bytes of this $`M'`$ for key, committee, name of the sharing, naming and $`A`$ (or each $`A`$), in one record. Otherwise it calls `assist`, unasked, so that holders outside $`A`$ see $`M'`$ and spend items.
- It forms $`M'`$ itself for both calls, with first byte 0 or 1, and declines if SHA3-512 of its copy of $`M'`$ is not the hash in the request. Our caller takes the empty context, and a caller that takes contexts has no default.
- The caller asks before the program tests the items, so a repeated request asks again.

#### Users and hashes

- Users of $`\mathsf{pk}`$ verify by ML-DSA.Verify or HashML-DSA.Verify on the message itself, with mode and context fixed by the user (with our caller and in the test of D9: pure, empty), never on an $`M'`$, $`\mu`$ or $`\mathit{tr}`$ from the sender. They verify under a $`\mathsf{pk}`$ only if its hash is that of the reports (D2; compared once they are heard) or of the own stored share. A miss ends the claim for this user, and a test so verified has not passed.
- A hash that stands for content, before signing or inside a message, binds it at half its bits at most (no count). The application refuses a pre-hash below the strength that FIPS 204 asks for.
- Hashes in approvals, in records and in D2, D6 and D9 are compared whole.

#### The meaning of a yes

- The application decides, on resharings too, by owner and use in a copy of the naming that has the hash in the secret. How orders of the owner are told from others is outside these rules. An order is no yes in the sense below, and a yes to a message on a forged order approves it (no count).
- A poll spends nothing, a set $`A`$ in it binds nothing, and a yes there is no approval: `begin` asks anew.
- An answered `begin` counts as a signature for ever, whatever the coordinator reports.
- $`T - f`$ honest approvals sign, and the coordinator picks $`A`$ in each request, so a refusal stops nothing (the party then assists). At $`T = f + 1`$ the own yes signs alone. A given honest party has approved for certain only if all honest parties of all committees with $`\mathsf{pk}`$ refuse every $`A`$ that has more than $`T`$ parties or lacks it, and then no approver may be silent.

#### Resumed machines

- In the game each `begin` at a clone is an approval, and key runs start unasked, but only on true descriptions within their bounds.
- A machine that is resumed, or whose disk or DIR is put back with application, settings, decisions or records, therefore counts among the $`f`$, once for each party that it holds or decides for, unless each approval that it can give, also on replayed input, is one by which its operator still stands.
- With APPROVE, its records or its channel inside the snapshot this condition fails, and a bare yes on a safe channel replays. It takes decisions that are signed outside the snapshot, under a key of this operator alone, over all that the approval names (one form of hash, kind of call, index; in key runs all of D2), and that cannot be withdrawn. This folder has no such approval device, and none is analysed for this program.

#### Decisions and records

- Whoever decides on content first tests that the bytes read have the hash on which it records, counts or signs, since a cut call leaves a prefix.
- A party decides one approval at a time.
- A yes from off the machine comes from an approval device of this operator alone, and is tested. It is signed or MACed, not by a link key and by a scheme with no coins and no state ([rule H1](../../proofs/moulin-majority-hosts.md#1-the-game-with-hosts)), over the yes, the record (in key runs, their line) and a fresh nonce of the party. This lifts no count.
- A record that spends or counts approvals is kept by $`\mathsf{pk}`$, over all names, sets $`A`$ and parties of the operator. It is tested and written durably before the yes, under one lock for all these parties (our caller locks one DIR only), and never comes back from a snapshot or backup.
- Such a record binds two sets only if $`2T - N \gt f`$, where parties that were put back or cloned since then, or that have ever lost this record, count in $`f`$. It never binds two committees that hold one key.

<a id="d9"></a>

### D9. Test and erasure

#### Test

- A sharing has *passed* once a signature under its $`\mathsf{pk}`$ verifies on the line `test of sharing NUMBER NAME TEXT`, with its own order number in decimal, and its own name and SHA3-512 of its naming in lower-case hex. $`M'`$ is the bytes 0, 0, this line and a line feed. Each verifier forms the line itself, on its copy of the naming, a true one or one that gives the word that it knows.
- No user of $`\mathsf{pk}`$ accepts a message with this start, in any context or hashed. A party approves one only if it is this line, in a batch on the stored share of this number and name, after its own report, which it then keeps, and once it has backed up secret, naming, description, key file and report (D6; a missed backup does not count among the $`f`$). On such a message the caller takes `assist` only where it would approve.
- After a passed test, $`N_0 - f \gt f`$ honest operators have therefore reported and can vouch, and parties that hold this share without a report sign and reshare with it.
- Counted reports alone show less. One cheater picks who reports, so that of $`f + 1`$ reports one may be honest, and $`2f + 1`$ may be told to some parties only.
- Whoever sees the signature sends it on, off the coordinator's path.

#### Erasure

- A party that wrote a stored share ends its processes and erases secret and key files, with all copies and backups (other parties of the machine are backed up anew first), as soon as all of (a) to (d) hold for each of its keys, and not sooner.
  - (a) A sharing with a higher number has passed under the $`\mathsf{pk}`$ of the own share.
  - (b) The operator knows the description of this sharing.
  - (c) It has heard, off the coordinator's path and from the operators at $`f' + 1`$ indices of this description, equal reports of this number and name, with $`\mathsf{pk}`$, the own mark, the hash of this description and that of an old one (which need not be the own).
  - (d) The rule on $`N''`$ below allows it.
- An operator *knows* a description (its operators and its word, which alone gives $`T'`$ and $`f'`$) if it has approved `leave` of this $`\mathsf{pk}`$ toward it or has itself reported this name. It also knows it if, of one committee of this $`\mathsf{pk}`$ (the own, the old one of the own `join`, or one so known), the operators at more indices than the $`f`$ of that committee say in person, with equal lines, that they know it in one of these ways. An operator that has not itself heard the operators of the description for an approval that it gave (D2) uses one such group for a description, knows only the operators whom all of the group name at equal indices, and counts each index once.
- Let $`N''`$ be the number of indices whose operators now say in person that they hold secret and key file of this name, with passing closing hashes, and have not begun to erase. If $`N'' - f' \lt N_0'`$, or if the party has since approved a number above that one, its operator must also accept that the key can then end (section 7). At $`N'' \lt N_0'`$ the party does not erase.
- A party that erases sooner counts as lost. This is for a machine that is about to be corrupted, or for a key that all its users have let go and none can still take from reports of any of its committees (how to know this is outside these rules). It is never for a run that seems to have failed.
- A party that has no key file, in DIR or in a backup, once its processes have ended, erases when its naming or description is given up.

#### Failure

- The coordinator or one cheater can withhold the test or this count. Another coordinator or set tries first.
- Then all keep shares, bounds and rules, also parties without a report and on a run that seems to have failed, since a held reply or signature can still come. $`N_0`$ old parties reshare again, to the description tried last, unless it was given up, or to the next number (D2), which releases lower numbers as above.
- If too few parties have a report on a $`\mathsf{pk}`$ that users hold, $`f + 1`$ known operators of the one description that they show as their own (D2, with its $`f`$ as known before), who hold the share, vouch for a `join` in place of reports, with name, $`\mathsf{pk}`$ and their words. The game asks only for a name that an honest party has written.

<a id="d10"></a>

### D10. Code

- The bounds are stated for program and binaries, and not for the printed C and Rust.
- All honest parties run the proved code, without faults and in time independent of secrets: in the modes DIT on Arm, and DOITM and MXCSR 0x1FBF on Intel, and under the other premises and rules of section 6 (clones: D5, D6; a kill without a wipe: D7). Neither kernel nor hypervisor merges or compresses their pages.
- The stack of each thread of a party that runs entries is taken ahead and is wiped when the tool ends (kills: D7). Its size is that which the printed header names and 0.5 MB more, and 128 kB for `make`.
- Compilers are trusted to keep the semantics and to add no branch or address that depends on secrets. This is tested on named builds only, and a build that adds one breaks D10. Compiled C can leave values that depend on secrets in registers (section 7), which puts no party among the $`f`$.
- The printed Rust, which our caller does not use, serves a party only if all of the following hold too.
  - The target is x86-64, and the build is fresh, without wrappers of rustc, overflow checks, PGO or any LTO.
  - Each call of rustc (see `cargo -v`) has optimisation level 2, `-C codegen-units=1` and `-C llvm-args=-x86-cmov-converter=false`, each last on its option.
  - Static reading, taint, residue and `tests/ct/depth.sh` are clean on code equal to that which is linked. The tools in `tests/ct` make their own build, `caller-rust`, with these flags, and [the tests' README](moulin/tests/README.md) says what ran. No build here is shown to meet all of this, and the test for residue finds values in registers.
- The file `.cargo/config.toml` sets the two flags only for cargo started in or below the folder moulin, and yields to RUSTFLAGS and CARGO_ENCODED_RUSTFLAGS. The script `tests/ct/cmov.sh` tests this on a sample, and products of builds stay outside the tree. Without the second flag, key generation at ML-DSA-87 and in [chained-44](../chained-44) branches on a share, also at the level that Cargo.toml sets ([section 7](#layer-and-code)). Conditional moves on secrets remain.

<a id="d11"></a>

### D11. Links

D11 serves output, pairs and findings, and its counts are for these only.

- Each party has a link key for each coordinator: fresh bytes that the operator of the coordinator takes in person from the operator at this number and index (as in D2) and keeps secret. It is never drawn from secret or stored share, and is erased with the secret.
- A party whose link key was read, or was drawn on a machine of which an earlier snapshot is resumed, counts among the $`f`$ for output, pairs and findings of that coordinator.
- Each whole request and each whole answer (length, chain, bytes) carries one deterministic MAC (KMAC or HMAC, on the whole string and not by records, with no one-time keys), else it is missing. The MAC covers all its bytes (the private copies of D5), the direction, number and index of the party, fresh nonces of coordinator and party, the number of the request and, in an answer, the hash of its request. Each nonce is a MAC under the link key, in a domain of its own, of time and kernel bytes: no raw coins leave, and the outside source of coins (MOULIN_OUTSIDE) is not read.
- The first frame of a link states the mark, and a coordinator reads parties of its own mark only.
- Requests are taken in order, with no gap in the numbers. A start first ends the process in its slot of the link. The first answer to a request stands, a resent reply keeps its MAC, and each declined call of the program has no bytes.
- With each store the caller keeps a hash chain of all requests for this store, declined ones too (marked by a byte at a fixed place, always there), which begins with the whole frame of the start and the nonce of round 1. The chain lies outside the two arrays, yet is a part of the store for D5 and for clones, as far as findings go. The caller moves it and copies it out with each call (one call for D5), and adds it to the answer, also if the call ends the process or the caller declines.
- One chain for each link, over requests and answers and under the MAC of each answer, serves too, and our caller has this form. Then each later frame names its store by the first 16 bytes of the tag of its start, the caller declines a mismatch, the coordinator strikes all stores of a link that ended, and stores are cloned with the process of the link only. A party whose store is put back or moved alone counts among the $`f`$ for output, pairs and findings, beside D4, D6 and D8 (two starts on one frame share the tag). Its operator tells the operator of the coordinator, who drops all findings. A cheater can clear its name by such a statement.
- A store serves one link. Pings and polls move no chain of a store and carry the empty one. Starts carry the hash of the kind byte and the whole `msg`, polls that of the public part of the stored share, and the caller declines another.

<a id="d12"></a>

### D12. Tables of fingerprints

D12 belongs to disputes that open a pair key, and does not apply to a caller that keeps D5. Its text is in [section 8](#8-callers-that-call-hear).

<a id="d13"></a>

### D13. Caps

- The caller reserves and caps, for each link key (without D11: for the party), links, memory and the rate of all requests, with room for all that [COORDINATOR.md](moulin/COORDINATOR.md) sends. The memory suffices for the packing factor $`\kappa = 1`$, which with our caller is 2.9 GB for each listener.
- Starts that the network hands on late, on links that the coordinator has left, count under the cap until they expire, and can make a party late that missed no deadline.

## 4. Under adaptive corruption

[The adaptive proof](../../proofs/moulin-quorum-adaptive.md) lets the adversary corrupt parties during the play. The rules of section 3 stand, and a party that they count among the $`f`$ is a corrupted one (argued; exceptions below). Wherever this page, THEOREMS.md, SPEC.md or a README counts corrupt parties, machines or cheaters, all corruptions count, past and later, and honest approvals are those of parties that are never corrupted. D10 binds a party until it is corrupted, and all counts of $`f + 1`$ stay.

### Counts over time

- A party that is corrupted counts among the $`f`$ in all earlier sessions and windows too. D6 therefore tolerates at most $`n_\cap - 1 - f`$ parties of a committee that are ever cloned or rolled back (whole stores, between calls, never read, snapshots destroyed; else they are among the $`f`$ by D4 to D7) or started on repeated source bytes, also before any corruption.
- For the theorems with a clock, and with the clock of D6 at all parties, never failed, from the first start on, this is the count of each sliding window. A clone or such a start counts from its taking until it has expired, and a clone also until it is destroyed.
- With our caller, a machine that is resumed, or whose disk or DIR is put back with approvals, application, settings or records, counts among the $`f`$ at each of its parties (D8).
- A later corruption can leave a past session with no good party, fill a past window or make an $`M'`$ signed, years late. $`n_\cap - f`$ clones (at 17 of 25: 9 at $`n_\cap = 17`$, one at $`n_\cap = 9`$) and $`f`$ later corruptions can give the key ([tested](moulin/tests/adaptive) at $`N \le 5`$ only).
- Against quantum queries a late corruption is covered only by a guess of the corrupt sets, in a narrower game, at a factor for their number, which is trivial at large $`N`$ (D7).

### Sizes and the bytes of make

Two rules weigh more under adaptive corruption.

- $`T`$, $`f`$, $`N`$ and $`n_\cap`$ are a function of the order number, fixed before the first `make` of the family, and a naming or description that is given up uses up its number (D2). Without sizes fixed ahead the family is outside all theorems.
- No state of the generator that can be read, later or from an earlier snapshot, gives the 128 bytes of `make` (D1). No game reveals such a state, so each party where this fails counts among the $`f`$ from `make` on, read or not.
- Only `Adaptive.secureS` and `Adaptive.secureTS`, with their restatements, reveal the seed $`d`$ of ML-KEM among these bytes, so that there a party whose bytes are read is a corrupted one. For all other theorems, and for a party that is to count as erased (below), nothing of `make` stays outside the encapsulation key and the secret with its backup and stores. The caller wipes the bytes, the wipe of the stack is proved for whole calls on the binaries only, and the kernel is trusted.

### Duration of a corruption

- A corruption is for life, and counts against $`f`$ also after a resharing. A machine is one corruption for each party that it ever holds, backs up or decides for (D7, D8).
- A machine that can have been corrupted only after its party has erased all copies (D9), with all remains known destroyed and nothing read before, is no corruption of this party (argued). Remains (D7) are the stack after a signal or kill, killed stores, old blocks, buffers and swap of backup tools and the bytes of `make`, and a reboot need not clear memory. One old pair key and $`f`$ corruptions can give the key. The operator of such a machine counts among the $`f`$ in D2 and D9.
- One cheater can put the erasure off, and an early erasure loses the party. Beyond $`N - N_0 - f`$ lost parties, which is 0 at 17 of 25, corruptions can end the key.
- One committee beyond its $`f`$, also an old one or one that got no key, puts the family outside the theorems. Families, with their sizes, are chosen before any `make`.

### Outside the game

- A corruption does not reveal $`d`$ (but in `Adaptive.secureS` and `Adaptive.secureTS`), the generator, registers (compiled code can leave values there that depend on secrets, section 7), link keys or the approvals of the caller.
- Not in the game are descriptions of one number with two keys for a party (D2), a read of one store, stored share or pair key that leaves the party honest (a read of secret parts is a corruption, D7), and a corruption in the middle of `make` (with `Adaptive.secureS`: argued).

### Counts of signatures

`Adaptive.strong` counts requests that are [bound to a message](../../proofs/moulin-quorum-adaptive.md#a-count-of-signatures) by answers in round 1, not approvals or releases.

- A number $`j`$ of requests takes $`j(T - f)`$ answered calls of `begin` at parties that are never corrupted, for the least $`T - f`$ of all committees with $`\mathsf{pk}`$. With our caller one yes serves all repeats of $`M'`$ (D8), so the coordinator sets $`j`$.
- Each bound request excuses any one signature, also if it ends with none, is bound by a late corruption or has long expired.
- $`A`$ is part of the request, so one `begin` at each party (beside calls of `assist`) gives up to $`\lfloor (N - f)/(T - f) \rfloor`$ signatures in a committee. It gives one only if $`2T - N \gt f`$ (parties that are cloned, put back or have lost their record add to this $`f`$) and one committee holds $`\mathsf{pk}`$.
- This is not SUF-CMA, and it implies neither the count of [Navot and Tessaro, 2024](https://eprint.iacr.org/2024/1947), taken at the last round, nor TS-SUF. That $`\tilde{c}`$ was released is not proved, and another context gives another $`M'`$.

## 5. Rules for an honest coordinator

The theorems on output and names cover the coordinator's code for phases and its tests that name parties in batches. They rest on the following rules for the plain C around this code, which is not proved and is tested in part ([ML-DSA-65](moulin/tests/README.md), [ML-DSA-87](../quorum-87/moulin/tests/README.md)). A lapse can name honest parties (all rules but G3) or leave them out as late. A *wave* is one step of the code for a phase, which reads what has come, reports and sends calls. A *position* is the place of a party in the list of a run.

<a id="g1"></a>

**G1.** Each answer goes once, in order, to the phase and position whose call it answers (D11). After an empty answer that the tool made up, or a lost or declined one, nothing more of this link goes to this phase.

<a id="g2"></a>

**G2.** A wave is `r_next`, then `r_call` for each position, and calls leave in order. A phase that is dropped gets no further wave. Entries run whole, one at a time on each store, on stores of their own that start as zeros. Stores, and the bytes for position, kind and deadline, have the lengths of the statements, and most entries test neither. Threads have the stack that the README of `caller/` names, and the limits of links hold all true answers (for `free`: 3,904 bytes, and 5,440 at ML-DSA-87).

<a id="g3"></a>

**G3.** The byte for a deadline is set only when each open call has had its time, was declined, is on a link that is down or has missed a deadline, or only reclaims nonces. In the last case the wait is cut short after COORD_GRACE, and keys on their way, on slower links all of them, count as held (argued). Holders that were not called, declined an approval in time or were cut short are struck from the late ones. Lateness has no consequence in the cases that COORDINATOR.md lists, until a failure ends the cuts. The tool adds the holders that answered after their time (unless they were cut short before) and, at a failure without findings, those that lack an item by earlier lateness. Its deadlines count from sending, with two waits for a queue of `free`, poll and request, so an honest party that needs over two thirds of the wait for each call can be left out as late.

<a id="g4"></a>

**G4.** One phase runs at a time on a batch, with no other calls on its stores. Slow holders are called behind calls of earlier phases, which count as part of the play (argued, and not for clones). A phase number serves one request, else its end closes an older phase.

<a id="g5"></a>

**G5.** The public part of the stored share (the file KEY; the key file holds the share and is never handed out) and the description are true. $`M'`$ is that of the callers (D8) and does not start with the byte 255, else honest holders are late. At ML-DSA-87 it is also not empty, else no phase opens. The values of the batch come from the record that proved code keeps. The public parts $`\mathbf{y}^{\rm pub}`$ of nonces, the count of kits and the $`n_{\mathrm{q}}`$ of polls and waits come from plain C, and a false $`\mathbf{y}^{\rm pub}`$ costs signatures, with no finding. Requests list only items that each called holder has unused, with sets $`U`$ and $`A`$ that pass its tests, else honest holders answer empty and are late.

<a id="g6"></a>

**G6.** Findings and pairs are dropped when a link key changes or an operator tells of a moved store (D11). A pair is formed only on a value that came from its sender, by the events that [section 10 of the specification](../../specs/moulin-quorum.md#10-the-honest-coordinator) lists. A false echo tag in a phase makes no pair, and an empty answer to a reply of a phase is no lateness. A pair rests on the links alone, so a party counts among the $`f`$ for pairs if its link key was read, its store was moved or it computed a false value. The following are the tool's own work, under no theorem: pairs, their covers and the name on more than $`f`$ pairs; the filter on kinds of disputed values; the map from positions to parties; who is left out and who returns; the choice of sets and of the holders that are asked for whole responses; the clearing of cancelled findings or of more than $`f`$ names; and the file COORD_STATE of names, pairs and late parties, which is read back without a test of the names. The operator sets this file, since pairs last across calls of the tool only in it.

<a id="g7"></a>

**G7.** In batches, all replies of a round share the common part and the list of hashes that the record holds, once (task and reply 1 whole). Each reply follows a message of its party, and none but the last is sent twice. A test sees the records of just the replies that left before the answer, and a replay takes `l_tell`, then `l_same` and `l_step` in turn. Positions, cuts and hashes of messages are those of the bytes on the link. Tests run only on answers that came (on opened shares: from all holders), and `handed` and `close` only after a message. Lateness in batches and at polls is the tool's own work, and a short wait or a false reply leaves honest parties out.

## 6. Calls of a binary

This section states, for the binaries in `binary/`, the assumptions A2 to A5 and the rules R1 to R6 of [the proof on binaries](../../proofs/machine-code.md#8-assumed-trusted-and-owed-by-the-caller).

### The processor

- It runs the instructions of the binaries as [the model](../../../000015-processor-model/README.md) does, and unaligned access is allowed.
- The time of instructions depends only on what a step of the model reveals, `pmullw`, `lea` and 64-bit products of 32-bit values included. Vendors promise this only for listed instructions, in the modes DIT on Arm, and DOITM and MXCSR 0x1FBF on Intel, and for `rol` not even there (see [Arranz Olmos et al., 2025](https://eprint.iacr.org/2025/759), section 4.2).
- The binary sets no mode. Before each call our caller sets MXCSR, followed by `lfence`, or DIT where the kernel reports it, followed by `dsb nsh` and `isb` (`caller/system.c`). On Intel's cores, Skylake-SP, Cascade Lake and Sapphire Rapids apart, it also asks the kernel for SSBD, and the operator checks that it is granted and that CPUID names the true core. It does not set DOITM, which is left to the operator.
- Nothing leaks by transient execution, prefetch on data, store elimination, power or faults.
- There is no shadow stack, since a failed commit unwinds one frame. The object file lacks the marking for shadow stacks, so the linker drops it for the whole tool.
- The system is ELF, LP64, System V or AAPCS64, little-endian, with no signed or tagged pointers, and code pages can be read.

### Around a call

- Coins and stores have the lengths of the specification. Strings have at most $`2^{31}`$ bytes, and each part of a store fewer.
- Arrays, workspace, stack, the table `moulin_io` and the binary lie apart, and none changes during a call but by the call.
- The layout (addresses, `ctx`, kept registers) depends on no secret, and all of `Call.Ready` ([Call.lean](../shared/all/lean/Processor/Call.lean)) binds. `ctx` and the registers that a function keeps hold no secret at the call.
- `commit`, `reveal` and `reply` have three addresses, also if compiler or linker fold equal functions. They return or end the process, and take a time that reveals no secret.
- Callbacks read no secret of the call but their arguments, change nothing in the arrays that they are given, and leave no secret in the word `ctx` or the kept registers (on AArch64 also x18 and all of v8 to v15).
- Signals are blocked or end the process, or their frames fit the stack that is wiped, as those of the callbacks do.
- The caller clears the registers that the code cannot name: zmm16 to zmm31, the upper parts of ymm and zmm and the mask registers, or x18, the upper halves of v8 to v15 and SVE state. It clears them after each call, also a cut one, and after copies of secrets, before blocked signals are let in and before it returns or forks. Where the handler of an open signal does not end the tool, the caller then wipes the stack below again.
- A signal that ends the process leaves no dump, and no profiler or tracer samples registers or stack during a call. The memory of a call that is killed is gone.

### Stores and callbacks

- `make` and `asm` (Assemble) get empty stores. Starts get stores of zeros, both parts whole: only byte 0 of `pub` is tested, and on a used store the key can be lost (D4). Later calls get the same arrays unchanged, with `priv` and `coins` empty. The binary tests no bound that the program does not test.
- A call runs whole and alone, and a process whose call was cut is wiped and ended. `pub` is read between calls only, and the store is never copied.
- `commit` reads nothing and returns 1, and no theorem covers another value. Pointers given to callbacks hold until these return. Callbacks call no entry, and leave DIT and all bits of MXCSR as they are.
- `sec` is zero in the states 5 and 6 (byte 0 of `pub`), and the caller wipes a process that it drops.
- The binary also holds fifteen entries that wipe the store. They have no global symbol, and no instruction of the binary leads to them.
- The caller sizes stores with compiled code. It hashes secrets and key files with the entries of its proved tests. For these the rules on layout, callbacks, registers and whole calls hold too; their public store is the sheet, which the caller writes between calls.
- Most entries of the coordinator test neither the lengths of their stores nor those of the bytes that name position, kind or deadline. They must get the lengths of the statements in lean/Coordinator (G2). The premises on time, on secrets in registers and on wipes are not needed for them.

### Linking

- `binary/Makefile` links tools and binaries for the processor at hand. It is run into an empty OUT, since the build keeps objects that another tree left there.
- linked.py (D1) does not cover which address a call in the tool goes to (`moulin` tests its table of entries at start), the loader, or compiled entries in the tool (`binary/check/run.py` tests for these, on its own build only).
- Tests run in a second copy of the folder, since they leave files that D1 bans.

## 7. Limits that bear on operation

### Model

- Committees and their sizes are fixed before the keys. Corrupt sets are fixed too in the static theorems and in those on the coordinator. The adaptive theorems let them grow during the play (classical queries; else by a guess). A party that is corrupted or read later counts among the $`f`$ in all past sessions and windows (D7), and none recovers.
- The name of a sharing binds order number, $`T`$, $`f`$, $`N`$, $`n_\cap`$ and the keys of its holders (by reading; the game hands out true descriptions). It does not bind the old description of a resharing, and a false description that is given to all deceived parties passes, so D2 stays.
- Operators, owner and use are in no game, and the description has no field for them. Our caller binds the naming to secret, words and reports, not to key files (`CCode.decides` states the tests; the rest is tested). Its hash is signed in the test, which under a $`\mathsf{pk}`$ taken by D2 needs $`N_0 - f`$ honest parties with this naming (argued; fewer with clones).
- True namings, namesakes, groups and orders rest on people, and we know no rule for them that holds. An owner that cheats can pass a key of its own, and a naming once chosen stays true. The fixed fields never change (16 sizes at most), so those whom they let order or choose can end or take the key. One operator out of reach stops a key run, and a try that seemed to have failed can leave a second $`\mathsf{pk}`$ under the same fixed fields.
- The theorems tolerate clones of processes. With our caller a machine that is resumed or put back whole also brings back its approvals, and none is tolerated beyond the $`f`$ (D8).
- The game counts a replayed `begin` as an approval. Each party beyond the $`f`$ that such a machine holds or decides for lowers the $`T - f`$ true approvals by one, over the life of $`\mathsf{pk}`$ and also with the clock: at 17 of 25 with 8 corrupt and 8 restored parties one true approval signs, and with 9 none is needed. A replayed approval of a key run can lie outside the game.
- Such parties can also be lost, retired ones come back, and a test (D9) then shows one report less for each.
- Without a clock, clones and repeated coins on one batch add up over its life. The clock must lie outside each snapshot (D6).
- A session with no good party ends the claim for all keys of the family. With the clock it takes a window beyond the bound too, which on paper such a session brings, up to a guessed nonce. One family for each key limits this, with committees that share no `make` and no resharing with it run by the adversary (argued).
- A refused call (other than a call of `phase`) that is followed by an answered one can still fork two clones. So can one reply that is taken with other slots for tags, another choice of whole responses or another bit, as when an honest coordinator serves a restored snapshot again.
- The least $`T - f`$ and the least $`n_\cap - f`$ of all committees that ever hold $`\mathsf{pk}`$ count, since the coordinator picks $`m`$, old stored shares load, batches and `assist` need no consent, and users see the sizes in the fixed fields, not which were used.
- At $`n_\cap \lt N_0`$ fewer clones than in [chained Moulin](../chained-65) can give the key: one at $`n_\cap = f + 1`$, if $`N \ge 2N_0 - n_\cap`$. The same holds at each overlap against a committee that signs there with all of a large set of holders: at $`m = 25`$, $`f = 8`$ and $`n_\cap = 17`$ it takes 9 clones here and 17 there. Keys may not be moved between this program and chained Moulin (D1).
- Repeated coins are tolerated in runs within the bound of D6 (none at $`n_\cap = f + 1`$), and never in `make`.

### Wipes

- Pair values and the one-time keys of a phase are as secret as the share, for ever but for the keys that open, since all encrypted responses are public.
- The wipes are hygiene and give no forward secrecy. Run keys, one-time keys and key polynomials of phases and the dither of the rounding follow again from secret, stored share or store with the transcript. The dither is thus no more secret than the stored share while transcripts are kept, and the bound of the signing layer needs it hidden. No game on secrecy reads a store of a party that stays honest.
- The wipe of a batch that failed in silence is in no statement. The wipes of the late coin, the kits, $`u`$ and the first part of $`\mathbf{y}`$ of spent nonces, and the wipe after a false key in `free`, are in `Out.wipes` only (program text, single calls).
- The following stay in the store: $`u`$ and $`\mathbf{y}`$ of nonces whose phase gets no end; kits that a short list leaves idle; the seal keys of round 1 of phases; the pair keys to parties that are not holders; the share of $`\mathbf{s}`$ modulo $`P`$ after the key is loaded; and seeds, run keys and scratch space until the reply to the echo *committed*. A batch with no item left keeps share and pair keys until it is dropped or expires.

### Committees

- Old committees can still sign, and each committee must stay within $`f`$ for the life of the key, that is while anyone holds $`\mathsf{pk}`$ or can take it by D2. A committee toward which a resharing was approved holds the key, reported or not, and must stay within $`f'`$.
- These bounds cover operators too, for as long as users, new parties or parties under D9 may hear them, also once parties are erased, a description is given up, no key was made or the key has ended.

### Silence

- Only phases tolerate silence. A batch or key run needs all its parties and a deadline, and each failure costs the run.
- Parties that stop can end a key. Batches and resharings need $`N_0`$ parties, and a resharing also all new ones, so that one false party in each new description stops it. Only $`N - f \ge N_0`$ tolerates $`f`$ parties that stop or are lost (17 of 25 with $`f = 8`$ has no margin), and below it the consent of D9 can lose the key.
- A batch among $`N_0`$ holders (at $`n_\cap = N_0`$ also $`N_0 + 1`$) has $`n_{\mathrm{q}} = m`$ and tolerates no silence.
- $`m - n_{\mathrm{q}}`$ can be below $`f`$ (4 against 8 at 17 of 25). Then $`m - n_{\mathrm{q}} + 1`$ cheaters that fall silent stop all phases of a batch, unnamed, and its nonces are lost. Silent approvers are tolerated for certain only if $`A`$ holds $`T + m - n_{\mathrm{q}}`$ parties.
- Reclaimed nonces lie only at holders that took `free`, so silent sets that change leave fresh items only, unless the late holders catch up. A process that ends (cut link, restart, false key) counts against $`m - n_{\mathrm{q}}`$ for the rest of the batch.
- Cheaters in the rounds of key runs are never named.
- Three rounds need all of $`U`$ and $`f + 1`$ whole responses. Unseal, a check of terms, a repeated reply and `free` with bit 1 add one round each, and the poll is not counted.
- A request that more than $`m - n_{\mathrm{q}}`$ holders take spends its items, whether a quorum answers it or not, so `assist` alone can use up a batch.

### Retiring

- Parties of a key generation that left stored shares and never passed have no rule to erase. Neither have older parties with such a share beside a live key, or parties that hear too few operators.
- No game here erases or loses a secret or stored share, or cuts a call between its message and the write of its file, so D9 does not follow from `secure` and `sure`. It is argued, on further premises: a call cut there reveals nothing (D3 to D5), and files that operators say they hold stay whole. Test and erasure adapt rules 2 and 3 in [section 11 of majority Moulin's specification](../../specs/moulin-majority.md#11-resharing), and bind in their place.
- Stores that are not zero at a start are in no game (D4). The program tests byte 0 of the public part only (`refuses`).
- Keys that no key generation has reported at an honest party are outside the theorems, also if a resharing reports them.

### Faults

- One flipped bit in a store can reveal a share, and one in a value that a test value $`v_g`$ or a verdict $`b_j`$ reads can open accept keys that should stay shut, at all holders (D10). Failed replies, unseal and checks of terms can be repeated without end, so only the cap of D13 slows attacks by faults or timing.
- One leaked pair key of two honest parties, with the $`f`$ corrupt ones, opens all one-time keys of both, recorded ones too, and so both responses on a nonce, their shares and the signing key.

### Function and findings

- `secure`, `heard`, `aligned`, `locked`, `parted`, `Out.tables`, `Out.finishes`, `Out.finds`, `Out.copied`, `Out.judges`, `Out.settles` and the other games alone hold for parties that refuse all calls. Function is in `refines`, `Out.takes` and the theorems on honest runs, with them in the theorems on the coordinator (conditional, as stated), and in the tests. The rate at which phases sign is measured only.
- The tests that the code makes twice against faults stand in no statement.
- That a phase has its outcome with false holders ($`n_{\mathrm{q}}`$ responsive ones, $`T`$ in $`A`$) and that the coordinator's entries name no honest party is proved on ideal links, for an honest coordinator with the true stored share and description whose tool keeps G1 to G7, while every session has a good party, and with clones only in phases and on their chain. The step from D8 and D11 to these links and the name on more than $`f`$ pairs (plain C) are not proved.
- The number of failed runs is bounded for an abstract rule only (`Count.counts`), whose premises leave pairs out, so no count holds for our coordinator.
- Findings convince the coordinator only. A false coordinator prints any name, so parties act on none. Operators who replace parties on its word let it choose who stays, so that D2 must count all machines that were tried. An honest coordinator can leave honest parties out as late.
- A false tag or term gives a pair at most, and a name only after pairs with more than $`f`$ others. Silence, refusal and rollback prove nothing, and naming by decoding needs $`2f + 1`$ true entries.
- Cheaters can spoil a batch for each pair and, after each new pair, again for each of up to $`2^f`$ covers, unnamed, so a call of our coordinator can end unsigned. Without the file COORD_STATE two cheaters among seven can use up the tries of each call. It stops if it finds no cover that leaves $`N_0`$ parties. From $`f = 18`$ its search misses covers, and it holds 4,096 pairs at most.
- A phase that the coordinator ends early spends up to three nonces, and a false key in `free` ends the process of a holder with all its nonces.
- The verdicts $`b_j`$ up to the first accepted place are opened.

### Other programs

- SHAKE256 also serves as the oracle for late shifts and for the streams under one-time keys, on inputs of 52 bytes that no internal function of FIPS 204 uses, and for the hash of a description (first byte 255; 3,565 bytes or more, and 4,717 at ML-DSA-87). On 48 bytes (64 at ML-DSA-87) it is SampleInBall, and no other call in an entry of a party has this length (by reading). Caller and coordinator can hash frames of this length, and at ML-DSA-87 empty texts, outside the games on forgery.
- The entries take an empty $`M'`$ at ML-DSA-65 and refuse it at ML-DSA-87. The caller forms none.
- The caller's hashes and MACs are proved to compute SHA3-512, SHAKE256 and HMAC (`CCode.decides`); no theorem bounds the chance of a collision or a forged tag. No theorem covers those of the coordinator (`caller/hash.h`, `caller/coord_link.h`) or its own text of Keccak (`caller/coord_math.h`). SHA3-512 is also the function G of ML-KEM, and SHAKE256 and cSHAKE256, which they compute on public data, are oracles of the games.
- Tasks and draws have kind bytes of their own: 56 to 58 and 56, 58, 59 (at ML-DSA-87, 52 to 54 and 52, 54, 55). Each parameter set has its own customization string, and chained-65 shares that of this folder.
- Heads of descriptions and stored shares have 12 bytes, with $`192 + f`$ in place of $`f`$. Parties (`refuses`) and the coordinator test this byte, and parties of chained-65 refuse such heads (`tests/foreign.py`). The two parameter sets have the same heads and other lengths. Other printed code for the same protocol and parameter set is not told apart by them. No theorem covers two programs.
- Public keys, approvals of $`M'`$ and the proved program carry no mark, and keys from `make` have one form in all programs with the same parameter set of ML-KEM (768; 1024 at ML-DSA-87). Nothing but the caller (its test of the mark is proved, its guards at the start are tested), with D1 and D2, holds a party to one printed C, against slips, and only the operator (D1) holds it to one binary. Before a key run, only the words of D2 show the parties that a committee mixes builds.
- A start on keys of another program at parties not counted among the $`f`$, also if it is stopped or on one side only, can put both families outside the theorems. So can equal coins in two calls of `make`.
- Any change of the prime, of a field, a length, of circuits, of the selection of challenges, a cap, the window, the quorum, a key polynomial or a key needs new kind bytes and a new mark, and so new parties and a new $`\mathsf{pk}`$. Two builds that differ only in the length of the zero bytes before a response open a share on repeated coins. The program in `ref/` never serves a party.

### Layer and code

- The audit of the rounding binds little. Large errors in 1, 4 or 8 rounding pairs pass with chance 0.80, 0.39 or 0.14 on fresh salts ($`\binom{40 - k}{8}/\binom{40}{8}`$ for $`k`$ false pairs, as 8 of 40 are audited), and small errors pass. Parties test no row, so a false coordinator need not audit, and it can pick the audited pairs by trying salts. This spoils signatures, not secrecy.
- The count $`n`$ of the theorems is of moves. It includes refused calls, unseal and checks of terms, which need no approval, so the coordinator sets $`n`$ up to the cap of D13. The proofs charge each move as a batch, and no code counts batches.
- That values opened in batches and phases are true is not restated as an end theorem. `Out.finishes` states the outcome that an honest coordinator reports.
- The binaries wipe their own stack, workspace and free registers. The wipe of the stack in the printed code is tested for all entries but `asm`, for gcc -O2, clang -O2 and rustc at level 2 with the flags of D10 only, on the inputs that the tests' READMEs name. In chained-65 and chained-44, gcc -O3 -march=x86-64-v3 reaches beyond the wipe in `step`. The compiled `step` needs about 2.4 MB of stack (3.1 MB at ML-DSA-87).
- Compiled entries can leave values that depend on secrets in registers, and do so after most calls in the tests. The caller clears the vector registers, not the general ones.
- Compilers can break D10. At ML-DSA-87 on x86-64, rustc 1.99 (nightly, level 2) branches on the carry of a sum of shares in key generation (`j_keyTrip`; [details](../quorum-87/README.md#compiled-rust), and see [Pornin, 2025](https://eprint.iacr.org/2025/435), section 2). With the second flag of D10 the tests find no such branch at level 2. At ML-DSA-65 they find none with the flag or without it.
- Of the coordinator only the parts that THEOREMS.md lists under output and names are proved. It can stop any run, and limits on time and memory are outside the proofs.
- A zero source (a random value whose opened square gives a bit) ends a batch, about one in 15,000 (11,000 at ML-DSA-87; [computed](../../code/calc/moulin/lighter-layer.py)). About one key generation in a hundred fails the key test, a rate of this layer that is not measured on this program. At $`N = 128`$ the conversion of the key wraps in 4 of $`10^4`$ key generations (6 at ML-DSA-87; [estimated](../../code/calc/moulin/quorum-sizes.py) under a normal law).

### Output and names

- No phase is promised a signature: the outcome is that of the tests on the stored values. Distribution and support of nonces, noise and masks are not restated (`Hon.honest_batch` has the support, and the proof of `secure` the distribution), nor is the tie of $`\mathbf{w}`$ and $`\mathbf{y}_1`$ to the nonce. Nothing bounds how often the tests hold with cheaters, whose false roundings often pass the audit (above) and spoil nonces without a finding.
- The outcome is claimed with up to $`m - n_{\mathrm{q}}`$ holders that are corrupt ($`f`$ at most) or not responsive, if $`T`$ responsive ones are in $`A`$. That is 4 at 17 of 25 with $`n_\cap = 17`$, and corrupt holders count even if they answer truly.
- The tool strikes holders in $`A`$ that decline in time (G3), so a failure by them need not leave a finding. With $`2f`$ or fewer responsive holders (also by a cut or a refusal) a failure need not leave a finding, so that a liar can take the reclaimed nonces of each batch, unnamed. One ready store with another transcript hash ends the claims under the premise `Agreed`.
- Batches and key runs need all their parties, and the coordinator's rounds and arithmetic for them are plain C. It is not proved that a batch leaves ready stores when a party is corrupt, so that the premises are met on code. This is tested at 5 and 7 parties only, on printed C and binaries and without the tool (`tests/beside.py`). The count over batches and the schedule of COORDINATOR.md have no theorem.
- Also for the coordinator as a function in Lean, a batch can fail with lateness only, by silence (also at `close`, where one late party stops all replays and a shut disclosure stops its own). It can fail with no finding, by a false entry in round 19 with $`2f`$ or fewer honest holders, the audit, rare events that cheaters can steer, or too few valid kits.
- Names are sound on G1 to G7 (in batches for one line of calls, not for clones), and complete only as `Out.brands` and `Out.lines` say. Tags of zeros name nobody. An empty answer to a reply of a phase is no lateness, nor is silence in a phase that reclaims no nonce, which ends without a deadline. Rounds of key runs name nobody.
- On code no name is promised for a shut seal, a false disclosure, false opened shares, a false message 18 or 20, or a false message before the failing round. Opened shares name only with $`2f + 1`$ true entries in a cell of nine bytes (at ML-DSA-87 the last cell overlaps the one before), and never at $`m = 2f + 1`$. An answer above the limit of the link is lost, not named.
- One name comes from plain C: a party in pairs with more than $`f`$ others. It rests on `Count.pairs_name` and on the premise that each pair holds a corrupt party. `Out.pairs` states this premise for claims on view tags and terms in one phase, on ideal links, and for pairs from batches it is argued from D11. Names of earlier calls are read back from a file without a test (G6).
- Waves are counted, not time. Answers just inside the deadlines cost nothing, and only the tool sets deadlines.
- Outside these theorems are phases side by side, calls owed from before a phase, stores that the caller has ended (silent holders), the slots of a link, a restart of the coordinator, MACs, hashes and keys of links (no term in the bound), faults in the coordinator, quantum queries, adaptive corruption and other programs.

### Not covered

- Our coordinator has a part of the rules of COORDINATOR.md only, as its README says. Output is claimed only where $`n_{\mathrm{q}}`$ responsive holders are among those that it calls and awaits, on G1 to G7.
- There are no names in key runs, no findings for outsiders, no count of batches by run and no batches of fewer than 32 nonces. There are no signed records of a sharing (the key files of majority Moulin's specification), and the test of D9 stands in their place.

## 8. Callers that call hear

[Section 8 of the specification](../../specs/moulin-quorum.md#8-option-a-dispute-on-a-tag) describes an option under which a dispute on a tag opens the pair key. The entry `hear` stays in the binary of a party and the entries `h_open`, `h_take`, `h_next` and `h_call` in that of the coordinator, with their theorems (`heard`, `Out.judges`, `Out.settles`, `Out.tables`) and tests of the library. The tools here do not call them. The forgery bounds hold with these calls allowed, and so also without them. A caller and coordinator that take the option keep sections 3 to 7 with the following changes. The calls *row*, *accuse*, *witness*, *show* and *held*, claims, notes and fingerprints are those of the specification.

### Changes to D1 to D11

- D1, D2: such a caller is another build, with a mark of its own, new parties and a new $`\mathsf{pk}`$, and the naming fixes the option for the whole family. The closing hashes of tables cover the mark.
- D3, D5 to D7, D9 and D10 cover `hear` and the requests on tables.
- D3: `hear` gets both parts of the stored share from the tested file, which is tested before each call, and never from a request. It reads $`f`$ and $`N`$ there, and a lower $`f`$ or a higher $`N`$ opens pair keys.
- D4, section 6: `hear` gets two empty arrays as its store, the public part of the stored share as `msg` and the secret part as `priv`.
- D5: each call of `hear` runs on its own copy of the stored share and of `inp`, and no byte leaves before the log below is written.
- D7: a key that *show* replies is public, and all other pair keys are as secret as the share.
- D9: a party approves the test only once it keeps a table (D12), so that a missing row fails a key run, and has backed up the table with its other files.
- D11: requests and answers of `hear` carry the MAC too. `hear` has a link of its own. It and the requests on tables move no chain of a store, carry the empty one, and carry the hash of the public part of the stored share. Without D11 anyone who reaches a party can call `hear`.
- Findings need D12 beside D11, and so does the test of D9. The counts of D12 are argued and, like those of D11, are left aside where D6, D8 and the test of D9 count parties among the $`f`$. Tables have no theorem for a late corruption, and a corruption does not reveal them.

### The table (D12)

- The caller keeps a table, the replies to *row* of all parties: the first one for each name, for good. It keeps one only if it has all $`N`$ rows, row $`\ell`$ at place $`\ell`$, the own row equals the reply of *row*, *held* with $`i = \ell`$ passes for each other row $`\ell`$ (the caller forms the digest from $`\ell`$ and the row), and both ends of each pair agree.
- It hands the table to coordinators under D11. D3 and D4 cover it, with the name inside and a closing hash. A miss on this file by the operator's own slip or by damage counts by the next rule only.
- A table comes only from these tests at this party, or from the copy of such a table in the own backup. This file alone is not put back in the sense of D6, and a damaged one with no copy is removed.
- A party with another table counts among the $`f`$ for findings. It removes the table, from backups too, approves no test (D9) on it (one that it gave fails the rule on the test), and tells the operators of its coordinators, who drop the table and the list of late parties. Names do not rest on tables. Where all findings are dropped together, as at a new link key, a cheater can clear its name by such a statement.

### The log (with D13)

- Each *show* that gives a key, and no other, is logged as (number, name, $`i`$), once for each such triple (which stops no later *show*), after the call returns and before the key leaves. D3 and D4 cover the log. A party that has begun to erase answers no call of `hear`.
- A party whose claim opened a key at an honest party (honest at the time of the *show*) is among the $`f`$ of its committee for the life of the key. Operators count it on logs heard in person from $`f + 1`$ other parties of its own description that still hold their share. The own log shows that $`i`$ or the own party is corrupt. The operator of an erased party on a corrupted machine (section 4) counts among the $`f`$ here too.
- An operator whose log holds $`f + 1`$ indices of one number, or one that is known to be honest, tells the users. They cannot test a log, and decide whether to drop $`\mathsf{pk}`$ as in D6.

### The coordinator

- G1 and G2 hold for each dispute and row as for a phase, with `h_next` and `h_call`. The store of a dispute that waits is made again by the same calls. Calls of *witness* wait until the dispute may run, and a row that only serves an entry of the table gets no further wave.
- G6: claims get name, indices and fingerprint (from $`f + 1`$ tables, or from equal rows of both ends) and are heard once each, on the schedule of COORDINATOR.md. Claims in batches, the merge of tables, pairs and exclusions on unequal or missing rows, the number of values that may stay without a claim, and calls for *held* are the tool's own work. Findings are also dropped as D12 asks.
- G7: lateness at tables is the tool's own work.
- The code for disputes tests of the head only that the byte for $`f`$ is 192 or more, that $`N \le 128`$ and that the indices are in range. The tool makes the full test before it opens a dispute.

### Limits under the option

- One fault in *accuse* or *show*, or in *witness* in the presence of $`f`$ cheaters, can open the pair key of two honest parties. Some values are formed twice as a matter of hygiene. Once the $`f`$ corrupt parties have this key, they can recover the signing key and, by way of disputes, all pair keys. Calls of `hear` are not subject to approval, can be repeated any number of times and count in $`n`$.
- `hear` does not read the kind byte of a task or draw. The first byte of a claim is 5, and a change in the form of a claim, in its kinds or in the disputed value must come with a new first byte ([SPEC.md](moulin/SPEC.md), on disputes), a new head and a new mark. Two parties that compute the value in different ways open the pair key they share.
- A dispute names a false accuser but never the sender of a false tag or term, and such a sender is left out as late. Completeness of the names goes no further than what `Out.judges` states.
- A false claim can end with no one named and the honest accused left out as late, unless $`2f + 1`$ honest parties answer in time. That condition is never guaranteed at $`N \le 3f`$, and for 25 parties with $`f = 8`$ it fails as soon as one party is late. A dispute can leave out a responsive party when at most $`2f`$ parties are responsive.
- The table demands all $`N`$ parties again after the report. If one party withholds or falsifies its row, or is lost at that stage, the test of D9 cannot pass, and turning to another set does not help.
- Until the table is full, pairs are formed from rows that differ (`Out.tables`, `Count.pairs_name`). Pairs can cost up to $`2^f - 1`$ batches while fewer than $`f + 1`$ tables answer.
- The step from D12 to the ideal links has no proof, and the join of claims from batches, or from phases with clones, to disputes is argued.
