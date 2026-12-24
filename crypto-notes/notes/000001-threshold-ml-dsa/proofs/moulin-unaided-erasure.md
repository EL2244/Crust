# Unaided Moulin: what the steps on old shares keep and remove

The file contains a proof that in the resharing of Unaided Moulin ([section 9 of the specification](../specs/moulin-unaided.md#9-resharing)), steps 1 to 5 on old shares lose no key and remove the old secrets, except at the places that [section 3](#3-the-proof) names at its end. It also adds four rules under which a key can move again. Its starting point is [the frame on hosts](erasure-hosts.md).

In a handover of the key from one committee to a new one, each old machine keeps its share until the move is safe, then erases it. Meanwhile, machines can crash, lose power or read back damaged bytes. The proof draws on three of the specification's rules for stored parts:

- **S0:** each write or erasure is durable before the following one.
- **S1:** damaged parts are checked and refused.
- **S2:** a key file is written alongside the held one and never overwrites it.

The frame on hosts supplies the model: corruption is adaptive, and key generation without a dealer produces the key. Queries are classical, and queries in superposition fall under a quantum form. The bound, $`\varepsilon_W`$, is the adaptive forgery bound for Unaided Moulin with two small terms added. The claims about the shares that signing needs and about moving the key again are bounded by $`\varepsilon_W'`$, which has two terms more (Table 2). Where a model, fact or theorem is cited with no other name, it is the frame's.

Without K1, K2 and K4, the specification can still leave a key that never moves again. [Section 4](#4-moving-the-key-again) has four schedules that freeze a key. It also has four rules, K1 to K4, that govern what applications keep and when they pass files on, and once they hold the key moves again. [Section 5](#5-a-search) has the outcome of searching all schedules of small groups. The search turns up the attacks that S1 and S2 bar and the four schedules that freeze a key, and it checks that each named rule bars the case it answers.

*Words.* The *host* is the machine or program, with its store and all processes on that store, that runs a party.

## 1. The text in the terms of the frame

A host is a machine, an operator is its application, $`f = T - 1`$ and $`T^+ = T`$. The disk of a place holds its *keys* (the ML-KEM key, $`\mathsf{hk}_i`$ and their seeds), the *flag* on their use, the *entry* (hash and order number of the committee), the *key hash* (of $`\rho`$ and $`\mathbf{t}`$), and shares and marks by name. Entry and key hash are the note of the frame. A place is *joined* if its keys were drawn for a resharing. The kit of a share is the stored share with its name in the list, the ML-KEM key and $`\mathsf{hk}_i`$ or their seed, the entry, and at a joined place the key hash. The step is step 3 and the give-up is the clearing of section 1, in the numbers of the specification.

| Act | Tests | Writes or removes, in this order |
|-|-|-|
| draw | none | keys and flag of a new place |
| C1, with the start of a session | own key in the list; entry and, if joined, key hash fit the task; the flag, where a share is to come; no held file of the key is above a committee of the task; in a key generation no share stands | where they are absent: the key hash, if joined, then the entry |
| store | keys on disk; no held file of the key is above the place; joined: no share of another key; else no share stands | in a key generation the key hash; the name with its space; the share |
| mark | all tags of the last echo | the mark, with its tag under $`\mathsf{hk}_i`$ |
| step 3 | the file is valid; no held file of its key is higher | the file, in place of the held one; then, at each place of this key with lower order, sessions, batches and consents end, and keys, then under each name the mark and the share, then key hash and entry go |
| clearing | no share stands | sessions end; seeds, then keys go |

**Table 1.** All acts that write or remove a part. Section 1 makes C1, store, step 3 and clearing atomic over the sessions of a machine.

Section 1 bears one reading. (R1) Steps of sessions are acts too, and a session (online, a request) that an act ends, or in which a load or a test at the store fails, erases its memory and sends nothing more.

| | Duty of an application | Source | Read by |
|-|-|-|-|
| O1 | keys are fresh for each committee, and each listed key is confirmed by its holder on the committee's hash | section 1 | (E1), (E3) |
| O2 | consents, told values and files come to the machine directly, so from the application alone, also after a read; the memory of batches stays off the disk | sections 1 and 9 | (E4), F0 |
| O3 | a new party is told a move only after its application has seen a file under the told key on the old committee | section 9, the test of a key file | F8, section 4 |

Since the adversary chooses everything else, claims (a) to (c) below use neither the agreement on numbers in step 5 nor a wait before a file is handed on. The duties on words, copies and the source in section 9 give the premises of the frame.

**Lemma E.**<sup>proof</sup> Let machines and applications keep sections 1 to 10 under R1 with [the duties (a) to (c) of section 9](../specs/moulin-unaided.md#duties-under-mobile-corruption), in this count of lives and exposures, and let the link key of a place count among its keys. Then (E1) to (E4), O1 and O2 hold, except with chance $`\varepsilon_x`$, which claims (a) to (c) of section 2 and the mobile part of [Theorem 4.1 on second committees](second-committees.md#4-unaided-moulin) add. It sums a forgery under the key of an application before its corruption, a forgery under the link key of a place before its machine is read or controlled in the life of this place, the distance in (c), a start value that equals an earlier one or one that an earlier word names, a collision of the hashes that words name, and a key of the adversary under the hash of a drawn key that an application compares by hand. With $`n_a`$ applications and $`n_p`$ places the two forgeries cost $`n_a`$ and $`n_p`$ times the advantage against one key, since the forger guesses the key, and the distance in (c) counts once for each call. The specification names no scheme for these keys, and the quantum form needs one that stands against a quantum forger. With $`\mathsf{Hash}`$ in the words their collisions lie in $`\mathsf{CR}`$. A clean machine draws its key, so for the key the hash by hand needs no more than a second preimage: on a random oracle cut to 32 bytes this costs $`n_pQ_h2^{-256}`$, which is $`2^{-47}`$ at $`2^{29}`$ places ($`2^{22}`$ committees of 128) and $`2^{180}`$ calls,<sup>[computed](../code/calc/terms/moulin_unaided.py)</sup> or about $`4n_pDQ2^{-256}`$ for $`Q`$ quantum queries in $`D`$ layers. A later word that is compared by hand and holds a value of the adversary's choice needs a hash with no collision, which 32 bytes give only below about $`2^{128}`$ calls. For $`n_s`$ starts and $`n_w`$ words the start values cost at most $`n_s(n_s + n_w)2^{-256}`$.

*Proof.* (E1). Each secret of a place comes from bytes that are drawn for it, or from $`\mathsf{PRF}`$ and $`G`$ on such bytes (sections 1 and 3). By (c) these are fresh given each earlier state of the machine and each other call of the source. So two places share public records, the public key of the application, matrices that $`G`$ gives and the pair keys of sessions that list both. (E2). By F6 the step ends all sessions and erases keys, seeds, marks and shares, in memory and on disk. By (b) nothing else depends on them, and by (c) the state of the source is independent of all bytes that were drawn for the place, so it is fresh coins. (E3) and O1. A confirmation of a line is a word of the kind *confirm* under the key of the application named for it, which each reader holds and no read shows. This application took the ML-KEM key by hand, where a clean machine shows the drawn one or its hash, or on the link of this place. A forger puts its challenge at this link key and gives up at a read or control in the life of the place. Earlier states do not depend on the key by (c), and later ones by (E2), so the forger plays these reads. No link key or hash is taken twice. So the listed key is the drawn one, or the place was exposed before. Keys are fresh by section 1 and (c). (E4) and O2. A clean machine holds the true public key of its application and takes kinds that are given to machines alone. Name and start value, which no earlier state foretells by (c), bind a word to this machine and this start, the hash to its place or file, and the count lets it pass once, in the order given. A word that is held back comes at a time that the adversary picks, or never, as in the frame. The link key is one more of the keys of Table 1, which no act but the words of the place reads, and it is no part of the kit. So F0 to F8 stand. $`\square`$

The crate has no transport and no disk, so these duties lie with its caller.

Each rule on stored parts is in the specification: section 1 states S0, section 1 and step 3 state S1, and step 3 states S2.

| | Rule | Without it |
|-|-|-|
| S0 | Each write and erasure of Table 1 is durable before the next one and before anything leaves. One that reports a failure stops the machine until a start. After a start, and after an erasure that failed, a part or its absence serves only once it is flushed, and a flush that fails is a load that fails. Where an erasure fails at a start, or again on a later file, step 3 leaves the rest of this place and goes on. A draw replaces no keys. | Let keys, entry and share alone be durable. The key hash loads after a restart of the process, serves a session and vanishes at a power cut. No file then finds the keys, which open recorded points. |
| S1 | Keys, flag, entry and key hash carry a check, and the last three are written whole or not at all. The key hash is $`\mathsf{Hash}`$ under a label of its own. A name with no whole share is a damaged share. The name of a share is in the list, with all space that share and mark will take, before the first secret byte and until this space is cleared. It enters and leaves whole or not at all, and until it is durably gone the space serves no other part, also while the list fails. C1 and the store refuse where a part of the place that they test fails, and a list of shares that fails counts as a share that stands. At a joined place a share that fails counts as one of the key in the key hash. Step 3 ends sessions by the key and order in their memory. On disk it passes over a place whose key or order loads neither from a share nor from key hash and entry, or whose list of shares fails, reports it, and goes on. | Key hash and share of a joined place fail at one C1, on a task for a key $`Y`$ of the adversary. The machine notes $`Y`$, the share fails once more, and a higher file of $`Y`$ erases it. Or entry and share fail at a start, the missing order reads as lower, and the own file erases the share. At $`N - T + 1`$ machines the key is lost with no lasting fault. |
| S2 | A file is written whole or not at all, under a name that holds key and order, beside the held one, which then goes, and only if it is higher or the held one fails and is not. Where its removal fails, the machine goes on. C1 and the store compare with this name, so a file that fails still bars lower committees, and it erases nothing. A name or list of files that fails bars C1 and the store for all keys. | The machine has erased on a file of order 2, whose load fails at C1 and at the store of a told target of order 1, or whose second write a crash cuts. Holders that lack this file deal to it. No key is lost, and a lower share stays. |

A part that fails stops its own place under S1, and a clearing ends this place if no share stands. Names of files that fail for good stop the whole machine, which Theorem 2 does not count and (U) excludes.

## 2. The theorem

Take the standard key set, four online rounds, with or without late approval, and a key $`X`$ that an unexposed place stored in a key generation on a fit list. *True* is read as in [Theorem 2 on key files](adaptive-moulin-unaided.md#7-key-files-are-whole), for the shares $`\mathsf{sh}`$, which keep the key since a resharing reads these alone. Let $`\varepsilon_W`$ be the bound there for claims (i) to (iii), under the counts of [Theorem 4.1 on second committees](second-committees.md#4-unaided-moulin) and with the calls of Lemma 1. It is the bound on forgery with $`\Sigma_2^\circ`$ raised by $`Q_c\mathsf{n}P^{-6} + Q_h2^{-505}`$. Here $`\mathsf{n}`$ is the largest $`\binom{N}{g}`$ at $`g = \min(N - T, T - 1)`$ over the shapes that the game allows. Let $`\varepsilon_W'`$ be the same with $`Q_c\mathsf{n}2^{-167.9} + Q_h2^{-526}`$ more, for claim (iv). [The quantum form](adaptive-quantum-moulin-unaided.md#2-the-theorems) gives both for queries in superposition.

**Theorem.**<sup>proof</sup> Let machines follow sections 1 to 10 under R1, and take (E1) to (E4), (B), O1 and O2. All parts read S0 and S1, and (b) alone reads S2.

- (a) *No loss.* Except with chance $`\varepsilon_W`$, parts (a) and (b) of Theorem 2 hold at all times, and the sound places of a marked name hold one CRS seed. Under (A), and except with chance $`\varepsilon_W'`$, their shares $`\mathsf{sq}`$, which signing needs, are true as well.
- (b) *What is gone.* With O3, Theorem 3 holds, place by place, where a list of shares that fails counts as a share that stands and does not load, except with chance $`\varepsilon_W`$.
- (c) *Secrecy.* Corollaries 4 and 5 hold, for the adaptive bounds on forgery of Theorem 4.1.

But for the form of the key hash, S0 to S2 add nothing that the proof reads on a store where each write and erasure that no crash cuts succeeds and is durable at once, drawn keys are written before they are shown, no draw replaces a key, no part but a share is ever cut, changed or failing, and a share whose write was cut stands.

| $`T`$ of $`N`$ | $`g`$ | $`Q_c\mathsf{n}P^{-6}`$ | $`Q_c\mathsf{n}2^{-167.9}`$ |
|-|-|-|-|
| 17 of 25 | 8 | $`-221.4`$ | $`-125.9`$ |
| 67 of 100 | 33 | $`-153.5`$ | $`-58.0`$ |
| 65 of 128 | 63 | $`-117.3`$ | $`-21.8`$ |

**Table 2.** $`\log_2`$ of the added terms for one key generation, at the cap of $`2^{22}`$ key sessions and where no worse shape may be named.<sup>[computed](../code/calc/security/adaptive-moulin-unaided-whole.py)</sup> With all advantages at zero and $`\alpha = 2^{14}`$, $`\varepsilon_W`$ is $`2^{-65.3}`$ for one key at the caps, beside the terms for channels, and $`\varepsilon_W'`$ is $`2^{-65.3}`$, $`2^{-58.0}`$ and $`2^{-21.8}`$ in the three rows, where the last, the worst of all shapes that the specification admits, holds unless applications refuse such shapes.<sup>[computed](../code/calc/security/adaptive-moulin-unaided-terms.py); the three rows and the worst shape [computed](../code/calc/terms/moulin_unaided.py)</sup>

A place may hold several names. A file on a later one, with too few or false shares, has the same order and erases no more.

## 3. The proof

Lemma 1, Theorems 2 and 3 and Corollaries 4 and 5 give the claims, once these points stand.

*(G).* (W1) and (W3) are claims (i) to (iii), which hold at each mark. The string of a file holds the order in the signer's own share. The finder behind $`\mathsf{CR}`$ runs the real game, so it can also read what machines hash to write or test a key hash, which then fixes its key. The steps to tables are [Games 1 and 2](adaptive-moulin-unaided.md#61-channels-commitments-and-reference-strings-games-1-to-4), or [steps 1 to 5 of the quantum form](adaptive-quantum-moulin-unaided.md#3-steps-on-the-oracles-taken-once). They run the code of all parties and charge $`2^{-256}`$ for each of 255 tests in a run. By [Lemma 2(a) of the static proof](moulin-unaided.md#4-channels-games-1-and-2) an entry serves one tag, and Lemma 2(b) gives (W4). In Theorem 4.1 only keys toward exposed lines are not hidden. Such a key is formed from messages, the decapsulation key, one entry for a seed and entries at its own origin, also under a replayed ciphertext (step 4 of the quantum form). Each later reduction draws all ML-KEM keys (step 3 there), and streams toward corrupt parties are [known terms](moulin-unaided.md#7-from-the-protocol-to-the-signing-functionality-game-6). So these keys may be handed over.

*(D).* Three kinds of input precede a write. A task meets C1, which reads words and public parts. The last reply before a store meets C2 to C6, C10 and C11 in round 29 of a key generation, and C3 and C4 in round 18 of a resharing. The reply to the last echo meets C3 and C4. But for the tags of C4, the checks on replies read the reply, the digest, and lists, sums and commitments of earlier rounds.

*(V).* Each test of Table 1 and each answer to the application reads files, numbers, hashes of keys, words, verdicts and which parts stand or load. Flag, entry and key hash, whole or cut, can outlast the secrets of a place. A verdict says whether they were written, and their bytes are public. A mark holds a value of $`\mathsf{PRF}`$ under $`\mathsf{hk}_i`$, so it counts among these secrets. While it stands, whole or cut, its place is live, and a read corrupts the party, whose key and inputs give the bytes. A whole mark passes the test of its tag, which is thus the check of a load. The tag is never sent, nothing else reads its label, and the steps to tables hide $`\mathsf{hk}_i`$ as one secret for all labels. So it adds honest calls and no term.

*F0.* Section 1 runs each step once and keeps sessions and consents out of what lasts over a restart. O2 serves batches. The steps that load and write nothing are C12, a later pass of C1 and those on the replies to rounds 0 and 1, whose checks are public. A share goes only after the keys, so no cut lets a place store anew. R1, S0 and S1 give the rest.

*F1.* Flag and entry are written once, C1 refuses other committees, and a share holds the committee of its session. At a joined place the key hash is written before all else, and by S1 no later pass writes it again or admits another key. A store takes $`\rho`$ and $`\mathbf{t}`$ from a session that passed C1. At a place of key generation the store writes key hash and share in one act with the test that no share stands. By S1 step 3 reads no other key or order.

*F2.* Step 5 of section 6.3 and step 1 on old shares store durably and then echo. The rest of the kit was durable at C1, and a clearing or step 3 since then would have ended the session. The mark follows C4 on a tag of each other receiver. C12 forms the string of the file from the share that the batch holds, and asks for the mark on these bytes and the own index.

*F3.* Let a share stand. A draw makes another place, C1 finds entry and key hash standing, step 4 bars a store over a share, and the mark is a record of its own. A clearing refuses, also on a damaged share. Step 3 acts by F1, on a valid file whose signed order is higher.

*F4.* Table 1 and S0 give the order of writes. The task holds the hash of the key, which C1 tests on both sides and each tag covers. A clearing leaves key hash and entry.

*F5.* Step 3 stores the file first and is repeated first at each start, and S2 guards the held file, also while it fails. Then C1 refuses each task on a lower committee of this key. A key generation has no key before its store, which refuses a share of this key below the file before it writes the key hash.

*F6.* Step 3 and a clearing end all sessions, key generations of another key too, and erase keys and seeds, and step 3 the marks and the shares with their pairwise keys. Where step 3 does not pass over a place, it has the whole list of names (S1). A mark follows its share, lies under its name and goes before it, so none outlasts the last share, and a clearing meets none. C1 and the store need the keys, so a consent that a clearing leaves serves nothing.

*F7.* C1 asks for $`T`$ or more dealers and spends the consent. No step reads $`\mathsf{sh}_i`$ or $`\mathsf{sq}_i`$ before the final check passes, but for the test of the stored hash, and its last echo carries tags to each dealer from all others, under stored keys, and from each new party.

*F8* is O3. $`\square`$

**What stays,** beside the places that the frame lists. Keys that never passed C1 go by a clearing alone, which no start repeats after a crash. Two committees of one order both stay, and step 5 does not exclude them: machines of a given-up target that hold its file count no answer of the lower committee that still serves, and can name its next number again. A place that step 3 passes over or leaves stays until its parts load and go at a later step. Without O3 a key can move while a place of its key generation still waits before its store, and this place outlives the file.

## 4. Moving the key again

By O3 a move needs a file on the source. A machine with an old place and none in $`K'`$ takes a file on $`K'`$ only after $`T'`$ new parties have said that their machines hold it. Section 9 gives this wait as a guard on numbers. It also bars Proposition 6, but not these schedules. They keep (A), (B) and each duty and advice of section 9 outside K1, K2 and K4, but for the last, which drops K3 below. Where a machine loses its disk, let its application lose its files too, which makes no further place unsound. In each, $`N' \gt T'`$, all new places store, the coordinator lets $`T'`$ of them mark, these sign, and old machines that have erased leave or are controlled at no charge.<sup>proof; [computed](../code/calc/security/erasure-unaided.py)</sup>

| Schedule | Barred by |
|-|-|
| 1. The marked machines take the file and vouch, and the old ones erase. These files fail for good (without S2 it serves that the file is handed again and a crash cuts each second write). One marked place loses its disk. | K1 |
| 2. Let $`N' \ge 2T'`$. After the erasure, all $`T'`$ machines that vouched lose their disks. The same holds for the $`T`$ reports on a first committee. | K2, if $`N' \gt 2T'`$ |
| 3. $`N - T + 1 \lt T'`$ marked machines with a place in both committees take the file, with no word that others hold it, and erase. The files that these machines hold fail for good, and another marked place loses its disk. | K1 |
| 4. Let the file of O3 have to name the share of the move. Two sessions store at all places, under $`R`$ with one mark and under $`R'`$ with the file. The old shares go. Then the share under $`R'`$ fails for good at $`N' - T' + 1`$ places, and (A) holds for $`R`$ alone. | K3 |

In each the sound places hold fewer than $`T'`$ marks on their name and no file that serves, and they sign if a file that fails does not bar its own committee. With $`N - T`$ old machines lost, one marked machine in both committees serves, also under K1: it takes the file, erases and loses its disk, a fault of $`K'`$ alone. Here K2 only moves the count, since the loss then meets a live old place. If a reader can speak for a line, the exemption also freezes a refresh on the same machines, with two targets whose files go to one machine each.

Section 9 has K3 among its duties, and gives K1, K2 and K4 as [the rules that keep a key movable](../specs/moulin-unaided.md#keeping-a-key-movable).

| | Rule |
|-|-|
| K1 | An application keeps durably a file on the committee of its place, tested under the key of this place, and shows it until it has handed its machine a higher one. It keeps each file that it hands on, and hands it again where it fails. No test of a machine reads these files. |
| K2 | It hands its machine a file on $`K`$ only after the applications that are named for more than $`g_K = \min(N - T, \lfloor (N - 1)/2 \rfloor)`$ distinct lines of $`K`$ have said that they keep one. The word names key and hash of $`K`$, on a channel on which no secret of a machine lets a reader speak. No machine is exempt, and a verifier takes a key only on such words. |
| K3 | The file of O3 may name any sharing on the old committee. The name comes from the words of $`T`$ old parties. |
| K4 | [Cap, own notes and window](false-committees.md#3-order-numbers) replace the tests on numbers in section 9. |

K2 needs K4. At 2 of 2 one word lets the old machines erase while no new one holds the file. They then tell the top number, and by step 5 the new applications accept it and can consent to nothing.

**Corollary.**<sup>proof</sup> Take S2, O3 and K1 to K4, the timely operators of [Theorem 3 on numbers](false-committees.md#3-order-numbers), (U) and the premises of section 2, and read (A) at $`g_K`$. Here (U) lets sessions and attempts that fail be repeated on new consents. Then Theorem 7 holds except with chance $`\varepsilon_W'`$, and K4 gives its order.

*Proof.* K1 and K2 are (M), and by K3 a kept file serves each name on $`K`$. K3 admits no false source. By induction on the order of writing, each share under $`X`$ at an unexposed joined place of a committee of $`X`$ lies in the history. For by (W1) the source is a committee of $`X`$, and the place stored on tags of $`T \gt f`$ dealers. So an unexposed dealer holds a share under the key and name of the task. At a joined place it comes from an earlier move. At a place of key generation it is the one that the file names, since by (W2) the place stored this one, and it stores once (row store, S1, F0). Hence the source lies in the history, and the move is agreed. $`\square`$

The induction needs O3 at each earlier new party. A place whose application skipped it can hold a false share, and beside $`T - 1`$ corrupt lines it moves this share on, which a file on the name of the move would bar.

Each kept file adds 7,893 bytes under the rules: 3,309 for the signature and 4,584 for [the parts](../specs/moulin-unaided.md#9-resharing) that it signs (64 each for the committee's hash and the name, 8 for the order number, 32 for $`\rho`$ and 4,416 for $`\mathbf{t}`$ at 23 bits a value). Each handing adds one exchange of words beforehand, which lengthens $`\tau_2`$ in Corollary 5.

No claim reads a wait until $`T'`$ new parties have read back their marked share, and section 9 has none. Such a wait guards against a target that had died when the words were said, which lies outside (A), and it lets a cheater who helped to sign keep the old shares alive.

## 5. A search

[A search](../code/calc/security/erasure-unaided.py) puts Table 1, with ideal tags, signatures and shares, through all schedules of small groups, from 2 of 2 to 3 of 5. Its cases include as many as four committees, shared machines, two names, two keys, a key belonging to the adversary, cut writes and failing loads, though never all together. S0 is an assumption of the search.

In all 35 cases under the specification without K1, K2 and K4, no key is lost and no finished step leaves a secret, and the key freezes in 10 of them. The search finds the attacks in rows S1 and S2 and schedules 1 to 4, and each named rule blocks its counterpart. When K1 and K2 are added, and K4 where applications keep numbers, 29 cases of up to 6,162,623 states have no lost or frozen key and no finished step that leaves a secret. Each of 47 controls deletes or splits one clause or premise, and in each a claim fails.

The model omits the tag on a mark and its erasure, lists that fail, the space of a write, erasures that fail, restored disks, clocks, a reader that disturbs runs, and whether the words that K2 waits for ever arrive.<sup>[computed](../code/calc/security/erasure-unaided.py)</sup> [A second search](erasure-hosts.md#7-cut-writes-by-search) plays lists, marks, their space and erasures that fail on the disk of one host.

## 6. Limits

- There are no repeated sources in the model, and no parties that are cloned or reset. The code stores nothing on disk, so the program that calls it must itself follow Table 1 and every rule in this file.
- No theorem on key files exists for three rounds, identifiable abort and a lasting engine key, nor for batches on modules beside second committees, so in these settings $`\varepsilon_W`$ has no bound.
- The claims hold with [products by carries](engine-carries-forms.md#2-unaided-moulin), which [the file on key sets](moulin-key-sets.md#4-proof-of-theorem-2) takes to Theorem 4.1. They are also valid for [blocks](block-sessions.md#6-the-bound) in rows 0, 1 and 3, at the bytes of that bound, with $`\varepsilon_W`$ from [Theorem F5](block-sessions-lifts.md#2-adaptive-corruption) under the premises of [Theorem S](block-sessions-lifts.md#5-second-committees-late-committees-and-the-strong-form), and at the high digits 2 and 4, to which [Theorem 3 on sizes](moulin-engine-sizes.md#2-the-theorems) carries both theorems on its order of bytes. A row alters no act of Table 1, no round and no step to tables. Its tests at C1 and C3 inspect the byte and lengths, and its other tests are in the engine's rounds, which write nothing. Key sessions, marks and files are those of the base, step 3 ends a block as it ends a session, held tables live in memory and end with an install, and basis files are public and belong to no kit.<sup>proof</sup>
- They hold for key sets 1 to 3, the narrower dithers and the lopsided key among them, on batches of four rounds, with $`\varepsilon_W`$ and *true* as [Theorem 2 on key sets](moulin-key-sets.md#2-the-theorems) states them in (b), (c) and (f). A key set alters no act of Table 1, no round and no step to tables, and all its tests at C1 do is refuse.<sup>proof</sup>
