# Glaze in the sealed form: the table of requests

[Theorem 2 on copies](resets-glaze.md#2-glaze-in-the-sealed-form) states that, under the seals of [the compiler](../security/randomness.md#4-compiler), Glaze tolerates copied processes, repeated draws and restored disks when each pool contains one good signer, on condition that no count, verdict or work can be read from timing. Its proof, for a dealt key, is the subject of this file. It reduces to [Glaze's proof](glaze.md) ("the plain proof") and uses the same notation. The five rules, the table of inputs (Table B) and the statement of the theorem are taken from [that file](resets-glaze.md#2-glaze-in-the-sealed-form). This sealed form has neither a specification nor an implementation in any crate.

The compiler asks little, but what it asks holds for all messages. Two processes at one node must send identical bytes, and public data must determine how long those bytes are. A reduction that holds no share must be able to fill in all verdicts, names and refusals at a cap. These demands are checked against a list that gives, for each request of a session, what it holds, what it reads and what it returns, in the byte formats of [the specification](../specs/glaze.md), [the engine](../specs/moulin-unaided-engine.md) and the crates. The rules leave seven points undecided; Section 1 decides them. After that, the list completes the proof, and the bound has no term for the caps.

## 1. Seven readings of the rules
A *call* is one step of the plain form: a round of the engine at one party, or a step of section 9 of the specification. A session has $`m = \lvert S\rvert`$ signers, $`B`$ blocks (the letter of the specification), $`A = BK_b`$ attempts and a chain of $`n`$ bits. The *description* is the dealer's one description of the group, which is public. The count $`Q`$ of the theorem runs over all requests that honest processes take, openings among them.
- (R1) *Opening.* The opening request holds $`g`$, $`S`$ and $`B`$ in the clear. The process forms the engine's task itself, and it ignores each opening request after the one that it took.
- (R2) *Own tables.* The process forms the numbers and tables of the group, the reference string, $`\kappa^{-1}`$ and $`\varphi`$ itself, from its store and the opening request. No call takes such a value from the caller. The digest of rule 2 fixes the program that computes them, bit for bit.
- (R3) *Parsing.* The name, the count of blocks, the fields of length, the place of the party, the request in $`\tau^0`$ and the description fix the length of each field, by Tables 1 and 2. A request of any other form cannot be parsed. A value out of range is left to the call.
- (R4) *Turns.* A round of the engine, or its last delivery, that is not the one which the engine awaits runs no call and changes no state. Such a round has the part of a refusal, and the delivery has no part, in turn or out of it. All other calls test their turn themselves. Pool1 and Commit also have names with no delivery before them.
- (R5) *Parts.* A part has the byte of its verdict and then $`\max(L, 2)`$ bytes, for the length $`L`$ in the tables. A name is the number of the party plus one, in two bytes.
- (R6) *Approvals.* Rule 5 tests the approval of each message that a request of Reveal names, for $`g`$ and $`S`$. Each call then gets its own message as the approved one.
- (R7) *Caps.* At a cap the process drops engine, coins and pool, and this call and each later one refuse with no name. A cap may be any public rule on the verdicts of the tries that this call has made so far. Outside the engine a build has no loop with a verdict or a cap but those of Table 3, and each other loop runs a fixed count. In the exact model a draw of direction, radius, nonce (with its redraw at $`q - 1`$) or dither is one step with no loop. It is a fixed function of its parameters and of the answer of an oracle at the bytes of the call, its names and the number of the draw. A mask reads the oracle at pair key, content and attempt, and the dealer's draws read it at its seeds, as in the plain proof.

Because a signer in the reference code computes only with integers, a digest of the binary is enough for (R2). The signer's loops are also confined to those listed in (R7), and the restriction is needed. A build could find the root in the score with Newton steps from $`b`$, stopping as soon as a step no longer lowers the value. Such a build satisfies Table 9, yet how many steps it takes depends on $`\kappa c`$. In a toy at 8 of 8, 2,000 of these counts, exposed as in (G2), leaked $`\kappa^2`$ at the roots up to a shift and a factor (correlation above 0.9). The leak varies with the key and the precision. Of 24 keys, 3 showed it at 80 bits after the point and 16 at 96 bits; at 64 bits, or with a fixed number of steps, none did.<sup>[measured](../code/calc/security/attacks-glaze-spectrum.py)</sup>

## 2. The requests
Request $`\mathsf{E}_r`$ brings the reply to round $`r - 1`$ of the engine and asks for the message of round $`r`$, and $`\mathsf{D}`$ is the last delivery. Put $`\ell = 3 + \max(n - 1, 6)`$ for the last round of the program, $`\lambda = \lceil\log_2 m\rceil`$, $`t = 32(m - 1)`$ and $`v(x) = \lceil 5.5x\rceil`$. The [layout](glaze.md#the-pool-on-the-engine) gives $`n_c`$ ciphertexts, $`n_p`$ pairs and $`h_i`$ hidden slots for the party at place $`i`$, from $`A`$, $`n`$ and $`m`$. An attempt opens $`o_r = 5, 9, 5, 3, 2`$ values in rounds 4 to 8 and one in each later round up to $`\ell`$, on all rows.

**Table 1.** The engine, in bytes. The node hashes the common part whole, and a list of $`m`$ digests where there is a private part. The strings enter $`\tau^0`$. Only $`\mathsf{E}_0`$ takes bytes, 64 of them, and all draws of the engine follow from these and sid. A refusal ends the engine and names nobody.

| Request | common part | private part | reply $`L`$ | tests on sent bytes | tests on a secret |
|-|-|-|-|-|-|
| opening | $`g`$, $`S`$, $`B`$ | | the string, 32, with no node and no seal | rule 5 | |
| $`\mathsf{E}_0`$ | strings, $`32m`$ | | 64 | | pair keys and own key apart |
| $`\mathsf{E}_1`$ | $`64m`$ | | $`1{,}109{,}632 + 233{,}472n_c`$ | C3, C2 | |
| $`\mathsf{E}_2`$ | $`52{,}608m + 1{,}057{,}024 + 233{,}472n_c`$ | | $`157{,}760 + t`$ | C3, C2 | |
| $`\mathsf{E}_3`$ | $`64m + 2{,}048(77 + \lambda)`$ | tags, $`t`$ | $`2{,}048\,\mathsf{bt}\,n_p + 3{,}584`$ | C3, C2, C5, E1 | C4, own E2 |
| $`\mathsf{E}_4`$ | $`v((n + 7)A) + 32(112 + 3\lambda)`$ | slots, $`v(h_i)`$ | $`v(5A)`$ | C3, E2, C7 | |
| $`\mathsf{E}_r`$, $`5 \le r \le \ell`$ | $`v(o_{r-1}A)`$ | | $`v(o_rA)`$ | C3 | |
| $`\mathsf{E}_{\ell+1}`$ | $`v(A)`$ | | $`64 + t`$ | C3 | |
| $`\mathsf{E}_{\ell+2}`$ | $`64m`$ | tags, $`t`$ | 831,872 | C3, C2, C5 | C4, E3 |
| $`\mathsf{E}_{\ell+3}`$ | $`52{,}224m + 634{,}240 + 2{,}048(71 + \lambda)`$ | | $`64 + t`$ | C3, C2 | |
| $`\mathsf{E}_{\ell+4}`$ | $`64m`$ | tags, $`t`$ | 39,424 | C3, C2, C5 | C4, E4, own E5 |
| $`\mathsf{E}_{\ell+5}`$ | $`10{,}752m + 2{,}048(14 + \lambda)`$ | | $`t`$ | C3, C2, E5 to E7 | |
| $`\mathsf{D}`$, before Pool1 | none | tags, $`t`$ | no part | C3 | C4 |

**Table 2.** Pool and blocks, in bytes for one part. The node hashes each request whole, but for Answer, where it hashes the first 34 bytes and $`m`$ digests for each block. An attempt has $`w`$ bytes of cells (1,920, 2,112 or 2,816), a salt has $`\sigma`$ bytes (24 or 32), and the pool's tree has the depth $`d = \lceil\log_2(B + A)\rceil`$. Each call also tests its turn, the ranges of its values and the pool id, where it gets one. A miss at the own place in (V3), (V3a), (V3c) or (V9) names nobody.

| Call | request | takes | reply $`L`$ | refuses with no name | names | tests on a secret |
|-|-|-|-|-|-|-|
| Pool1 | $`36 + 2m`$ | 32 | 192 | (V1) | | coins are held; pair keys and own key apart; share against rest; digits of $`\kappa`$ and $`\mathbf{a}`$ |
| Pool2 | $`192m`$ | | 32 | (V2) | | |
| Pool3 | $`32m`$ | | $`24A`$ | | (V3) | |
| Pool4 | $`24A`$ | | 32 | | | |
| Pool5 | $`32m`$ | 32 | 64 | | (V3a) | |
| Pool6 | $`64m`$ | | 50 | (V3b) | | |
| Pool7, before Commit | $`50m`$ | | 0 | (V3d) | (V3c) | |
| Commit | 34 | 32 | $`64 + wK_b`$ | (V4) | | |
| Reveal | $`38 + \lvert M\rvert + 64m + wK_b`$ | | 32 | (V6), (V7) | | |
| Score | $`34 + 32m`$ | 32 | $`6K_b`$ | (V8) | (V9) | $`\kappa c`$ fits $`b`$ |
| Prove | $`36 + 6m`$ | | $`6{,}374 + \sigma + 128d + \pi_{\max}`$ | (V10) to (V12) | | the witness fits; the own leaf, block commit and link, which never fail |
| Answer | 34, the own digest, and $`m - 1`$ replies after their lengths | | 3,680 or 5,152 | (V13), (V13′), (V16) | (V14), (V15) | |

**Lemma 1 (lengths).** A call that passes returns the $`L`$ bytes of its row, once a proof is filled to $`\pi_{\max} = 50{,}848`$ bytes at the parameters for 192 bits and 65,448 at those for 228.<sup>proof</sup>

*Proof.* In the engine the round, the layout and $`m`$ fix the fields. The program names the values that open without reading a value, and an opened value enters only factors and C7. Each value fits its field: residues are reduced, the two roundings modulo $`\mathsf{Q}_2`$ stay under $`2^{77}`$ and $`2^{71}`$, and projections and responses leave only after their own tests. By (R4) a call runs only on the round that the request names. In Table 2 a call that passes holds $`A`$ coins, so its $`B`$ is that of the opening.

A proof has a root, 7,188 elements of 44 bits, a solution of 64 bits, 27 salts, a count of 16 bits and the nodes of its tree. All but the nodes make 40,240 bytes. If the paths of $`q`$ leaves meet $`a_j`$ nodes at depth $`j`$, the proof holds $`\sum_{j=1}^{13}(2a_{j-1} - a_j)`$ nodes. This is largest at $`a_j = \min(q, 2^j)`$, where it is 221 for $`q = 27`$. At 228 bits there are 8,721 elements, 49,064 fixed bytes and at most 256 nodes of 64 bytes, for $`q = 32`$. $`\square`$

Measured lengths matched the formulas of [the script](../code/calc/security/resets-glaze-requests.py) over three sets of runs: 119 rounds of the lattice engine with 2, 3, 5 and 8 signers; 117 steps of pools and blocks with 5, 7 and 8 signers and each of the three cell sizes, on dealt coins; and 97 proofs at both levels.<sup>[measured](../code/experiments/attacks-glaze/tests/requests.rs)</sup> The longest proofs were 50,416 and 64,744 bytes long, under the computed bound $`\pi_{\max}`$ of Lemma 1.

## 3. What the plain game may show

The reduction needs to know when a process reaches a cap, even on a stream that it cannot read. The *counted game* extends the plain game by the four gifts listed below. Its draws query the oracle of (R7) in the exact model.

- (G1) Each start of an honest process and each honest call, $`\mathsf{D}`$ and Pool7 among them, shows whether it passed, and the name if it has one.
- (G2) Each try of each loop outside the engine shows its verdict when it is made, and the proof of work shows its start.
- (G3) After any try the adversary may end the process, which then computes and sends nothing more.
- (G4) Under Corollary 1 the adversary names, at each start of a process, a program that meets [Table 9](glaze.md#fixed-point) and has the loops of (R7).

**Lemma 2 (counts may show).** The plain theorem and its Corollaries 1, 3 and 4 (a) hold in the counted game as printed, for a dealt key.<sup>proof</sup>

*Proof.* Each game must give the gifts from values that it holds, and each hop must keep its bound. A try reads a hidden seed, key or root only through the answer of an oracle. So it leaves each chance of a guess as it was, and the aborts of Games 1, 2, 4 and 5 keep their prices. Their reductions run Glaze's steps themselves. The tries of the samplers also read latents, the rest and $`\kappa`$, which no hop before Game 6 needs hidden. A query to the oracle of (R7) names step, pool and party, and the block where the call has one, so it tests one secret of Lemma 8 (a). The words of a uniform stream are independent, so the list of verdicts of a loop that keeps the first word in a fixed set, its *pattern*, is independent of all values kept and of all later bytes. Table 3 goes through the loops.

*(G1).* Game 0 makes the test of the own key pass, and tries read the bytes of a call through the hedge alone. Up to Game 2 the code gives the verdicts. At a start a true entry can fail only one test on a secret, the one on a zero rest. [Game 2](glaze.md#theorem) makes it pass outside $`U^\ast`$, and inside $`U^\ast`$ the rest is a known value. From then on the verdict of $`\mathsf{D}`$ follows from the tags that were sent and from keys that meet $`U^\ast`$, and the simulator of Lemma C keeps the code of echoes. All other verdicts and all names follow from sent bytes, by Lemma 7 (d) and the order of the tests, or the plain game shows them by a missing reply. The tries before a refusal of Pool1 also show which attempt needs a fifth digit. Game 5 drops this refusal.

*(G3).* The end follows from the view, so two neighbouring games end a process alike. To all later steps it is a pool that stops, which Lemma 9 (a) covers, and calls that are not made do not count in $`Q_h`$. *(G4).* Lemma 11 (a) bounds each draw given the past, for each such program, and all public values come from the integer programs of the specification. $`\square`$

**Table 3.** The loops outside the engine. ExpandA and SampleInBall read public streams, up to a fixed number of bytes.

| Loop | in | its stream hashes | why its tries may show |
|-|-|-|-|
| below($`P`$), for pads | $`\mathsf{D}`$, Pool5 | a pair key | Lemmas 6 (d) and 4 read only the values kept. The game draws one pattern for each input, which both ends show, and it holds the keys that meet $`U^\ast`$. The engine's simulator reads no such stream |
| normal values, $`\mathbf{n}_0`$, rounding, image | Pool1, Commit, Score | the bytes of the call | the paragraph after Lemma 11 prices them inside $`\Lambda_{\rm s}`$. The exact model has no such loop |
| elements of a block | Pool1, Prove | the seed of the block | Lemma P (c) puts fresh values in their place. All readings are of one stream, so the game draws one pattern for each block. It shows it whole at the commitment and at the proof, and its first part at each reading of the mask |
| challenge of the degree test | Pool1, Prove | the root of the block's tree | the simulator forms the root at Pool1, from uniform digests of leaves, and reads the oracle. No claim of Lemma P needs an unseen root |
| combinations, points, work, positions and the walk of the tree on them | Prove | the transcript | the messages have one distribution in the prover and in the simulator, which reads each challenge from the oracle and does the work. Both come here only if the witness fits. If the process ends, no leaf opens and nothing is set |
| start of the work | Prove | the hedge on pool, block and attempt | it serves nothing else and is a function of store and request, which the simulator forms by the oracle; Lemma P does not read the start |
| $`\lambda'`$, coefficients of the check, rotations, the steering, the searches for the own place and for a failed opening, a verifier's challenges, searches and walks of a tree | Pool1, Pool3, Pool5, Pool7, Commit, Score, Prove, Answer | values that stand in requests | the adversary can make the same calls, also on the strings that Game 8 sets |

## 4. The proof

Take step (1) of [the general proof](../security/randomness.md#4-compiler). It excludes collisions of $`H`$, a node that is named before $`H`$ gives it, two draws of a party with one string, and queries at a hidden key, at a seed, or at the key of a seal that holds an unsent tag. A draw is the pair of bytes and build. The reduction below leaves out the dealer's test on the keys of the compiler, which fails with chance under $`2N^32^{-256}`$. The term $`4Q_h2^{-256}`$ holds this for $`Q_h \ge N^3`$, since a query meets one key. Since $`Q_h`$ counts the calls of honest code, it covers the digests of Answer. A process *steps* at a node when it takes the request that gives this node. A block is *marked* at a process once its caller has retired it.

**Lemma 3 (one state at a node).** For each honest $`i`$ and node $`\tau`$ there are a state and a reply such that each process of $`i`$ that steps at $`\tau`$ sends this reply under its seal, and then holds this state on all but its marked blocks. They are those of a process of the plain form that gets the calls of the chain up to $`\tau`$ in order, but for rounds out of turn, on the coins of its nodes, with no block retired and each message approved, and that ends at a cap.<sup>proof</sup>

*Proof.* By induction along the chain. The node $`\tau^0`$ fixes the string, and so the seed and the build, and it fixes $`g`$, $`S`$ and $`B`$, and so the entry of the store. By (R2) it fixes all tables. A later node fixes its parent, the name, the count and the common part. It fixes the private part, since the process has tested its digest, and in Answer the pool id, the block and the replies of the others, while no call reads the own digest. By (R3) these bytes split into parts in one way. The coins are those of the node. So each call has one input, and it is a fixed function of store, state, input and bytes, by rules 2 and 4 and (R7). By (R4) the turn of the engine is a part of the state.

An ignored request changes nothing, and no call reads an approval or a mark. Nothing is wiped before the pool is ready. After that, Pool2 to Pool7 refuse on their turn and Pool1 finds no coins. A call on a block reads the toss, the links, the roots, the digests of the tree and the values of this block only, and a request that is taken names no marked block. No call writes the store or reads another pool, and none has an effect but its part. $`\square`$

**The reduction.** $`\mathcal{B}`$ plays the counted game and corrupts $`C`$. It draws the keys of the compiler, answers its four oracles and passes all other queries on. By (G1) it reads once for each entry, from a process that gets no request, the verdict of the test on a zero rest, which reads the entry only. It gives a fresh string for each new draw and repeats it for a repeated one. It computes each node from requests alone and applies the tests of rule 5, which read requests, strings, approvals and marks. A node *opens* when each honest signer has a process that stepped there. A good signer takes one request after another, so the open nodes above $`\tau^0`$ lie on one chain, and each opens after its parent. $`\mathcal{B}`$ stops if a second chain would open.

At a node that is not open, a step shows tags and a uniform string of the length that Lemma 1 and (R5) give. $`\mathcal{B}`$ keeps one process of the counted game for each honest signer and $`\tau^0`$, and starts it on the named build when the first node opens. When a node opens, it feeds each such process the calls of the request in order, skips a round out of turn, and ends the process at a cap by (G2) and (G3). It knows the turn, writes verdicts and names by (G1), and fills the proof. For the signer whose step opens the node it reads $`G`$ at the key and seals the true parts. For each seal that left before it sets $`G`$ so that the seal opens to these parts, at a key that held an unsent tag until now. At any node, later steps of a party repeat its first, by Lemma 3. The bytes that the game draws for a call stand for the coins of the node, which nobody has read.

*Free fields.* The draw enters only a hash under $`\kappa^\ast_i`$, and a repeat makes its party hit. Strings and digests at other places, the own digest in Answer and all fields that are left to the calls enter the node. So another value moves the process to another node, and the plain process gets it once this node opens, as the plain game lets the coordinator pick it. An ignored request shows a verdict that $`\mathcal{B}`$ computes itself, so it may be tried any number of times. A repeat takes a new node and new coins, so no call that takes bytes meets one request twice on the same ones, as the plain host must ensure. A good signer tags also where it refuses, so an open node says nothing on verdicts, and $`\mathcal{B}`$ needs none. All that the coordinator reads is the adversary's.

By Lemma 3 this is exact off the excluded events. $`\mathcal{B}`$ meets the duties of [Table 1 of the plain proof](glaze.md#model): each call that takes bytes gets fresh ones, no state is copied, each engine starts on a request of the party's own group for a listed set, and its coins go to this process. It approves a message only when a node of Reveal that names it opens, and then each honest signer has taken this request. So a winning message is not approved in its game. It adds no query to the oracles of the plain form, and runs, attempts and answers count at open nodes only. The plain proof widens $`C`$ to $`U^\ast`$ inside its games, which touches no key of the compiler. Lemma 2 gives $`\varepsilon_{\rm plain}`$. $`\square`$
## 5. What each point stops, the price, and limits
| Left out | What a replay of one party on its old bytes showed on the crates |
|-|-|
| the digest of a private part | With one hidden slot of a MAC changed it sent the same messages, passed the final check and held another share of this MAC under the same pool id. It sent a second value at Pool5, and its later refusals opened a second leaf |
| (R2) | The crate takes the reference string from its caller in each round and refuses if it is missing. Zeros from a copy that was lent none opened a second leaf of another copy |
| (R4) | It took the request for round 14 under the name of round 15, and sent 528 bytes where the named round has 192, as an ended engine sends |
| the tests of marks and approvals before the tags | It refused where the first run replied (at Score on a mark, at Reveal with no approval), and its zeros opened a second leaf |
| coins from the node | Other bytes at Score gave a second score at one node, and then a second leaf opened. On a [variant of the crate](../code/experiments/attacks-glaze/variants/prove-takes-bytes.toml) in which Prove takes bytes, copies on one request opened other places, and four proofs gave the witness by interpolation, or two by lattice reduction; as built the crate sends one proof |
| nothing | With six unused blocks retired, one before the pool was ready, it sent the same bytes in all steps; not so on a [variant](../code/experiments/attacks-glaze/variants/replays-wipe-drops-digest.toml) in which a mark clears the digest of its block |

**Table 4.** Replays of copies on a thin sealed layer over the crates, at 5 of 7 on the lattice engine, with one party hit, one good and three corrupt. *A second leaf* is the reply to Prove on another attempt of a proved block, opened at a node that the good signer never tagged; it shows the difference of the party's shares of $`E`$ and $`\mu`$. With all rules in place, each move fails.<sup>[measured](../code/experiments/attacks-glaze/tests/replays.rs)</sup> The [layer](../code/experiments/attacks-glaze/tests/sealed/mod.rs) produces signatures that stock verifiers accept under all rules. It has no caps and no fixed times, and it takes one block in a request, so it is not a build of the sealed form. A second check uses a model whose replies are hashes of state, request and coins. The model has one session and one call in each request, and it has no strings, names or digests of replies. Its plays drop one of the following at a time: a rule of the first five rows, the rule that nothing is wiped before the pool is ready, or the good signer. Some plays with copies, marks and approvals then break one of four properties: the length that the name of a round fixes, one value under each seal, one chain, or the replies of one plain process. Without (R4) only the length breaks. With all rules in place, none of 3,000 plays has a fault.<sup>[measured](../code/calc/security/resets-glaze-requests.py)</sup>

**The tests of Table B.** [A second toy](../code/calc/variants/sealed_glaze_inputs.py) carries out the attacks of Table 5 at 3 of 3. Of its parties, one is corrupt, one hit and one good. The plays on the raised count and on honest pools involve no corruption. Moves marked † depend on further conditions, given in the caption of Table 5. Values are linear forms over a small field, and what is revealed is fixed by the rank of the view. With full-size parameters, the toy signs at 5 of 5, using stock components under a borrowed row.

| Step | Rule dropped | What showed or passed |
|-|-|-|
| deal | no key of zero †; keys apart †; erasure †; no keys after the deal | a share |
| start | the tag on both keys †; on the field †; the form from the entry; no identifier of an earlier pool | a share |
| opening | one opening; the set of the entry; the count in the draw; the build in the string; its digest from the program; own tables | a share |
| start; list | memory only; one list, where a second list also starts the calls again | the key, and at full size $`\mathbf{s}_1`$ and a signature on a new message that a stock verifier accepts |
| | one list, where a second list only sets the first node again | a share |
| opening | the count is raised in the act of the draw (in the form with [link keys](resets-lift-glaze.md#3-glaze-in-the-sealed-form); all sources repeat, so no signer is good, and sessions start from copies of one process taken before the draw) | the key, also at full size |
| list, private parts | the own string; the list in $`\tau^0`$; the own digest; digests in the node | a share |
| Reveal | the approval; each message | a release on a message that no caller approved; at full size a signature that a stock verifier accepts |
| | no call reads an approval; the sums in the node | a second score |
| list; Answer | the request in $`\tau^0`$ (a second process of the hit party opens with another $`B`$); formed digests | two replies of a party at one node, and no secret |
| node, coins | parent; name; the node in the coins | a share |
| calls, reply | a round out of turn is sealed; the named round | the verdict of a round shows at a node that never opens (16 of 16 verdicts of a stand-in test in the toy's engine) |
| | a call on a block out of turn is sealed; filled refusals; sealed verdicts; no verdict to a caller that would end the pool on a refusal | a second score: a copy scores on other sums, and further copies are asked to prove on guesses of this score, where only the true one passes (V11); one request may carry a guess for each block that it names, and one score takes about $`2^{37}`$ guesses on the rows of Table 1 of [the specification](../specs/glaze.md), where its deviation of 0.089 to 0.157 nat spans $`2^{35.6}`$ to $`2^{36.4}`$ score units, and guesses from the centre outward take about 1.6 times this span in the mean<sup>estimated</sup> |
| reply | the seal; the node in a tag; sender and receiver in it; the tags of all others | a share |
| Pool1 | no fresh bytes | a share |
| marks, Prove | marks before tags; no call is undone; one act; calls between requests; a mark stays; a wipe keeps the tree | a second proof |
| | no fresh bytes, on a variant in which Prove takes bytes; the first solution | further proofs of one attempt open other places: two, three and four proofs fix up to 27, up to 54 and all 56 entries of a row (a row of 56 entries, 27 random values and 27 of 8,192 places stands for the commitment) |
| between requests | no wipe before the pool is ready; silence at the end of the pool | a share |
| the coordinator | a failed test names nobody | an honest party was named |
| | the stored reply of a slow signer; a second copy to all (each at 14 names of requests) | honest pools stalled |

**Table 5.** What shows or passes when one rule is dropped. The five moves marked † lie outside the theorem. In the order of the table, they need a source of the dealer that gives zeros, one that repeats a key of one party, a later read of the dealer, a changed store of the hit party, and changed stores of both honest parties. A source that gave $`k^\ast_{12} = \kappa^\ast_3`$ passed both tests of the deal, and a share showed under all rules, so these tests do not replace fresh bytes. *A share* is some $`E_k^{(i)}`$ of the hit party in a pool that gets ready, and *a second proof* on another attempt of a block shows the difference of two directions; on the same attempt it opens other places, and four proofs give $`\kappa`$.<sup>[measured](../code/calc/variants/sealed_glaze_inputs.py)</sup>

The proof needs $`\kappa^\ast_i`$ in the string, although the hedge already hides known coins. It also needs a separate part of the coins for each call, and node, set and own number among the inputs of the stream that seals a reply. It makes no use of the test for a block that appears twice, because all that test does is make a call refuse earlier. In the toy the form is simpler. The lattice engine is a stand-in that runs five rounds; the check of the links and the argument are ideal; Score has no dither; the only cap is on Pool1; and proof length is fixed. Prove takes no bytes in the toy, as in Table 2, apart from one play on a variant that does take them.

**Overhead.** A pool uses $`n + 14`$ sealed requests before its check is delivered, and five of them contain a private part. With the parameters of [Table 4 there](resets-glaze.md#2-glaze-in-the-sealed-form), each pool adds 3 to 15 kB to what a signer sends and $`272m`$ bytes, under 4 kB, to what it receives.<sup>[computed](../code/calc/security/resets-glaze-requests.py)</sup>

**Limits**, the most serious first.

1. *Time.* The bound holds for any caps, but each of them costs progress or time. A pool executes millions of loops. To keep the probability that one loop stays unfinished below $`2^{-64}`$, a rounding needs a cap of 43 tries (mean 1.55), an element of the argument 17 (mean 1.07) and the proof of work 181,683 (mean 4,096).<sup>[computed](../code/calc/security/resets-glaze-requests.py)</sup> These caps concern one loop at a time. To bound all loops of a pool together, larger caps are needed. Separately, the engine's loops and each refusal must take fixed time. Since the crates reveal verdicts and counts through timing, a wrapper around them falls outside the model. Whether counts may show at nodes that never open is left open for this form; [the bound form of joined Glaze](glaze-joined-bound.md#3-the-plain-bound-with-runs) lets them show.
2. *Failures.* The process becomes corrupt on a panic, on an out-of-memory condition that reads the state, or on a fault. Under their premises, the ties in Lean show that the calls of [a signer](../code/glaze/core/README.md) never panic unless the prover does. They also show, for the default build, that the calls of [the lattice engine](../code/moulin/mpc/README.md) never panic when made in order on well-formed replies. The tie for [the pool's session](../code/glaze/engine/README.md) shows, under its premises and in the same build, that neither the start nor the calls panic on any bytes. These results do not extend to the prover.
3. *One program for each string* is a premise, (R2).
4. *The plain theorem* holds for the calls of the specification, in which a refused call may be followed by a further one ([proof](glaze-calls.md#1-refused-calls)). All its limits are inherited, including the budget of one good signer for all time.
5. *Excluded:* key generation, other deals on the same hosts, Glaze with a centred row, and the remaining variants of Glaze.

**Formal verification.** Lean checks a simpler form of [the sealed compiler](../lean/Resets/Main.lean#L15 "Resets.padded"), but it checks no lemma of this file.
