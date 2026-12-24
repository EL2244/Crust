# Tracked Moulin

This file specifies tracked Moulin, a signing protocol for any $`T`$ of $`N \le 128`$ parties. Up to $`T - 1`$ cheaters are tolerated. After a small number of spoiled attempts on average, an honest coordinator either identifies one of the cheaters or finds that a party has gone silent. The nonce, the rejection test and the signature are defined in the [signing layer of Moulin](moulin-signing.md), and this protocol realises that layer. In place of the layer's block of four nonces, the appendix specifies a block of 30. The proofs in [moulin-tracked.md](../proofs/moulin-tracked.md), [moulin-tracked-stock-key.md](../proofs/moulin-tracked-stock-key.md) and [adaptive-gyre.md](../proofs/adaptive-gyre.md), together with the specification of the [group key](group-key.md), depend on the protocol defined here. Each step is given as mathematics along with the checks that security depends on; byte formats are omitted. Because omitting any one check can break the design, Tables A to F pair the inputs of every step with their tests.

Tracked Moulin adds four things to the signing layer:

1. No batch touches the key until every party has committed to the same view of it (sections 3 and 7).
2. Because the response is released by *accept labels*, each attempt spans three rounds (section 8).
3. A commitment is made to each stored share, so that a party can later prove what it sent (section 9).
4. In the proof, the public commitments to key shares can be opened to arbitrary values. This means stored seeds may leak at any time (sections 2 and 6), provided that the number of parties ever corrupt, leaked or taken over does not exceed $`T - 1`$. A takeover of a running process lies outside [the proof](../proofs/moulin-tracked.md#5-leaks-at-any-time), which also leaves a leak during key generation [open](../proofs/moulin-tracked.md#6-what-is-open).

## 1. Setting

All messages are routed through one coordinator. It is trusted only for blame: when it is honest, its links are authentic and its replay gives the bytes of a party's own run, any party it identifies is corrupt. A finding convinces only the coordinator, because the key of a link is known to both of its ends, and no outsider can judge it. A party stores one seed of 32 bytes. From this seed it derives its ML-DSA-87 identity key, which is used under a distinct context for each purpose and signs hedged, on 32 fresh bytes for each signature, and the seed opens the party's share in the public recovery data. Nothing in the rules stops a seed from serving several committees, and no proof covers this case. The party's operator also has a secret link key. It is used only for blame and is not derived from the seed. Anyone who learns this key can get the party identified. Blame therefore tolerates a leaked seed only as long as nobody has learned this key. For each run, the key of a link is derived from a handshake that authenticates the link keys of both ends and takes as input the request, the party's index and fresh bytes from both ends. Apart from these secrets, a party stores nothing but public data (section 6, steps 8 and 9). Any other state exists only in the memory of one process, which must never be copied or resumed. Following [the rule on tables of inputs](definitions.md#descriptions-inputs-and-parameter-sets), Tables A to F list the inputs of each step.

The signing layer defines the prime $`P`$, the values $`\Gamma`$, $`\mathbf{x}`$, $`u`$, $`g`$ and $`\Lambda`$, the matrix $`\bar{\mathbf{A}}`$ and the steps $`\mathsf{Lift}`$, $`\mathsf{Pick}`$ and $`\mathsf{Assemble}`$, and this file takes them from there, except where the appendix gives other forms. Shares are additive modulo $`P`$ inside a batch. The stored key is shared by Shamir's scheme at degree $`T - 1`$: $`\mathbf{s}`$ and $`\Gamma`$ modulo $`P`$, and $`\mathbf{s}_1`$ modulo $`q`$. Party $`i`$ has the point at $`i`$, and $`L_i`$ is its Lagrange weight in the signer set $`S`$, computed in the field of the share that it multiplies. The first party of $`S`$ adds public terms. *All parties* of a run are all of $`S`$ in a batch and all $`N`$ in key generation. $`\mathbb{K}_3`$ and $`\mathbb{K}_5`$ denote the fields of $`P^3`$ and $`P^5`$ elements. The map $`\iota : \mathbb{K}_3 \to \mathbb{K}_5`$ copies the three coefficients; it is thus linear over $`\mathbb{F}_P`$ and injective, and $`\iota(1) = 1`$. Each hash has a label of its own and takes as input the run, the use, and the party or pair whose secret it derives. A *use* names the round, the step, the attempt or piece, the coin, the vector of the engine, the commitment and its part, the field, the number of a proof, for a pad or a pair value its sender and receiver, and for a sharing of zero on tag shares the party whose key they carry. Draws that these names do not tell apart, such as the coefficients of a dealing, also encode their place in a fixed order, so that each stream serves one draw, as the signing layer requires. All streams of a pair seed name sender and receiver, except the stream of a sharing of zero: the party with the lower index adds that stream, and the party with the higher index subtracts it. Values modulo $`P`$ or $`q`$ come from streams by rejection sampling. A Gaussian value that is *cut* at a bound is drawn again until its absolute value is at most that bound. The matrices of all commitments are fixed SHAKE256 streams, which nobody chooses. Until a run is named (section 3), its hashes take as input the request where this file says so, and else the start of the view.

**Table A.** Descriptions, links, requests, stores, loads and verifiers. Description, group name and recovery data are defined in section 6. The signed strings name no receiver, because all parties read them, and the group name stands for both the key and the run. Any write, read back, load or verifier may repeat. They store nothing but public data that have passed their tests, under the group name, and they never replace anything. If a request comes again on a different link, it starts a new run on fresh draws. A refusal in this table changes nothing; in Tables B to E it closes the run, as section 3 explains.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| a process starts | stored seed, secret link key | trusted | the party's own store, to which no one else writes; apart from these two, only public data outlive a process |
| | hash of a description; group name, accepted coordinators | trusted | its operator; its application, which takes a group name only after the tests that a verifier makes |
| | approval of one key generation | trusted | its operator, who counts it as spent; never the party's disk |
| a coordinator starts | secret link key; identified parties, withheld audits, batches given up | trusted | the coordinator's own store; runs and batches are held in memory, and a restart loses them along with their open audits |
| | kind, description or group name, number of blocks | trusted | its caller; it tests a description as a party does |
| read a description | $`T`$, $`N`$, parameter set, identity keys in order | tested | its hash equals the one that the operator gave; a set listed in this file; $`N`$ distinct keys, none [blank](definitions.md#blank-keys); $`2 \le T \le N \le 128`$, and $`T`$ is at most the bound of the set |
| | own index | formed | the place of the party's own identity key, which must stand there |
| link, at a party | link key of the coordinator | picked | an accepted one; the request names it, and the handshake proves it |
| link, at a coordinator | link key of party $`i`$ | trusted | from the operator of the identity key at place $`i`$ of this description, on a path that does not rest on the seed; the handshake proves it |
| | link | formed | one for each index and run |
| each frame, at both ends | request, message, reply or answer | tested | a tag under the key of this link, on direction, number and body; any other frame is ignored |
| each frame, at a party | number | tested | above the last number that the party accepted on this link, with or without a gap; any other frame is ignored and brings no exit; the party's answer carries this number |
| each frame, at a coordinator | number of its own frame | formed | above all earlier numbers on this link, in runs and in sessions; a frame that is sent again keeps its number and its bytes |
| | number of an answer | tested | that of a frame on whose answer it waits; once it has asked for exits, it waits for them under the number of this request and under that of its last reply; any other frame is ignored |
| request | kind | picked | key generation or batch |
| | description, in key generation | tested | as above; an approval of the operator, which this start spends |
| | group name, in a batch | picked | this process has loaded its share under it |
| | set | formed; picked | all $`N`$ in key generation; in a batch by rising index, inside $`1, \dots, N`$, with the party's own index, of at least $`T`$ parties and at most the bound of the parameter set |
| | number of blocks, in a batch | picked | 1 to 8 |
| | parameter set, shape, circuit, widths, counts of rows | formed | from the description, the set and the number of blocks |
| | 32 fresh bytes of the coordinator | free | in this request and in each reply that this file names |
| write | recovery data | tested | after step 7 of section 6, on any path; all tests of a read back; the party writes them to its own durable store |
| read back | group name | picked | data under it stand in the party's own durable store, and a new process reads them there; the acknowledgement follows the tests below |
| | description | tested | as above |
| | last view, name of the run, $`\rho`$, $`\mathbf{t}`$, shift, $`N`$ commitments | tested | the party forms the group name from them, and the next two rows test this name |
| | $`N`$ ciphertexts with their MACs | tested | for each $`j`$, the signature of $`j`$ on the name, ciphertext $`j`$ and its MAC |
| | own ciphertext | tested | its MAC on name and ciphertext; all tests so far come before the party decrypts |
| | own opening, own point | formed; tested | from the decrypted seed and the run's name; the opening lies within its cut and opens all 24 rows of the commitment at the party's index |
| load | recovery data | tested | from the party's store or on any path; all tests of a read back; the name is the one that the application names |
| | acknowledgements | tested | signatures of all $`N`$ on the name; the party writes them to its store, with the data |
| | share, public key, $`\mathit{tr}`$, $`\mathbf{A}`$, commitments and keys of peers | formed | from the data that passed; the share is the point plus the shift |
| a coordinator loads | recovery data, acknowledgements | tested | as at a load, on the record of its own operator, except for MAC and opening; before a request it hands the acknowledgements to each party of the set and to its application, sends only a name so formed, and judges on these data |
| a verifier takes a key | $`T`$, $`N`$, parameter set, identity keys in order | trusted | the verifier's own record, which the description must equal |
| | recovery data; public key | free; formed | the verifier forms the group name, and the key from $`\rho`$ and $`\mathbf{t}`$ |
| | acknowledgements | tested | signatures of all $`N`$ on this name; the verifier keeps them with the key and hands them to each party and to its application, since a cheater can give its own to one verifier only |

## 2. Building blocks

| Block | What it is | What it must give |
|-|-|-|
| $`\mathsf{Com}`$ | [BDLOP](https://eprint.iacr.org/2016/997) commitment over $`\mathbb{Z}_P[X]/(X^{256}+1)`$, rank 16, two binding rows, 16 message rows (a longer vector is split, and each part is committed under its own opening), uniform ternary openings of 34 polynomials | statistical binding ($`2^{-1800}`$), hiding under MLWE |
| $`\mathsf{ComKey}`$ | $`\mathbf{B}\mathbf{u} + (\mathbf{B}'\mathbf{a}; \mathbf{a})`$ over the same ring, with 24 rows and $`\mathbf{B}`$ beginning with an identity block, where 6 rows hold $`\mathbf{B}'\mathbf{a}`$, and an opening $`\mathbf{u}`$ of 240 polynomials from a discrete Gaussian of deviation 104,580, cut at $`1{,}534{,}181`$ | binding under MSIS at twice the cut; under a trapdoor key, openings to any message |
| proofs | hash-based zero-knowledge arguments for linear and product relations with ranges, on committed values, under a label that names run, prover and use; at most $`2^{20}`$ bytes | committed values are extracted from oracle queries when they are listed, and no later proof opens any others; soundness $`2^{-224}`$ and simulation $`2^{-254}`$ per hash query, which the proofs take as a [premise](../proofs/moulin-tracked.md#1-model-and-assumptions) |
| pair seeds | one seed for each pair and run, sent under K-PKE of FIPS 203 at module rank 6 ($`\eta_1 = \eta_2 = 2`$, no compression on the first part of a ciphertext, $`d_v = 6`$), with keys made for that pair and run, where G and PRF also take the run and the pair as input, and the noise of a ciphertext also takes the receiver's key | hiding under MLWE; gives pads, sharings of zero and pair values |
| one-time signature | Winternitz, 67 chains of 15 steps on 32-byte values, for a 32-byte hash of the message under a salt of 64 bytes that stays secret until the signature reveals it; each step also hashes its chain, its place and the hash of the party's open seed | one signature; the key is erased at use |
| joint coin | hash of one share from each party, each committed by a hash in the first rounds of the run | a share leaves only after the reply that fixes what the coin tests, and all parties check it against its hash |

Each proof on $`\mathsf{Com}`$ shows a ternary opening, and each proof on $`\mathsf{ComKey}`$ an opening within the cut, with exactly this range. A hash that gives rows or a challenge of a proof takes as input the view (in a session, the values of the stage), the commitments and all values that it tests.

A claim modulo $`q`$ is proved over $`\mathbb{F}_P`$ as an equation of integers. Its values are written in limbs with proved ranges, its quotient by $`q`$ has a proved range of $`\pm 2^{20}`$, and the proved bound on the absolute value of the sum of its other terms, plus $`2^{20}q`$, stays below $`P`$. A commitment fixes a value modulo $`P`$ only, so the proved ranges also keep each value, as its limbs compose it, below $`P/2`$ in absolute value. Such claims are tested on 6 rows if a joint coin gives them, and on 10 if a hash does. Claims modulo $`P`$ take 5 rows of a joint coin, and inside a proof 6 rows of a hash. The rows of a joint coin test only values that were fixed before it.

A claim modulo $`Q`$ (section 5) is too wide for this, and is proved by rounding. Its values are written in limbs with proved ranges. The commitments hold the limbs, so a value above $`P`$ is fixed as an integer before the rows are drawn. A row gives each limb $`x`$ a coefficient $`a_x \in [0, Q)`$, and the party lists its value $`t \in [0, Q)`$ of the row. It proves $`\sum_x\lfloor a_xP/Q\rceil x = \lfloor tP/Q\rceil + \mathsf{sl}`$ modulo $`P`$, for a hidden slack $`\mathsf{sl}`$ whose proved range just covers half the largest sum of the $`\lvert x\rvert`$ and stays under $`2^{24.8}`$. A false claim on the sum of up to 128 parties passes a uniform row with chance under $`2^{-10.1}`$, so these claims take 23 rows.<sup>[computed](../code/calc/gyre/moulin_tracked_engine.py)</sup>

## 3. Runs

Key generation and a batch are both *runs* of one machine. A party sends message $`k + 1`$ only after it has taken reply $`k`$ whole and checked it. It hashes each reply into its *view*, which starts as the hash of the kind of run, the group (in key generation, its description), the set and the request. The coordinator draws fresh bytes for a reply after it has taken the last message of the round, and it hands the reply to all parties before it takes another message or gives the run up.

**Messages and replies.** A message has an *entry* for all parties, parts that the coordinator adds up, parts that only the coordinator reads, and parts for one peer (a K-PKE key or a ciphertext). Each part for a peer stands under a digest in the entry. A reply lists all entries, the sums and any common values, and these enter the view. The reply also hands each party its own parts and, in two steps, a sum for that party alone (dealt points, and rows on tags), which enters no view. A value that a party *lists* stands in its entry, and each party adds listed values itself in every round. The one exception is the total $`Y`$ of section 7. From the commit round on, a message of a run is an entry alone. On each reply a party makes the tests of the tables in this order, each over all parties by rising index, and exits at the first failure: the form and its *own entry*; sums and common values; each other entry; the parts addressed to it; and last the checks on sums. So a key or ciphertext that the network swaps changes its sender's entry in some view, and the commit round fails. The seed of a pair $`i \lt j`$ hashes the run, both indices, the key of $`j`$, and the ciphertext and plaintext from $`i`$.

**Start.**
1. Draw two values of 32 fresh bytes. Hash the first with the stored seed and the request to 64 bytes, hash the result with the second to 48 bytes, and derive from it an *open seed*, a *closed seed* and, in key generation, the share of the coin for $`\rho`$. Erase all else. These, the seeds of pieces and pads, the seed of an opening, the shares of joint coins and the salts of check values have 48 bytes. Digests, views, names, $`\mathsf{sid}`$ and all hashes that a party lists, sends or signs have 64, but for the 32 bytes under the one-time signature.
2. Derive from the open seed every byte sent after the first message and before the commit round, except round tokens, proofs and the commitments of the proof system, whose coins come from the closed seed. Derive from the closed seed the coins of proofs, the one-time key with its salt and a 32-byte *round token* for each round, which heads each message. Nobody else can predict it, so a view that holds it was made after the party answered.
3. Send the *first message*: a hash of the request, the own index and the open seed, the digest of the one-time public key and, in key generation, a hash of the share of the coin for $`\rho`$. The identity key signs these with the start of the view and the index. Its reply holds fresh bytes of the coordinator, and the view after it names the run. Each value that a party derives from the open or the closed seed after this reply reads this name, the keys and noise of K-PKE among them.

**Commit round.** When all checks of the key-free phase have passed, the coordinator's own among them, and every party has sent a last round token:
1. Sign the own view with the one-time key and with the identity key. Here and at each proof, verify the own output before it leaves, and on a failure erase the run and send nothing.
2. Erase the open seed, the closed seed, the one-time key and all values that later steps do not need. A run keeps a key for the coins of later proofs and for later round tokens, which was split from the closed seed at the start and gives nothing else. Send the signatures.
3. Go on only if the reply holds both signatures of all parties on the own view.

**Exit.** Before the commit round, a party whose check fails, or which the coordinator asks, sends its open seed, the number of the last reply taken and whether it complains, and erases the run. No process both exits and commits, and a failed check after the commit round erases the run. A party that stops for a reason of its own, such as a shutdown or a lack of memory, erases the run and sends nothing, since on an exit the replay would identify it.

**Replay.** If a run ends before the commit round, the coordinator asks all parties to exit. If no direct finding (below) names anyone, it reruns each party from its open seed on the replies that it sent, from the second message on, and copies round tokens, proofs and the commitments of the proof system from the messages received. A stop that a party meets while it makes a message, such as a noise out of range, a zero square or a failed key test, counts as a failed check on the last reply, in the replay too. The coordinator identifies a party whose rebuilt message differs from the one received, which went on after a check that fails in the replay, which complained where the replay does not fail on the same reply, or which exited unasked and with no complaint. A party is *silent* if it was asked and never exits, or if its message was missing when the coordinator gave the run up.

**Direct findings.** At any time the coordinator identifies the sender of a message that fails a test which an honest party passes on every view. It makes these tests before it replies. This covers the key step and the images of key generation, which no replay can reach.

**Table B.** Steps of each run. An entry of $`j`$ names $`j`$ by its place.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| start | none | formed | fresh bytes of its own source |
| each reply | its number $`k`$, which is not that of its frame | tested | the next one, in the process that sent the message before it; any other reply is ignored and closes nothing |
| | entries | tested | one for each party of the run, in the layout of this round; values below their moduli; its own entry as it sent it |
| | round tokens of others | free | 32 bytes each |
| | sums, common values | free; formed | below their moduli; they enter the view as received, or by a digest that the party computes; a value that it can compute is equal |
| first reply | first messages | tested | the identity signature of $`j`$ on the start of the own view, $`j`$ and the hashes, which are free |
| | name of the run | formed | the view after this reply |
| keys | K-PKE key of each $`j \gt i`$ | tested | the digest in the entry of $`j`$; all coefficients below 3329 |
| ciphertexts | one from each $`j \lt i`$ | tested | the digest in the entry of $`j`$; each value of the right form decrypts, once |
| | pair seeds; pads, sharings of zero, pair values | formed | as above; streams under the labels of section 1 |
| joint coins | hashes of shares | free | one for each coin of the run, in an entry that stands in the view before the first share leaves |
| | the reply after which its share leaves | tested | the view holds each value that the coin tests, or its digest |
| | shares | tested | the hash that $`j`$ listed, on run, coin and $`j`$; the coin hashes all shares in order |
| a commitment after its digest | its bytes | tested | the digest that $`j`$ listed in the step that the table names |
| each proof | the proof | tested | the reader forms label, view, rows and statement, with commitments and values from the entries of the prover; the ranges of section 2 |
| last token | none | formed | all tests of the key-free phase have passed |
| commit | last tokens | free | one from each party; it has not exited |
| pass | identity signatures | tested | all parties, on the own view |
| | one-time signatures | tested | all parties, on the own view, under the digest and the hash of the open seed that the first reply lists for $`j`$ |
| exit | a request to exit | free | it has not signed the commit; otherwise it ignores the request |
| a stop of its own | none | formed | it erases the run and sends nothing |
| coordinator: a message | frame | tested | the link of the index that owes it; the first one only |
| | layout, ranges, signatures, proofs | tested | as a party tests an entry; also on parts that it adds or reads alone, and on parts for a peer; a failure is a direct finding |
| | a value under a hash or digest of its sender | tested | a part for a peer, a share of a coin, a piece, a pad seed, a commitment; a mismatch is a direct finding |
| | checks on sums | tested | each check that reads public values only; a failure ends the run in a replay, and names nobody |
| coordinator: an exit | open seed | tested | the hash in the first message, on request and index; it has not yet answered the last token; otherwise the exit is dropped |
| | number of the last reply | picked | 0 or a reply that it has sent, and none below the last that this party answered; otherwise a direct finding |
| | complaint | free | |
| coordinator: replay | replies, parts, messages | formed | what it sent to this party and took from it, in memory; whether it asked for the exit before the exit came |
| | tokens, proofs, commitments of the proof system | free | copied from the messages taken |

## 4. Preprocessing functionality

The functionality $`\mathcal{F}_{\mathrm{pre}}`$ states what sections 5 and 7 realise. For a batch of the set $`S`$ it draws a MAC key $`\Delta \in \mathbb{K}_3`$ that nobody knows, a *label key* $`\Delta_i \in \mathbb{K}_5`$ that party $`i`$ alone learns, and blocks of 30 nonces, as the appendix prints them. It shares $`\Gamma`$ and $`\Delta\Gamma`$. For each attempt it draws $`E`$, $`r`$ and the cell bits as the signing layer says, and a mask $`\phi`$ and a multiplier $`\varkappa`$ in $`\mathbb{K}_3`$. Let $`\mathbf{f}`$ list the cell bits, the coordinates of $`\varkappa, \varkappa\Delta, \varkappa\phi, \phi`$ and the constant 1. Party $`j`$ receives

- shares of $`\mathbf{x}`$, $`u`$, $`E + r`$ and $`\mathbf{f}`$, and of the MACs $`\Delta u`$ and $`\Delta(E + r)`$;
- for each $`i \in S`$, *tag shares* $`\mathbf{g}_{j,i}`$ with $`\sum_j \mathbf{g}_{j,i} = \Delta_i\mathbf{f}`$;
- for each $`i \ne j`$, a *pair value* $`\zeta_{ji} \in \mathbb{K}_5^2`$, which $`i`$ receives too.

The adversary picks the shares and keys of corrupt parties, one more share that nobody receives (it holds what the coordinator adds to sums), additive errors on the totals of MACs and tags, and an offset on the copy of $`\Delta_i`$ that an honest $`i`$ receives. It fixes the offsets and its shares of $`\mathbf{x}`$ before honest shares of $`\mathbf{x}`$ and label keys are delivered. It may abort. At the end all honest parties hold one padded commitment $`\mathbf{d}`$ and one list of hashes of pad seeds for each attempt (section 7).

## 5. The engine

The engine opens sums of slot-wise products of random shared vectors, plus linear terms. It is depth-one BGV encryption under a joint key in $`\mathsf{R} = \mathbb{Z}[X]/(X^{16384}+1)`$, modulo a product $`Q`$ of three primes (131 to 139 bits). Since $`P \equiv 1 \pmod{2^{15}}`$, $`\mathsf{R}/P`$ has 16,384 slots. The elements $`\mathsf{a}_0, \mathsf{a}_1, \dots`$ are fixed SHAKE256 streams, $`\mathsf{D}`$ is a power of two, and a symbol with no index $`j`$ is the sum over $`S`$. The entries of a *ternary row* are independent: 0 with chance $`\frac12`$, and $`\pm 1`$ with chance $`\frac14`$ each.

1. *Upload.* Party $`j`$ draws $`\mathsf{s}_j, \mathsf{u}_j, \mathsf{e}_j, \mathsf{e}'_j`$ of deviation 2 (the first two cut at 20) and wide masks $`\mathsf{k}_j, \mathsf{f}_j`$ and the mask of step 3. It lists the salted hash commitment of the proof system to $`\mathsf{s}_j, \mathsf{u}_j`$, to $`\mathsf{k}'_j`$ of step 2 and to that mask, which the proof of step 5 opens and a replay copies. It sends $`\mathsf{b}_j = \mathsf{a}_0\mathsf{s}_j + \mathsf{e}_j`$, $`\mathsf{h}_j = \mathsf{D}\mathsf{s}_j - \mathsf{a}_0\mathsf{u}_j + \mathsf{e}'_j`$ and, for each random vector $`i \ge 1`$, $`\mathsf{c}_{j,i} = \mathsf{a}_i\mathsf{s}_j + \mathsf{v}_{j,i}`$. The noise $`\mathsf{v}_{j,i}`$ is Gaussian of deviation $`10.5P`$ on the coset that makes $`\mathsf{c}_{j,i}`$ vanish modulo the last prime, and the party's share of vector $`i`$ is $`\mathsf{v}_{j,i} \bmod P`$.
2. *Square of the key.* With $`\mathsf{k}'_j = \mathsf{k}_j - \mathsf{s}_j^2`$ and $`\mathsf{f}'_j = \mathsf{f}_j - \mathsf{s}_j\mathsf{e}'_j - \mathsf{u}_j\mathsf{e}_j`$, party $`j`$ sends $`\mathsf{s}_j\mathsf{h} + \mathsf{u}_j\mathsf{b} + \mathsf{D}\mathsf{k}'_j + \mathsf{f}'_j`$. The sum, centred modulo $`Q`$, lies near a multiple of $`\mathsf{D}`$, and the quotient is a public $`\mathsf{O}`$ with $`\mathsf{O} - \mathsf{k}' = \mathsf{s}^2`$.
3. *Norm.* A joint coin gives 256 ternary rows. Each party sends their product with its noise $`\mathsf{v}_j`$ on all vectors of the run, plus a Gaussian mask of its own. The masks do not cancel. A test on the sum makes $`B_{\mathsf{v}}`$ a bound on the norm of $`\mathsf{v}`$.
4. *Opening a product of vectors $`x, y`$.* Put $`\mathsf{d}_0 = \mathsf{c}_x\mathsf{c}_y`$, $`\mathsf{d}_1 = \mathsf{c}_x\mathsf{a}_y + \mathsf{a}_x\mathsf{c}_y`$ and $`\mathsf{d}_2 = \mathsf{a}_x\mathsf{a}_y`$. Then $`\mathsf{d}_0 + \mathsf{d}_2\mathsf{O} - \mathsf{d}_1\mathsf{s} - \mathsf{d}_2\mathsf{k}' = \mathsf{v}_x\mathsf{v}_y`$ modulo $`Q`$, which is linear in each party's secrets. Each party subtracts its own product $`\mathsf{v}_{j,x}\mathsf{v}_{j,y}`$ from its term and moves the product's residue modulo $`P`$ into its linear part, so that all it shows is linear in its secrets. It maps the term $`\mathsf{X}`$ to the torus as $`[P^{-1}\mathsf{X}]_Q/Q`$, adds $`[-Q^{-1}l]_P/P`$ for its linear part $`l`$ and a narrow Gaussian noise, and sends the top $`44 + \beta`$ bits (with $`\beta`$ as below), all by coefficient. The sum is taken modulo 1 and read at the middle of its cells, that is with $`\lvert S\rvert/2`$ steps of the last bit added. It decodes to the nearest multiple $`k/P`$ of $`1/P`$, and the opened value is $`-Qk \bmod P`$.
5. *Check.* It tests the sums as each party received them, and has three repetitions.
   - *Weights.* A second joint coin gives, for each repetition and each ring element of a checked opening, a weight that is a sum of seven signed monomials. Each party sends the weighted sum of its linear parts modulo $`P`$, without the residue of its own products, masked by its share of a spare random vector, one for each repetition, that serves nowhere else.
   - *Rows.* A third joint coin gives, for each repetition, slot weights uniform modulo $`P`$, a scalar uniform modulo $`Q`$ and 46 ternary rows. It also gives four vectors uniform on $`[0, 2^{45})^{256}`$, and 256 more ternary rows.
   - *Claims.* Each is linear in the parties' committed secrets and has a public total. (a) The three key equations, for $`\mathsf{b}`$, $`\mathsf{h}`$ and the sum of step 2, hold under the 256 rows, with errors whose images are short. (b) The sum of step 3 is the summed mask plus the rows of step 3 on $`\mathsf{c} - \mathsf{a}\mathsf{s}`$, tested on the four vectors, three of them inside (c) under the scalar. (c) The masked sums of linear parts are true, tested on the slot weights. (d) The weighted sum of all products less the weighted opened values, plus the masked sum of linear parts less the noise of the spare vector, is $`P`$ times a short vector, tested on the 46 rows.
   - *Proof.* A party sends its shares of (c) and (d), each plus $`P`$ times an integer noise, which for (d) is centred at minus the row on its weighted own products over $`P`$. It lists a second commitment, to these integers and to the images of its errors. A hash of the view then gives 23 combinations of all claims, uniform modulo $`Q`$. The party lists its values of them, and proves that they follow from its commitments and that all committed values lie in their ranges. The range for (d) holds the own products, and the parameters keep all sums from wrapping modulo $`Q`$.
   - *Verdict.* Table C lists its tests.

A *shape* is a parameter set with a size of $`S`$ and 1 to 8 blocks, or with $`N`$ in key generation. It fixes the circuit and all parameters. In each shape no vector enters two products of one opening, and linear parts read random vectors and public values only. Each prime of $`Q`$ has at least 42 bits, and the last is about $`8.2P`$. All noises and wide masks are Gaussian, with widths that follow from the counts of a circuit (Table 2). Read as linear hints, all that one party sends has a total precision below $`3/4`$ on its keys and below $`0.28/P^2`$ on its noise, which is what the proof can simulate.

All openings are checked, those for $`\varkappa\Delta`$ and $`\varkappa\phi`$ among them, since an error of $`-1/v`$ on $`\varkappa\Delta`$ would turn a reject into an accept. The one exception is the last product on a value, which is never opened: a tag, or a MAC on $`\mathbf{x}`$, on $`E + r`$, on $`r_\Gamma`$, on the mask inside $`u`$ or on the mask of a row (section 7, steps 3 and 6). There each party keeps the integer part of $`P`$ times its term of step 4, noise included, as its share, and sends only the next $`\beta`$ bits, for the least $`\beta`$ with $`\lvert S\rvert/2 + 2^{\beta - 4} \lt 2^{\beta - 1}`$. The carry is $`\lfloor(\text{sum} + \lvert S\rvert/2)/2^\beta\rceil`$. Share and carry are then multiplied by $`-Q`$, as in step 4. The adversary can shift such a total by a known error, as section 4 allows. Step 5 leaves these products out, and no honest party tests the tags toward a cheater. So only the norm keeps their $`\beta`$ bits from revealing a share.

**Table C.** The engine, beside Tables A and B. A row names the step that reads the value. Centred means centred modulo $`Q`$.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| all | $`Q`$, $`\mathsf{D}`$, each $`\mathsf{a}_i`$, widths, ranges, bounds, $`\beta`$; the lists of vectors, openings and last products | formed | the shape |
| 1 | none | formed | it uploads all vectors of the run, spare ones and those of last products among them |
| 2 | first commitments | free | one in each entry of the reply to the upload |
| | sums $`\mathsf{b}`$, $`\mathsf{h}`$, $`\mathsf{c}_i`$ | free | modulo $`Q`$, each $`\mathsf{c}_i`$ as a multiple of the last prime; claims (a) and (b) bind them |
| 3 | sum of step 2 | tested | centred, each coefficient lies within $`\mathsf{D}/32`$ of a multiple of $`\mathsf{D}`$, with a quotient of at most $`B_{\mathsf{O}}`$ in absolute value; it forms $`\mathsf{O}`$ |
| | first coin; rows | tested; formed | Table B; its share leaves on a view that holds all first commitments and all $`\mathsf{c}_i`$; the rows cover all vectors |
| 4 | sum of step 3 | tested | centred, of squared norm at most $`27.4B_{\mathsf{v}}^2`$; claim (b) binds it |
| | $`\mathsf{d}_0`$, $`\mathsf{d}_1`$, $`\mathsf{d}_2`$; public factors and terms of linear parts | formed | sums, $`\mathsf{O}`$, listed values and opened values in its view |
| | sum of top bits; opened value | tested; formed | within $`0.49/P`$ of a multiple of $`1/P`$; it decodes the value, which is free until the verdict except for the forms in Tables D and E |
| | sum of $`\beta`$ bits on a last product | free | added over the integers, below $`P`$; the first party forms the carry from it |
| 5, weights | second coin | tested | Table B; its share leaves on a view that holds the sums of all checked openings, and no checked opening follows |
| | weights; spare vectors | formed | one weight for each repetition and each ring element of each checked opening; one spare vector for each repetition |
| 5, rows | masked sums | free | modulo $`P`$, one for each repetition; claims (c) and (d) bind them |
| | third coin; rows | tested; formed | Table B; its share leaves on a view that holds the masked sums and the sums of steps 2 and 3 |
| | own integers and images | formed | each lies in its range, or the party stops |
| 5, proof | sums of (c) and (d) | free | modulo $`Q`$; the verdict tests them |
| | second commitments | free | one in each entry of the reply that holds these sums |
| | 23 combinations; public totals | formed | a hash of the view after this reply, on all claims; sums, opened values, weights and rows in its view |
| 5, verdict | listed values, proofs | tested | 23 values below $`Q`$ from each $`j`$; the proof opens both commitments from the entries of $`j`$, by limbs (section 2), with the ranges of the appendix on $`\mathsf{s}_j`$, $`\mathsf{u}_j`$, $`\mathsf{k}'_j`$, the mask, the images and the integers, and the range on the slack |
| | their sum | tested | it adds the values itself, and they equal the combinations of the totals |
| | sums of (c); sums of (d) | tested | centred, each is a multiple of $`P`$, of absolute value at most $`B_c`$; at most $`PB_d`$ |
| coordinator | uploads, terms, bits, shares of claims | tested | count and modulus, and bits below their power of 2; only a replay tests their values |
| | sums | formed | it adds what it took, and tests sums and proofs as in Table B |

## 6. Key generation

All $`N`$ parties run 22 rounds.

1. The engine draws $`\mathbf{s}`$, computes $`\Gamma`$ and opens the two bits of the key test. A failed test ends the run by exits.
2. After the reply to the upload, party $`i`$ draws a uniform integer mask $`\mathbf{k}_i \in [0, 2^{34})^{2816}`$. The parties open $`\mathbf{s} + \sum_i \mathbf{k}_i`$, read as a centred integer, which does not wrap modulo $`P`$, and $`\Gamma`$ less a uniform mask. These two public values are the *shift*.
3. Party $`i`$ deals $`-\mathbf{k}_i`$ and its share of the mask on $`\Gamma`$ by polynomials of degree $`T - 1`$, modulo $`P`$ and, for the block that masks $`\mathbf{s}_1`$, modulo $`q`$. Each dealt vector also holds fresh masks for the rows of step 4. The value for party $`j`$ is the polynomial at $`j`$ plus a pair pad, in its own field, a dealer sends zero toward itself, and the coordinator delivers sums, added modulo $`P`$. Party $`j`$ first refuses a delivered sum of residues modulo $`q`$ that reaches $`Nq`$. Then it subtracts the pads and adds its own value over the integers, and reduces once. Its share is this point plus the shift.
4. Party $`j`$ commits to its dealing under $`\mathsf{Com}`$, and to its point under both $`\mathsf{ComKey}`$ and $`\mathsf{Com}`$. A joint coin then gives rows that are uniform in their fields. Dealers list the rows applied to their polynomials and receivers to their points, each row plus a dealt mask of its own, with proofs on the commitments. Each listed polynomial, a row plus its mask, is given by exactly $`T`$ coefficients in its field. No mask is listed alone. A dealer's proof reads one committed $`\mathbf{k}_i`$. It shows that this lies in $`[0, 2^{34})`$, and that the listed values at 0 follow, in both fields, from it and the other masks in the committed dealing, which ties the values modulo $`q`$ to those modulo $`P`$. A receiver's proof reads both of its commitments. It shows that they hold one point, and that its listed rows follow, in both fields, from this point and the points of the masks under $`\mathsf{Com}`$. All check that the points lie on the summed polynomial in each field, and that the dealings fit the engine. For this each party first lists $`\mathbf{k}_i`$ less its share of a uniform engine vector, which makes the masks engine values, and the opening of step 2 is a checked opening on them. These lists and all commitments come before the coin. Five more rows act on that vector and on the mask of $`\Gamma`$. The engine makes a checked opening of each row plus an engine mask, each party lists and proves the same form on its committed dealing and its committed share of that mask, and all check the sum.
5. The commit round also opens the shares of the coin for $`\rho`$, and $`\rho`$ is the hash of these shares and of the view that the parties signed, so no signature enters it. The opening of the point's commitment under $`\mathsf{Com}`$ is erased in this round.
6. Party $`i`$ lists $`\bar{\mathbf{A}}\mathbf{k}_i \bmod q`$ in its entry, with a proof on its commitments. Each party adds the $`N`$ images itself and subtracts the sum from the image of the value opened in step 2, which gives $`\mathbf{t} = \bar{\mathbf{A}}\mathbf{s}`$ exactly.
7. The *description* of the group holds $`T`$, $`N`$, the parameter set and $`N`$ distinct identity keys, and each operator approves its hash before the run. The *group name* hashes the description, the last view and the public data, which are the run's name, $`\rho`$, $`\mathbf{t}`$, the shift and the $`N`$ commitments under $`\mathsf{ComKey}`$. Each party encrypts the seed of its opening under its stored seed, with a MAC on the group name and the ciphertext, and signs both with the group name. The *recovery data* hold the description, the last view, the public data and these $`N`$ signed ciphertexts.
8. The coordinator hands the recovery data to each party. The party writes them to its own durable store, reads them back from this store in a new process (Table A), and only then signs an acknowledgement of the group name. Data and acknowledgements are no messages of the run: they may travel on any path, bad ones are dropped with no finding, and a missing acknowledgement counts as silence.
9. A party loads its share, and a verifier takes the public key, only beside all $`N`$ acknowledgements, and both keep them (Table A). Acknowledgements alone do not serve a verifier: the same parties may also have made a key at a lower threshold or beside more cheaters.

**Table D.** Key generation, alongside Tables A to C.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| 1 | opened squares or cubes | tested | not zero and of their form, as [in the signing layer](moulin-signing.md#9-what-a-protocol-must-guarantee); checked openings |
| | bits $`[r \lt P]`$ for the masks of the key test | tested | 0 or 1; checked openings; a mask with no candidate below $`P`$ ends the run as a failed test does |
| | masked statistics; test bits | free; tested | checked openings; both bits are 1 |
| 2, 4 | lists of $`\mathbf{k}_i`$ minus a share of the engine vector | free | entries, before the opening that reads them; each party adds them |
| 2 | shift | free | checked openings; the first is read centred, and its residues modulo $`q`$ are formed from this integer |
| 3 | sum of dealt values | free; tested | elements modulo $`P`$; on the block modulo $`q`$ each lies below $`Nq`$, tested before any pad is removed; no other test reads it before the rows |
| | pads, own value | formed | streams under pair seeds that name field, sender and receiver |
| 4 | commitments to dealings and to points | free | entries, whole or by digest, before the coin; a dealing holds $`\mathbf{k}_i`$, the share of the mask on $`\Gamma`$, the values at 0 of all dealt masks and the shares of the five engine masks; a point under $`\mathsf{Com}`$ also holds the points of all dealt masks, in both fields |
| | rows | formed | one joint coin: 5 modulo $`P`$ and 6 modulo $`q`$ on dealt vectors, and five more |
| | listed polynomials | tested | $`T`$ coefficients each, with $`T`$ from the description; the dealer's proof |
| | listed rows on points | tested | the receiver's proof, on both commitments of $`j`$: one point, and these rows on it; for each row and each $`j \le N`$, the sum of the listed polynomials at $`j`$ |
| | five opened rows | free | checked openings |
| | five listed forms | tested | the dealer's proof, with its list of step 2; they sum to the opened rows |
| 5 | shares for $`\rho`$ | tested | the hash in the first message of $`j`$; read only after the pass |
| 6 | images | tested | below $`q`$; a proof on the dealing of $`j`$, under the $`\bar{\mathbf{A}}`$ of the party's own $`\rho`$ |
| | $`\mathbf{t}`$ | formed | from the shift and the images |
| 7 | last view, public data, group name | formed | the view after the reply to step 6; its listed commitment opens to its point |
| coordinator: 3 | dealt values | tested | below the modulus of their field, and zero toward their dealer |
| coordinator: 7, 8 | signed ciphertexts; acknowledgements | tested | on the group name that it forms itself; a bad signature in step 7 is a direct finding |

## 7. A batch

The parties of $`S`$ run 19 rounds for 1 to 8 blocks.

1. *Pieces.* A party's local part of a nonce is a *piece*: a uniform vector $`\mathbf{p}^{(i)}`$ modulo $`P`$ with three more entries for the masks of step 6, its $`\mathsf{Lift}`$ $`\bar{\mathbf{y}}^{(i)}`$ with the dither, a pad seed $`\mathsf{sd}_i`$, the padded commitment $`\mathbf{d}_i = \bar{\mathbf{A}}\bar{\mathbf{y}}^{(i)} + \mathsf{XOF}(\mathsf{sd}_i)`$, the hash of $`\mathsf{sd}_i`$, and a commitment under $`\mathsf{Com}`$ to $`\mathbf{p}^{(i)}`$ and $`\bar{\mathbf{y}}^{(i)}`$. A party makes 38 pieces for each block of 30 attempts. It first sends the hash of each piece's seed, expands the piece from that seed and the view after the reply, which holds fresh bytes of the coordinator, and then sends a digest of the padded commitment, the hash of the pad seed and the digest of the commitment.
2. *Audit.* The next reply holds fresh bytes of the coordinator, and a hash of the view picks 8 pieces per block for each party. The party opens their seeds, the coordinator recomputes them, and they never serve. If the batch ends after this reply and before the coordinator has found a party's audit right, it recomputes the picked pieces from the open seed in that party's exit, also beside a direct finding. A miss is a failed audit, and a party with no such exit has *withheld* its audit. The other pieces go in order to the attempts that are not void (step 3), and those left over are erased.
3. *Circuit.* The engine computes the values of section 4 with uniform masks $`\mathbf{r}_s, r_\Gamma`$ in place of $`\mathbf{s}`$ and $`\Gamma`$. An attempt that gets no mask $`r \lt P`$ is void, and all drop it on the opened bits. For each attempt the engine makes a checked opening of $`\sum_{k \lt 11} g x_k r_{s,k}^\ast`$ less a fresh mask. Each party adds a share of zero to its shares of $`\mathbf{r}_s, r_\Gamma`$ and of five masks that the engine draws, commits to the results under $`\mathsf{Com}`$ and lists the digest. A *joint* coin then gives five uniform rows. The engine makes a checked opening of each row plus its mask, each party lists the same form on its committed shares, and all check that the lists sum to the opened totals. A coordinator that knew these rows ahead could shift the key in $`u`$ unseen, and so bend the test.
4. *Move.* For each attempt a party adds a share of zero to its shares of $`\mathbf{x}`$ and of the three masks for the rows on $`\mathbf{x}`$ (step 6). It sends the result less $`\mathbf{p}^{(i)}`$, and $`\mathbf{p}^{(i)}`$ becomes its share. It also sends $`\mathbf{d}_i`$, and lists the hash of the pad seed and the digest of the commitment. The coordinator keeps the sum of the moves as the term $`\mathbf{x}^{\mathrm{pub}}`$, which it never sends, and returns the hashes and $`\mathbf{d} = \sum_i \mathbf{d}_i + \bar{\mathbf{A}}\bar{\mathbf{y}}^{\mathrm{pub}}`$.
5. *Labels.* For each attempt party $`i`$ draws a uniform *reject label* $`K_i \in \mathbb{K}_5`$ and sends the hashes, on the attempt and its own index, of $`K_i`$ and of the *accept label* $`K_i + \Delta_i`$. Both hashes take one label. A party sends them also if they are equal. They then count as a failed check on sums, at the coordinator before its reply and at their sender on the next reply, which only a replay settles.
6. *Consistency.* Each $`j`$ has sent its share of $`\Delta_i`$ under a pad toward $`i`$, and $`i`$ never sends its own. The sum toward each $`i`$ stands among the sums of a reply before the move. The engine also gives each party a share of $`\Delta`$ and, for each attempt, masks for the rows below with their MACs and tags. The share of $`\mathbf{x}`$ and its three masks are the piece, under the commitment of step 1, and the shares that step 3 committed stay under that commitment. Each other share that the batch will keep, the other eight masks and the MACs and tags of all masks among them, and never the share of the key, gets a sharing of zero added and is committed under $`\mathsf{Com}`$. The pair values in both directions and the reject label are committed too, with no sharing of zero. All digests are listed, and a hash of the view, with fresh bytes of the coordinator, then fixes rows that are uniform over $`\mathbb{F}_P`$. Each attempt has rows, masks and checks of its own.
   - *Values.* Each party lists the rows applied to its committed shares, plus its committed masks: three rows on $`\mathbf{x}`$, three on the other values under MACs ($`r_\Gamma`$ among them, in each attempt), and five on $`\mathbf{f}`$. The coordinator adds the rows on $`\mathbf{x}^{\mathrm{pub}}`$ and the sums of the moved masks, one to each row, so a false move shows in the total. Call a total $`Y`$.
   - *MACs.* For the first six rows a party forms the row on its MAC shares, plus its share of the mask's MAC, less $`Y`$ times its share of $`\Delta`$. It lists a salted hash of these check values one round before it lists the values, which must sum to zero.
   - *Tags.* The five rows on tags for $`i`$ also cover the pair values toward $`i`$, as tags of the value 0. They go to $`i`$ alone, hidden by pair pads that sum to zero and lie inside the committed tag shares. Party $`i`$ adds its own row, which it never sends, and checks in private that the total is $`\Delta_i Y`$.
7. *Commit round* (section 3).
8. *Key step.* Party $`i`$ lists $`L_i(\mathbf{s}^{(i)}, \Gamma^{(i)}) - (\mathbf{r}_s^{(i)}, r_\Gamma^{(i)})`$ once, in its entry, with a proof against its commitment under $`\mathsf{ComKey}`$ and the commitment to its masks from step 3. The proof also shows that the five values listed in step 3 follow from that commitment. Each party adds all values itself. The sum $`(\mathbf{s} - \mathbf{r}_s, \Gamma - r_\Gamma)`$ turns the shares of step 3 into shares of $`u`$ and $`\Gamma`$ with their MACs, by local linear steps.

**Table E.** A batch, alongside Tables A to C. Here and in Table F *the load* is the one under the group name of the request. Only the coordinator reads the hashes and digests of step 1, the opened seeds, the moves and the hashes of labels.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| 1 | $`\mathbf{A}`$, the view that pieces read | formed | the load; the reply to the hashes of seeds |
| 2 | picks | formed | the view, once in a batch; a picked piece is struck off before its seed leaves |
| 3 | opened squares | tested | as in Table D |
| | bits $`[r \lt P]`$ | tested | 0 or 1; checked openings; void attempts, the numbers of attempts and the piece of each party for each attempt follow from them and the picks |
| | other opened values | free | checked openings |
| | carries of last products | free | unchecked (section 5) |
| | digests of commitments to masks | free | entries, before the coin |
| | five rows | formed | a joint coin |
| | five listed forms | tested | they sum to the opened rows; the proof comes in step 8 |
| 4 | sum toward each $`i`$ | free | a common sum, in the view before the move leaves; $`i`$ forms its copy of $`\Delta_i`$ from it, its pads and its own share |
| | $`\mathbf{d}`$; hashes of pad seeds, digests of commitments to pieces | free | one for each attempt; one for each attempt and party, in entries; kept as they entered the view |
| 5 | own hashes of labels | formed | they differ |
| 6 | digests of commitments | free | entries, in the view that the rows read |
| | rows | formed | a hash of this view, for each attempt |
| | listed rows, totals $`Y`$ | free | $`Y`$ is a common value, and no party tests it against the lists |
| | hashes of check values | free | entries, in the view before its values leave |
| | check values, salts | tested | the hash that $`j`$ listed, on run, attempt and $`j`$; each sum is zero |
| | sum of rows on tags toward itself | tested | with its own row it is $`\Delta_iY`$, for its own copy of $`\Delta_i`$ |
| 8 | own share, $`L_i`$ | formed | the load and $`S`$; only after the pass, and once |
| | commitments to masks | tested | the digests of step 3 |
| | key steps | tested | a proof on this commitment and on the commitment under $`\mathsf{ComKey}`$ that the load gave for $`j`$, with shift, $`L_j`$, and the rows and five forms of step 3 |
| coordinator: 1 | hashes of seeds, digests of pieces | free | 38 for each block |
| coordinator: 2 | opened seeds | tested | the picks that it forms; each meets its hash, and its piece meets its digest; else a failed audit, which is a direct finding |
| coordinator: 2, at an early end | picked pieces | formed; tested | from the open seed of an exit that passed; each meets its digest, else a failed audit; with no such exit the audit is withheld |
| coordinator: 4 | moves; $`\mathbf{d}_i`$, hash of the pad seed, digest of the commitment | free; tested | the digest of the piece that serves this attempt |
| coordinator: 5 | hashes of labels | tested | they differ; else a failed check on sums |
| coordinator: 6 | shares of $`\Delta_i`$ and rows on tags toward $`i`$ | free | from each $`j \ne i`$; it keeps them, and forms each $`Y`$ from the lists and the moves |

## 8. Signing

Attempts enter their first stage once the reply to the key step has passed. A session spends one attempt, on the link of its batch. The stage of an attempt only moves forward: a party sets the next stage before its answer leaves, and each session ends by erasing the attempt, on the coordinator's word or when the batch is dropped. Write $`Y_c(u, \Gamma)`$ for the linear form in section 7.1 of the signing layer, so that $`v = Y_c(u, \Gamma) + E + r`$.

**Round 1.** On an approval of the application, compute $`\mu`$ for pure ML-DSA, set $`\mathsf{sid} = H(\text{key}, \text{run}, \text{attempt}, \mu)`$ and send $`\mathsf{sd}_j`$.

**Round 2,** on the pad seeds of all of $`S`$.
1. Set $`\mathbf{w} = \mathbf{d} - \sum_i \mathsf{XOF}(\mathsf{sd}_i)`$ and run $`\mathsf{Pick}`$ on $`\mathsf{rd}(\mathbf{w})`$. If it returns $`\bot`$, end.
2. Send $`v_j = Y_c(u_j, \Gamma_j) + (E + r)_j`$ and $`\hat{v}_j = Y_c((\Delta u)_j, (\Delta\Gamma)_j) + (\Delta(E + r))_j + \phi_j`$.

**Round 3,** on the totals $`(v', \hat{v}')`$.
1. The *masked verdict* $`\hat{b} = b(v') + \varkappa\hat{v}' - \varkappa\phi - v'\varkappa\Delta`$ is a linear form in $`\mathbf{f}`$. It equals $`b + \varkappa\delta`$ for the check value $`\delta = \hat{v}' - \phi - \Delta v'`$. Let $`\mathcal{L}`$ be the form $`\iota(\hat{b})`$, with coefficients in $`\mathbb{K}_5`$.
2. Set $`V = H(\mathsf{sid}, \tilde{c}, v', \hat{v}') \in \mathbb{K}_5^2`$. For $`i \ne j`$ set $`\ell_{j,i} = \mathcal{L}(\mathbf{g}_{j,i}) + \langle V, \zeta_{ji}\rangle`$, and set $`\ell_{j,j} = \mathcal{L}(\mathbf{g}_{j,j}) - \sum_{i \ne j}\langle V, \zeta_{ij}\rangle + K_j`$.
3. Send the share $`\hat{b}_j`$, all $`\ell_{j,i}`$, and $`\mathbf{z}^{(j)} = \mathbf{y}^{(j)} + cL_j\mathbf{s}_1^{(j)}`$ encrypted under a stream keyed by $`\mathsf{sid}`$, $`j`$ and $`K_j + \Delta_j`$. The stream is added modulo $`q`$.

**Combine.** In round 2 the coordinator adds $`Y_c(\sum_k g x^{\mathrm{pub}}_k (s_k - r_{s,k})^\ast, 0)`$ to the sum of the $`v_j`$, and nothing to the MAC value, whose shares were never moved. Now it sums $`\ell_i = \sum_j \ell_{j,i}`$, which is $`K_i + \Delta_i\iota(\hat{b})`$ if all parties saw one view.
1. If each $`\ell_i`$ meets the hash of the accept label, decrypt and run $`\mathsf{Assemble}`$. On $`\bot`$, ask for the response proof.
2. If each meets the hash of the reject label, the attempt is rejected.
3. Otherwise ask for the label proof on the first $`i`$ whose label does not meet the hash that $`\hat{b}`$ calls for (neither hash, if $`\hat{b}`$ is no bit), or on the first party if there is none.

## 9. Blame in a session

The coordinator sends at most one request for an attempt. A party answers once and erases the attempt before its answer leaves. It proves statements about the values that its stage holds, so it proves what it sent.

- *Label proof.* The party sends its commitments to tagged values, tag shares and pair values. It proves that $`\hat{b}_j`$ and $`\ell_{j,i}`$ follow from them, and so do the rows on them that it gave in section 7. If $`\hat{b}`$ is not a bit, it also sends its other commitments of steps 1, 3 and 6 for this attempt and for the batch. It proves $`v_j`$ and $`\hat{v}_j`$ on them, with its six rows on values under MACs and its check values, on its committed share of $`\Delta`$. The commitment to tagged values also holds the party's own $`K_j`$, which is never shown, and $`i`$ proves nothing on its own rows on tags. A commitment that does not meet its digest counts as a failed proof. Each party whose proof fails is identified. If all answered, none failed and $`\hat{b}`$ is a bit, party $`i`$ is identified. A party that does not answer is silent, and in every other case nobody is identified.
- *Response proof.* The request carries the party's own accept label. The party sends nothing unless the label is right and its response encrypts to what it sent. It proves that $`\mathbf{z}^{(j)}`$ follows from its piece, which fits its listed rows, and from its point under $`\mathsf{ComKey}`$ plus the shift. If all checks pass, the attempt failed by chance (too many hints, or the bound on $`\mathbf{z}`$) or through a false piece that the audit missed, and nobody is identified.

**Table F.** Sessions and blame. A request that fails a test gets no answer and changes no stage.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| each request | attempt | picked | one of this batch, not void and not erased, in the stage that the round needs |
| round 1 | context, message | tested | fields of the request; the application approves these bytes together with the group name of this batch; no context of the identity key |
| | $`\mu`$, $`\mathsf{sid}`$ | formed | from the loaded key |
| round 2 | pad seeds | tested | one for each party of $`S`$, its own from memory; the hash that step 4 listed for $`j`$ and this attempt |
| | $`\mathbf{d}`$, $`\mathbf{w}`$, offset, $`\tilde{c}`$, $`c`$ | formed | memory of the batch and $`\mathsf{Pick}`$ |
| round 3 | $`v'`$, $`\hat{v}'`$ | free | coordinates in $`[0, P)`$ |
| | admitted cells, $`\mathcal{L}`$, $`V`$ | formed | from these totals, the parameter set and the stage |
| end | a word of the coordinator | free | it erases the attempt, or the batch |
| request for a proof | kind | picked | response proof, or label proof with or without the values of round 2; after round 3, one for an attempt |
| | index $`i`$, in a label proof | picked | a party of $`S`$ |
| | accept label, in a response proof | tested | equal to its own, in constant time |
| | own response | formed | under this label it encrypts to what it sent |
| | statement | formed | values that it sent and took in this attempt and batch; never its own rows on tags |
| coordinator: a session | group name, context, message | trusted | its caller; one request of each round for all of $`S`$ |
| | attempt | formed | one that it has not used |
| | $`\mu`$, $`\mathsf{sid}`$, $`\mathbf{w}`$, the pick, its public terms | formed | as a party forms them, with $`\mathbf{x}^{\mathrm{pub}}`$, $`\bar{\mathbf{y}}^{\mathrm{pub}}`$ and the sum of the key steps from memory; on $`\bot`$ it ends the attempt |
| coordinator: round 1 | pad seed | tested | its hash; a miss is a direct finding |
| coordinator: rounds 2, 3 | $`v_j`$, $`\hat{v}_j`$, $`\hat{b}_j`$, one $`\ell_{j,i}`$ for each $`i \in S`$, ciphertext | free | form and range, else a direct finding; it forms the totals, and keeps each share |
| combine | $`\ell_i`$ | tested | the two hashes that $`i`$ sent in step 5 for this attempt |
| | responses | free | each ciphertext minus its stream, modulo $`q`$ |
| judge a proof | commitments | tested | the digests that $`j`$ listed in section 7 |
| | proof | tested | the statement is formed from its load, its replies and the messages that $`j`$ sent on its link, and in a response proof from the response that it decrypted |
| new request | set | picked | as in Table A, with no party that it has identified; the three duties below |

The bound on spoiled attempts rests on three duties of the coordinator. It keeps at most one audit open for each party, and holds back the reply of step 2 of another batch until that audit ends. It counts a withheld audit against its party, bars identified parties from new batches, and opens no further session on their batches. And it ends a batch only in a pool of prepared attempts, in a replay, or by giving it up on record. Silence is never a finding: by dropping frames, the network can force it on an honest party, and a withheld audit with it.

## 10. Operational requirements

| Duty | If it is broken |
|-|-|
| A process, batch or attempt is never copied, rewound or resumed. | Two responses on one nonce give the key. |
| The fresh bytes of each start are uniform, are never stored, and are erased. | A leaked seed reveals past runs. If both draws repeat on a replayed request, an exit in one run reveals the open seed of another, whose key step then [reveals the share](../security/randomness-other.md#tracked-moulin) with no leak. |
| No process both exits and commits, and the key step waits for the one-time signatures of all parties. | An opened mask and the key step together give the share. |
| A delivered sum is reduced once, after the pads are removed over the integers. | A [wrap leaks bits of the key](../ideas/across/key-leaks.md). |
| Links are authenticated in each direction, with one key per run that is not derived from the stored seed. | An honest party can be identified as a cheater. |
| A link never resumes in another process, and the coordinator opens one link for each index and run. | Two processes answer for one party, which is then identified or counts as silent. |
| The coordinator loads the group as Table A says. | A false copy under the true name makes it identify an honest party. |
| A party stores the recovery data durably before it acknowledges them. It keeps what it has written even if the run seems to have failed, since a cheater or the network can hold an acknowledgement back and give all $`N`$ to a verifier later. Parties and verifiers keep all $`N`$ acknowledgements. | The key is lost, or one lost seed stops all signing. |
| The expansion of an opening from its seed stays exact to the bit for the life of the key. | The share no longer loads. |
| An approval of a description serves one key generation, and operators bound their number. A start spends the approval even if the next frame is dropped, so the network can spend all of them with no finding. | The margin falls by a bit at each doubling. |
| An application serves requests only from coordinators that it accepts. | Whoever reaches a party can start batches, which cost work and count as attempts in the proof. |

## Appendix: parameters

The bounds in the proofs use the [lopsided key](moulin-signing.md#appendix-the-variant-with-a-lopsided-key) of the signing layer's appendix, with other forms of some of its steps. Where sections 6 to 8 name $`\mathsf{Lift}`$, $`\mathsf{Pick}`$ or the key test, the forms below take their place.

- *Nonce.* A block has 84,480 coordinates and serves 30 attempts. An entry takes 14 signs $`\mathbf{e}`$ and three bits, which select $`\langle\mathbf{a}_1, \mathbf{e}\rangle, \dots, \langle\mathbf{a}_4, \mathbf{e}\rangle`$ with probabilities $`\frac12, \frac14, \frac18, \frac18`$. The mixer is the Kronecker product of the Paley matrices of the second kind of orders 220 and 12 with the Sylvester matrix of order 32. Each mixed coordinate is multiplied by one more fresh sign, as in step 4 of $`\mathsf{Block}`$. The variance is the same $`\sigma_x^2`$, and a coordinate costs 18 squares and four products.
- *Lift.* A party rounds $`q[\Lambda\mathbf{p}^{(i)}]_P/P`$ plus a fine-grained Gaussian of variance 6.25, and adds a discrete Gaussian on the integers for the rest of its dither.
- *Pick.* It reads $`\mathbf{w}`$ unrounded. A public score chooses one of $`2^{13}`$ offsets, and 64 candidates for $`\mathbf{w}_1`$ differ in the six coefficients nearest an edge. The first candidate whose challenge passes the filter is taken. [Theorem 3](../proofs/moulin-tracked.md#2-signing-with-ideal-preprocessing) is sketched for each score, rule for ties and order that reads no value of the hash at a candidate. The rate of signing depends on them.
- *Key test.* Each statistic is opened under a mask, and one bit says whether it lies in a window of whole cells. The windows are chosen so that each value that they let pass lies inside the caps. Then a key outside the caps passes only where a statistic wraps modulo $`P`$, as the second can when read on $`\Gamma`$. The proof takes $`2^{-126}`$ a run for this chance as a premise.
- *Mask.* A batch of $`a`$ attempts makes $`a + \lfloor a/10\rfloor + 8`$ candidates for $`r`$, and those below $`P`$ go to the attempts in order.
- *Window.* With $`\mathsf{U} = 6\sigma_x^2`$ it runs from $`9B\mathsf{U} + 4J`$ to $`\Omega - 16.8B\mathsf{U}`$. Of the cells that $`\mathsf{Admitted}(v)`$ takes for this window, a fixed count of cyclically consecutive ones is kept, from the cell that gives the least values of $`v - r`$. The last set joins cells in pairs, and takes a pair only if it takes both cells.
- *Cell bits.* In their place $`\mathbf{f}`$ lists 96, 60, 60 or 30 sums of this count of consecutive cell bits, in the four sets. Each other such sum is a constant less some of these.
- *Autocorrelation.* The two parts of $`\Gamma`$ are dealt and stored apart, and the key step applies the scales.

```text
a1 = (-639, -730,  166,   93,  579, -476, -371, -731, -1011,  -148,  -64, -272,  304,  148)
a2 = ( 124, -499, -573,  258,  343,  678, -905, -678,  -474, -1811, -503,  450, -257, -679)
a3 = (-344,  230, 1057, 2000, 1124, -344,  320,  680,  -461,   648, -305, -180, -347, -165)
a4 = ( 997,  687,  848,  687,  998,  686, -369,  848,   996,   558, -848,  475, -765,  995)
```

**Table 1. Parameter sets.** $`B`$ is [computed](../code/calc/gyre/moulin-tracked.py) from the caps. A party's dither has variance $`F_j^2/T_c`$ in part $`j`$. It splits as in condition 5 of the signing layer, which leaves $`\sigma_r`$ for smoothing.<sup>[computed](../code/calc/gyre/moulin_tracked_engine.py)</sup> The caps are on $`\Gamma`$.

| bound on $`\lvert S\rvert`$; $`T_c`$ | $`g_1, g_2`$ | $`F_1`$; $`F_2`$ | $`\sigma_r`$ | caps | $`B`$ | cells |
|-|-|-|-|-|-|-|
| 16; 8 | 3, 20 | 28,290; 9,220 | 4,245; 2,963 | $`2.560 \cdot 10^6`$; $`3.88 \cdot 10^{11}`$ | 0.03789 | 72 of 120 |
| 32; 32 | 4, 20 | 64,610; 10,230 | 9,182; 1,193 | $`3.281 \cdot 10^6`$; $`6.25 \cdot 10^{11}`$ | 0.04284 | 60 of 120 |
| 64; 64 | 4, 24 | 76,440; 14,670 | 6,720; 1,442 | $`4.001 \cdot 10^6`$; $`9.22 \cdot 10^{11}`$ | 0.04728 | 60 of 120 |
| 128; 128 | 5, 30 | 101,400; 18,780 | 7,127; 1,391 | $`6.251 \cdot 10^6`$; $`2.25 \cdot 10^{12}`$ | 0.05909 | 30 of 60 |

With the standard key, the nonce above and otherwise the signing layer's own steps and tables, the engine draws trits in key generation, the design's own hashes are cSHAKE256 with a customization string, and sections 3 to 9 stand. [Three lemmas](../proofs/moulin-tracked-stock-key.md) treat the masked key and the honest signers of this variant. A second format outputs ML-DSA-87 signatures under a uniform ternary key, with 22 attempts per block. It takes $`\mathsf{ComKey}`$ with 30 rows and an opening of 300 polynomials. This file fixes no scales, dithers, caps or cells for it, and [no theorem covers it](../proofs/moulin-tracked.md#6-what-is-open).

**The engine.** [A script](../code/calc/gyre/moulin_tracked_engine.py) holds the counts of each circuit, in the forms above, and the rule that turns them into $`Q`$, $`\mathsf{D}`$, widths, ranges and bounds. The two formats have 3,539 shapes, with up to 1,075 vectors and nine moduli. Put $`n = 16{,}384`$, and let $`m`$ be $`n`$ times the number of vectors. One vector enters at most $`\mathsf{use}`$ products, where a square counts four. The symmetric matrix that counts the checked products of each two vectors, with 2 for a square, has norm at most 3. An honest party's noise has norm at most $`B_1 = 10.5P(m + 20\sqrt{m} + 180)^{1/2}`$, except with chance $`2^{-143}`$, and $`27.4B_{\mathsf{v}}^2 = 1.76 \cdot 256\lvert S\rvert(\sigma_3^2 + B_1^2/2)`$.

**Table 2. Widths of the engine.** The precisions hold against the largest multipliers that the checks let through: noise of norm $`B_{\mathsf{v}} + B_1`$, keys with coefficients up to $`20\lvert S\rvert`$ and key errors of norm $`3.15 \cdot 2^{12}\lvert S\rvert`$. They need two bounds on the norms of ternary rows, which fail with chance under $`2^{-127}`$ a run.<sup>[computed](../code/calc/gyre/moulin_tracked_engine.py)</sup>

| Value | Deviation | Precision |
|-|-|-|
| mask of step 3 | $`\sigma_3 = \sqrt{5}P(\sqrt{m} + 64)`$ | $`0.10/P^2`$ |
| noise of step 4, times $`Q`$ | $`(n \cdot \mathsf{use}/0.24)^{1/2}(B_{\mathsf{v}} + 2\lvert S\rvert^{1/2}B_1)`$ | at most $`0.067/P^2`$ |
| integers of (c) | $`\frac12P\sqrt{300m}`$ | $`0.01/P^2`$ |
| integers of (d), cut at 10.5 deviations from their centre | $`21(B_{\mathsf{v}} + B_1)(187.1n/0.05)^{1/2}`$ | $`0.05/P^2`$ |
| $`\mathsf{k}_j`$ | $`2^{18.8}\lvert S\rvert/\sqrt{0.095}`$ | at most 0.08 |
| $`\mathsf{f}_j`$ | $`3.06 \cdot 2^{12}\lvert S\rvert(n/0.106)^{1/2}`$ | at most 0.12 |

Let $`R_c, R_d`$ be the proved ranges of a party's integers in (c) and (d), and $`R_{\mathsf{k}}, R_{\mathsf{f}}`$ those of $`\mathsf{k}'_j`$ and of the images of $`\mathsf{f}'_j`$. The proved range is 20 for $`\mathsf{s}_j, \mathsf{u}_j`$ and $`2^{12}`$ for the images of $`\mathsf{e}_j, \mathsf{e}'_j`$. Let $`\sigma_4, \sigma_d`$ be the deviations in the second and fourth rows of Table 2, and $`p`$ the script's bound on the sum, over checked openings of one ring element, of the squared number of products. Put $`\mathsf{own}(k) = 39.72\sqrt{7p}(6.7kB_0^2/P + \sqrt{n})`$, with $`B_0`$ the value of $`B_1`$ at $`m = n`$. Then $`B_d = 7.45\lvert S\rvert^{1/2}\sigma_d + \mathsf{own}(\lvert S\rvert)`$, the range $`R_d`$ just covers $`10.5\sigma_d + \mathsf{own}(1)`$, and $`R_c`$, $`R_{\mathsf{k}}`$ and the ranges on the images and on the mask of step 3 cover at least 14.2 deviations. The check is sound under three conditions, and a fourth keeps the error of a carry known.

1. For (a): $`123 \cdot 2^{12}\lvert S\rvert^2\sqrt{n} + 2\lvert S\rvert R_{\mathsf{f}} \le 15\mathsf{D}/32`$, and $`Q \gt 2\mathsf{D}(2B_{\mathsf{O}} + 1)`$ with $`B_{\mathsf{O}} = \lvert S\rvert R_{\mathsf{k}} + 400n\lvert S\rvert^2`$.
2. For (b) and (c): $`Q \gt 4B_c + 4P\lvert S\rvert R_c + 2P`$ with $`B_c \ge \frac12P\sqrt{m}B_{\mathsf{v}} + P`$.
3. For (d), with under $`2^{20}`$ checked openings: $`Q \gt 14(B_{\mathsf{v}}^2 + P/2) + P(4B_d + 4\lvert S\rvert R_d + 7 \cdot 2^{20} + 2)`$.
4. For carries: $`Q \gt 8(B_{\mathsf{v}} + 2\lvert S\rvert^{1/2}B_1)^2 + 8\lvert S\rvert B_1^2 + 192P\lvert S\rvert\sigma_4`$, which keeps the summed noise under $`1/16`$ of a step.

All four hold on all shapes, the third with 0.02 bit of room at the least.<sup>[computed](../code/calc/gyre/moulin_tracked_engine.py)</sup> The counts of the circuits are a [premise](../proofs/moulin-tracked.md#1-model-and-assumptions) of the proofs. The variant on a stock key has other circuits, whose counts are open.
