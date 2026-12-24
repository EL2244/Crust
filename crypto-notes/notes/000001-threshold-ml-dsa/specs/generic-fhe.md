# Specification: the whole signer under threshold FHE

This file specifies set-up, signing and resharing for a threshold signer that runs all of ML-DSA-65 signing under threshold FHE and produces a signature for stock ML-DSA-65 (unmodified FIPS 204). The tests that each step applies to its inputs are also given here. [The proofs](../proofs/generic.md) of this signer depend on this specification.

The ML-DSA secret key is encrypted under a homomorphic encryption scheme. Each party holds a share of the decryption key. For signing, every party evaluates the stock signing algorithm on that ciphertext locally. Next, it returns its decryption share for each output bit, flooded with noise, masked as the form requires, and accompanied by a proof of correctness. The signature is recovered from enough answers that pass verification.

Tables A, B and C give the inputs of each step, together with the test applied to each one:

- Table A covers set-up, loads and names.
- Table B covers answers and Combine.
- Table C is for [resharing](#reshare), the step that transfers the key to a new list and threshold by way of a shared log. [The resharing proof](../proofs/generic-resharing.md) analyses resharing in the form given in this file.

No parameter set is fixed.

## Conventions

Algorithm numbers are those of FIPS 204. $`\mathsf{Enc}`$ and $`\mathsf{Eval}`$ belong to a levelled homomorphic encryption of GSW type with prime modulus $`P`$ and decryption key $`\mathbf{k}`$. $`\mathsf{PRF}`$ and $`F`$ are pseudorandom functions, and $`F`$ has values in $`\mathbb{Z}_P`$. $`G`$ hashes to vectors over $`\mathbb{Z}_P`$ of the length of $`\mathbf{k}`$ and is called in the clear. $`\mathsf{Hash}`$ is a collision-resistant hash. The security proofs take $`G`$ as a random oracle that is neither SHAKE256 nor SHAKE128, which FIPS 204 also names G. The circuit evaluates Keccak, so $`G`$ lies outside the SHA-3 family, or the forms that call it stand on rung 4b. The proof $`\pi_i`$ on an answer is non-interactive and never fails on a true statement and its witness. It is sound and zero knowledge for many statements, chosen after its one reference string. Commitments hide, and encryption under an epoch key is secure against chosen plaintexts. All values of $`\mathsf{PRF}`$, $`F`$ and $`G`$ are drawn exactly, by rejection on integers from an output stream (for $`F`$, up to [a bound on tries](#parameters)), and each tuple that enters them, $`\mathsf{Hash}`$ or a signature is encoded injectively: a tag for its kind, each field with its length, and sets sorted with no repeats. Each encryption and each commitment takes independent coins, at a dealer and inside both functions. Parties have indices in $`1, \dots, N`$, and $`\lambda_i^A`$ is the Lagrange coefficient of $`i`$ at zero for the set $`A`$.

Two choices are fixed at set-up for the life of the key. The *form* is unmasked, zero-share, zero-share with a named signer set, or pairwise. Requests name a set in the last two forms and never in the first two. The *format* of an answer is long, short or named (see [short answers](#short-answers)).

## Parameters

| Name | Value | Reason |
|-|-|-|
| $`N`$ | the largest committee, fixed at set-up | the modulus grows as $`N \log N`$ bits |
| $`\Lambda`$ | $`(2N)^N`$ | bounds $`N! \lambda_i`$ and $`N!/\lambda_i`$ |
| $`L`$ | 26,473 | a signature of 3,309 bytes and a failure flag |
| $`B_0`$ | bound on an error of the encryption | the error distribution has exactly this support, so $`B'`$ never fails |
| $`m_0`$ | the rows of the binary $`R`$ of a fresh ciphertext | enters $`B'`$; the leftover-hash term $`\varepsilon_{\mathrm{hash}}`$ of [the bound](../proofs/generic.md#4-the-main-theorem) is small only if $`m_0`$ well exceeds $`\log_2 P`$ times the length $`n + 1`$ of $`\mathbf{k}`$; [the theorem on resharing](../proofs/generic-resharing.md#2-the-theorem) takes $`m_0 \ge 256`$ and $`P^n \ge 2^{256}`$ |
| $`B'`$ | bound, which never fails, on the noise after evaluation, divided by $`(N!)^2`$ | formed from $`B_0`$, $`m_0`$ and the evaluator, whose digits are binary ([read-out at any scale](../proofs/generic-short-answers.md#1-read-out-at-any-scale)) |
| $`B_\chi`$ | bound on an LWE error | used by the proof of the zero-share mask |
| $`B_{\mathrm{sm}}`$ | $`2^{192} N L \Lambda \max(B', B_\chi)`$ | statistical flooding, so it sets no cap on signatures |
| $`P`$ | a prime above $`4((N!)^2 B' + N\Lambda B_{\mathrm{sm}}) + 2`$ | every bit decodes |
| loop bounds | 814 attempts; 221 bytes for SampleInBall | FIPS 204, Appendix C, Table 3 ([NIST's list of potential updates](../references.md#fips204-updates) raises 814 to 821, which adds 1% of work) |

The dimension follows from $`P`$ and the level wanted for LWE, raised by the logarithm of the time of one evaluation, which the reductions spend on each message ([the price](../proofs/generic.md#10-the-price)). Proofs and commitments take the same raised level, and keys of 32 bytes lose these bits. Loops that run inside the functions of Tables A and C, or inside a statement, have bounds too: 894 and 481 bytes for Algorithms 30 and 31, by the same Table 3, and for each other draw by rejection the least count of tries that is passed with chance under $`2^{-256}`$. Past a bound such a function aborts. Past its bound $`F`$ takes the value 0, at both ends of a pair and in the statement, so an honest proof still passes. The *parameters* are these values, the dimension and the errors of the encryption, and the choice of each function and scheme that this file names.

## Data

- **Identities.** A list maps indices to parties, each named by a lasting *identity* under which its words are authentic. A word holds a tag for its kind and all fields that its row names. Any other string that an identity or a dealer's key signs, as in the handshake of a link, starts with a tag that no word has. A party counts as corrupt from the time at which the adversary can forge its words or reach its store or memory, and nobody reaches a dealer between its draw of a key and its erasure. A party is set free only [as in the mobile model](definitions.md#corruption): it comes back under a new identity, with an empty store, and takes its anchor as a newcomer.
- **Lost stores.** A party whose store is lost, or set back to an older state, comes back as one that is set free, and its old identity gives no further word. A machine that runs on such a store or on a copy may only load, answer and read the log, or else the party counts as corrupt from then on. A party that has lost only keys or dealt data, and still holds all its anchors, numbers, hashes of descriptions and marks of steps, goes on under its identity, and this loss is no erasure either. A dealer is never copied or set back.
- **The description of a set-up:** a number; the *kind*, dealt or generated, with a public key that the dealer drew for this deal only or with the reference string of the protocol that replaces it; $`N`$, $`T`$ and the list; the parameters, the form and the format; the log of [Reshare](#reshare), or none for a key that never moves; and the hash of the evaluator, which fixes each gate of the circuit, their order and the gadget decomposition. Its $`\mathsf{Hash}`$ is the *origin* of the key, so whoever holds the origin holds all these values.
- **Fixed:** this description; the ML-DSA-65 public key $`\mathsf{pk}`$; $`\mathsf{ct} = \mathsf{Enc}(\mathsf{sk}, K')`$; the reference string of the proofs, with any key of the commitments.
- **Public, for each epoch:** the fixed data; the name of the epoch before it and the run's number, after a resharing; the threshold $`T`$; the map from each index of the committee to its party, ML-DSA-87 key and epoch key; a commitment to each share and mask key; the encrypted dealt data, after a resharing; the reference string of the next resharing. The *name* of the epoch is the $`\mathsf{Hash}`$ of all this, for the first epoch too.
- **Party $`i`$, dealt:** the share $`\mathbf{k}^{(i)}`$; the share of zero $`\mathbf{u}^{(i)}`$ (zero-share forms) or the pair keys $`k_{ij}`$ (pairwise form); the openings.
- **Party $`i`$, drawn alone for each set-up and each run:** a PRF key $`k_i`$, an ML-DSA-87 key and an epoch key for public-key encryption, from fresh and secret coins. No commitment or proof covers $`k_i`$.
- **Request $`l`$:** the epoch's name, the formatted message $`M'`$ of Algorithm 2, and a signer set $`S`$ where the form asks for one. It is *well formed* if $`M'`$ has the format of Algorithm 2 and it names a set exactly where the form asks, with $`S`$ in the committee and $`\lvert S\rvert \ge T`$.
- **Partial signature:** $`(l, i, \mathbf{p}^{(i)}, \pi_i, \mathsf{sig}_i)`$, with $`L`$ values $`\mathbf{p}^{(i)}`$ in the key's format, a proof $`\pi_i`$ and party $`i`$'s ML-DSA-87 signature $`\mathsf{sig}_i`$.
- **Context strings:** one each for partial signatures, outputs and closes of a resharing, and channels inside a protocol. Step 3 of Partial gives the hedging value of a partial signature. All other signatures under these keys are hedged on fresh coins.

## Inputs

The tables read each field in one of [six ways](definitions.md#descriptions-inputs-and-parameter-sets), under the rules stated there. An *anchor* is the name of a set-up that a party holds as true, and it holds one for each origin. Five tests recur.

- **The list test.** The indices are distinct and lie in $`1, \dots, N`$, the identities are distinct, and $`1 \le T \le`$ the size of the list.
- **The refusals.** The named format stands only in the pairwise form. $`P`$ and $`B_{\mathrm{sm}}`$ meet the conditions of this format, at the $`B'`$ that the party forms from the parameters. The evaluator's hash is that of its own build, which runs these parameters.
- **The test of announcements.** There is one for each line, a word of its identity on this description, the index and the two public keys. No key stands twice, and a [blank](definitions.md#blank-keys) key is refused, as is, under an encryption scheme other than ML-KEM, an epoch key whose bytes are all zero. The keys are otherwise free.
- **The test of signatures**, on an output or a close out of an epoch. It bears exactly $`T`$ signatures, by rising index, each under the key listed at its index, with $`T`$ and the keys read from the data of that epoch. One failure drops it.
- **The chain test.** The first data hash to the anchor. Each next output names the epoch before it, holds the fixed data of the first data, and passes the test of signatures.

Words and signatures on public values name no receiver, since anyone may hold them. Inside a protocol a party signs each message with the $`\mathsf{Hash}`$ of the common input, the round, the sender and the receiver, under the context string for channels. Partial, VerifyPartial, Combine, both steps that sign, Accept, a reading of the log and the steps from *report* to *tell a name* answer a message as often as it comes, and they come in any order. Each reading of the log takes all of serve, leave and give up that apply, also inside a join or a load that then refuses. Apart from this a refusal writes nothing and closes no run, except a false hash at a dealer and an abort inside a protocol. The proofs bear each refused try, since only the tests of openings read a secret, on data from the dealer's link or from a true output. A restart drops loaded data and each run of a protocol, which is not taken up again. It keeps the store. Anyone may keep public data and hand them on. The data of the set-up stand in no log, so some honest host keeps them.

## Setup

A dealer runs steps 2 to 7, or the parties compute them by a composable protocol with abort, over channels that the announced ML-DSA-87 keys authenticate (Proposition 3). Its reference string was drawn honestly, and it serves one description unless the protocol bears many runs under one string.

1. Each party draws its keys and announces the public halves.
2. Run Algorithm 6 on a fresh seed to get $`(\mathsf{pk}, \mathsf{sk})`$, and draw $`K'`$ of 32 bytes.
3. Generate $`\mathbf{k}`$, and encrypt $`(\mathsf{sk}, K')`$ bit by bit with errors of bounded size, in multiples of $`(N!)^2`$, or of 1 in the named format.
4. Share $`\mathbf{k}`$ by a uniform polynomial of degree $`T - 1`$ over $`\mathbb{Z}_P`$.
5. Share the zero vector in the same way, or draw one key $`k_{ij} = k_{ji}`$ for each pair, as the form asks.
6. Draw the reference string, and commit to each share and mask key with a perfectly binding commitment.
7. Draw the reference string of the first resharing. Publish the public data, and give each party the epoch's name and its dealt data in private.
8. Each party stores them, and serves once it knows that all have stored. A dealer erases then, or gives the deal up, as in [Graupel's section 13](graupel.md#13-duties-that-no-check-enforces).

**Table A.** Set-up, loads and names.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| draw a key, at a dealer | the time of *give up* | trusted | its caller; a fresh signing key for one deal; the dealer stores nothing but its word, so a restart before the word ends the deal |
| draw keys | description | trusted | its caller, and never a coordinator; the list test and the refusals; its identity stands in the list, which gives its index; fresh keys, once for a description and written before it announces; a repeated call gets the stored announcement, or a refusal once the keys are erased |
| deal, at a dealer | description | trusted | its caller; its kind is dealt, and it names a key that this dealer holds; the list test and the refusals; once, on coins drawn for this deal; it may send the same sealed bytes again, each on the link that first carried them |
| | announcements | tested | the test of announcements |
| take a deal | description | picked | one of the kind dealt, for which it drew keys and has taken no deal; a repeated deal with the same bytes gets the same hash |
| | name, dealt data | trusted | a link with the dealer that the description names, private and authentic in both directions, under keys that both ends draw for this deal and that no lasting key opens |
| | public data | tested | from anyone; their $`\mathsf{Hash}`$ is the name; they hold the description, its $`T`$ and list, no epoch before, and its own keys at its index; the refusals; its openings fit; no other anchor stands for this origin; it writes name, anchor and dealt data, and sends the $`\mathsf{Hash}`$ of name and dealt data back on the link |
| publish, at a dealer | these hashes | tested | one from each line, on its link, equal to the $`\mathsf{Hash}`$ of the name and data that it dealt there; it writes its word on origin and name, erases all else of this deal, its key and the keys of the links too, and then sends the word as often as it is asked |
| give up, at a dealer | none | formed | before its word, a hash differs, it finds a string on a wrong link, or a time that its caller set has passed since it drew the key; it erases all of this deal and gives no word; a new deal takes a new key, and so a new description |
| join key generation | description | picked | one of the kind generated, for which it drew keys; once; the reference string and all values of the function come from it; fresh coins |
| | announcements | tested | the test of announcements |
| | messages of the protocol | as the base | [Proposition 3](../proofs/generic.md#7-key-generation-with-no-dealer); peers have the announced keys; the function takes one input for each line, and aborts unless all hold one description and one list of keys |
| the function | coins | free | it takes their exclusive or, and each draw reads a part of its own |
| take its output | public and dealt data | as the base | from its own run; the tests on public data of a deal; it writes, and erases its inputs and state in the same act |
| report | name | picked | a first epoch from key generation whose dealt data it stores; a word on the name |
| confirm | name | picked | a first epoch whose dealt data it stores |
| | words | tested | from anyone; by the kind of the description, the dealer's word on origin and name under the key in it, or the reports of all lines; it writes them, and this is its current epoch now |
| hand on, at a party or an asker | name | picked | a first epoch whose words it has written; it sends them to anyone |
| load | names, index, dealt data, drawn keys with their origins, keys of a link, descriptions, anchors, words of *confirm*, numbers of runs and all marks of steps | trusted | its own store; erasure keeps anchors, words, numbers and the hashes of descriptions |
| | public data | tested | from anyone; their $`\mathsf{Hash}`$ is the name under which these dealt data are stored; the refusals; each start also reads the log of each origin under which it stores keys, where the set-up names a log, and a reading that refuses bars loads of its own origin only |
| tell a name | origin | picked | its current epoch of this origin |
| | nonce | free | a word on origin, name and nonce |
| take a name: a user, judge, coordinator or newcomer | origin, with $`T`$ and the list of the committee that serves | trusted | its own record, from a source that it trusts; fewer than $`T`$ of these parties are corrupt while it asks |
| | name | tested | words of $`T`$ distinct lines on origin, name and a nonce of 32 bytes that it drew for this call; or, for a first epoch of the kind dealt, only the dealer's word |
| | words of *confirm*, for a first epoch | tested | from anyone; as at *confirm*, under the description in the first data |
| | public data back to the set-up | tested | the last hash to the name, the first name no epoch before them, each other names the one before, and all hold the same fixed data; the origin is that of its record, and so are $`T`$ and the list of the last data, after words of parties; no other anchor stands for this origin; it writes the anchor and these words |

## Evaluate($`M'`$)

1. Compute $`\mathsf{tr} = H(\mathsf{pk}, 64)`$, $`\mu = H(\mathsf{tr} \Vert M', 64)`$ and $`\mathbf{A}`$ in the clear.
2. Let $`\mathcal{C}_\mu(\mathsf{sk}, K')`$ be Algorithm 7 from $`\mu`$ on, with $`\mathit{rnd} = \mathsf{PRF}(K', \mu)`$ and each loop unrolled to its bound. Its output is the first accepted signature, encoded by Algorithm 26, and a failure flag, which is set exactly when the sequential signer would pass a bound; all signature bits are then zero. Attempts after the first accepted one do not count. Gates are NAND, XOR as $`a + b - 2ab`$, or a selection $`x a + (1 - x) b`$, so that each wire holds 0 or 1 over the integers.
3. Return the $`L`$ ciphertexts $`\mathsf{ct}'_\nu`$ of $`\mathsf{Eval}(\mathcal{C}_\mu, \mathsf{ct})`$. An evaluated matrix $`\mathbf{C}`$ gives $`\mathsf{ct}' = \mathbf{C}\cdot\mathbf{G}^{-1}(0, \dots, 0, \lceil P/2\rfloor)`$ for the gadget matrix $`\mathbf{G}`$, with the last entry of $`\mathbf{k}`$ equal to 1 and $`\lceil P/2\rfloor = (P + 1)/2`$. No other vector of $`\mathbf{C}`$ is ever decrypted. Evaluation is deterministic and follows the evaluator that the fixed data name. Also return $`h = \mathsf{Hash}(\mathsf{ct}'_1, \dots, \mathsf{ct}'_L)`$.

## Partial($`i`$, $`l`$)

1. Make the tests of Table B.
2. Run Evaluate. Never take ciphertexts from another party, and keep them only under the fixed data and $`M'`$.
3. Let $`h_i`$ be the $`\mathsf{Hash}`$ of the share and the mask keys as read for this call. Expand $`\mathsf{PRF}(k_i, (i, l, h, h_i))`$ into $`e_\nu`$ uniform in $`[-B_{\mathrm{sm}}, B_{\mathrm{sm}}]`$ for each position $`\nu`$, into the proof's coins and into the hedging value of step 7. Each of these reads a part of its own.
4. Set the mask $`M_\nu`$ to zero (unmasked), to $`\langle G(l, \nu, \mathsf{ct}'_\nu), \mathbf{u}^{(i)}\rangle`$ (zero-share; the hash also reads the evaluated ciphertext, which costs no bytes and serves [the proof against adaptive corruption](../proofs/adaptive-other-forms.md#3-the-whole-signer-under-fhe)), or to $`(\lambda_i^S)^{-1}\sum_{j \in S, j \ne i} \pm F(k_{ij}, (l, \nu, \mathsf{ct}'_\nu))`$ with sign $`+`$ for $`i \lt j`$ and $`-`$ otherwise (pairwise).
5. Set $`p_\nu = \langle \mathsf{ct}'_\nu, \mathbf{k}^{(i)}\rangle + M_\nu + N! \cdot e_\nu \bmod P`$.
6. Prove that the $`p_\nu`$ have this form for the committed keys and some $`e_\nu`$ of size at most $`B_{\mathrm{sm}}`$.
7. Sign $`l`$, $`i`$, the values and the proof with the ML-DSA-87 key, under the context string for partial signatures, and output the partial signature.

## VerifyPartial

1. Make the tests of Table B up to the signature. On failure, drop the message and blame nobody.
2. Run Evaluate, once for each $`M'`$ and fixed data, and check $`\pi_i`$ for the statement of the key's format. On failure, the signed message is evidence, for the origin of the anchor at which the chain starts, against party $`i`$ that anyone can check.

## Combine($`l`$, $`S'`$)

1. Take a set $`S'`$ of $`T`$ parties, or $`S' = S`$ in the pairwise form, whose partial signatures on $`l`$ passed.
2. For each $`\nu`$, compute $`\sum_{i \in S'} \lambda_i^{S'} p^{(i)}_\nu \bmod P`$ in $`[0, P)`$, and read the bit as 1 if it lies between $`P/4`$ and $`3P/4`$.
3. If the failure flag is set, output no signature. Otherwise check the signature bytes by Algorithm 8 for $`M'`$, and output them.

In the pairwise form, a coordinator that meets silence sends a new request to another set, which its parties must approve.

**Table B.** Answers, judges and the coordinator.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| Partial | name in $`l`$ | picked | a current epoch whose data it has loaded |
| | index, form, format, $`T`$, committee, $`\mathsf{pk}`$, $`\mathsf{ct}`$, all keys | formed | the record that the name picks |
| | $`M'`$ | tested | the format of Algorithm 2 |
| | $`S`$ | picked | only and always where the form asks; it rises strictly, lies in the committee, has $`T`$ or more members and holds $`i`$ |
| | approval | trusted | a word of its caller on all of $`l`$: name, $`M'`$ and $`S`$ |
| | $`\mu`$, $`\mathbf{A}`$, ciphertexts, $`h`$, $`h_i`$, noise, masks | formed | Evaluate on its own build, and the labels of steps 3 and 4 |
| VerifyPartial, at anyone | chain of public data | tested | the chain test from its anchor; the last data hash to the name in $`l`$; the evaluator's hash is that of its own build, which runs these parameters |
| | $`l`$ | tested | well formed for these data |
| | $`i`$ | picked | a line of these data, in $`S`$ where $`l`$ names it |
| | $`\mathsf{sig}_i`$ | tested | under the key listed at $`i`$ and the context string, on $`l`$, $`i`$, the values and the proof |
| | ciphertexts, form, format, commitments, bounds | formed | Evaluate on its own build, and these data |
| | values, $`\pi_i`$ | tested | the statement that it forms; a failure, also of the count $`L`$ or of [the range of the format](#short-answers), names $`i`$ |
| Combine | $`l`$ | free | it fixes which answers serve |
| | answers | picked | each has passed its own VerifyPartial on the bytes of $`l`$; $`T`$ distinct indices, or all of $`S`$ in the pairwise form; the weights are formed |
| | the output | tested | the flag is clear, and Algorithm 8 accepts under $`\mathsf{pk}`$ of the data |

## Short answers

A key has one format, and a party never answers in another. A value $`y`$ in $`[0, P)`$ that is *rounded* travels as the integer $`\hat{y} = \lfloor (y + B_{\mathrm{sm}})/2B_{\mathrm{sm}} \rfloor`$. Its range is 0 to $`\lfloor (P - 1 + B_{\mathrm{sm}})/2B_{\mathrm{sm}} \rfloor`$, and the statement and Combine read $`2B_{\mathrm{sm}}\hat{y} \bmod P`$.

- **Long.** The values are the $`p_\nu`$, in $`[0, P)`$.
- **Short.** The values are $`p_\nu/N! \bmod P`$, rounded, and Combine multiplies by $`N!`$ again. The condition on $`P`$ and the proof's statement take $`2B_{\mathrm{sm}}`$.
- **Named**, in the pairwise form alone. The values are $`\lambda_i^S\langle \mathsf{ct}'_\nu, \mathbf{k}^{(i)}\rangle + \lambda_i^S M_\nu + e_\nu \bmod P`$, rounded under the same conditions, and Combine adds them. The factors $`N!`$ and $`\Lambda`$ drop from Setup and from the table. This format must not run on a ciphertext whose errors are multiples of $`(N!)^2`$, since the flooding would have to hide that factor too.

## Reshare

A run has a *description*: the name of the old epoch, a number, the new list and the new threshold $`T'`$. A retry takes a new number, and a number is always read with the name of its old epoch. Two sets of old parties may still be led to run one description, so a party that is corrupt for one output of a description counts as corrupt for all of them. The fixed data name a *log*, a list of entries on which the parties agree and to which anyone may add.

1. *Announce.* Each new party draws fresh keys for this description and announces the public halves.
2. *Join.* $`T`$ old parties compute, by a composable protocol with abort, the function that interpolates $`\mathbf{k}`$ from their shares and runs steps 4 and 5 of Setup, the commitments of step 6 and the draw of step 7, for the new list and $`T'`$. Runs out of one epoch, retries included, share that epoch's reference string, so the protocol must stay secure for many runs under one string.
3. The output is the public data of the new epoch, with each party's dealt data encrypted under its epoch key. Each output is an epoch, whether or not it comes to count.
4. *Sign.* Each of the $`T`$ old parties signs the output. Old parties can also sign a *close* of a number.
5. *Accept.* A new party tests the output, and only then decrypts.
6. *Serve, leave, give up.* These steps follow the log. Backups count as copies, and each must be erased too. On disks this follows [the rule on erasure](definitions.md#erasure).

**Table C.** Resharing and the log. Outputs and closes are signed under the ML-DSA-87 keys of the old epoch and the context string for outputs.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| announce | description | trusted | its caller; its identity stands in the list; fresh keys, once for a description and written, with the origin of the data below, before it announces; a repeated call gets the stored announcement, or a refusal once the keys are erased |
| | public data back to the set-up | tested | the last hash to the old name, each names the one before, all hold the same fixed data, and the first hash to its anchor, since with no dealer nobody may be left to tell the name later; the refusals |
| join | description | trusted | a word of its caller on all of it; the list test, with $`N`$ from the fixed data |
| | announcements | tested | the test of announcements |
| | a view of the log | tested | it reaches a nonce of 32 bytes that the party drew from fresh and secret coins after these announcements came, and then added; it is read by the rows below, in the log and from the anchor of the origin under which the party stores the old epoch |
| | old name | picked | a current epoch whose data it has loaded; no output out of it counts in this view |
| | number | tested | not closed in this view; it has joined no run of this epoch under it, and writes it before its first message |
| | old indices | picked | $`T`$ distinct lines of the old epoch, its own among them |
| | old public data, share, openings, reference string, coins | formed | its record; fresh coins for each run |
| | messages of the protocol | as the base | [Proposition 4](../proofs/generic.md#8-refresh-and-resharing); peers have the keys of the old epoch, as [premise P5 of the proof of resharing](../proofs/generic-resharing.md#1-the-model) asks |
| the function | description, announced keys, old indices, old public data | tested | equal in all inputs, with one input for each old index |
| | shares | tested | each opens the commitment to the share at its index |
| | coins | free | as in Table A |
| sign an output | output | as the base | from its own run; it signs the word *output*, the $`\mathsf{Hash}`$ of the output and its index |
| sign a close | old name, number | trusted | a word of its caller, on an epoch that it stores; it signs the word *close*, name, number and its index |
| add to the log, at anyone | an output, a close or a nonce | free | it counts only by the next rows |
| read the log | entries | trusted | for their order only: the log that the fixed data name, read from its start with no gap; an entry, once read, keeps its place, and each reading judges an entry only on the entries before it |
| | data of the set-up | tested | they hash to its anchor for their origin, their fixed data name this log, and the reading serves only epochs and descriptions of this origin |
| | an output | tested | it *counts* if it stands whole, names the set-up or an output that counts as the epoch before, holds the fixed data of the set-up, passes the test of signatures, its number is not closed, and no output out of that epoch counts yet |
| | a close | tested | it closes its name and number if it names the set-up or an output that counts, passes the test of signatures, and no output out of it under this number counts; all other entries are dropped |
| accept | description | picked | that of a run, for which it still holds keys |
| | chain of public data | tested | the chain test from its own anchor for their origin; the last data have this description and its keys at its index; the refusals |
| | dealt data | tested | the ciphertext at its index in these data; its openings fit; it writes them under the $`\mathsf{Hash}`$ of the data |
| serve | none | formed | an output that it accepted counts, and has no successor that counts; this is its current epoch now, and it erases this epoch key and all that the key opened from another output |
| leave | none | formed | an output out of an epoch that it stores counts, and never sooner; this epoch is current no more; it erases the dealt data of this epoch, the keys that it drew for it and its state in the set-up and in runs out of it, keys of links and channels included; it keeps keys drawn for other descriptions |
| give up, for the description of a run | none | formed | its old name and number are closed, or an output with another description counts out of the same epoch, or one with this description counts and has a successor that counts; it erases the keys that it drew for this description and all that they opened |

The fixed data do not change. A refresh is a resharing to the same committee, and it also repairs a lost share. A party that comes back under a new identity gets its share by a resharing to a list that holds this identity.
