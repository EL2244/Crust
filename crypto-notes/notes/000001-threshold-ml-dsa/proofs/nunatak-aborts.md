# Nunatak: what an abort shows

When a party of [Nunatak](../ideas/test-opened/nunatak.md) refuses an input, it reports [one of eight reasons](../specs/nunatak.md#1-setting). An honest caller benefits from the reason, but an attacker sees the same reason. A test that consults a secret leaks it when run at a point where its verdict depends on that secret.

We show that if tests are ordered according to five rules, each bound named in [section 1](#1-the-claim) holds, at the same value, in games that let the attacker see two further things. After each call of an honest party, it sees the marks that the party keeps to order its steps. At each refusal, it sees the reason and the test that refused. The claim takes in key generation, static corruption, adaptive corruption with the factor 4, classical and quantum queries, and a key that one party kept. For an imported key, its scope is static corruption and classical calls. The specification keeps all five rules.

What follows uses the symbols of the proofs of Nunatak, and assumes them. $`\eta`$ and $`\tau`$ are written where the specification writes $`\nu`$ and $`\varphi`$.

Section 2 classifies each test by what the simulator of the proofs must have in hand to give its verdict. Tables 1 to 3 confirm, test by test, that the simulator does have it. Section 7 works through two cases where the reason depends on a secret. In one, a signer reads the fields of a body before their MAC. In the other, a signer tests the division by 8 first and singles that test out by name.

*Words.* A *host* is a party with its caller, as in [section 6 of the proofs](nunatak.md#6-hosts-owners-and-reports).

## 1. The claim

The *marks* of a party are all that it keeps to order its steps. In a batch these are the plan, the request, the turn, and the counts of bodies, halves, coins, levels and ends that it has sent and taken. Between batches they are each recorded $`\mathsf{sid}`$, and the names, roles and marks *used*, *busy* and *spent* of what it keeps. In signing they are the session with its roles, $`M'`$, $`w`$ and the stage of each attempt, and the marks *released*. In key generation and in an import the mark is the round.

In the *shown* form of a game the attacker sees, after each call of an honest party, all its marks and, at a refusal, the reason and the test that refused. Over $`\mathcal{F}_{\mathsf{prep}}`$, which has no calls of a batch, the attacker sets the marks of batches and orders each forgetting that the rules of use allow. In the shown form of Theorem 2 the simulator also gets the marks of signing. A *test* is one condition of a refusal in the specification, so a MAC, a tag or a proof has one verdict. Each test stays in the call in which the specification has it, before the reply, and none moves across a mark that the specification sets there. Within these bounds tests may come in any order that keeps five rules.

- (O1) A refusal of the dealer's message or of a body ends the batch at this signer, a refusal of a frame ends the session, and [a refusal inside a run](nunatak.md#6-hosts-owners-and-reports) of key generation or import ends the run.
- (O2) No test reads bytes from under a pad before the MAC or tag on them has passed, and no step uses a coin before its tag has passed. The head $`\delta_\epsilon`$ is taken earlier, and enters that tag alone.
- (O3) In signing the MAC comes before the dealer's tags, the tag on $`\eta`$ before any use of $`c`$, the tag $`\tau`$ before the test, and the test before the division by 8, the hints, the norm and Verify.

- (O4) Each choice that the specification leaves to a build follows from marks, calls and verdicts, among them the order of tests, the attempts that $`E_1`$ picks for a set, the calls at which a signer forgets, and what a refused call ends.

- (O5) An approval is tested only on the share that made it, as the statement of Theorem 3 takes it.

The specification keeps (O1) to (O3) in its steps and tables, (O4) in [its rules of use](../specs/nunatak.md#rules-of-use) and (O5) among [the duties of the caller](../specs/nunatak.md#duties-of-the-caller).

**Theorem.** Under (O1) to (O5), [Theorems 1](nunatak.md#14-the-theorem), [2](nunatak.md#27-the-adder-and-its-check-realize-the-functionality) and [3 and their sum](nunatak.md#3-key-generation), the factor 4 for adaptive corruption and [Theorems 1 to 4 on quantum queries](nunatak-quantum.md) hold in the shown games of the specified form, with the same bounds. So do [Theorem 3.3 on a key that one party kept](second-committees-rime-nunatak.md#3-nunatak-a-key-that-one-party-kept), for classical and for quantum queries, and [Theorems B and C on an imported key](nunatak-import.md#2-the-game-and-the-theorem). <sup>proof</sup>

## 2. Four kinds of test

Let $`P^\ast`$ be as in the proofs, and let *the simulator* be the program that plays the honest parties there, once $`F`$ and $`\mathsf{MAC}`$ under the keys that the attacker lacks are random functions. It holds the keys and pieces of $`P^\ast`$, all that it has sent and taken, and in signing $`\mathbf{g}`$ and what the proof of Theorem 1 gives the attacker. A test is

- *public* if it reads only marks, the caller's inputs, $`\mathsf{pk}`$, $`\mathbf{t}_0`$, lengths, bytes that travel in clear, and the flags and counts of a body between honest signers, which Lemma 1 gives;

- *held* if the simulator holds each value that it reads, with the true joint distribution, and so runs it as it stands;
- *matched* if, outside a named event, it passes on one input at most, the *true* one, which the simulator can tell from all others;
- *void* if it passes whenever the tests before it had the simulator's verdicts.

**Lemma 1 (marks).** If the simulator knows the verdict of each test up to the end of a call, and those of the early test and the test of each attempt, then it knows the marks after this call, the reason, and the length and layout of each message that leaves. <sup>proof</sup>

*Proof.* By induction over calls. The first test that refuses names the reason. Marks change only in [the rounds and algorithms of a batch](../specs/nunatak.md#4-a-batch), [the steps](../specs/nunatak.md#the-steps-of-an-attempt), [the rules of use](../specs/nunatak.md#rules-of-use), [the rules on sessions](../specs/nunatak.md#sessions-and-sets-of-parallel-attempts) and the rounds of section 7 there. Each change is fixed by the earlier marks, the call, the names, flags and counts that came in, the fresh string that the call sends, the verdicts and (O4). This holds also for items of a frame whose replies a later refusal keeps back. The fields of a body follow from the counts (Send), so the simulator knows the flags and counts of a body between honest signers without its pad. All other lengths follow from plan, roles, round, verdicts and the lengths that came in. □

Tables 1 to 3 sort all tests of honest parties in batches, signing and key generation. [The refusal of a start on a busy nonce](nunatak-resets.md#1-the-model) reads marks alone, so it is public, and so is the test of the identity keys wherever a run takes them.

## 3. Batches

| Tests | Reasons | $`D`$ corrupt | A signer corrupt | Nobody corrupt |
|-|-|-|-|-|
| plan, request, $`\mathsf{tr}`$, roles, turn, batch in work, old nonces, recorded $`\mathsf{sid}`$, outer lengths, count of bodies | Malformed, Order, Used | public | public | public |
| request tags, at $`D`$ | Mac | | held | held |
| MAC on the dealer's part | Mac | held | matched | matched |
| layout and ranges of the part | Malformed | held | void | void |
| MAC of a body | Mac | matched (a) | held | matched (a) |
| flags, counts, inner lengths, order of halves, coins and levels, an empty reply | Malformed, Order | public | held | public |
| last point and test of the dealer's proof | Proof | held | held (b) | void |
| tag on a coin | Tag | held | matched | void |
| sizes, order and nodes in [Table C4](../specs/nunatak.md#the-final-test) | Malformed, Order | void | void | void |
| test of the other signer's proof | Proof | matched (c) | held (d) | void |
| end | Mac | void | held | void |

**Table 1.** Tests of a batch. A request tag under a key that the attacker lacks is drawn when it is first sent or tested, as in the proof of Theorem 2. A false part, body or coin passes with chance $`2^{-256}`$.

(a) The signers alternate, so the input of the MAC is longer than each earlier input under this label. It passes on the body last sent at most, and does so if both hold one $`\mathsf{sid}`$, which is public, and one transcript. For the first body this asks for equal digests. An honest $`D`$ gives equal ones, and beside a corrupt $`D`$ the simulator compares them, since it holds seeds $`A`$ and $`B`$ and both parts.

(b) The simulator holds the digests, and so the point. It has drawn the honest signer's pair by [Lemma 7](nunatak.md#26-the-check), also while this pair is unsent.

(c) Both signers hold the same opened bits and the true $`\mathbf{g}`$ of each old nonce, and the prover's statement is true on the values that it holds. So the pair that $`V_1`$ computes on them passes, and the simulator computes it from seeds $`A`$ and $`B`$ and the dealt bits. A pair changed by $`(\delta_u, \delta_z) \ne 0`$ passes only if $`\delta_u v' = \delta_z`$, for a uniform $`v'`$ that nothing shows.

(d) The test reads the prover's two seeds, the dealt halves, the opened bits and the levels, all in the view, and the coins, which come from the hidden seed under a label of their own. The simulator draws them. So after a false bit, too, the verdict reads nothing of the hidden piece beyond the view. A pass on a false bit is the event of Lemma 6.

The void entries hold since an honest dealer sends its layout with values in range, honest proofs are complete, each string of 32 bytes is an element, and a true coin is no node.

## 4. Signing

Frames and messages travel in clear. The proof of Theorem 1 gives the attacker $`(\mathbf{w}_1, \psi')`$ when an attempt is settled, $`\psi`$ when it opens, and then the hidden masks and dithers if its true values pass.

| Tests | Reasons | Kind |
|-|-|-|
| call, context, $`w`$, frame, kinds, names, positions, session, marks, batch and key of a step, lengths, first byte, ranges of received values | Malformed, Order, Used | public |
| lengths of held vectors | Malformed | void |
| key and pair keys of an approval | Order | void, by (O5) |
| MAC | Mac | held beside a corrupt signer, else matched |
| tag on $`\eta`$ | Tag | held if $`D`$ is corrupt, matched if the sender is, else void |
| tag $`\tau`$ | Tag | the same (e) |
| early test; test at $`E_2`$; test in step 5 | none; none; Verify | held (f) |
| division by 8, hints, norm, Verify | Verify | held (g) |

**Table 2.** Tests of signing. A false message passes its MAC with chance $`2^{-256}`$, a false $`\eta`$ its tag with $`24/2^{256}`$, and a false vector with $`q^{-9}`$. A true value under another tag never passes.

(e) Beside a corrupt $`D`$ messages are true, so the test passes if and only if the dealer's errors on the two vector tags and $`\sum_k c_k`$ times its errors on the key tags sum to zero. The attempt is settled, so $`c`$ is given.

(f) The tag on $`\eta`$ has passed, so $`c`$ is the true one. The early test reads $`\mathbf{w}_1`$, the top bits as sent and $`\psi'_A + \psi'_C`$, which follows from $`\psi'`$ and the two pieces of $`P^\ast`$. The test reads $`\psi`$ and $`\psi'`$, which are true after $`\tau`$, on an attempt that has opened or opens in this act.

(g) By (O3) the true values have passed, so all masks and dithers are given, and these tests read them, what came in, $`\psi`$, $`\mathbf{g}`$, $`\mathbf{w}_1`$, $`\tilde{c}`$ and $`\mathsf{pk}`$.

## 5. Key generation

| Tests | Reasons | Kind |
|-|-|-|
| number and length of an input, identity keys, the test of FIPS 203, the head with the run digest | Order, Malformed | public; decapsulation refuses nothing |
| the caller's check of a message of round 1 | none of the eight | held (l) |
| tag of a message | Mac | held on a link of $`P^\ast`$, matched on the other (h) |
| ranges of packed values and of elements | Malformed | held on a link of $`P^\ast`$, else void |
| sizes, order and nodes in Table C4 | Malformed, Order | void |
| last points and test of a proof | Proof | held (i) |
| keyed hash of an opening | Key | held if $`P^\ast`$ sends the hash, else matched (j) |
| echo | Mac | held from $`P^\ast`$, else void (k) |
| piece hashes | Key | held (j) |

**Table 3.** Tests of key generation beside a corrupt $`P^\ast`$. With nobody corrupt the caller's check is held, each tag and keyed hash is matched, and all else that is not public is void. A false input passes a tag or keyed hash with chance $`2^{-256}`$.

(h) Each place has a key and lengths of its own, so heads and body fix the input. Two honest parties with different $`\mathsf{sid}`$, which is public, hold independent keys. With one $`\mathsf{sid}`$ the tag passes on the message sent for this place if the heads are equal. A $`\delta_\epsilon`$ is equal at both ends, since it comes from one $`o^{(\epsilon)}`$ or from a body whose tag passed. A final between honest parties belongs to the proof of $`P^\ast`$, whose chains are the digests that it sent and $`\mathsf{Digest}`$ of what it sent, under a salt from its own key. On a link of $`P^\ast`$ the simulator holds the heads too: it has drawn or computed the digests of each honest prover, and it forms the $`\delta_\epsilon`$ of a corrupt signer as $`D`$ does, or reads it from the first body.

(i) If $`P^\ast`$ is the prover, its two keys and the messages on its links fix all that both verifiers read, and a pass on a false statement is the event of section 2.6. If it is a verifier, the simulator has drawn the honest verifier's final by Lemma 7.

(j) An honest party $`j`$ takes piece $`j`$, which $`P^\ast`$ holds beside the other honest party. So the simulator knows the true opening, the salt and the true piece hash.

(k) An echo from $`P^\ast`$ reads its key and a piece that it holds. An echo from an honest peer reads the hidden piece, and passes if both hold the same $`\mathsf{sid}`$, $`\rho`$, $`\mathbf{t}`$ and piece. They do: each took the true opening of the piece that it lacks, and the common piece comes from their seed or from $`d_1`$ and $`d_2`$ under their tags.

(l) The check passes on each message that its sender ever authenticated, in any run. The simulator makes the honest parties' keys of authentication, which serve only to authenticate, and runs the check as it stands. The proof of Theorem 3 pays $`\mathsf{Adv}^{\mathsf{auth}}`$ for a pass on bytes with this label that the holder never authenticated.

## 6. Proof of the theorem

Take the hops of each proof up to the random functions. Their solvers run the parties' code on their oracles, answer the test of an approval by a pass, and so show marks and reasons as they are. Now let the simulator answer public and held tests as they stand, void tests by a pass, and matched tests by a pass on the true input alone. By Lemma 1 and induction over calls it shows the marks, reasons and tests of the real game until one of three events: a matched test passes on another input, a proof passes on a false statement, or an event on calls of the oracles comes (a guessed fresh seed, salt or key of $`\mathsf{Digest}`$, a collision, a late preimage, a repeated or guessed fresh string). No test in Tables 1 to 3 reads a fresh seed, a salt, or a key of $`\mathsf{Digest}`$ or $`\mathsf{MAC}`$ but as the name of a point in an honest call. So verdicts show nothing of these strings, and the terms for the third event stand. The bounds pay for the other two as follows.

- *Batches.* By (O1) the first false input at a matched test ends the batch at its signer or is the event. So a batch pays $`2 \cdot 2^{-256}`$ at most, within the term $`8 \cdot 2^{-\lambda}`$. Refused plans and requests meet public and held tests only. False statements cost $`\varepsilon`$, $`\mathsf{Adv}^{\mathsf{prg}}`$ and $`\varepsilon_r`$, as in Theorem 2.

- *Signing.* Each of the four tags of an attempt is tested once, since the tag on $`\eta_A`$ follows the mark *used* and its test, a pass moves the attempt on, and a refusal ends the session. This costs $`2/q^9 + 48/2^{256}`$, and each false message counts in $`V_s`$. After G1 the marks are functions of what the proof gives and of what the attacker sets, and a forgotten name is refused, as a spent one is, under a reason that the marks fix (Order in place of Used). So marks read the masks of an attempt that does not open only through its sample, which is all that Detach and One call ask.

- *Key generation.* Each of the 32 keys is checked once, by (O1).

The simulator calls an oracle only where an honest party does, so $`Q`$, $`Q_h`$ and $`n`$ stand. The simulator of Theorem 2 is an attacker of the shown game of Theorem 1, which gives it the marks of signing. In the sum each run and key has such a simulator or runs its real code. Under the guess for adaptive corruption the guessed party runs its real code, which gives its own refusals. Against quantum queries these calls are classical. Steps 1 and 3 of that proof, and Theorem 4 there for the keys of $`\mathsf{MAC}`$, ask that honest code reads hidden strings only to name points, which was just shown, step 2 halts at a false MAC (Theorem 4 there bounds the same passes), step 4 reads honest calls alone, and step 5 reads only messages and uniform values.

For [a key that one party kept](second-committees-rime-nunatak.md#3-nunatak-a-key-that-one-party-kept), Theorem 3.3 there splits the win into four parts and bounds them by its Lemmas 3.1 and 3.2. Both hold in the shown games. The simulator does not read which keys count, and Table 3 serves each run up to its last call, whether or not a share is kept. A party that has not kept is in no batch or session of this key, so its marks of this key are those of its run. The proof that an echoed key is that of the ideal step reads matched runs, the first two events, and that openings leave after the tests of step 4, which (O1) and the place of each test in its call keep. This gives Lemma 3.1. The event $`\mathsf{Lone}`$ of Lemma 3.2 reads the rounds of runs and the values $`(\mathsf{sid}, \rho, \mathbf{t})`$ that they hold, so the solvers of the first hops test it. It reads no fresh seed and no key, so against quantum queries Lemma 1 of that proof bounds $`\mathsf{Lone} \vee \mathsf{win}`$ in its step 1 and in its Theorem 4. After these hops and the halt at a false tag, with nobody corrupt, a party keeps only on the messages of round 8 that its matched peers sent, on the values that all three hold by (k). So $`\mathsf{Lone}`$ does not come.

For an imported key, [the simulator there](nunatak-import.md#4-batches-signing-and-the-end) runs the real code of each inner run, where the numbers decide steps 1 and 2 of Import, by its fact F3. Its wrapper runs all other code, and F5 and F6 give the verdicts of hosts, owner and loads. So marks, reasons and tests are exact. One test reads a hidden piece under a key that the attacker may hold, the echo beside a peer that lacks this piece, and that proof pays for it. It reads Theorems 1 and 2 sharing by sharing, on true shares, where Tables 1 and 2 serve, and F4 gives (O5). □

## 7. What the order is for

In the two cases below, (O2) or (O3) is broken, and the reason or the test that refused depends on a secret.

- *The MAC before the fields* (O2). Let a signer read the fields of a body first. A corrupt dealer knows the layout of $`E_1`$'s first body. Through the pad it turns the count of halves from 1 to 0, and adds $`g \oplus 1`$ to the next byte, for a guess $`g`$ of this byte. $`E_2`$ now reads the byte as the flag of a coin. It names Order if the guess is right, and Malformed if the result lies above 1. The byte is $`E_1`$'s half of the first masked carry at eight coordinates, which the dealer knows up to the low three bits of $`r`$ from piece $`C`$. The batch ends, so no kept value shows, but the reason is then no function of the view. <sup>proof</sup>
- *The test before the division* (O3). By [step (ii) of Lemma 2](nunatak.md#13-an-accepted-attempt-is-a-stock-signature), $`N \equiv U - g \pmod 8`$. Write $`\psi = N + 8c\mathbf{s}_1 + \iota q`$ with $`\iota \in \lbrace -1, 0, 1 \rbrace`$. As $`q \equiv 1 \pmod 8`$, true dithers give $`\psi + g - U \equiv \iota \pmod 8`$. So the division is exact at a coefficient if and only if $`\psi - 8c\mathbf{s}_1`$ lies in $`[a_0, a_0 + q)`$ there. A corrupt $`E_2`$ knows $`\psi`$ and $`a_0`$. Let it release an attempt with one coefficient outside the window of (T3). If the division is tested first and named apart, it reads a bound on this coefficient of $`c\mathbf{s}_1`$. The specification gives these tests one reason, so the reason alone shows nothing in either order, but the shown games also show the test that refused. <sup>proof</sup>

The crate is built to uphold (O1) to (O4). For each planted false input, the tests of [the exchange](../code/nunatak/tests/exchange.rs) and of [the engine's checks](../code/nunatak/tests/checks.rs) pin down which refusal it receives. Upholding (O5) falls to the crate's caller. Wherever the specification leaves the order open, the crate [checks both tags of a round](../code/nunatak/src/keygen.rs) in a single verdict before reading a body. When the crate [compares the kind of an item](../code/nunatak/src/party.rs) with a release or reject, step 5 has always already run. If a context is longer than 255 bytes, [`sign`](../code/nunatak/src/party.rs) first ends the session in progress and only then refuses the context. An approval's key and pair keys are [checked in a single verdict](../code/nunatak/src/party.rs).

## 8. Limits

- No state is reset or cloned. A clone repeats tests, in breach of (O1). [The theorems on resets](nunatak-resets.md) are not stated for the shown games.
- Time is not part of the games, which show what a call returns but leave out the call's running time.
- Loading a share, like starting a party, reads all stored secrets. These tests are void while nobody else writes the store. If the store carries one tag, [Lemma 2.1 on stores](nunatak-resets.md#2-stores-restarts-and-several-processes) shows that after blind faults the verdicts of these tests are set by moves the attacker itself made, and it counts the cost of overwrites if each store ends for good at its first refusal.
- An approval that reaches another share goes through a test on hidden pair keys. [A lemma on new runs](nunatak-import.md#5-approvals-and-new-runs) bounds its chance of passing.
- Tables 1 to 3 omit the tests that belong to [the options in section 5 of the proofs](nunatak.md#5-options-with-no-code), to [refresh and repair](nunatak-refresh.md) and to [the steps of hosts and owners](nunatak.md#6-hosts-owners-and-reports). For the last of these, [fact F6](nunatak-hosts.md#3-exposure) says what governs the verdicts outside a run.
