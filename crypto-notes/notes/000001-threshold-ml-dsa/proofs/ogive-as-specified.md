# Ogive as specified

This file establishes the two theorems of [the main proof](ogive.md) for Ogive in the exact form that [the specification](../specs/ogive.md) prints, byte for byte, on all 16 parameter sets, for an adversary limited to classical queries. The bounds from the main proof still apply once one extra term, $`\varepsilon_{\rm new}`$, is added, and section 2 collects the full set of terms. Symbols and lemmas are named as in the main proof, and readers should go through that proof first. "The parent" is [Glaze on committees](glaze-committees.md), and an unlinked "section" points to a section of the specification.

The model is the main proof's, extended with keepers, acts of hosts and time, and subject to the premises of [section 1 below](#1-the-game). One party is corrupt. Parts (a) and (b) of Theorem 1 fix that party from the outset, and part (c) lets it be corrupted at any point, at the cost of a factor $`N`$ and under a premise on $`Q_g`$. Keys are output by the key generation in section 4. The proof treats SHAKE256, SHAKE128 and cSHAKE256 as independent random oracles and $`F`$ as a PRF independent of them. The bound reduces to the unforgeability of the identity signer as built, taken in the game where its trace is visible, and to Rime's problems. After $`2^{128}`$ hash calls, the bound on a forgery in (a) and (b) is at most $`2^{-121.2}`$ among three signers and, among two pairs, at most $`2^{-123.1}`$ at $`N = 4`$ and $`2^{-119.8}`$ at $`N = 16`$, in the setting of one start of a run at each party, $`2^{64}`$ pools, $`Q_a`$ at its cap and all advantages zero.<sup>[computed](../code/calc/security/ogive-as-specified.py)</sup> These figures are what the bound adds beside its factors on the advantages, and at this count a search among the challenges alone has an advantage near $`2^{-98}`$ against SelfTargetMSIS. The theorem is a statement about the specification as written, and [the refinement proof](../code/ogive/README.md) relates the crate to this text call by call.

## 1. The game

Let $`\mathsf{G}_3`$ and $`\mathsf{G}_2`$ be the games of [Theorem 1](ogive.md#2-three-signers-under-one-test) and [Theorem 2](ogive.md#3-two-pairs-with-local-tests), with $`C = \lbrace u^\ast\rbrace`$. The *specified game* has their set-up, oracles and wins, for one description of section 4. Honest parties run sections 4 to 11 to the byte. A *host* is the calling program of a party, and section 14 lists its duties. The adversary also has these moves.

- *Keepers.* It starts any number of keepers on each Recover, hands each finished pool to one of them, and ends a keeper at any time, which is a restart.
- *Acts of hosts.* At any time it lets a keeper end a pool, close a list, drop its blocks or decline a list. It has a request answered by the stored reply to an equal request. It learns whether a Recover passed, which is all that the word of section 14 says.
- *Time.* With each step it sees (T1) the verdict of each test that can refuse the step and that the step reaches, but one verdict for all tests of Call that read a secret; (T2) for each nonce, noise and piece whether a draw fails, and on a grid the number of draws and the row of $`\mathbf{A}`$ at which each ends; (T3) the places of refused bytes in pads, shifts and pieces, and of refused draws of points in the check; (T4) the trace of each identity signature, with the refused places of the key.

Most premises are duties of section 14. Seeds and fresh bytes are uniform, unseen and serve once, and a seed serves this description alone. No keeper, pool or state is cloned or reset, and each step runs whole. ([Other files](#10-rules-and-limits) ask less.) An approver answers List only on an approval of its own for its gid, $`S`$, context and message. Time shows nothing beyond (T1) to (T4), public values, and the bytes that a Commit or a round of key generation has formed for sending before a draw or a signature fails. Two rules remain, the first from section 13 and the second from section 14. [The crate](../code/ogive) keeps the first, and the second is a duty of the host.

- (O) *Order of tests.* The order of tests reads no secret. A step ends at its first failed test, or after the other tests of this kind (pieces, MACs, final tests, tags, identifiers, images). In a keeper, tests on requests, names and caps come before a counter moves or a draw reads a secret, and tests on names and caps also before each test that reads a secret. In key generation the tests on a reply come before the next message is formed, and Load before the signer. Check comes before the mac, the mac before Load, (V8) before (V9), each tag before its digest in (V6), (P4) before the points of a verifier, and both MACs of (P5) before last points and final tests. Beyond this the order is free. A step that shows one joint verdict and no more, and spends what this order spends, may take any order, since its view is a function of the view in this order.
- (H) *Acts of hosts.* An act of a host reads only requests, replies, approvals, clocks and what time shows, so the adversary can order it. All that the interface of the crate returns follows from these and from public data.

Counts are those of the main proof. $`Q_h`$ also counts each verdict of (L4), Reclaim and Call. $`Q_p`$ counts the states of pools under one key, and $`Q_{\rm off}`$ under all keys. $`\mathsf{Adv}_{\rm EUF}`$ is read for the signer as built, in [the game that shows its trace](signer-tries.md#1-what-time-shows), and the other problems are [Rime's](rime.md#2-assumptions).

## 2. The theorem

Put $`\varepsilon_A = 2^{-219} + 2^{-540}`$, $`\varepsilon_2 = Q_a(Q_h + 2^{12}Q_a)2^{-830}`$, $`\varepsilon_{\rm grid} = 2^{20}Q_a2^{-700}`$ on the parameter sets 7 to 12, 15 and 16 and 0 on the others, and

```math
\begin{aligned}
\varepsilon_{\rm key} &= (N - 1)\mathsf{Adv}_{\rm EUF} + (N - 1)Q_{\rm run}\mathsf{Adv}_{\rm CCA} + \big(Q_{\rm run}^2 + (N - 1)Q_h + (N + 0.01)Q_hQ_{\rm run}\big)2^{-256}, \\
\varepsilon_{\rm new} &= (N + 2Q_{\rm run})2^{-256} + 3Q_{\rm off}2^{-384} + Q_h2^{-425}, \\
\varepsilon_{\rm run} &= \big(\tbinom{N}{2} + 1\big)\mathsf{Adv}_{\rm PRF} + Q_h2^{-256} + (N - 1)^22^{-512}, \\
\varepsilon_{\rm pool} &= 2Q_pQ_h2^{-384} + (3Q_h + 8Q_p)2^{-256} + (Q_h + 18Q_p)2^{-250} .
\end{aligned}
```

**Theorem 1.** In the specified game, with $`\Lambda_{\rm s} = 0.002`$ and $`X = \mathsf{Adv}_{\rm MLWE} + \mathsf{Adv}_{\rm ST} + \varepsilon_{\rm grid}`$:

(a) For three signers on the parameter sets 1 to 12, $`Q_a \le 2^{70}`$, $`\varepsilon_E = 2^{-77.9}`$ and [the order α of the set](ogive-integers.md#1-the-score),

```math
\begin{aligned}
\Pr[\text{win}] &\le 7Q_h^22^{-513} + \varepsilon_{\rm key} + \varepsilon_{\rm new} + Q_g\big(\varepsilon_{\rm run} + \varepsilon_{\rm pool} + \varepsilon_A + Q_h(2^{-384} + 2^{-254}) + e^{\Lambda_{\rm s}}\varepsilon_{\rm core}^{1 - 2^{-14}}\big), \\
\varepsilon_{\rm core} &= \varepsilon_2 + 4Q_a2^{-200} + \big((1 + \varepsilon_E)e_{\rm s}^6\big)^{Q_a}(1 + 1.21\,\Omega_\alpha)^{Q_a/\alpha}\big(e_{\rm s}^{2Q_a}(X + Q_a2^{-197})\big)^{1 - 1/\alpha} .
\end{aligned}
```

(b) For two pairs in both forms on the parameter sets 13 to 16, $`4 \le N \le 16`$ and $`Q_a \le 2^{64}K`$, with $`K = 12`$ on stock pieces and 9 on Gaussian ones,

```math
\begin{aligned}
\Pr[\text{win}] &\le Q_{\rm off}^22^{-385} + 3Q_h^22^{-513} + \varepsilon_{\rm key} + \varepsilon_{\rm new} + Q_g\big(\varepsilon_{\rm run} + \varepsilon_A + Q_h(2^{-384} + 2^{-253}) + e^{\Lambda_{\rm s}}\varepsilon_{\rm core}^{1 - 2^{-14}}\big), \\
\varepsilon_{\rm core} &= \varepsilon_2 + e^{1643/4096}\big(e_{\rm s}^{4Q_a}(X + Q_a2^{-443})\big)^{1 - 1/4080} .
\end{aligned}
```

(c) Let one party be corrupted at any time, let at most $`N - 2`$ parties make more than $`Q_g`$ runs, let the counts cover all parties, and in (a) let $`Q_a`$ count the attempts of all pools on which two parties have sent Show on one pid. A forgery on a message that fewer than $`T`$ parties approved under its gid, the corrupt one counted, has at most $`N`$ times the bound. (d) All parts hold with $`\mathsf{Adv}_{\rm NMA} + \mathsf{Adv}_{{\rm MLWE}, \eta} + Q_h2^{-254}`$ for $`\mathsf{Adv}_{\rm ST}`$, as in [Rime's Corollary 1](rime.md#4-the-theorems).<sup>[proof](#9-the-other-departures-and-the-end-of-the-proof)</sup>

Consequently, the specification's net effect is to add $`\varepsilon_{\rm new}`$ to the bounds of the main proof. Apart from this, (T4) transfers EUF to the game with traces at a [cost](signer-tries.md#2-the-theorem) of roughly $`3Q_h2^{-256}`$ plus, per key, $`10^7`$ more signatures than in the standard's game. Summed over $`N - 1`$ keys, the first of the two adds at most 0.4 bit to the figures below (in (b) at $`N = 4`$, where $`9Q_h2^{-256}`$ is added to a bound of about $`30Q_h2^{-256}`$). With a single run started at each party, $`2^{64}`$ pools, the caps on $`Q_a`$, and every advantage taken as zero, we get $`\varepsilon_{\rm new} \lt 2^{-250}`$. At $`Q_h = 2^{128}`$ the bound in (a) is dominated by the search on the check, and the resulting values are those quoted at the top of this file. With $`Q_h = 2^{96}`$ the bound is $`2^{-125.1}`$ in (a), while in (b) it is $`2^{-155.1}`$ at $`N = 4`$ and $`2^{-151.8}`$ at $`N = 16`$.<sup>[computed](../code/calc/security/ogive-as-specified.py)</sup>

Each reduction runs the adversary once and does the honest parties' work. The solvers for MLWE and ST add at most $`2^{20}`$ simulated trials for an attempt in (a), and 2,331 trials in (b). A trial [forwards at most 16 inputs](rime.md#66-games-10-to-12-take-the-hidden-piece-out-of-signing), so the solver for ST makes at most $`Q_h + 2^{24}Q_a`$ or $`Q_h + 37{,}296\,Q_a`$ queries, up to $`2^{94}`$ or $`2^{82.8}`$ beyond $`Q_h`$ at the caps. On a grid the trials of an attempt can be held to [2<sup>20</sup> or 2<sup>16</sup> draws in all](ogive.md#5-a-grid-other-options-and-roads-that-lose), so $`2^{90}`$ or $`2^{83.6}`$ at the caps.<sup>[computed](../code/calc/terms/ogive.py)</sup> The advantages in $`X`$ are read at [this work](../security/margins.md#the-work-of-the-reductions).

In outline, Lemma 1 charges $`\varepsilon_{\rm new}`$ in the real game and Lemma 2 strips out names, keepers and hosts. The game left over, $`\mathsf{G}^+`$, is $`\mathsf{G}_3`$ or $`\mathsf{G}_2`$ on the specified inputs of the hashes, with (T1) to (T4) visible. Lemmas 3 to 6 adapt the hops of the main proof to $`\mathsf{G}^+`$.

## 3. Short streams and zeros

**Lemma 1.** Drop the refusals of zeros, of equal strings and of bytes that equal the seed, and the caps on SampleInBall and ExpandA under the group's key. This lowers the chance of a win by at most $`\varepsilon_{\rm new}`$.<sup>proof</sup>

*Proof.* Run both games on the same tables and coins. They agree unless an honest seed is zero, the bytes of a run are zero or equal its seed, a string of a pool is zero, both strings of a state are equal, or an honest party calls one of the two functions on a short stream. In the last case a counted call has returned a value in a set that its input fixes, of measure under $`2^{-425}`$ at 256 bytes for a challenge and 1,008 for a polynomial,<sup>[computed](../code/calc/security/ogive-as-specified.py)</sup> as in [Theorem 2 on Rime as built](rime-carried.md#2-caps-on-streams). What a party does at a short stream is not read, and a verifier with caps accepts fewer signatures. ∎

## 4. Names, keepers and hosts

**Lemma 2.** After Lemma 1, each adversary in the specified game gives one in $`\mathsf{G}^+`$ with the same view, calls, counts and win.<sup>proof</sup>

*Proof.* A wrapper keeps a *book* for each keeper: the names of its pools with their pid, its counters, its blocks, free attempts and open lists by name, and the stored replies. pid, ct and $`d_1`$ are hashes of sent bytes that a keeper computes itself, so the wrapper's calls for them add no input. A name is a part of its digest, so both games hash the same requests into pb. A keeper takes no second pool of one name in its life and no second open list of one name. So in a book a name stands for one pid or one $`d_1`$, and an attempt for one pair of pid and index.

The wrapper runs on the book the tests that $`\mathsf{G}^+`$ lacks: the search for a state by name, the caps, and the refusal of a second pool or list of one name. By (O) these come before a counter moves and behind tests on requests and books alone. At such a refusal it passes nothing on. Open and Take find a block by pool and $`a`$, so at a wrong $`K`$ the wrapper strikes the block from the book. An act of a host, a restart and a stored reply touch the book alone. Each other request goes to the party of $`\mathsf{G}^+`$, with whole digests for names. By induction, each block, free attempt and open list of a book stands at this party in the same state, and the counters of each pool in a book are equal. So the party makes the same tests on the same values and sends the same bytes. Its verdicts and (T2) tell the wrapper what the step spent, also whether a failed draw ended the pool. A state that only the party still holds is never addressed again.

In $`\mathsf{G}^+`$ a party is one process. This loses nothing. A pool passes to one keeper, a list reads pools of one book, and the label of each value of $`F`$ in sections 7 to 11 is pid or a digest that fixes pid. Two states of a party reach one pid only on equal fresh strings or a collision. There the wrapper gives up, and we count this event as a win of $`\mathsf{G}^+`$ under the key of this pool, whose data passed Check. Game 1 or 4 prices it. A corruption shows the seed and all bytes drawn, from which the wrapper forms each state in a book. ∎

About $`2^{64}`$ calls are needed to find two pools or lists that share a name. A pair like that can route a request or a stored reply to the wrong place, with no effect beyond spending or repeating work, and parties that take one name for different pools or lists end up with different digests.

## 5. Keys

**Lemma 3.** [Rime's Lemma 1](rime.md#61-games-1-to-3-reach-an-ideal-key) holds for section 4 at the cost $`\varepsilon_{\rm key}`$, $`Q_g`$ and $`\varepsilon_{\rm run}`$, with $`p_{\rm pass} = 1`$, where $`U^\ast`$ is $`\lbrace u^\ast\rbrace`$ or the team of $`u^\ast`$ and part (d) reads (V9). All holders of $`\mathbf{s}_\ast`$ hold one seed, and among three signers so do the honest holders of each piece. A share that passes (V9) meets the premise on shares of the later games.<sup>proof</sup>

*Proof.* We follow [Appendix A](rime.md#appendix-a-proof-of-lemma-1).

- *Description.* The appendix reads it through its hash, the distinct keys, the place of the own key and the sets that index pieces. Fields of fixed length part the bytes, so did fixes form, parameter set, $`T`$, team and blocks. $`T`$ counts approvers, and in section 4 only (V1) and (V10) read it. Check only refuses more data than Rime's.
- *Blocks.* Three signers run the form for 2 of $`N`$ with $`N \ge 3`$, so [Lemma S1](rime-variants.md#4-keys-from-seeds-and-repair) applies, with the label common as in [the parent](glaze-committees.md#5-the-proof). Its identifiers give the second sentence. Among two pairs each party lies in one block, a set of one party from each team lies in none, and pair keys are made and tested for all pairs. So [Lemma 1 on turns](rime-in-turns.md#4-proof) applies.
- *Counts.* The labels of HK and H are Rime's, under a prefix of 64 bytes. A call meets at most $`2NQ_{\rm run} \le 32Q_{\rm run}`$ hidden strings of 64 bytes, inside the 0.01 of $`\varepsilon_{\rm key}`$. Sets fit their two bytes, and pair($`i`$, $`j`$) parts all pairs.
- *One draw.* Step 7 counts a failed draw of $`\mathbf{s}_\ast`$ or a failed (V9) as a loss, so no factor arises, and what a failed check shows is of no use on this view. [Gaussian pieces](rime-variants.md#3-gaussian-pieces) take the variances of Rime's parameter set 5.
- *No acknowledgement.* No step of the appendix needs one. Behind Check the box is the one that its owner signed, by (B1) and (B3), so all later tests of Recover pass, and by (O) none is reached on other data. A test of the own signature passes by (V2).
- *Traces.* The five premises of [the file on traces](signer-tries.md#4-in-the-proof-of-a-design) hold. The seed of the identity key serves this key alone, and rnd is a value of Draw, which the solver for (B3) forms itself, without the key. A run signs twice, a coin counts as hidden only until its run calls the signer, and by (O) a box is signed after all checks. [Section 14 of the specification](../specs/ogive.md#14-what-the-caller-must-ensure) counts a run before it starts, so each run that calls the signer is counted. A failed draw of an identity key belongs to EUF as built.
- *(V9).* Triple($`S`$, $`m`$) is $`3\mathbf{x}_G`$ for $`G = S \setminus \lbrace m\rbrace`$, and each group holds an honest party, which tests it. Passes is the test of [the all-live signer's Lemma 1](all-live.md#4-five-lemmas-on-the-new-parts) with $`9 \cdot 32`$ for 32, whose proof reads no range, so $`\nu^2 \le (1 - \zeta)B^2`$. Each piece comes from a seed by Piece, also under a corrupt dealer, so its values lie within 4, or within 13 deviations, and no word overflows. Among two pairs a share is one whole piece, and the parameters are Rime's for 2 of 2 but for hid,<sup>[computed](../code/calc/security/ogive-as-specified.py)</sup> which only the scores of Steer read. ∎

*Counting runs.* Before each start a host tests its cap and raises its count of runs in one act, for all processes of the party and in a store that no restart or restore lowers, and it never takes a raise back (section 14). With a cap $`c`$ this yields $`Q_g \le c`$ and $`Q_{\rm run} \le Nc`$. Starts that stop after round 1 must be counted. In round 1 the digest of a deal names the description and the two parties but no run. At $`N = 3`$, the deal between the two honest parties consists only of the hidden seed. Every start hence tests the same single table of $`Q_h`$ digests, which matches the term $`(N + 0.01)Q_hQ_{\rm run}2^{-256}`$ up to the factor $`N`$. For $`N = 3`$ and $`Q_h = 2^{128}`$ the term equals $`2^{-124.8}`$ with one start at each party, $`2^{-116.4}`$ with $`2^{10}`$ starts in total, and $`2^{-106.4}`$ with $`2^{20}`$. For three signers with $`N \le 5`$ and a single cap on both counts, it remains below the check's term $`cQ_h2^{-250}`$.

*Two holders of a known piece.* Among two pairs no identifier binds a seed, and (V8) tests the image alone. So the proof does not ask that two honest parties of $`A`$ hold one piece. The flag of $`A`$ in $`b_k`$ is the one that $`h`$ computes, the least honest party of $`A`$ in $`S`$. The main proof of Theorem 2 uses only that $`h`$ sends one of its two keys at a place, the one for this flag. The keys of a second honest party can only keep a value shut.

*Programmed inputs.* Beside challenge inputs and the streams of ExpandA, the games set inputs under dkg/rho, dkg/image, commit, shift and mask, with $`144 + 32N`$, 202, 294, 218 or 250, and 186 bytes, and among two pairs under the labels of chains and link keys, with 176 to 282 bytes. None has 48 or 832 bytes, and each begins with a prefix.<sup>[computed](../code/calc/security/ogive-as-specified.py), and matched to whole runs of [the Python reference](../code/ogive/reference)</sup> Calls under a hidden key need no value in the table, since each other call there is a stop, also the last Verify. So Lemmas 3 (c) and 12 (a) and Corollary 1 of Rime apply.

## 6. Pools

**Lemma 4.** [Lemma 2 on kits](ogive.md#2-three-signers-under-one-test) holds for section 7 at $`\varepsilon_{\rm pool}`$, with each verdict in view.<sup>proof</sup>

*Proof.* We lay section 7 beside [the parent's proof](glaze-committees.md#5-the-proof). (a) and (b) read ct, pid, toss, $`k_G`$ and salts, whose inputs hold the parent's parts and $`J'`$. (c) A MAC reads round, sender, message and seen_G. This digest starts at pid, which fixes the two rounds of the first toss, and takes in all later bytes of the link in both directions. So outside collisions equal MACs mean equal bytes. A Keep tests a MAC on the Show of each other party, who has passed (P4) and (P5) on both its links, and a MAC of Swap reads the six digests. dg_0 reads all bits that the prover sent. The weights come from a call on cn_0 and dg_0. Outside a late cn_0 its input fixes pid, prover and the bits, so a false relation survives it with chance $`2^{-256}`$. A point must miss the roots of one level, and up to 4,096 kits no level has a degree above 44,<sup>[computed](../code/calc/security/ogive-as-specified.py)</sup> so a call lifts a false claim with chance under $`2^{-250}`$. Show opens no bit, so (P6) has no piece to test. The hidden group has equal pieces by seen_G, and each gate meets its relation. The program Kit gives the masks and verdict bits of the main proof,<sup>[Lean](../lean/Ogive/Statement/Circuit.lean)</sup> with [the excess ε<sub><i>E</i></sub>](ogive-integers.md#1-the-score).

(d) A pad reads round and sender, and serves one message. Wire $`f`$ and gate $`t`$ read their own strings of a stream. A MAC from an honest sender passes on its own bytes or by a guess, at most six for a state. By (O) the final tests are reached behind both MACs alone, where their verdicts follow from the view, as there. The digests of an honest proof are uniform, and reach $`u^\ast`$ or may be handed to it, so the refused draws of points follow from the view too. ∎

Among two pairs section 7 is the pool of the main proof, with two empty fields in pid.

## 7. What time shows

**Lemma 5.** Games 2 to 12 of both proofs give (T1) to (T3) with no loss, and a short shift or pad costs no term.<sup>proof</sup>

*Proof.* For known groups and for $`A`$ the games run real code. Bytes that a Commit or a round forms and then does not send are drawn as if they were sent. Take hidden values.

*Draws.* At the first Commit of an index the game runs the draws of its hidden groups on fresh strings, as far as they fail, and stores the pattern for both holders. Draws are independent and alike given $`\mathbf{A}`$, and read no piece. So the kept nonce and noise are independent of the pattern, and wait for the completion, as in Lemmas [2](ogive-integers.md#1-the-score) and [3](ogive-integers.md#2-draws-on-a-grid) on the integers. The places of refused half-bytes of $`\mathbf{s}_\ast`$ are drawn and stored in the same way, at their first use in Game 3.

*Pads.* At Commit draw the places of refused bytes, and refuse if too few bytes are left. Then sd never leaves. Else the digits are uniform given these places. At the completion program each kept byte uniformly among those with its digit, or with any digit behind the last one that is read, and each refused byte uniformly among the refused values. This is exact.

*Shifts.* Let a tuple hold the whole string of 1,536 bytes. Given that it suffices, $`\mathbf{y}^+`$ is uniform on $`[-4, 4]^{1280}`$, so Lemma 1 (c) of the main proof holds. If it runs out the place has no pick, and the uniform trial is kept. Define $`\pi_0`$ on uniform strings. The chance of a pick keeps at least $`1 - 2^{-195}`$ of its size, and both capped loops keep their terms.<sup>[computed](../code/calc/security/ogive-as-specified.py)</sup> Picks read values that requests have carried, so their time shows nothing.

*Verdicts.* (B2) compares hashes of supplied strings. A test of one piece in (L4) passes on the sum of sent values, or guesses an unsent one. So does a showing. In Call the place is public. If the chain has opened up to a last slot before this place, the shown flags tell that sent_k fails. Else the joint verdict is 0 unless the value is an opened show, and there the flag of the place has shown. In key generation a tag of an honest sender passes on its own bytes alone. Behind it (V6) and (V8) pass on hidden values by step 5 of Appendix A, and they read known values elsewhere. A failed (V9) in a run loses this view, and Lemma 3 covers Recover. ∎

## 8. Counts of guesses

A call has one label, and a label names where its hidden part belongs. Call a value of 64 bytes *late* if a call returns it after an earlier call, or a list that an honest state has kept, held it in the field of this kind. The kinds are pid, cm, $`d_1`$ and each later digest $`d`$, and among three signers also the digests of tosses, toss, dg_n, cn_0, lb and pb.

**Lemma 6.** Late values have chance at most $`Q_h^22^{-512}`$. Outside them and collisions, a call or a test meets at most the values of Table 1, which are those at which a game stops. So the terms of Games 1, 4 and 6, or 1 and 5, of the main proof stand.<sup>proof</sup>

*Proof.* An earlier call holds at most one field of the kind and place that a later call names. For cm and the digests of tosses only kept lists count. A state that binds a list has made four calls or more for at most two foreign digests that a proof reads, and one that keeps the list of a toss has made two calls for one corrupt place. So a call meets at most $`Q_h`$ strings. Outside late values a digest in a call fixes its pool when the call is made, or no honest party ever forms it. The table then follows from the inputs in sections 7 to 11, whose labels whole runs of the reference meet, with no other.<sup>[computed](../code/calc/security/ogive-as-specified.py)</sup> ∎

| Form | Label or test | Named by | Hidden values met |
|-|-|-|-|
| both | each stream; commit | pid and group; pid, $`a`$, $`K`$, party | one $`k_G`$; one sd of 48 bytes |
| both | shift, opened; a piece in (L4) | $`d_1`$ | one sum with an unsent part |
| three | toss; pool, coins | set and party; pid or its list | $`Q_p`$ strings of 48 bytes; up to three |
| three | proof; common; blind | pid and prover; pid; lb | one salt; one seed (Game 2); one $`k_S`$ |
| three | mask; a showing; a MAC | pb and party; list; link and round | one seal; one seal; one MAC |
| pairs | across, start, key | $`d_1`$ or $`d`$ | the true and the taken link key of each honest party of $`A`$, so four |
| pairs | begin; chain, show; slot; Call | $`d`$ and group; an open chain value; the same; list and place | one unsent value, or one show |
| pairs | chain, show, body, slot | nothing | up to $`Q_h`$ shut chain values, which weigh one key |

**Table 1.** What one call or test can meet. Values have 32 bytes unless a cell says otherwise. Calls under claim and call hold bits that a search finds, which is why [no digest after the first Score is sent](ogive.md#2-three-signers-under-one-test).

So among three signers one guess for each call or test suffices where $`\varepsilon_1`$ has four, and among two pairs four suffice where it has eight. [Lean's proof](../lean/Ogive/Proof/Three/HideJoinBase.lean "cap_le") also charges one for each call, on up to $`4Q_h`$ calls. Its factor 7 holds these four and a part of its quadratic term.

## 9. The other departures, and the end of the proof

| The specification | Why the hops stand |
|-|-|
| All parts are framed. $`d_1`$ holds $`w`$, Claim holds its count and words of 8 bytes, pb reads whole requests, a chain value has zeros for absent keys after its flag, and the first one has the label begin | each input fixes the parts that the main proof names, and labels differ |
| One stream for a name and a digest | places, values, bodies and slots read disjoint bits, once each |
| A veil is one byte modulo $`\mathsf{G}`$, and cancelling masks fix bit $`k`$ of word $`k`$ | $`\mathsf{G}`$ divides 256; the words are uniform with a zero sum in each entry |
| Pads and fill read link_i; each Commit repeats the link string; (B1) compares it | further public parts; equal bytes under a pad that serves this message alone |
| Chain values, pads, shows and parts behind the last slot, and parts at places with flag 0, are formed for constant time | no message and no verdict reads them, so the games drop these calls |
| Flags names its first place; $`J`$ and $`J'`$ are multiples of 16; (L3) also reads did and the party; kits are erased below the counter | tests and acts of the main proof, or narrower ones |
| A pool with no kit or index left stays kept; a keeper has one gid | (S1) and (B0) refuse; this is the test of gid in (L2) |
| A second List leaves the list open; kinds of refusals are free, and their order within (O) | a refused List moves no mark; a kind follows from the verdicts of (T1) |
| Masks take ten bytes modulo $`p'`$ | a value costs under $`2^{-120.6}`$ at the order $`2^{14}`$, under the $`2^{-105.1}`$ in $`\Lambda_{\rm s}`$ |
| Score, Noise and Round in integers; $`L`$ = 32, 22 and 24; indices modulo $`16L`$ | [Lemmas 1 to 3 on the integers](ogive-integers.md), and a point depends on its index modulo $`16L`$ alone, modulo $`q`$ |
| Steer keeps or drops a short challenge; $`k_S`$ is formed late | Lemma 1; no byte changes |
| Requests on a run or on a pool in the making carry no name | the adversary delivers any bytes to any state |
| Coordinators and relays test lengths, digests and signatures | they hold no secret, and the adversary plays them |

**Table 2.** The short cases. The figure on masks is [computed](../code/calc/security/ogive-as-specified.py).

*Proof of Theorem 1.* Lemmas 1 and 2 lead to $`\mathsf{G}^+`$. The solver for EUF passes on the traces that its game shows, and all other games sign with real keys, which gives (T4). Lemmas 3, 5 and 6 give Games 1 to 3, and Lemma 4 gives Game 4 among three signers. By Table 2 the messages of sections 8 to 11 are those of the main proof under a renaming of inputs that is one to one. So Lemmas 1, 3 and 4 and the proof of Theorem 2 there hold as written, with Lemma 5 for time and Lemma 6 for their stops.

The parameter sets 1 to 12 meet the seven conditions on their integers. The file on the integers gives $`\Lambda_{\rm s} \lt 0.002`$ on these sets and on 15 and 16, and [Rime's Lemma 4](rime.md#63-games-5-to-7-make-draws-lazy-and-exact) at two signers gives it on 13 and 14. For (b) read [Theorem 1 (a) on turns](rime-in-turns.md#3-the-model-and-the-theorems) at $`f = 1`$, with $`\Lambda \le 1{,}643`$. For (c), the wrapper passes the corruption on, and the guess of $`u^\ast`$ uses (a) or (b) as a black box, where it runs the keepers and hosts of $`u^\ast`$ on real values. For (d), the table differs from the oracle only at inputs that begin with a prefix or with the $`\mu`$ of an opened list. ∎

## 10. Rules and limits

The rules below each back one step of the proof. For the first three, the attack that comes with the rule shows what is lost if it is dropped.

- *Marks by pool and index, the gid in (L2), and bytes that serve once* are the rules behind Lemma 2. Dropping any one of them makes a second response or a foreign nonce visible.<sup>measured: [marks](../code/experiments/attacks-pingo/variants/ogive-marks.out), the others [among three](../code/experiments/attacks-pingo/tests/ogive/three.rs) and [among two pairs](../code/experiments/attacks-pingo/tests/ogive/pairs.rs)</sup>
- *Approvals by gid.* An approval filed by message and party, and by nothing else, signs under another key.<sup>[measured](../code/experiments/attacks-pingo/tests/ogive/duties.rs)</sup> The did inside an approval is there for [hosts in several committees](ogive-committees.md#1-game-and-rule).
- *Order of tests.* A box is formed from its secret plus a pad that the mac names, so a cheater can change a seed it knows while the mac stays the same. Suppose that this order is dropped and time shows the verdict of (V9) behind a failed Check and a failed mac, on data that list the new seed. With three signers and $`N \ge 4`$, an honest party then tests $`3\mathbf{s}' + \mathbf{s}_\ast`$ at each Recover, for pieces $`\mathbf{s}'`$ that the cheater picks, and a search over about $`2^{15}`$ seeds or more turns up a piece near the bound. In a model of parameter set 2, 60,000 verdicts of this kind leaked over 1,300 of the 1,536 values in the second part of $`\mathbf{s}_\ast`$.<sup>[measured](../code/calc/security/ogive-order-of-tests.py)</sup>
- *One verdict in Call.* The flag of a dead place is never drawn in the games, so they do not model a verdict on (R2) alone.
- *Acts of hosts.* A host that ends a pool or a list according to a secret, such as a flag or a count, leaks that bit, and no game releases it.
- *Wider games.* Other files extend the game with [clones of keepers and pools](ogive-cloning.md#6-key-generation-and-the-specified-form) while sound parties are present, [seeds that serve several descriptions](ogive-committees.md#2-theorem-and-proof), [quantum queries](ogive-quantum.md#2-the-theorems) where time shows verdicts alone, and [levels and the count of signatures](ogive-notions.md#5-levels).

- Nothing claimed here extends to compiled code, timing on a machine, erasure or faults.
- No code enforces the caps on $`Q_a`$, $`Q_g`$ and $`Q_{\rm run}`$. The last two are a duty of the host, and nobody counts $`Q_a`$.

## The Lean model

One step of this proof is formalized in Lean. The others are pen-and-paper arguments or computations. [Statement.Circuit](../lean/Ogive/Statement/Circuit.lean) defines Kit, the program used in Lemma 4, together with its masks and verdict bits. It also states the property `Computes`, which says that on plain bits Kit produces the verdict bits for its number and the sum of its three masks. The property is proved by [kitComputes](../lean/Ogive/Main.lean "Ogive.Main.kitComputes"). In the Lean model of the main proof, [cap_le](../lean/Ogive/Proof/Three/HideJoinBase.lean "cap_le") totals the charge for guesses among three signers, although no step of the present proof relies on it. That model also charges each call one guess, but across up to $`4Q_h`$ calls, as described at the end of [section 8 above](#8-counts-of-guesses). Its factor 7 accounts for these four and for a part of its quadratic term.

## Credit

The argument for keys mirrors [Rime's Appendix A](rime.md#appendix-a-proof-of-lemma-1), the argument for pools mirrors [the proof of Glaze on committees](glaze-committees.md#5-the-proof), and the identity signer's trace is dealt with as in [the file on signer traces](signer-tries.md#4-in-the-proof-of-a-design).
