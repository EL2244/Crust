# One round after the message

FROST signs in one round once the message is known. The sections below work out what is needed to sign in one round after the message when the output has to be one standard ML-DSA signature that the unmodified FIPS 204 verifier accepts. Three options are weighed: restricting the group to two signers; sending large first messages, called tokens, while the message is still unknown; or combining tokens with a short digest, called a stamp, written into the signature's context string. The discussion works around a lower bound, [the bound on rounds](../walls/rounds.md), and takes [Rime](rime.md) as its base.

## The obstacle

ML-DSA derives the challenge $`c`$ by hashing the message and the commitment $`\mathbf{w}`$. In a threshold signer, $`\mathbf{w}`$ is the sum of the signers' parts. Each signer learns from the coordinator's *request* what to sign and who its co-signers are. A signer replying within one round works out the final commitment from the data already in its possession, with nothing more to wait for. A corrupt signer is in the same position and can do this for any message.

If the honest part of $`\mathbf{w}`$ is fixed before the message, the adversary tries many values for the corrupt part and builds two lists of challenges, one list under a message that will be signed and the other under a message that will not. A collision between the two lists means that one honest response signs both messages. ML-DSA-65 has $`2^{225}`$ challenges. As a result, a common challenge is found after around $`2^{113}`$ hashes, and a forgery after about $`2^{115}`$ with these two lists, or $`2^{114}`$ with one list only.

The signers are assumed to hash in the clear, each computing the challenge itself, and no party is assumed to be trusted. Two main approaches are available under these assumptions.

- The other signers get the honest signer's contribution before hashing. This costs network delays. The section after this one applies the approach to two signers.
- The request modifies the honest part of $`\mathbf{w}`$, much as FROST's binding factor does, so the adversary cannot know that part in advance. In the case of one open session that always signs, the search gets to $`2^{192}`$ only if its space is about 155 bits larger,<sup>[Lean](../../lean/LowerBounds/Rounds/Main.lean#L49 "LowerBounds.Rounds.levels")</sup> and a hashed factor that, unaided, selects among commitments fixed in advance must range over more than $`2^{157}`$ values ($`2^{159}`$ are enough against classical queries in a generic model).<sup>[proof](../../proofs/lower-bounds/rounds-factor.md#1-a-free-field)</sup> The Lean count takes as a premise that the map to challenges is balanced to within 0.1%. More values are needed with [many open sessions](../../proofs/lower-bounds/open-sessions.md), or when part of the request is the adversary's free choice. The rest of the page pursues this approach.

## Two signers

The setting has $`T = 2`$ and the coordinator on one signer's machine; a phone signing together with a server is an example. Rime has each signer encrypt its commitment under a one-time pad and send it before the message. Once the message is known, a signer opens its commitment by sending the pad and then sends its response.

Running on the coordinator's machine, the local signer opens at no network cost, and its pad goes to the remote signer along with the request. By the time the remote signer hashes, it already has the local signer's opening, and it opens and responds in one reply.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/rime-pair-dark.svg">
  <img src="../../figures/rime-pair.svg" width="640" alt="Two orders of delivery for two signers when the coordinator runs on the first signer's machine. In the usual order the remote signer is asked twice. If the local signer opens first, its opening rides on the request, and the remote signer opens and responds in one reply.">
</picture>

Figure 1. Rime with two signers, its messages delivered in a different order and otherwise unchanged.

Rime's steps are untouched, and the order of delivery is the one thing that differs. Rime's proof, along with its bounds on forgery, holds as it stands, because the adversary in the security game already chooses that order. This schedule adds no bytes, and the remote signer is spared a round trip.

A deployment must satisfy two conditions. The local signer must run in a process where the coordinator can neither read nor write its memory, storage, source of fresh randomness or approvals; without this isolation it cannot count as honest when the coordinator is corrupt. Moreover, the schedule is limited to two signers. With a third signer, two signers are remote and one of them needs the other's opening; that path then has three network delays on a mesh and four through a coordinator.

[2Schnorr](https://www.ndss-symposium.org/ndss2003/proactive-two-party-signatures-user-authentication/), a two-party Schnorr signer, uses the same schedule. [TOPCOAT](https://link.springer.com/article/10.1007/s10791-024-09449-2) is a further two-party signer with local rejection, with three rounds and a verifier designed for it. [ThAigis-2P](https://eprint.iacr.org/2026/2987), which targets the verifier of the lattice scheme Aigis-sig, also has two signers, local rejection and one online round.

## Tokens

A *token* is a first message that a signer sends before the message is known. It commits to nonces that the signer will use later, and the request fixes how they are combined. In FROST the token is a pair of nonce commitments, combined by a hash of the request ([RFC 9591](https://www.rfc-editor.org/rfc/rfc9591)). With such tokens, FROST signs in one round.

### The two-nonce token

The *two-nonce token* is the lattice counterpart of this construction. It extends ML-DSA's public matrix by an identity block, $`\bar{\mathbf{A}} = [\mathbf{A} \mid \mathbf{I}]`$, and a nonce $`\bar{\mathbf{y}}`$ for this matrix has one part multiplied by $`\mathbf{A}`$ and another added directly. Each party publishes $`\mathbf{D} = \bar{\mathbf{A}}\bar{\mathbf{y}}_0`$ for a wide nonce and $`\mathbf{E} = \bar{\mathbf{A}}\bar{\mathbf{y}}_1`$ for a narrow nonce, whose coefficients are small. For a given request the commitment of a party is $`\mathbf{D} + \rho\mathbf{E}`$, with $`\rho`$ a dense ternary polynomial of 405 bits hashed from the request. The party's response $`\bar{\mathbf{z}}`$ applies the same weights to the two nonces and adds $`c`$ times the key $`\mathbf{s}`$. The second nonce must be narrow, because $`\rho`$ scales it and the sum has to remain short. No attack on this token is known as long as each token is answered once, but a signer that is cloned or reset can answer twice.

FROST's proof, a reduction from one-more discrete logarithms, breaks down in this setting. Its rewinding makes it answer one token for two requests ([Bellare, Tessaro and Zhu, 2022](https://eprint.iacr.org/2022/833), Lemmas 5.2 and 5.5), and on lattices the difference of two answers to one token no longer contains the wide nonce:

```math
\bar{\mathbf{z}}_1 - \bar{\mathbf{z}}_2 = (c_1 - c_2)\mathbf{s} + (\rho_1 - \rho_2)\bar{\mathbf{y}}_1 .
```

The narrow term is now the key's sole mask. A single pair discloses $`(c_1 - c_2)\mathbf{s}`$ modulo $`\rho_1 - \rho_2`$, and from three or four pairs one computes the key's part $`\mathbf{s}_1`$, for a key of the standard distribution or one of deviation 64, on requests that pass two public tests.<sup>[proof; computed](../../proofs/two-nonce-token.md#2-two-answers-on-one-token)</sup> Executed over the algebra, the attack needs two to four pairs for a key of the standard distribution (two or three at the token's narrow nonce) and three to five at deviation 64.<sup>[measured](../../code/calc/security/attacks-token-answered-twice.py)</sup> Security would then hinge on a one-more assumption close to the security of the scheme, and no reduction of it to a studied problem is known. [Two jointly secret nonces](../test-hidden/two-nonces.md) outlines this option for a large group with an honest majority.

For the scheme of [Espitau, Katsumata and Takemure, 2024](https://eprint.iacr.org/2024/496), [Zhu and Tessaro, 2025](https://eprint.iacr.org/2025/436) reduce a one-more problem to MLWE and MSIS. Their proof shifts the key along a planted short vector, which only works with a wide Gaussian key. A standard key, uniform on $`[-4, 4]`$, cannot absorb the shift.

### The gadget token

Another option is a proof without rewinding, whose simulator has no key and answers signing queries by programming the hash. The simulator picks $`c`$ and the response first and derives the commitment from them, but by then the token has already been sent. It needs the ability to open a given token anew for each request, toward a target it chooses later.

The *gadget token* achieves this. The narrow nonce becomes $`m`$ narrow columns. The signer stores a short secret matrix $`\mathbf{R}`$ of $`m`$ columns and publishes $`\mathbf{E} = \bar{\mathbf{A}}\mathbf{R}`$. The polynomial $`\rho`$ is swapped for a vector $`\mathbf{u}`$ of $`m`$ small digits hashed from the request. The commitment is $`\mathbf{D} + \mathbf{E}\mathbf{u}`$, and $`\mathbf{R}\mathbf{u}`$ is added to the response. For each request the columns are combined differently.

The proof substitutes $`\bar{\mathbf{A}}\mathbf{R} + \mathbf{G}`$ for $`\mathbf{E}`$, where $`\mathbf{G}`$ is a public gadget matrix. The switch cannot be detected, since $`\bar{\mathbf{A}}\mathbf{R}`$ is already indistinguishable from random under MLWE. The commitment now has a term $`\mathbf{G}\mathbf{u}`$, which can hit every multiple of a step $`\Gamma`$. The step can be as coarse as the signer's noise, because the directly added part of the nonce is also the simulator's choice and absorbs the remainder.

Concretely, ML-DSA's modulus satisfies $`q - 1 = 2^{13} \cdot 31 \cdot 33`$. One row of $`\mathbf{G}`$ with entries $`\Gamma = 2^{13}`$ and $`31\Gamma`$ sends two small digits to any multiple $`(u_0 + 31 u_1)\Gamma`$. After fixing $`c`$ and the response, the simulator solves for the digits that bridge the gap from $`\mathbf{D}`$ to its target, and programs one hash to output those digits and the challenge hash to output $`c`$ (Figure 2). No matter which tokens the corrupt parties send, a public shift of the commitment, obtained by hashing, keeps the input of the challenge hash fresh.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/one-round-token-dark.svg">
  <img src="../../figures/one-round-token.svg" width="640" alt="In the protocol, hashed digits pick a combination of a token's narrow columns, so each request gives another commitment, which the signer can open. In the proof, a gadget hidden under the columns lets programmed digits move the commitment to any target modulo q.">
</picture>

Figure 2. One token, in the protocol and in the proof. The number lines depict one coefficient of the commitment.

Similarly, the proofs of MuSig-L ([Boschini, Takahashi and Tibouchi, 2022](https://eprint.iacr.org/2022/1036), section 4.3) and Ringtail ([Boschini et al., 2025](https://eprint.iacr.org/2024/1113)) plant a trapdoor in the first message. In those proofs the binding vector is a Gaussian preimage, while in this token it is simply a vector of digits. By [Ringtail's printed rule](../../proofs/room-for-two-rounds.md#4-ringtails-rule), with its constant fitted to the paper's table, the preimage already adds to one signer's response a term several times wider than the margin that ML-DSA-65's verifier leaves. On lattices, combining many nonces by a hash of the request is due to MuSig-L, which follows [MuSig2](https://eprint.iacr.org/2020/1261) and [DWMS](https://eprint.iacr.org/2020/1245); for $`T`$ of $`N`$ it is due to [Espitau, Katsumata and Takemure, 2024](https://eprint.iacr.org/2024/496), under a one-more assumption, and to [Chairattana-Apirom, Tessaro and Zhu, 2024](https://eprint.iacr.org/2024/467). The [extractable digest](../aggregate/extractable-digest.md), employed when separate signatures are aggregated, follows the same pattern, with a trapdoor that only the proof contains.

### The guessing loss

A *guessing loss* accompanies the gadget token. The reduction plants $`\mathbf{G}`$ by embedding an MLWE challenge in $`\mathbf{E}`$, and for that reason $`\mathbf{R}`$ is not known to it. Answering is nonetheless possible, but only for digits that it fixes at the time the token is sent. At that point the reduction must already know which request the token will answer. Of the $`Q_u`$ hashed requests that the attacker makes, the reduction guesses one.

This loss is largely unavoidable. The argument is about a classical black-box reduction from a non-interactive problem. The reduction runs the attacker a single time and answers hash queries almost uniformly; we assume further that all of its valid answers on a real token open the same nonce. Under these conditions, every answer is a linear equation in the secrets. With more than $`5m+10`$ such equations, one can solve for the key. A reduction of this kind can answer only a small number of requests, and its loss is roughly $`Q_u/(5m+10)`$. [This lower bound](../../lean/LowerBounds/Reductions/Statement/Guess.lean) is valid in a model that has binary digits, a single honest signer, one attempt per token, no steering, and no rounding of the token. In this model, the columns and keys have coefficients no larger than approximately 1,100, and a heuristic volume count gives a token a single opening.<sup>[estimated](../../code/calc/bounds/reductions.py), with [the proof](../../proofs/lower-bounds/reductions.md#the-guess-of-the-answered-request)</sup> The Lean formalisation samples each challenge from 256 bytes of hash output (the maximum the code reads); if those bytes are exhausted, the challenge has fewer than 49 terms ([bounds and premises](../../lean/BOUNDS.md#s3)). The bound is a limit on a proof technique rather than an attack.

The loss can be absorbed by widening the columns, by aborting rarely, much as in [Pan and Wagner, 2023](https://eprint.iacr.org/2023/198), or by putting a code on the digits. The code introduces a new assumption, for which no reduction to a studied problem is known. One-round Rime, described below, combines the first two, while coded tokens, which appear further on, use the third.

### Gadget tokens in ML-DSA-65's format

[Whiteout](../test-skipped/flooding.md) never rejects, and its key is dealt and capped. Equipped with gadget tokens, it signs in one round against $`T-1`$ static corruptions and classical queries, under ML-DSA's lattice problems at parameters that differ from the standard's, if no state is reset and no token is cloned.<sup>[proof](../../proofs/gadget-tokens.md#2-model-and-theorems)</sup> A signer refuses a list that names a party twice, answers each token once and keeps the columns secret, and [each of these rules stops an attack](../../proofs/gadget-tokens.md#7-what-the-bound-loses). A token is 55, 82 or 162 kB in size for at most 4, 16 or 64 signers,<sup>[computed](../../code/calc/obstacles/gadget_tokens.py)</sup> and a signer reads all the tokens in its set. The note measures an attacker's success probability relative to the work it spends ([time over cost](../across/margins.md#cost-of-an-instance)). Under that measure the guessing loss counts in full against the classical bound. With $`2^{64}`$ tokens and the same number of requests, the bound certifies fewer than 120 bits in gates, while for ML-DSA-65 the figure is 204.<sup>[estimated](../../proofs/gadget-tokens.md#7-what-the-bound-loses)</sup> A [list of votes](../chain/vote-lists.md), where each party contributes one ordinary 3.3 kB signature, is already a one-round scheme, and in ML-DSA-65's format it is preferable unless a signature has many verifiers, since each of them reads all the votes.

ML-DSA-87's format is larger and has enough space to absorb the loss. That is where gadget tokens are combined with Rime.

## One-round Rime, with and without a stamp

We work with ML-DSA-87's verifier and [a key sized for category 3](rime-shorter.md), the level of ML-DSA-65. Throughout, *narrower key* means this key. ML-DSA-87's verifier accepts it, but its estimated security level is ML-DSA-65's, and so the goal differs from that of signing under the ML-DSA-65 verifier. The format has a large enough noise budget that Rime's local rejection, in which each signer tests the part that belongs to it, works up to 4 of 5.

In *one-round Rime*, a signer's nonce has three summands: a core, an independent part, and the combination of the token's columns $`\mathbf{R}`$ with the hashed digits $`\mathbf{u}`$ as coefficients. The columns are guarded as follows:

- the rejection test reads only the nonce's core, keeping the columns out of it;
- the independent part masks what the digits disclose about the columns.

Two more measures lower the guessing loss:

- The coordinator draws the request afresh until its hash has 17 zero bits and the digits are narrow, and a signer refuses any other request. Fewer requests qualify under the zero bits, which divide the guessing loss by $`2^{17}`$. The narrow digits bound what the responses disclose about the columns.
- A signer aborts one token in 4,096, on a private coin. Without the coin, guessing token by token would lose the number of tokens times the number of requests. With the coin, the proof embeds one MLWE challenge in many tokens and lets a token abort when its guess misses, and the loss becomes a sum. On a second MLWE instance of the columns it loses the square of the number of tokens, times the chance of the abort.

Even so, on one MLWE instance of the columns, the proof loses a factor about equal to the number of hash queries. This forces the columns to be wide, and with the independent part they account for about half of the noise budget.

The protocol ([specification](../../specs/rime-one-round-plain.md)) outputs an ordinary signature under an arbitrary context. Signing has one round before the message and one after it, against $`T-1`$ corrupt parties. The argument, a sketch, treats static corruption and classical hash queries, under SelfTargetMSIS and MLWE at the widths of the pieces and columns. In other words, it works under ML-DSA's lattice problems with distributions or sizes different from the standard's.

### The stamp

A quantum reduction cannot observe the attacker's queries, and this forces the oracle to decide whether an input $`\mu \Vert \mathbf{w}_1`$ is programmed purely from that input. This is possible only if $`\mu`$ identifies the *batch*, the set of tokens that the session uses.

In *stamped one-round Rime* ([specification](../../specs/rime-variants.md#8-one-round-after-the-message)), a second round, run before the message, locks in an unpredictable digest of the batch. The digest and a counter take up 66 bytes and go into the context string, which is the one field that the standard verifier hashes and a signer may choose. This *stamp* lets the oracle decide without looking beyond its input, as an argument against quantum queries demands; that argument is a sketch.

The stamp leaves the loss in the number of hash queries in place, and for quantum queries that loss worsens with their depth. The stamped form asks for 8 zero bits in the request's hash, down from 17, and offsets this with wider columns, which shortens the coordinator's search for a request.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/rime-columns-dark.svg">
  <img src="../../figures/rime-columns.svg" width="640" alt="FROST mixes two committed nonces by a hashed binding factor. Stamped one-round Rime mixes many committed short columns into each nonce core by small hashed digits, and the stamp that fixes the digits also heads the context string that the verifier hashes.">
</picture>

Figure 3. FROST and stamped one-round Rime, compared. The stamp sets the hashed digits that combine the columns and also forms the start of the context string that the verifier hashes. The independent part of each nonce is not shown.

[ML-DSaaS](https://eprint.iacr.org/2026/814) (Rambaud, Roth and Urban, 2026) is another design with a *salt in the context string*. Its salt is chosen fresh with the message by a client, or by a client together with a relayer. It uses no columns, but some party besides the signers must be honest.

### Comparison with two-round Rime

Saving the round comes at the expense of several times as many bytes sent in advance, three MLWE instances that we chose on top of Rime's one, and part of the margin over ML-DSA-65. The unstamped form offers no argument against quantum queries, and in the stamped form the loss gets larger with their depth. [Two-round Rime](rime.md) keeps the same factors on its lattice problems against quantum queries as against classical ones, and for most uses it is preferable.

## Limits

- Verifying a stamped signature calls for a verifier that prepends the stamp, which arrives with the signature, to its context string. The stamped form is ruled out for TLS 1.3 and X.509, whose contexts are fixed. No application that interprets contexts of 66 bytes or more differently may use the key.
- Tokens of one-round Rime are bound to their signer set, and if no batch has been prepared for a message, signing it goes through all the rounds.
- Aborts cannot be told apart from rejections, and a wrong response cannot be traced back to its sender.
- From a few answers on one token with columns, the share can be recovered. At the median, at most four to seven uses of one token suffice (four to six with the stamp). With probability at least 0.36, three uses do it at 4 of 5 in the plain form; in the stamped form at 3 of 5 that probability is at least $`3.4 \cdot 10^{-3}`$. Leakage begins with two answers: together with $`T-1`$ corrupt signers, a share also falls out of $`2^{17}`$ to $`2^{21}`$ tokens used twice ($`2^{17.1}`$ to $`2^{21.2}`$ with the stamp, $`2^{17.4}`$ to $`2^{20.8}`$ without), by least squares and linear algebra alone.<sup>[computed](../../code/calc/security/randomness-rime-once-counts.py)</sup> No exchange is left in which a co-signer could protect a cloned signer, as [the option of bound sessions](rime.md#limitations) does in two rounds.
- The columns must stay secret indefinitely. Reading a signer's columns, even after the session has ended, lets the reader fall back on a birthday search against that signer. That search is far cheaper than breaking the signer, and it becomes cheaper as more tokens are read.
- A party that sees the batch together with the replies binding it, and that chooses the message, can look for a message on which signing fails more often. In the unstamped form the coordinator is the one party able to do this.
- The column widths are nowhere near those of any standard instance, so estimates of their hardness are extrapolated.
- If the standard signer is strongly unforgeable, then no classical black-box reduction to it exists that keeps the key and answers each query to a random hash truthfully. There is a [proof](../../proofs/lower-bounds/reductions.md#one-round) of this at ML-DSA-65's parameters. It is not known whether a reduction that programs a hash or changes the key exists.

## Smaller tokens and open problems

### Coded tokens

A *coded token* is one proposed way to make tokens smaller. It adds parity digits to make the columns narrow in the response but wide to an attacker. The code on the digits would then cover the guessing loss, a job otherwise done by wide columns. On a dealt and capped key in ML-DSA-65's format (one allowed only a limited number of signatures), the plain token's bound holds at the coded token's widths. A second bound is conditional on a new assumption that is not known to reduce to any studied problem.<sup>[proof](../../proofs/gadget-tokens.md#6-the-coded-token)</sup> The upshot is that the code helps only if that problem is much harder than MLWE at these widths. Whether some reduction gives more than the plain bound is not settled. A coded token is no smaller than a plain one. A coded token for up to 16 signers comes to 83 kB, and a plain one comes to 82.<sup>[computed](../../code/calc/obstacles/gadget_tokens.py)</sup>

### A product-form rejection test

This approach calls for more honest parties. An honest majority does not suffice to escape the bound on rounds if the coordinator and one signer on another host may be corrupt. Against $`f`$ corrupt parties out of $`3f+1`$, on the other hand, tokens can be generated jointly and later used by any set of exactly $`2f+1`$ signers.

When the nonce is joint, the [one-scalar test](../test-hidden/one-scalar-test.md) adds a round, in which the parties learn whether the test passed before the response is released. A *product-form rejection test* folds the two rounds into one. The challenge selects hidden shared counts that add up to zero when the test passes.<sup>[proof](../../proofs/product-form-test.md), section 2</sup> The parties send shares of the response plus this sum times a secret uniform vector. In consequence, a pass leaves the response in the clear, and a sum that is nonzero modulo $`q`$ hides it. Among the $`3f+1`$, each token is released once, if parties refuse any request that does not name exactly $`2f+1`$ signers or whose challenge fails the public test on $`cc^\ast`$, erase the token on answering, and are never reset or cloned.<sup>[proof](../../proofs/product-form-test.md#5-release-and-single-use-among-3f1)</sup>

In this design a signer sends one message per attempt. The test [roughly halves the pass rate](../../proofs/product-form-test.md#4-what-the-test-costs) of the one-scalar test, and the design needs many times the preprocessing of [majority Moulin](../test-hidden/moulin-majority.md), which uses a few rounds rather than one. No [bound on forgery](../../proofs/product-form-test.md#6-limits) is proved for a signer on such tokens, even with ideal preprocessing and static corruption, and the key can be reconstructed from any $`f+1`$ shares. Because a false share appears as a rejection, cheaters are not identified.

Analogues of the components of this test appear in other work. [BLISS](https://eprint.iacr.org/2013/383) (section 6, Lemma 6.1) builds a coin of exponential bias as a conjunction of independent coins. [Gärtner, 2024](https://eprint.iacr.org/2024/2052) (sections 1.2 and 4) applies one rejection step to each nonzero coefficient of $`c`$. [Beskar](https://eprint.iacr.org/2026/3023) (the rejection protocol, steps 1 to 4) aggregates hidden tests for single coefficients into one value that masks the keys to $`\mathbf{z}`$, and in that protocol look-up indices are opened first.

### The minimum size of a token

One way to bound the size of a token is to count the bits its digits carry. The known attacks call for anywhere from 157 to nearly 192 bits. According to [a sketch](../../proofs/lower-bounds/open-sessions.md#4-what-a-binding-factor-must-carry), 384 near-uniform bits defeat the search that sums open sessions. One added column is enough for these. Unless it solves ML-DSA-65's MSIS or MLWE, a key-free simulator with a small loss for signers that never reject needs more bits than a search can cancel.<sup>[proof](../../proofs/token-size.md#3-digits-that-cancel)</sup> At Whiteout's widths, with 15 or more signers, $`2^{128}`$ requests cancel 329 to 416 bits.<sup>[computed](../../code/calc/obstacles/token_size.py)</sup> [Flurry](../test-skipped/flurry.md) is another design that never rejects. At its widths, simulators that hide a gadget in the columns need more than 12,000 bits, which translates into tokens of at least 24, 35 and 44 kB at 3 of 5, 17 of 25 and 67 of 100.<sup>[proof](../../proofs/token-size.md#2-a-simulator-that-is-blind-to-the-key-vector); [computed](../../code/calc/obstacles/token_size.py), on [three premises](../../proofs/token-size.md#2-a-simulator-that-is-blind-to-the-key-vector)</sup> Nothing in the gap between these bounds has been proved from standard problems, so it is unknown whether a small one-round token exists.

### Smaller ideas

- *Several challenges per local nonce.* If the coins are independent, [the gain](../../proofs/token-size.md#5-several-challenges-on-one-local-nonce) is at most a factor of $`1 + ((1-p)/p)^T`$, with $`p \ge 1/2`$ the pass rate of a single signer. A signer releases on one challenge at most, since two responses on one nonce give its share.
- *Jointly generated tokens that any signer set can use.* With $`T - 1`$ parties corrupted, the same token is answered by two disjoint sets of honest signers. If both use one nonce, [a pair under two challenges gives the key](../../lean/LowerBounds/Copies/Statement/Twin.lean). If the two nonces are jointly Gaussian with a correlation strictly between 0 and 1 in size, then under Gaussian rejection [enough such pairs reveal the key](../../lean/LowerBounds/Leak/Statement/ReuseGauss.lean) in a continuous model that places no bound on $`\mathbf{z}`$, if the challenges give a well-conditioned system of least squares.
- *Totally unimodular rows binding $`j`$ nonces to a request.* Since at most $`j^2 + j + 1`$ such rows exist ([Heller, 1957](https://doi.org/10.2140/pjm.1957.7.1351)), [a search finds a repeat](../../code/calc/security/attacks-unimodular-rows.py), and a single nonce ends up used with two challenges.

## Other approaches to one round

Up to this point the signers have computed the hash in the clear. A third approach hides it from them. [Garbling the end of SHAKE](../test-hidden/garbled-hash.md) lets a large group with an honest majority sign in one round under a long-term key. Each signature costs megabytes, and one of its theorems is unproved.

In the variant [on seeds](../test-hidden/one-round-on-seeds.md), for groups of 25 parties or fewer, that theorem is [proved](../../proofs/one-round-on-seeds.md#2-the-padded-test) in a model with ideal key generation. The argument for the whole form models SHAKE in two ways, and the step that reconciles them needs an assumption for which no reduction to a studied problem is known. That variant lets a message be announced two rounds in advance and approved at the last moment. With preprocessing done by all 25 parties, 17 of them sign despite eight corruptions in just over one round after [the approval](../test-hidden/one-round-on-seeds.md#late-approval-of-an-announced-message), under the standards themselves.

Something similar works for a 17-of-25 key that resists sixteen corruptions without helpers. In most honest runs, [earned responses on an announced message](corner-rounds.md#local-tests-with-eager-responses) again let a preprocessed set sign in one round after the approval. The variant is short-lived: each party has a budget of $`2^{44}`$ attempts, an attempt meaning one nonce paired with one challenge. Under ML-DSA-87's verifier with the narrower key, its security is founded on three things: ML-DSA's lattice problems at parameters that differ from the standard's, premises about draws and programs, and premises about a measured share of challenges. The argument is a sketch, for static corruption and classical queries. The variant needs more attempts, and it eats into the margin that this key has in the SelfTargetMSIS term of its bound.

## Related pages

[Keys that answer one request](../test-skipped/one-request-keys.md) each sign just once. They need one round and no gadget, and they have half the security level. The columns of one token can be shared across [a batch of messages](batched-tokens.md). Also relevant are [the bound on rounds](../walls/rounds.md) and [Rime](rime.md).
