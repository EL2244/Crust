# The quorum lock: specification

Here we specify the formats and algorithms of the quorum lock, a scheme that keeps the payload of a vote closed until one message has the votes of a quorum, in which every corrupt party is counted. [Freshet](freshet.md) builds on the lock. Its [specification](freshet.md), [byte formats](freshet-bytes.md) and [proof](../proofs/freshet.md) draw on this document for the lock's rows, tags, salts and check; for the field encoding; for the search that Open runs; and for the erasure of a share. The [proofs](../proofs/quorum-lock.md) establish the claims about Open. The implementation is in [code/quorum-lock](../code/quorum-lock/README.md).

Each *instance* of the quorum lock is a single vote by $`N`$ parties, for example one kind of vote in one view. A trusted dealer distributes a share to each party in advance. After that, each party locks one payload on one message using a single broadcast. The votes of $`T = N - f`$ honest parties for one message suffice for anyone to open their payloads, no matter what the remaining $`f`$ parties send. Because corrupt parties can form their rows for any message, they count toward every quorum (Figure 1).

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../figures/quorum-lock-dark.svg">
  <img src="../figures/quorum-lock.svg" width="640" alt="Each voter reveals one row of a polynomial in two variables that depends on its message. Five rows for one message fix the row of keys at zero. Rows for different messages do not combine, so the keys stay hidden.">
</picture>

**Figure 1.** A quorum lock for $`N = 7`$ and $`f = 2`$. The keys can be found from five rows for one message.

## Parameters and encodings

| Parameter | Value |
|-|-|
| parties | numbered $`1`$ to $`N`$, with $`N \le 200`$ |
| $`f`$, $`T`$, $`\rho`$ | $`\lfloor (N-1)/3 \rfloor`$, $`N - f`$, $`\lfloor f/2 \rfloor + 1`$ |
| $`\mathbb{F}`$ | $`\mathbb{F}_q[U]/(U^9 - 10)`$ with $`q = 8380417`$ |
| $`K`$ | 5 multipliers |
| tag, salt, check | 10, 16 and 24 bytes |
| instance, seeds | 32 bytes each |
| payload | $`L`$ bytes, one public length for all parties, at most $`2^{20}`$ |

The element $`a = \sum_{k \lt 9} a_k U^k`$ with $`0 \le a_k \lt q`$ is written as the number $`\sum_k a_k 2^{23k}`$ in 26 bytes, least significant first. A reader refuses any other string of 26 bytes. A polynomial is the list of its coefficients, lowest first, and a party's number takes one byte.

Each hash is cSHAKE256 ([SP 800-185](https://doi.org/10.6028/NIST.SP.800-185)) with an empty function name and the customization string `quorum-lock/` followed by the label below. Its input is the listed parts, joined in this order. To read a field element from a stream, take 3 bytes as a number, least significant first, clear its top bit and keep it if it is below $`q`$, until nine values are kept, $`a_0`$ first.

| Hash | Label | Input | Output |
|-|-|-|-|
| $`H_{\mathrm{deal}}`$ | `deal` | seed of the dealer, instance | field elements |
| $`H_{\mathrm{sto}}`$ | `stored` | instance, $`i`$, $`N`$ in one byte, rows and columns of party $`i`$ | 32 bytes |
| $`H_{\mathrm{dig}}`$ | `digest` | instance, message $`M`$ | the digest $`\mathsf{dig}`$, 48 bytes |
| $`H_{\mathrm{mult}}`$ | `multipliers` | $`\mathsf{dig}`$ | $`K`$ field elements |
| $`H_{\mathrm{salt}}`$ | `salt` | seed of party $`i`$, $`i`$, $`\mathsf{dig}`$, payload | 16 bytes |
| $`H_{\mathrm{tag}}`$ | `tag` | $`\mathsf{dig}`$, salt, $`i`$, $`j`$, field element | 10 bytes |
| $`H_{\mathrm{chk}}`$ | `check` | $`\mathsf{dig}`$, salt, $`i`$, field element | 24 bytes |
| $`H_{\mathrm{pad}}`$ | `pad` | $`\mathsf{dig}`$, salt, $`i`$, field element | $`L`$ bytes |

## Deal

The dealer takes a uniform secret seed, refuses one of 32 zero bytes, and deals each instance once.

1. Read $`(K+1)T(f+1)`$ elements from $`H_{\mathrm{deal}}(\mathsf{seed}, \mathsf{instance})`$. The element at place $`(kT + l)(f+1) + e`$, counted from 0, is the coefficient of $`X^l Y^e`$ in $`\Phi_k`$.
2. On a private link that authenticates the dealer, the instance and the party, send party $`i`$ the rows $`\Phi_0(i, Y), \dots, \Phi_K(i, Y)`$ then the columns $`\Phi_0(X, i), \dots, \Phi_K(X, i)`$, and last the value of $`H_{\mathrm{sto}}`$ on them. The party stores this string. To load it, it forms the value again under its own instance, number and $`N`$, compares in fixed time, and refuses the string unless the two are equal and all elements decode.
3. Erase the seed, the polynomials and each string once it is sent.

## Lock

Party $`i`$ holds its share and a uniform secret seed of its own, which may serve all instances. It refuses a seed of 32 zero bytes and a payload whose length is not $`L`$: it then erases the share and sends nothing. Else it locks the payload $`x^{(i)}`$ on the message $`M`$.

1. $`\mathsf{dig} \gets H_{\mathrm{dig}}(\mathsf{instance}, M)`$ and $`(\alpha_1, \dots, \alpha_K) \gets H_{\mathrm{mult}}(\mathsf{dig})`$.
2. Form the row $`\Phi(i, Y)`$ and the column $`\Phi(X, i)`$ of $`\Phi = \Phi_0 + \sum_k \alpha_k \Phi_k`$.
3. $`\mathsf{salt}_i \gets H_{\mathrm{salt}}(\mathsf{seed}_i, i, \mathsf{dig}, x^{(i)})`$.
4. For $`j = 1, \dots, N`$: $`\mathsf{tag}_{ij} \gets H_{\mathrm{tag}}(\mathsf{dig}, \mathsf{salt}_i, i, j, \Phi(j, i))`$.
5. $`\mathsf{chk}_i \gets H_{\mathrm{chk}}(\mathsf{dig}, \mathsf{salt}_i, i, \Phi(0, i))`$ and $`\mathsf{ct}_i \gets x^{(i)} \oplus H_{\mathrm{pad}}(\mathsf{dig}, \mathsf{salt}_i, i, \Phi(0, i))`$.
6. Erase the share, stored copies included, and the column $`\Phi(X, i)`$ with its values. If the erasure of a stored copy fails, send nothing. Else send the salt, the check, the row, the tags and the ciphertext, in this order.

No claim covers a fault inside Lock: a key that is zeroed in step 5 opens the payload.

## Open

The receiver opens one message $`M`$ of one instance, with $`\mathsf{dig}`$ as in Lock, and needs no secret. It holds at most one string from each party, received on an authenticated link. $`W_0`$ is the set of parties whose string has the length of a vote and whose row decodes, and $`R_j(Y)`$ is the row that $`j`$ sent. Voter $`i`$ *rejects* $`j`$ if $`\mathsf{tag}_{ij} \ne H_{\mathrm{tag}}(\mathsf{dig}, \mathsf{salt}_i, i, j, R_j(i))`$, and two voters *conflict* if one rejects the other.

- **Test($`W`$).** Let $`J`$ be the $`T`$ lowest parties of $`W`$, and $`\varphi(Y) = \sum_{j \in J} R_j(Y) \prod_{m \in J, m \ne j} m/(m - j)`$. Party $`i \in W_0`$ *passes* if $`\mathsf{chk}_i = H_{\mathrm{chk}}(\mathsf{dig}, \mathsf{salt}_i, i, \varphi(i))`$. If $`T`$ parties pass, stop Open and return $`\varphi`$, with the payload $`\mathsf{ct}_i \oplus H_{\mathrm{pad}}(\mathsf{dig}, \mathsf{salt}_i, i, \varphi(i))`$ of each party that passes.
- **Trim($`W`$).** While $`\lvert W \rvert \ge T`$ and some party of $`W`$ rejects itself or has more than $`\lvert W \rvert - T`$ conflicts in $`W`$, remove the lowest such party.
- **Finish($`W`$).** Let $`W'`$ be the parties of $`W`$ that reject nobody in $`W`$. If $`\lvert W' \rvert \ge T`$, run Test($`W'`$).

1. If $`\lvert W_0 \rvert \lt T`$, return *closed*. Run Test($`W_0`$).
2. Compute who rejects whom, and let $`W`$ be Trim($`W_0`$).
3. While $`\lvert W \rvert \ge T`$ and some party of $`W`$ has $`\rho`$ or more rejecters in $`W`$, let $`u`$ be the lowest. Run Finish on Trim($`W`$ without the parties that conflict with $`u`$). Then let $`W`$ be Trim($`W`$ without $`u`$).
4. Run Finish($`W`$). Return *closed*.

A receiver may run Open again as votes arrive. Once it holds $`\varphi`$, the value $`\varphi(i)`$ opens a later vote of party $`i`$ whose check passes.

Suppose $`W_0`$ holds $`T`$ honest votes for $`M`$. A false row agrees with the true one in at most $`f`$ points, so unless a corrupt party has found a collision on a tag, at least $`T - f \gt f`$ honest voters reject it, which is more conflicts than Trim allows. The first Trim then removes every false row, the following test succeeds, and Open runs at most two tests. Step 3 tolerates rows that match up to $`T - \rho`$ honest tags, through true values and collisions together, with at most $`\lceil f/2 \rceil + 2`$ tests.<sup>[proof](../proofs/quorum-lock.md#opening-beside-false-rows)</sup> This tolerance is what allows the tags to be short. Lean proves the bound on the number of tests [for the model](../lean/QuorumLock/Main.lean#L28 "QuorumLock.Opening.finds_keys") and [for the code](../lean/ties/Refine/QuorumLock/Main.lean#L27 "Refine.QuorumLock.quorum_opens"), assuming that the tags are sound and that no test makes an honest check pass under a false key. The model also assumes that honest voters send true rows, reject no true row and pass their own checks, which Lean [derives for the code's locks on the message](../lean/ties/Refine/QuorumLock/Rows/Main.lean#L7 "Refine.QuorumLock.Rows.locks_stand"). For the code, Lean also assumes that the hash for the multipliers of the message returns, because its reading loop has no bound ([premise](../lean/BOUNDS.md#s42)). The claim below on a result of Open takes the same premise, and the bounds on hiding take the multipliers as uniform field elements.

## What the caller must ensure

The properties of the lock hold under the following conditions.

- Each party accepts one share for an instance, from the single dealer that it knows for that use, and the instance identifies the committee.
- A share is used for one lock. A party that locks two messages in one instance is counted among the $`f`$.<sup>[measured at N = 4](../code/quorum-lock/tests/hiding.rs)</sup>
- A share remains secret until it is erased, whether or not it was used, and so do the column $`\Phi(X, i)`$ formed in Lock and its values. The value of the column at $`X = 0`$ is the party's key, and together with the keys of $`f`$ corrupt parties it determines the polynomial of keys of this message. The constant terms of the dealt columns of $`f + 1`$ parties give every key of the instance, while those of $`f`$ parties do not.<sup>[measured, N = 4 to 100](../code/quorum-lock/tests/hiding.rs)</sup>
- A stored share is kept under authentication. Load refuses a string that an erasure or a torn write has changed, or that was dealt for another instance or party, unless $`H_{\mathrm{sto}}`$ reproduces its last 32 bytes, which happens with probability $`2^{-256}`$ for each such fault.<sup>sketch</sup> This test guards against faults only and is outside the margins given below. It is unkeyed, so an attacker able to write the store can substitute a share of its choice, such as zeros, and the vote on such a share can open to anyone without a quorum: zero columns under a fresh check open under the key 0.<sup>[measured](../code/quorum-lock/tests/stored.rs)</sup> A party that finds its share erased or damaged does not vote in this instance and does not load this share again. Write access to a store of secrets counts as corrupting its party, since a false store can be loaded, and blind writes combined with loads can read it, [also under a tag](definitions.md): where the party loads again after a refusal, all 64 places of a share are read in 8,131 loads.<sup>[measured](../code/experiments/attacks-general/tests/stores_crates.rs)</sup> The store must be writable by its party alone.
- The seed of a party remains secret for as long as its payloads must. The salt is a public hash of the seed and the payload, so the seed allows guesses of a payload that never opened to be tested: with a retained seed one of 1,024 guesses is found, with a new seed none.<sup>[computed](../code/calc/security/attacks-quorum-lock-duties.py)</sup> A party that is corrupt in one instance is thus counted among the $`f`$ in every instance for which its seed is used, including earlier ones. A new seed for each committee keeps the counts of different committees separate. An erasure that leaves zeros produces a known seed, which is why Lock refuses a seed of 32 zero bytes; [a test](../code/quorum-lock/tests/stored.rs) catches the [mutant](../code/quorum-lock/tests/mutants.tsv) that drops this refusal. Lock refuses no other seed, and each of 32 other known seeds still allows a guess to be tested.<sup>[computed](../code/calc/security/attacks-quorum-lock-duties.py)</sup> An erasure of the seed on disk therefore deletes the record or leaves 32 zero bytes, since Lock accepts a torn seed and one overwritten with other bytes.
- The dealer deals each instance once. Its seed determines every share that it dealt: all $`N`$ shares follow from a known seed, and a second dealing on the same seed opens votes of the first.<sup>[measured](../code/experiments/attacks-varve-freshet/tests/locks_quorum.rs)</sup> No two instances may share polynomials, since the openings of six such instances would give the keys of a seventh, while five would not (rank 45 of 54), at $`N = 7`$ and $`N = 100`$.<sup>[computed](../code/calc/security/attacks-quorum-lock-duties.py)</sup> For this reason $`H_{\mathrm{deal}}`$ takes the instance as input.
- The instance is an injective encoding of its use, such as chain, epoch, view and kind of vote, and never a digest, since two uses whose 32-byte digests collide would share polynomials.
- The link authenticates the sender, the instance and the whole string. A vote names neither its sender nor its instance, so an old vote can replace a new one, and a modified ciphertext modifies the payload: flipping one bit gives the payload with that bit flipped.<sup>[measured](../code/quorum-lock/tests/opening.rs)</sup>
- A forwarded vote carries its sender's signature on the instance, the message and the string. After an opening, anyone can form a vote that passes for a party that never voted: from $`T`$ rows it passes the check and the tags, and from $`T - 1`$ it does not.<sup>[computed](../code/calc/security/attacks-quorum-lock-duties.py)</sup> Passing is therefore not evidence of a vote, and removal by Trim is not evidence of a fault.

Two further limits apply. With $`g \le f`$ corrupt parties, $`T - g`$ honest votes open the payloads to the adversary in private,<sup>[measured, all splits at N = 4 and 7](../code/quorum-lock/tests/hiding.rs)</sup> so as few as $`N - 2f`$ votes can suffice. A payload from a corrupt party can be any string and can differ between receivers, since the check binds the key and not the ciphertext.

## Margins and costs

The lock relies only on random oracles. Against $`Q_h \le 2^{192}`$ classical hash calls, those of honest parties included, and $`g \le f`$ corrupt parties, the payloads for a message stay hidden until $`T - g`$ honest parties have locked it, except with probability $`Q_h/2^{206}`$ and the two terms below, for the dealer's seed and for the digest.<sup>[proof](../proofs/quorum-lock.md#hiding), [Lean](../lean/QuorumLock/Main.lean#L20 "QuorumLock.lock_hides_dealt"), [Lean](../lean/QuorumLock/Main.lean#L21 "QuorumLock.loss_at_field")</sup> The bound $`Q_h/2^{206}`$ takes one corrupt set, fixed in advance for all instances, uniform polynomials, and hashes that read instance and message whole. It also holds [for the code's Deal and Lock](../lean/ties/Refine/QuorumLock/Main.lean#L19 "Refine.QuorumLock.public_hides") in one instance, with ideal coefficients, if votes are counted by digest and each share is used once. The dealer's seed adds $`Q_h/2^{256}`$, since a call of $`H_{\mathrm{deal}}`$ names one instance. The value of $`H_{\mathrm{sto}}`$ adds nothing, since it is a function of the share and stays with it. Counting votes by message over all instances adds $`Q_h^2/2^{385}`$ for the digest, which is the largest term from $`2^{179}`$ calls on and reaches $`1/2`$ at $`2^{192}`$.<sup>[proof](../proofs/quorum-lock.md#hiding)</sup>

Opening has the lower margins. A call makes an honest check pass under a false key with probability $`2^{-192}`$,<sup>[Lean](../lean/QuorumLock/Main.lean#L31 "QuorumLock.Opening.checks_bind")</sup> and up to $`Q_h = 2^{128}`$ calls the same holds for a message with another digest. The party makes one check in the instance. A call on another digest that comes after this check has a fresh output, as in [Lemma 2](../proofs/quorum-lock.md#opening-beside-false-rows). A call that comes before it must hold the salt, which is fresh unless a call holds the seed, and its output must equal that of one of the $`Q_h`$ calls, so it passes with probability at most $`2^{-128}Q_h2^{-192}`$.<sup>proof</sup> Apart from these events, a result of Open contains the true keys and the true payloads of the honest voters, however few of them there are.<sup>[Lean](../lean/ties/Refine/QuorumLock/Main.lean#L26 "Refine.QuorumLock.open_is_safe")</sup>

The tags affect only progress, and Lean does not bound their failure. For a failure probability of $`2^{-40}`$ in one instance, the salt allows $`2^{88}`$ calls. Tags of 10 bytes are the shortest that reach this at every $`N`$: they allow $`2^{90}`$ calls for each pair of parties at $`N = 7`$ and $`2^{114}`$ at $`N = 100`$, where 8 bytes would suffice.<sup>[computed](../code/calc/chain/quorum-lock.py)</sup>

A vote has $`40 + 26(f+1) + 10N + L`$ bytes, made up of the salt and the check, the row, the $`N`$ tags and the ciphertext; this is the vote length that Open requires. A stored share, including its check, has $`156(N+1) + 32`$ bytes, and the party keeps its 32-byte seed alongside it.

Test vectors are in [code/quorum-lock/vectors](../code/quorum-lock/vectors/quorum-lock.txt).
