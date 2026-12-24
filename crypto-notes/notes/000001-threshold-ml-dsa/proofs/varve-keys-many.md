# Varve keys: many views and messages

This file proves that messages sealed to [Varve keys](../specs/varve-keys.md) stay hidden, and that what stays hidden is independent of what the message says, until its view opens or a read of its sender lays it bare. The adversary decides on views, messages and honest senders in the course of the run and may expose up to $`f`$ parties at any point, and no trusted dealer takes part in generating the keys. Theorem 1 states the result for classical queries and Theorem 5 for quantum ones. The reduction is to the CCA advantage against ML-KEM, to the G and PRF of its key generation and to forgery under the parties' ML-DSA keys. $`H`$ is a programmed random oracle, some of whose entries the ideal game sets late, at the opening of a slot or a view.

Both theorems also cover coins that a sender hashes from a secret of its own, and section 6 treats a value that anyone can hash from the secret of a view's key once that secret is released. This file continues [the proofs of Varve](varve.md) and [of Varve keys](varve-keys.md) and inherits their model, bad events, bound $`\epsilon_0`$ and lemmas.

## 1. The game and the results

The adversary of [the model](varve-keys.md#1-model) runs any number of epochs. For the phase of an epoch's table, $`\tau`$ is the time of the first honest post of step 8. A *voter* of $`u`$ is a party that was asked for its field of $`u`$ under a table whose head names the session's $`\mathsf{sid}`$ and passes its test of the join list, and $`S \supseteq C`$ holds the corrupt parties and the voters. There are five more moves.

- **Name** a *target*, an epoch with a keyed view $`u`$, before the time $`\tau`$ of that epoch. A target is *closed* while $`\lvert C \rvert \le f`$, $`\lvert S \rvert \lt T`$ and, until the keys' root is final, the premise of one chain holds and corrupt parties and $`X`$ number at most $`f`$. It *opens* when one of these fails.
- **Encrypt** a label and a message $`M`$ at an honest sender, which need not be a party. The coins are uniform, or hashed as in [step 3 of sealing](../specs/varve-keys.md#3-sealing): they are the value of $`H`$, under a label of its own, on a one-to-one encoding of the sender's secret $`\xi`$, bytes $`\varphi`$, $`\mathsf{ek}_u`$, $`\mathsf{ad}`$ and $`M`$. Secret and bytes serve only in their fields of this hash. The bytes are drawn afresh, served again or supplied by the adversary. A sealing whose input to this hash has served in an earlier sealing is a *repeat*. It gives the same output again, which the game takes from its record.
- **Read** a sender's memory, which shows $`\xi`$ and all bytes, coins, shared keys, masks and messages that it has not wiped.
- **Ask a verdict** on a label and bytes at a view with a key, from $`\tau`$ on, in a phase that reached $`\tau`$ beside at most $`f`$ parties that are corrupt or in $`X`$. The game runs steps 4 and 5 of [opening](../specs/varve-keys.md#4-opening) under the true secret.
- **Test** a view that is [closed for its seed](varve.md#4-secrecy), for this seed, once an honest party has passed step 6 of its session, or, from $`\tau`$ on, a closed target with a key, for its *value* $`H(\mathsf{value}; \mathsf{sid}, u, \mathsf{pack}(\mathbf{s}))`$ (section 6). A second test gives the same reply.

A sealing is *sound* if (a) it goes to a closed target, (b) the two roots that the sender took are those that became final under the premise of one chain, so that the leaf is that of the target's phase, and (c) for hashed coins, $`\xi`$ or $`\varphi`$ is unread. With one committee, (b) holds for a sender that took the roots before the $`(f+1)`$-th vote key was read. Bytes count as read unless they were first drawn afresh for a sealing with (a) and (b). The $`k`$-th sound sealing to $`u`$ that is no repeat takes the *slot* $`(u, k)`$, and the slot $`(u, 0)`$ is never taken. A slot is *hidden* from the start of the run until it opens: when its target opens, when a read shows its coins, shared key, mask or message, or when both $`\xi`$ and $`\varphi`$ are read. The game gives no verdict on the label and bytes of a hidden slot. Readers act on data that the adversary may have, so their calls are outside calls, and so are the calls under `tag` and `mask` of a sealing that is not sound.

Targets are indexed in the order of their naming. $`N_{\rm key}`$ caps their number, $`m_u`$ the slots taken at the target with this index, $`N_{\rm sl} = \sum_u (m_u + 1)`$, $`N_{\rm v}`$ caps the verdicts and $`N_{\rm snd}`$ the honest senders that hash their coins. $`\epsilon_{\rm dec}`$ bounds the chance that K-PKE decrypts an honest ciphertext to another message.

**The ideal game** is the last game of each proof below. It has three properties.

- (I1) A sealing that takes a slot outputs a ciphertext on coins drawn ahead, and uniform strings $`\mathsf{tag}`$ and $`c`$. The game reads $`M`$ only to test for a repeat, and when the slot opens. It then sets $`H(\mathsf{tag}; K, \mathsf{ad}, \mathsf{ct}, M) = \mathsf{tag}`$, $`H(\mathsf{mask}; K, \mathsf{tag}) = c \oplus M`$ and the entry of hashed coins.
- (I2) A verdict at $`u`$ on bytes with the ciphertext of a hidden slot of $`u`$ is a refusal.
- (I3) A test gives fresh bytes, which no step reads until the view opens. They are then the entry of $`H`$.

**Theorem 1.** The chances that a classical adversary outputs 1 in the real and in the ideal game differ by at most

```math
\epsilon_{\rm many} = \epsilon_0 + Q_h 3329^{-21} + N_{\rm key}\big(2^{-261} + \mathsf{Adv}^{\sf G} + \mathsf{Adv}^{\sf PRF}\big) + N_{\rm sl}\big(\mathsf{Adv}^{\rm cca} + \epsilon_{\rm dec} + Q_h 2^{-256}\big) + N_{\rm v} 2^{-256} + \epsilon_{\rm coin},
```

where $`\epsilon_{\rm coin} = (N_{\rm snd} + N_{\rm sl}) Q_h 2^{-256}`$ for hashed coins and 0 for uniform ones.<sup>proof</sup>

So messages may be related, and views and senders may open them in any order: what is still hidden does not depend on its message.

**Corollary 2 (one bit).** Let each sealing take a pair $`M_0, M_1`$ and seal $`M_b`$, and let each test give the true string or fresh bytes by the same hidden bit $`b`$. Let each sealing with $`M_0 \ne M_1`$ be sound and stay hidden, and each tested view stay closed, until the guess. Let each sealing repeat the same earlier sealing for both bits, or none. Then the advantage in guessing $`b`$ is at most $`\epsilon_{\rm many}`$.<sup>proof</sup> *Proof.* Put the challenger's bit into the adversary of Theorem 1. It seals $`M_b`$, and if $`b = 1`$ it replaces the reply of a test by bytes that it draws once for this string. By (I1) to (I3) all that it passes on has one distribution for both bits in the ideal game. $`\square`$

For one target and one message, $`N_{\rm sl} = 2`$, and on uniform coins Theorem 1 gives the bound of [Theorem 3 there](varve-keys.md#5-secrecy) with $`N_{\rm v}`$ in place of $`2N_{\rm v}`$. Allowing $`N_{\rm m}`$ messages to go to any of the targets gives $`N_{\rm sl} \le N_{\rm key}(N_{\rm m} + 1)`$. If the adversary picks views only after their keys are shown, all of them must be named, and $`N_{\rm key}`$ then counts all keyed views in reach. The first two terms of $`\epsilon_{\rm many}`$ and the term on verdicts are counted only once.

## 2. States and three maps

*Game 1* halts at the first bad event. In it the draws under unexposed seeds, the streams of hidden ciphertexts, and the short keys, pads and masks that have not left are uniform *table entries*, which honest code alone reads until an exposure or a vote shows them. Values are read from bytes by skipping candidates, and a change of the values that keeps the skipped candidates is a bijection on the bytes. An exposure in the phase shows all that the party has held in the phase, also what it has erased.

Fix a batch that reaches $`\tau`$ beside at most $`f`$ parties that are corrupt or in $`X`$, and put $`r = \lvert A \rvert - f`$. By [Lemmas 1 and 2 there](varve-keys.md#2-three-lemmas-on-a-batch) it is the one batch of its phase that reaches step 8, no honest party shows its seed in it, each dealer of $`A`$ has one post, and the squares $`y`$ are true. Other batches draw under other names and read no tail. A process runs the phase for one table, and $`C \cup X`$ has fewer than $`T`$ parties, so no second list opens on these tails, also on a later fork.

A dealer $`j`$ that is unexposed at $`\tau`$ has polynomials $`p_j, b_j`$ of degree at most $`f`$ (values and blinding) and $`z_j, b'_j`$ of degree at most $`2f`$ (zeros and blinding), with the widths of step 2. Its draws are $`p_j(0)`$ and $`b_j(0)`$, and its stream to $`h`$ is its point at $`h`$ less $`I_h`$, where $`I_h = 0`$ for a streamed $`h`$. The parts stand in the transcript, so entries and polynomials determine each other. The polynomials of the other dealers are their true families.

A *state* holds the polynomials of the dealers that are unexposed at $`\tau`$, with any *constants* $`c_j = z_j(0)`$, and the session's entries for pads, masks, blinding values and streams. All other randomness is *fixed*. A state is *real* if all $`c_j`$ are 0. It *fits* a transcript if each item there has the value that the state gives, and then $`b'_j(0) = -\mathsf{Hk}_{36}(w, c_j)`$, since $`Z(0) = 0`$. At each place of a sharing, step 4 gives $`r`$ *outputs* $`\sum_{j \in A} j^l p_j`$, or the same for $`z_j`$. Write $`\alpha_v`$ for an output of the first sharing, $`\zeta_v`$ for the output of the second that masks $`\alpha_v^2`$, and $`x`$ for the list of all $`\alpha_v(0)`$, unused ones included. $`E(\mathit{tr}, x, c)`$ is the set of states that fit $`\mathit{tr}`$ and have these values and constants.

Let $`\lvert C \rvert \le f`$ and $`\ell = \prod_{h \in C}(1 - X/h)`$. To *add* a polynomial $`\delta`$ *at* dealer $`j`$ is to add it to $`p_j`$ or $`z_j`$ and to subtract $`\mathsf{Hk}_{36}(w, \delta)`$ from the blinding polynomial beside it. For $`r`$ dealers $`U \subseteq A \setminus C`$ the matrix $`(j^l)`$ is invertible, so any changes $`D_0, \dots, D_{r-1}`$ of the outputs of a place are made *through* $`U`$ by adding the $`\delta_j`$ with $`\sum_{j \in U} j^l\delta_j = D_l`$. We take the $`r`$ lowest dealers that may serve.

- $`\mathsf{Move}(\nu)`$ adds $`\nu_v\ell`$ to each $`\alpha_v`$ and, where $`\alpha_v`$ is squared, $`-(2\alpha_v\nu_v\ell + \nu_v^2\ell^2)`$ to $`\zeta_v`$, through dealers of $`A \setminus C`$. $`\mathsf{Move}(-\nu)`$ undoes it.
- $`\mathsf{Clean}(h)`$, for $`h \in A \setminus C`$ and $`\lvert C \rvert \lt f`$, adds $`-c_h\ell`$ to $`z_h`$, and $`h^l c_h\ell`$ to output $`l`$ through dealers of $`A \setminus (C \cup \lbrace h \rbrace)`$, which has $`r`$ or more. Each output stays, and now $`c_h = 0`$.
- $`\mathsf{Shift}(\theta)`$, for $`\lvert S \rvert \lt T`$, is [the change of the seed's proof](varve.md#4-secrecy) on row $`u`$, with these sets $`C`$ and $`S`$ and an amount that is 0 on the head and $`\theta`$ on the tail. It adds $`\theta\ell`$ to the tail of $`\Phi_0`$.

All degrees stay within their bounds, and each map is a bijection on states. Table 1 is the invariant.

| Item | Under the maps |
|-|-|
| joins, ciphertexts, parts, headers, weights | fixed |
| $`Z`$, statements | stay, since the blinding takes up each change |
| streams and points of a party of $`C`$, its tail points, its whole dealing | stay, since $`\ell`$ vanishes on $`C`$ and nothing is added at a dealer of $`C`$ |
| slices and results of the squares, go, void | stay, since $`\alpha_v^2 + \zeta_v`$ stays as a polynomial |
| points of $`\omega`$ | gain $`\nu\ell`$ |
| points of $`\hat{\mathbf{t}}`$ and $`\mathsf{off}`$ | gain $`\ell`$ times the change that $`\nu`$ makes to $`\hat{\mathbf{t}}`$ and to $`\mathsf{pack}(\mathbf{s})`$, less $`\theta\ell`$ on $`\mathsf{off}`$ |
| posts of the session, tables, tests of fit, fields, secrets of $`S`$, heads of $`P(0)`$ | stay, by the seed's proof, whose steps read the amount nowhere else |
| leaves, roots, signatures, halts | functions of the rows above and of fixed randomness; only a post that no honest process made can cause Split, and its streams are fixed |

**Table 1.** What the maps do to each item of a transcript whose exposed parties lie in $`C`$ and, for $`\mathsf{Shift}`$, whose corrupt parties and voters lie in $`S`$.

## 3. Planting a key

**Lemma 3 (keys drawn ahead).** Let *game 2* draw 8,192 signs and 44 digits for each target at the start. At $`\tau`$ it applies $`\mathsf{Move}`$, with the set $`C`$ of that time, for the targets that are then closed, which gives them one such time and a batch as in section 2. It moves them to the values that have these digits $`\omega`$ and, at the first 8,192 nonzero squares of a target that gets a key, these signs. Games 1 and 2 give one distribution of transcripts and true secrets.<sup>proof</sup>

*Proof.* Given the fixed randomness and the transcript $`\mathit{tr}_\tau`$ up to $`\tau`$, the state is uniform on the real states that fit. Let $`x'`$ differ from $`x`$ only in digits and in signs. No honest point of $`\omega`$ has left, so $`\mathsf{Move}(x' - x)`$ keeps each item. It changes $`\zeta_v(0)`$ by $`x_v^2 - x'^2_v = 0`$, so it adds nothing to the constants. Hence it maps $`E(\mathit{tr}_\tau, x, 0)`$ onto $`E(\mathit{tr}_\tau, x', 0)`$. So signs and digits are uniform, and given them the state is uniform on its set, before the move and after it. $`\square`$

**The planted game** for a target $`u`$ is game 2, but it is given only $`\omega`$ and $`\hat{\mathbf{t}}`$ of this target, and the replies to sealings, verdicts and tests that read its $`\mathbf{s}`$. At $`\tau`$ it computes each $`\alpha_v`$ from the points of the unexposed members and moves the values of $`u`$ to $`\tilde{x}`$. These have the digits $`\omega`$, and in place of a sign the field element 0, or $`2\tilde{e}_i`$ at the first of the four places of coefficient $`i`$ of $`\mathbf{e}`$, for $`\tilde{\mathbf{e}} = \mathsf{NTT}^{-1}(\hat{\mathbf{t}})`$. So step 8 forms $`\tilde{\mathbf{s}} = 0`$ and $`\tilde{\mathbf{e}}`$ from them, which give the same $`\hat{\mathbf{t}}`$. Before it answers an exposure of a member $`h`$ of $`A`$ it applies $`\mathsf{Clean}(h)`$. With $`c_h = 0`$ the polynomials of $`h`$ are those that $`\mathsf{Deal}`$ forms from their entries. Of a dealer that stays unexposed it shows only the streams to $`h`$.

**Lemma 4 (planting).** Fix the signs and digits that are drawn ahead. Each transcript $`\mathit{tr}`$ that ends at or after $`\tau`$ with $`u`$ closed has the same chance in game 2 and in the planted game, for each value of the fixed randomness.<sup>proof</sup>

*Proof.* Let $`x`$ be the values after the move of game 2, and let $`\tilde{x}`$ equal $`x`$ off the places of $`u`$. Both games give one distribution to $`\mathit{tr}_\tau`$ and to these common values.

1. *Game 2.* The state is uniform on $`E(\mathit{tr}_\tau, x, 0)`$ and does not change, and the run gives $`\mathit{tr}`$ exactly if the state fits it. So the chance is $`\lvert E(\mathit{tr}, x, 0) \rvert / \lvert E(\mathit{tr}_\tau, x, 0) \rvert`$.
2. *The planted game.* The move changes $`\zeta_v(0)`$ from 0 to $`y_v - \tilde{x}_v^2`$, since the squares are true. So it gives constants $`c^0`$ that depend on $`\mathit{tr}_\tau`$ and $`\tilde{x}`$ alone, and it maps $`E(\mathit{tr}_\tau, x', 0)`$ onto $`E(\mathit{tr}_\tau, \tilde{x}, c^0)`$ for the values $`x'`$ before it. Each $`\mathsf{Clean}`$ adds a vector that the transcript so far and $`c^0`$ fix, and keeps all earlier items. Let $`\kappa`$ be the sum of these vectors along $`\mathit{tr}`$, and $`c^1`$ the constants at the end. By induction on the items, a state $`\sigma`$ after the move gives $`\mathit{tr}`$ exactly if $`\sigma + \kappa`$ fits $`\mathit{tr}`$. So the chance is $`\lvert E(\mathit{tr}, \tilde{x}, c^1) \rvert / \lvert E(\mathit{tr}_\tau, \tilde{x}, c^0) \rvert`$, and the two denominators are equal.
3. *The numerators.* Take $`C`$ and $`S`$ at the end of $`\mathit{tr}`$. To a state of $`E(\mathit{tr}, x, 0)`$ apply $`\mathsf{Move}(\tilde{x} - x)`$ and $`\mathsf{Shift}(\mathsf{pack}(\tilde{\mathbf{s}}) - \mathsf{pack}(\mathbf{s}))`$. By Table 1 the points of $`\omega`$, $`\hat{\mathbf{t}}`$ and $`\mathsf{off}`$ gain 0, and all else stays. The constants are now some $`c''`$ that $`\mathit{tr}`$, $`y`$ and $`\tilde{x}`$ fix. Both $`c''`$ and $`c^1`$ vanish on $`C`$ and give the same outputs at 0. So adding $`(c^1_j - c''_j)\ell`$ at each unexposed $`j`$ keeps each output and each item. The three maps form a bijection onto $`E(\mathit{tr}, \tilde{x}, c^1)`$. $`\square`$

If $`u`$ gets no key, the planted game moves only its digits, and is game 2.

The maps $`\mathsf{Clean}`$ are needed in the planted game because that game cannot keep the constants at 0. With the true squares and the planted $`\hat{\mathbf{t}}`$, the values would give a secret in range for the key. A reduction has no such secret, so its values are false, and some $`\zeta_v(0) = d`$ is nonzero. Here is an example: $`N = 4`$ with all parties active, so that $`r = 3`$, and three keyed views, of which the first is the target. Output $`l`$ of each place of the zeros goes to view $`l + 1`$, and at 0 the outputs at the place of $`\zeta_v`$ are $`(d, 0, 0)`$. The constants there belong to the line $`d(3, -3, 1, 0) + \lambda(-1, 3, -3, 1)`$. This line has no point with two zero coordinates. Indeed, $`c_i(i, i^2) + c_j(j, j^2) = 0`$ forces $`c_i = c_j = 0`$. The batch seed of dealer $`h`$ determines its streams and, with the parts, its points at three members. From these points a reader interpolates $`c_h`$, and in a real run $`c_h = 0`$. So a reader of one dealer picked uniformly after $`\tau`$ sees constants left in place with probability at least $`3/4`$.<sup>proof</sup> $`\mathsf{Clean}(1)`$ maps $`d(3, -3, 1, 0)`$ to $`d(0, 6, -8, 3)`$.<sup>[computed](../code/calc/security/varve-keys-many.py)</sup>

## 4. Proof of Theorem 1

*Game 1* costs $`\epsilon_0`$, once, since its events are unions over the keys, ciphertexts and calls of the whole run, and each of their reductions runs all honest parties and so knows each true secret. In it a sound sealing reads the true key, by [the proof of Theorem 2 there](varve-keys.md#4-one-key-one-verdict). For hashed coins, [Lemma N0](adaptive-tools.md#5-keys-that-are-hidden-until-a-holder-falls) for uniform keys puts symbols in place of unread secrets and bytes, at $`\epsilon_{\rm coin}`$, since a call has one field for each kind. Each honest sealing, sound or not, calls this hash on the symbols of the unread strings that its sender holds. The entry that a slot's sealing reads then holds a symbol until both strings are read, and no other sealing reads it but a repeat. So all slots have uniform coins $`m_e`$.

*Game 2* is that of Lemma 3, with all $`m_e`$ drawn at the start. Each target has its key $`\mathsf{ek}_u`$ from the start, and each slot $`e`$ its pair $`(K_e, \mathsf{ct}_e) = \mathsf{Encaps}(\mathsf{ek}_u; m_e)`$.

*Game 3* draws $`\rho`$ uniformly and $`\omega`$ uniformly among the digits that give it, at $`2^{-261}`$ for each target. Then it takes $`\rho`$ and the 8,192 bits of the signs from G and PRF on a fresh seed, as FIPS 203's key generation does, with the map from bits to signs in [the proof of Theorem 1 there](varve-keys.md#3-distribution). A hybrid over the targets costs $`\mathsf{Adv}^{\sf G} + \mathsf{Adv}^{\sf PRF}`$ for each, since a distinguisher that holds the bits runs the whole game. Lemma 4 holds for all signs and digits, and so in game 3.

A *cell* is an entry of $`H`$. A slot $`e`$ has the cells under `tag` and `mask` whose key field holds $`K_e`$, a target those under `reject` and `value` at $`(\mathsf{sid}, u, \mathsf{pack}(\mathbf{s}))`$, and a view that under `seed` at the head of $`P(0)`$. The *own* calls are those of the sealing of $`e`$ and of verdicts at $`u`$ on $`\mathsf{ct}_e`$ for a slot, and those of verdicts and tests for targets and views. The ideal game is game 3 with (I2), in which own calls read a private table of their slot, target or view until it opens, all other calls read $`H`$, and an opening writes the private entries into $`H`$. Private entries are uniform and may be fixed late, which gives (I1) and (I3). The two games agree until one of these events, in which *another call* is one that is not own, at any time before the opening. The cell of a view counts only if the view is closed when an honest party first passes step 6 of its session, and those of a target only if it is closed at $`\tau`$, since no own call comes earlier.

| Event | Meaning | Chance at most |
|-|-|-|
| Miss | K-PKE decrypts some $`\mathsf{ct}_e`$ to another message than $`m_e`$ | $`N_{\rm sl}\epsilon_{\rm dec}`$ |
| Head | another call on the cell of a view | $`Q_h 3329^{-21}`$ |
| Find($`e`$) | another call on a cell of $`e`$ or, for $`e = (u, 0)`$, of its target | $`\mathsf{Adv}^{\rm cca} + Q_h 2^{-256}`$, as the first event and with no Miss |
| Tag | a verdict of (I2) would pass | $`N_{\rm v} 2^{-256}`$ |

*Head* is the event in [the proof of the seed's secrecy](varve.md#4-secrecy). Its change is 0 on the tails, and the phase, sealings and verdicts read tails and batch entries alone. For a call that comes before that first pass of step 6, which fixes $`P(0)`$, apply the change to the transcript up to the pass.

*Find.* The solver $`\mathcal{B}_e`$ gets $`(\mathsf{ek}, \mathsf{ct}^\ast, K^\ast)`$ and runs the planted game for $`u`$ on $`\mathsf{ek}`$, with $`\mathsf{ct}^\ast`$ as $`\mathsf{ct}_e`$. It answers own calls of $`e`$ and tests of the value from private tables, and sends each other ciphertext of a verdict at $`u`$ to its oracle. It stops with 0 before the reply that opens $`e`$. It outputs 1 if another call under `tag` or `mask` holds $`K^\ast`$ or, for $`k = 0`$, if a call under `reject` or `value` names $`(\mathsf{sid}, u)`$ and a canonical $`y'`$ whose secret decrypts $`\mathsf{ct}^\ast`$ to an $`m'`$ for which G gives $`K^\ast`$. It keeps a record of calls, and tests earlier ones at $`\tau`$. Let $`K^\ast`$ be the true key. Until a first event the cell under `reject` is a uniform seed of implicit rejection that verdicts alone read, so the key pair is stock, and by Lemma 4 the run is that of game 3. With no Miss, Find($`e`$) gives the output 1. A uniform $`K^\ast`$ enters these tests alone, one for each call. The slot $`(u, 0)`$ opens only with its target, so it serves as long as $`\mathbf{s}`$ is hidden.

*Tag.* Couple the games by taking the private entries as the cells of game 3. A verdict on $`(\mathsf{ct}_e, \mathsf{tag}', c')`$ forms $`M'`$ from the cell under `mask` at $`\mathsf{tag}'`$, and passes if the cell under `tag` at $`(K_e, \mathsf{ad}', \mathsf{ct}_e, M')`$ is $`\mathsf{tag}'`$. If the sealing of $`e`$ has read this cell, then a pass needs $`\mathsf{ad}' = \mathsf{ad}`$, $`\mathsf{tag}' = \mathsf{tag}`$ and $`c' = c`$, on which the game gives no verdict. Else no step of the ideal game has read it, and it is uniform. If two slots have one key, the first sealing in either is a Find for the other. $`\square`$

Nothing in the proof depends on the secret in range being unique. A reader that accepts another candidate is acting on public data.

The premise of one chain has exactly two uses: it gives each epoch a single time $`\tau`$, and it gives the sender the true key. [Theorem 11.1 on second committees](second-committees.md#11-varve-and-varve-keys) extends the bad events, the lemmas on a batch and the seed's change to forks and to committees held by the adversary. Its reading and counts are taken over, a target is made to name the ordinal of its phase among those that reach step 8 while fit, the clause on one chain is struck from the definition of closed, and (b) is made to require that the sealing read the true key. Theorem 1, and Theorem 5 below, then hold with these counts.<sup>proof</sup>

## 5. Quantum queries

Take the model, the counts $`Q`$, $`D`$, $`n`$, $`s = Q + n`$, $`N_{\rm s}`$ and the terms $`\epsilon_Q`$, $`\epsilon_F`$ of [the quantum proof](adaptive-seed.md#2-quantum-queries). Put $`\gamma = (\sqrt{s} + \sqrt{Q})^2 2^{-256}`$, $`F = N_{\rm sl}(\mathsf{Adv}^{\rm cca} + \gamma + N_{\rm sl}2^{-256})`$ and $`F' = (N_{\rm snd} + N_{\rm sl})\gamma`$.

**Theorem 5.** Theorem 1 and Corollary 2 hold against quantum queries with the bound

```math
\epsilon_Q + N_{\rm key}\big(2^{-261} + \mathsf{Adv}^{\sf G} + \mathsf{Adv}^{\sf PRF}\big) + \sqrt{N_{\rm key} s}\, 2^{-723} + N_{\rm sl}\epsilon_{\rm dec} + 2\sqrt{DF} + F + N_{\rm v} 2^{-256} + \epsilon'_{\rm coin} + \epsilon_{\rm seed} .
```

Here $`\epsilon'_{\rm coin} = 2\sqrt{DF'} + F' + (N_{\rm snd}^2 + N_{\rm sl}^2) 2^{-257}`$ for hashed coins and 0 for uniform ones. The term $`\epsilon_{\rm seed} = \sqrt{N_{\rm s} s\epsilon_F} + (N_{\rm s}s/2 + n)\epsilon_F + 4\sqrt{(D+1)Q\epsilon_F}`$ is 0 if no seed of a table is tested.<sup>proof</sup>

*Proof.*

1. *Tables.* Steps 1 and 2 of the proof of [Theorem 2 on quantum queries](adaptive-seed.md#2-quantum-queries) lead, at $`\epsilon_Q`$, to a game in which table entries are classical data of the challenger and the halts are classical events. These steps treat the whole run at once. Their halts at false fits read no value that $`\mathsf{Shift}`$ moves, so Table 1 stands. Its step 3, with amounts that are 0 on the tails, gives (I3) for seeds at $`\epsilon_{\rm seed}`$. For hashed coins take the proof of part 3 of [Lemma N0-Q](adaptive-tools.md#8-quantum-queries), for secrets and bytes that are drawn ahead, with $`(N_{\rm snd} + N_{\rm sl})2^{-256}`$ for $`\nu 2^{-\kappa}`$: no program names an input that holds an unread string with a higher chance, and the last term of $`\epsilon'_{\rm coin}`$ bounds two equal strings of one kind.
2. *Signs.* Make the move of Lemma 3, on signs and digits that are drawn at $`\tau`$. Lemmas 3 and 4 count states and read messages alone, so they hold for every program, and by [the shadow lemma](quantum-lift.md#2-the-shadow) for quantum adversaries.
3. *Redraw.* At $`\tau`$ give the cells under `reject` and `value` at $`(\mathsf{sid}, u, \mathsf{pack}(\mathbf{s}))`$ fresh values, for each target of the phase that is closed and gets a key. A coefficient has mass at most $`3/8`$, so the list holds a given cell with chance at most $`(3/8)^{1024} = 2^{-1449.0}`$. [Theorem 4 of the lift](quantum-lift.md#53-reprogramming) costs $`\sqrt{sW} + sW/2 \le \sqrt{N_{\rm key}s}\, 2^{-723}`$ for $`W = N_{\rm key}(3/8)^{1024}`$.<sup>[computed](../code/calc/security/varve-keys-many.py)</sup>
4. *Keys.* Draw signs, digits and coins at the start, and pass to seeded keys as in game 3, where G and PRF are black boxes. Call the draws *good* if there is no Miss and no two slots have one key. On good draws a verdict at $`u`$ on $`\mathsf{ct}_e`$ takes $`K_e`$, and we let all calls on the cells of $`e`$ read a table of this slot, which renames cells one to one.
5. *Hidden cells.* In a second game only own calls read the table of a hidden slot and the redrawn cells of a closed target. Other calls on them read a table apart, or the values before the redraw. Own calls are code of the game, and all other honest calls count among the $`n`$ classical queries. The oracles of the two games differ only on the union of these sets: while $`e`$ is hidden, $`\mathcal{S}_e`$ holds the inputs under `tag` and `mask` with $`K_e`$ and, for $`e = (u, 0)`$, from $`\tau`$ on, the inputs under `reject` and `value` that pass the test of $`\mathcal{B}_e`$ with $`(\mathsf{ct}_e, K_e)`$. With no Miss this test passes $`\mathsf{pack}(\mathbf{s})`$. On good draws [the semi-classical form](quantum-lift.md#52-hide-and-search) bounds the step by $`2\sqrt{DF^\ast} + F^\ast`$, where $`F^\ast`$ is the chance of a find in the second game, punctured on the union. It is at most the sum over $`e`$ of the chance of a find in the run that tests $`\mathcal{S}_e`$ first and stops at the others.
6. *The solver.* $`\mathcal{B}_e`$ plays that run on the planted game, with $`(\mathsf{ct}^\ast, K^\ast)`$ in its test, and it also outputs 1 if the key of another slot equals $`K^\ast`$. It tests each other set from ciphertexts and keys that it made itself. While $`u`$ is closed the second game reads $`\mathbf{s}`$ only in verdicts, under a redrawn and so uniform seed of rejection, and the oracle gives these. With the true key its run is that of step 5 on all good draws, so the chances of the output 1 sum to at least $`F^\ast`$ plus the chance of two equal keys. A uniform $`K^\ast`$ enters the tests alone. It puts an input into $`\mathcal{S}_e`$ with chance $`2^{-256}`$, so a find has chance at most $`\gamma`$, and it meets another key with chance at most $`N_{\rm sl}2^{-256}`$. Hence steps 4 to 6 cost the terms in $`N_{\rm key}`$, $`\epsilon_{\rm dec}`$ and $`F`$.
7. *Tags.* Tables of hidden slots are now classical data that own calls alone read, and (I2) costs $`N_{\rm v}2^{-256}`$ as in section 4. $`\square`$

On each query a solver compares the key field with its list of keys, and under `reject` and `value` it runs one decryption of K-PKE and one call of G. The slots share one square root, so doubling $`N_{\rm sl}`$ at fixed $`s`$ and $`\mathsf{Adv}^{\rm cca}`$ costs about half a bit of the bound for $`N_{\rm sl} \lt s`$. Running all slots is also part of a solver's work, and beyond about $`2^{40}`$ slots this work adds to the cost (Table 2). For $`N_{\rm sl} \le N_{\rm ct}`$ and $`2\sqrt{DF} \le 1`$, the sum of the terms in $`F`$ is at most $`2\sqrt{(D+1)F}`$, itself at most the first term of $`\epsilon_{\rm hide}`$ in [the quantum proof](adaptive-seed.md#2-quantum-queries). The bound does not assume a uniform matrix, and $`\epsilon_{\rm dec}`$ is not under the square root. Restricting to seeds, one gets [a bound that is linear in the advantage against ML-KEM](varve-quantum-erasure.md#2-the-theorems), for a committee that is fixed in advance and at a factor for its corrupt sets.

## 6. A seed from the released secret

Let `value` be a label that serves nothing else. Anyone who holds the leaf of $`u`$ with its path and a candidate $`y'`$ of 308 bytes runs steps 1 to 3 of opening, and outputs $`H(\mathsf{value}; \mathsf{sid}, u, y')`$ if they pass. The check reads no table.

**Corollary 6.** Under the premises of [Theorem 2 there](varve-keys.md#4-one-key-one-verdict), all outputs for a view equal its value, outside $`\epsilon_0`$ and $`2^{-1141.9}`$ for each key with a uniform $`\mathbf{A}`$, and passing fields of $`T`$ parties give it outside a further $`Q_h 3329^{-21}`$. While a target is closed its value cannot be told from fresh bytes, within the bounds of Theorems 1 and 5 at $`m_u = 0`$. If the adversary names a closed target with a key and a set of strings of share $`\mu_0`$, by a test that calls no $`H`$, the value lies in the set with chance $`\mu_0`$ up to the same bound.<sup>proof</sup>

*Proof.* The leaf is true, and $`\mathsf{pack}`$ is one to one onto the canonical values. So a second candidate that passes gives a second pair in range, which that theorem bounds, as it bounds a false tail. The other claims are (I3). $`\square`$

A view has no value unless it has a key. The adversary can withhold the keys' root of an epoch, and it does so while no value has yet been read.

## 7. What the bounds come to

| Targets, slots | Classical, in gates: level, core terms, online error | Quantum: depth $`2^{40}`$, depth $`2^{64}`$ |
|-|-|-|
| 1, 2 | 199.1, 261.3, $`2^{-142}`$ | 92.6, 85.9 |
| $`2^{26}`$, $`2^{27}`$ | 199.1, 235.3, $`2^{-142}`$ | 92.2, 85.2 |
| $`2^{26}`$, $`2^{36}`$ | 199.1, 226.3, $`2^{-138}`$ | 90.6, 83.5 |
| $`2^{34}`$, $`2^{44}`$ | 199.1, 218.3, $`2^{-130}`$ | 83.8, 73.4 |

**Table 2.** Levels in bits at 17 of 25, for $`2^{20}`$ epochs, $`N_{\rm v} = 2^{64}`$ and hashed coins with $`N_{\rm snd} \le N_{\rm sl}`$, in the models of [the margins](../security/margins.md). The quantum levels leave out $`\epsilon_{\rm seed}`$ and charge the honest work that a solver runs: the sessions as there, the streams of $`f + 1`$ batches for each target and 40 hash calls for each slot. Here $`N_{\rm ct} = 2^{32.7}`$, and $`2^{26}`$ targets are 64 keyed views in each epoch.<sup>[estimated](../code/calc/security/varve-keys-many.py)</sup>

Each row takes its classical level from a forgery under a long-term key.

## 8. Limits

- Before the keys' root is final, a target is closed only while the bound on $`X`$ holds. Under the untimed plan, which trusts no deadline, $`X`$ contains only exposed parties, barring Forge and Collide ([Theorem 1 on the phase](varve-keys-phase.md#2-no-unexposed-party-is-named)). In a timely phase, barring Stall as well, the batch that proceeds includes every steady party ([Theorem 3 and Corollary 4 there](varve-keys-phase.md#3-a-timely-phase)).
- (I1) and (I3) set entries of $`H`$ late, so openings are explained in a programmed random oracle.
- The crate takes coins from its caller, so it is the caller that must follow the rules on coins in [step 3 of sealing](../specs/varve-keys.md#3-sealing). The label `value` of [section 6 above](#6-a-seed-from-the-released-secret) appears in neither the crate nor the specification.
- Reading a sender's memory uncovers $`\xi`$ and opens each slot whose bytes $`\varphi`$, coins, key, mask or message is still in that memory. Step 3 of sealing therefore has the sender wipe these.
- Step 3 of sealing hashes $`\mathsf{ad}`$ whole, with $`\mathsf{sid}`$ and $`u`$. Otherwise a committee that lists $`\mathsf{ek}_u`$ in a leaf of its own would see equal ciphertexts for equal messages.
- A repeat discloses that two messages are equal. For there to be a repeat, the bytes, view, label and message must be the same at one sender.
- A party whose process is cloned or reset is classed as exposed.

## 9. How the Lean model differs

Lean covers [the factor for many messages](../lean/Seed/Statement/LockMany.lean) on ideal dealings, for views that stay closed, and [the simulation of a phase](../lean/Seed/Statement/Phase.lean) with its moves of constants, for [a variant](varve-keys.md#6-what-lean-covers) and all views of a batch at once. [A paper proof](varve-padding.md#2-the-theorem) carries [the form of this simulation with a real KEM and real digests](../lean/Seed/Statement/PhaseDigests.lean) to the specified widths, for a KEM whose coins spread over ciphertexts, unless a member reads a malformed slice while its $`X`$ and the exposed parties number more than $`f`$.

## Credit

The KEM is ML-KEM of [FIPS 203](https://doi.org/10.6028/NIST.FIPS.203) (NIST, 2024). Game 3 follows its key generation from G and PRF, and the solver needs its implicit rejection. The quantum steps use the semi-classical oracle and its search bound of Andris Ambainis, Mike Hamburg and Dominique Unruh, [*Quantum security proofs using semi-classical oracles*](https://eprint.iacr.org/2018/904) (2019), in [the form with a moving set](quantum-lift.md#52-hide-and-search), and the reprogramming theorem stated with its credit in [quantum-lift.md](quantum-lift.md#53-reprogramming).
