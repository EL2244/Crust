# Tests in turn on kept pieces: protocols, proofs and a bound

This file shows how a signer of [Rime with accept bits first](../ideas/test-split/rime-shorter.md#accept-bits-before-responses) can keep an untested piece of its nonce for a later challenge. It holds:

- a verdict that a signer binds before the challenge and proves at a later point (section 1);
- a protocol where the first test is made by a signer co-located with the coordinator (section 2);
- a bound on a signer's gain when the other signers' messages come without proofs (section 3);
- proof and parameter sizes for the stock rows, and what dropped rules give away (section 4).

[Glaze on a menu](glaze-menu.md#8-a-host-tests-first) takes the rule, the verdict, the three outcomes, the long form and Lemma 1 of section 1, and the place of the host and the premise on draws of section 2. The lower bounds [on talk](lower-bounds/reject-talk.md), [on its steps](lower-bounds/reject-talk-steps.md#4-unproved-words) and [on kept pieces](lower-bounds/reject-kept.md) use the bound of section 3 and the fact that an unread piece can be kept.

Section 2 is a set of edits to [Rime's proof](rime.md) and retains that proof's notation, steps and games. Blocks, leaves and the log are the same as in [Glaze](glaze.md#single-use-the-proofs-and-the-log). Other letters, and $`\alpha`$ and $`\Phi(c)`$ with the definitions given here, are local to this file. The setting of Theorem 1 and Corollary 1 is Rime's instances with classical random oracles.

A *piece* consists of a signer's nonce and the image of that nonce. A signer *keeps* a piece it has not tested, so that if an earlier signer refuses, that piece can be put to another challenge. In the presence of cheaters, this is safe only if the data deciding the challenge a piece is released on were bound before the piece opened. If so, a piece not yet read by anyone can be kept. The tool for this is the verdict of section 1, which a signer binds first and proves later. For each step, Tables A and B give its inputs, with [the readings of the definitions](../specs/definitions.md#descriptions-inputs-and-parameter-sets). The prose form of the steps covers what is computed and what is sent.

*Words.* The *host* is the signer that is co-located with the coordinator (section 2).

## 1. A rule that is bound ahead

**The test as a form in the challenge.** Let a piece have the nonce $`\bar{\mathbf{y}}`$ with the variance $`V_m`$ on its polynomial $`m`$, and let $`\mathbf{x}`$ be the vector that the base tests (a share, a rest or a part of a key part). Put $`\alpha = \sum_m x_m^\ast\bar{y}_m/V_m`$ and $`\Xi = \sum_m x_mx_m^\ast/V_m`$, two real polynomials. For a challenge $`c`$ with $`\tau'`$ terms, $`\langle\bar{\mathbf{y}}, c\mathbf{x}\rangle_\Sigma = \langle c, \alpha\rangle`$ and $`\nu^2 = \langle cc^\ast, \Xi\rangle`$ on coefficients. So the logarithm of the base's test is

```math
\theta(c) = -\langle c, \alpha\rangle - \tfrac{1}{2}\tau'\,\Xi_0 - \sum_{k = 1}^{127}(cc^\ast)_k\,\Xi_k - \ln M .
```

With the piece the signer draws an exponential variable $`E`$ of mean 1. A test reads $`\theta + E`$ against two thresholds $`0 \le \mathsf{t}_1 \lt \mathsf{t}_2`$, and has three *outcomes*: *firm* if $`\theta + E + \mathsf{t}_1 \ge 0`$, *no* if $`\theta + E + \mathsf{t}_2 \lt 0`$, and *soft* between. For a party that proves, it is also soft if $`\lvert\langle c, \alpha\rangle\rvert \gt 3`$, or if the verdict below does not back it. So each proved statement is true by construction. The flag is 0 on no and 1 else. Only a firm piece is ever proved as accepted or released.

**Rule and verdict.** Let $`P = 2^{31} - 2^{27} + 1`$, $`\delta = 2^{-26}`$ and $`s \gt 0`$. The *rule* of a piece is $`r = (\hat\alpha, \hat{e}) \in \mathbb{F}_P^{257}`$, with $`\hat\alpha = \lfloor\alpha/\delta\rceil`$ and $`\hat{e} = \lfloor\min(E - \ln M + s, 4)/\delta\rfloor`$. The *long form* also reads $`\hat\Xi_0 = \lfloor\Xi_0/2\delta\rceil`$ and $`\hat\Xi_k = \lfloor\Xi_k/\delta\rceil`$, and the *short form* takes $`\hat\Xi = 0`$. Put $`\Phi(c) = \hat{e} - \langle c, \hat\alpha\rangle - \tau'\hat\Xi_0 - \sum_k(cc^\ast)_k\hat\Xi_k \bmod P`$. The *verdict* is *yes* if $`\Phi(c) \lt 2^{29}`$, *no* if $`P - 1 - \Phi(c) \lt 2^{29}`$, and *none* else. As $`P \gt 2^{30}`$, any $`r`$ and $`\hat\Xi`$ give one verdict for each $`c`$. Nothing ties them to the key or to the image.

**Lemma 1 (outcomes can be proved).** Let $`\tau' \le 49`$, $`\nu \le 1`$, $`\ln M \le 2`$ and $`\sum_{k = 1}^{127}(cc^\ast)_k^2 \le 2048`$. Put $`\rho = 305\delta`$, or $`26\delta`$ in the short form. If $`\mathsf{t}_1 \le s - \rho`$, a firm piece has the verdict yes. If $`\mathsf{t}_2 \ge s + \rho`$, or $`\mathsf{t}_2 \ge s + \rho + \nu^2/2`$ in the short form, a piece with outcome no has the verdict no. So on a checked key the second rule for soft never acts.<sup>proof</sup>

*Proof.* Read $`\Phi`$ over the integers. The roundings move $`\delta\Phi`$ by at most $`\delta(1 + \tau'/2 + \tau'/2 + \sqrt{127 \cdot 2048}/2) \le \rho`$. If the cut at 4 does not act, $`\delta\Phi`$ lies within $`\rho`$ of $`\theta + E + s`$, plus $`\nu^2/2`$ in the short form. On firm this is at least $`s - \mathsf{t}_1 - \rho \ge 0`$, under the cut it is at least $`4 - 3 - 1/2 - \rho`$, and it is at most $`7 + \rho \lt 8 = 2^{29}\delta`$. On no, $`E - \ln M + s \lt 3.5`$, so the cut does not act, and $`\delta\Phi`$ lies in $`(-8, 0)`$. ∎

**Names, addresses and draws.** A state that sends a root has a token tk as in its base, and the public *name* $`\mathit{nm} = H(\mathsf{name}, \mathit{tk})`$. The name travels with the root, and each list that holds the root holds the name. Each piece and each block of a state has an *address* of its own, made of numbers of four bytes, and a leaf in a block's tree adds its position. Each secret draw (a nonce, $`E`$, a salt, the seed of a block) reads the source of the base on a label that holds its purpose, tk and the whole address, in place of the base's $`j`$. The purpose of a salt names the kind of its leaf. So no two draws of a state share a label. Leaves, trees and blocks are hashed by cSHAKE256 with labels of their own. In section 2 this is a further random oracle, whose queries count in $`Q_h`$.

**Blocks, leaves and proofs.** These are [Glaze's](glaze.md#single-use-the-proofs-and-the-log), over $`\mathbb{F}_P`$. A *block* is one commitment of SmallWood with a name. It has $`n`$ *mask slots* (slots, for short), each with uniform masks for 257 entries and for 29 bits, and in the long form the rows of $`\hat\Xi`$. Each piece has one block and one slot, both fixed by its address, and one *rule leaf*, a hash of $`r`$ less the slot's mask. Each leaf of a party, of any kind, and each block's name hash a label, gid, the party, nm and the address. Kind and address fix the position of a leaf or digest under its root. Leaves take salts of 32 bytes, also in a block's tree, and a block takes a seed of 32 bytes.

A proof opens rule leaves on distinct slots and sends 29 masked entries $`\beta_i`$ for each slot of the block, zeros under their masks on a slot with no opened leaf. It shows $`\beta_i(\beta_i - 1) = 0`$ on all slots, and for each opened leaf $`\Phi(c) = \sum_i2^i\beta_i`$ for yes or $`P - 1 - \sum_i2^i\beta_i`$ for no. Its statement holds the session's view, the party, the block's name and digest, and for each piece its address, leaf, $`\tilde{c}`$ and verdict. A block gives one proof, and a leaf opens once. The suite byte names the level of proofs (192 or 228 bits) and [a list of counts](../code/calc/variants/kept_pieces_costs.out) by the number of slots, and a proof carries none. A block that needs another number takes the least listed number above it, and its further slots stay unopened. Counts for the long form also serve the short form. Counts keep each of the four round errors at most $`2^{-192}`$ and the chance in part (d) below at most $`2^{-230.5}`$ (at 228 bits, $`2^{-228}`$ and $`2^{-255}`$), as those of Table 1 do. A slot with no opened leaf enters no sum.

**Table A.** What the forms of section 2 share. A *verifier* is a remote signer at Respond. The *root of a party* is the one that the verifier bound for it: $`\mathit{rt}`$ or $`\mathit{sr}`$ in ssid.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| take a description | all fields | trusted | as in the base; (V1) and Check also make the tests that head Table B, and refuse a number of slots above the list of counts |
| key generation, Recover, acknowledge | replies, recovery data | as the base | with this (V1) and Check; form, sizes, widths and thresholds of these and all later steps come from the description |
| start again | seed, stored replies | trusted; as the base | states are gone, with their pieces and blocks |
| Offer | gid | picked | a key that this process has recovered |
| | a name of the request | free | it only files the stored reply, which answers a request with the same bytes and no other |
| find a state | handle or nm | picked | (V11): a state of this gid, party and role, at this step; the step uses it up |
| draw | fresh bytes; tk, labels | trusted; formed | the model of the base; tk as in the base, and labels from purpose, tk and the whole address |
| test a leaf | contents, salt | tested | one form in bytes, of the size that kind and address give; the verifier forms the hash with gid, party, nm and address (a part of the sum: gid and $`j`$) |
| | path | tested | it leads to the root of this party, at the depth and position that these give; an address outside the sizes of the description has none |
| test a proof | block and its name, slots | formed | from the party and the address of each piece |
| | form, $`\tau'`$, ranges, counts | formed | from the description and the number of slots |
| | view, party, nm | formed | the own state |
| | digest of the block; rule leaves | tested | a path as above, at the position of this block; the two rows on leaves |
| | addresses, values, verdicts | Table B | |
| | masked bits and the rest | tested | SmallWood's verifier accepts them on this statement |
| coordinate | replies | free | it holds no secret, names nobody and gives out only what Verify accepts |
| rely on a key | recovery data, signature | as the base | Check, the trusted pid and gid, Verify |

A refusal closes the run, since it uses up the state. A request that finds no state changes nothing. No string names a receiver, since all verifiers of a view read one root. A part of the sum names no run or sender, since $`\mathit{sr}`$ lies in ssid. A tree holds the digests first and then the leaves by address and kind, all at one depth. The block of section 2 has the address 0. Views have labels of their own, and an absent field is an empty string.

**Lemma 2 (commit ahead, prove later).** Glaze's Lemma P holds for these blocks. At such counts for 192 bits, parts (a) and (b) fail with chance $`\varepsilon_{\rm P} = Q_h2^{-190} + 2Q_h^22^{-384}`$, and parts (c) and (d) with $`\varepsilon'_{\rm P} = Q_h2^{-230}`$. With counts for 228 bits, $`2^{-226}`$ and $`2^{-254}`$ stand for $`2^{-190}`$ and $`2^{-230}`$. In (a) the log gives for each address under a cheater's root either nothing or $`r`$ and $`\hat\Xi`$. In (b) an accepted proof has for each piece the verdict that these give.<sup>sketch</sup>

*Reason.* The proof there reads the field, the degrees and the shape of rows through its Table 6 and three facts. In these blocks a witness row fills one column and a masking polynomial at least two, and the input for the positions holds 29 fresh uniform entries for each slot. The coset of a block's tree is chosen to miss the points at which the matrix is read. Here each of four round errors is at most $`2^{-192}`$, or $`2^{-228}`$, by the choice of counts. Part (d) leads the second term at 192 bits, and guesses of a salt or a seed lead it at 228.<sup>[computed](../code/calc/variants/kept_pieces_costs.py)</sup> States have distinct tokens, so an honest party uses no name twice. Parts (a) and (b) read the log alone, so Theorem 1 pays them once. Several leaves open under masks of their own, so each entry of a mask is still used once, which is all that (c) asks. An address with nothing has the verdict none. ∎

Each piece must have exactly one rule leaf. A piece with leaves under two different blocks would give a cheater two rules to pick from at proving time.

## 2. The host goes first

The base is suite 2, Rime with accept bits first, for any $`T`$ of $`N`$. One signer $`\mathsf{h} \in S`$, the *host*, is co-located with the coordinator, so its steps take no round. As [for two signers](rime-variants.md#8-two-signers-save-a-round), it counts as honest only if the coordinator can neither read nor write its memory, its store, its source of fresh bytes or its approvals. The other signers are *remote*. Each form of this section has a suite byte and a prefix of its own, so a key serves one form. The set-up fixes $`K`$, $`b`$ and $`n_{\rm w}`$ with $`T`$ and $`N`$, and the description must carry them. (V1) refuses rows on share estimates. An attempt $`j \lt K`$ has one piece of each remote signer and $`b`$ pieces of the host, its *leaves*, at the addresses $`(j, k)`$. The host uses the short form with $`\mathsf{t}_1 = 0`$, $`s = 2^{-16}`$ and $`\mathsf{t}_2 = 2^{-15} + \nu_{\max}^2/2`$. Its block has $`n_{\rm w}b`$ slots, and leaf $`(j, k)`$ lies on slot $`(j \bmod n_{\rm w}, k)`$. Labels are new, and roots are those of Merkle trees with 64-byte nodes. Each step comes once for a state, as in (V11), and makes the tests of Table B before it sends.

1. *Commit.* Remote signers commit as in Rime. The host draws its pieces for its share in $`S`$, each $`E`$ and one block. It sends nm and $`\mathit{rt}`$, the root over the block's digest, the rule leaves and the *cell leaves*, each a salted hash of the cells $`\mathit{hi}_{j,k}`$.
2. *Reveal.* The root $`\mathit{sr}`$ covers the parts $`\mathit{sum}_j`$ of the remote padded sum, each hashed with a label, gid and $`j`$. All bind $`\mathit{ssid} = H(\mathit{gid}, \mu, S, \mathsf{h}, \text{list}, \mathit{nm}, \mathit{rt}, \mathit{sr})`$. Remote signers send sd, and the host keeps the sum.
3. *Pick* (host). For each $`j`$ and $`k = 0, 1, \dots`$ it runs Steer on the opened sum of the remote cells and $`\mathit{hi}_{j,k}`$. It skips a leaf with no pick, tests the others, and stops at the first flag 1, at the leaf $`k_j`$. It sends $`\tilde{c}_j`$, or zeros if there is none, and forms lb from ssid and these values.
4. *Sign* (remote). The signer forms lb from ssid and the values $`\tilde{c}_j`$ of the request, and sets each flag by Accept. It runs no Steer.
5. *Prove* (host). For each wanted $`j`$ whose leaf $`k_j`$ is firm, it opens the cells of leaves $`0`$ to $`k_j`$ and the rule leaves of those that it proves, with the paths of these leaves and of the block's digest, and sends its masked response. One proof shows no at the tested leaves before $`k_j`$, and yes at $`k_j`$ unless $`k_j = b - 1`$.
6. *Respond* (remote). After (H1) to (H3) it sends the masked response under $`(\mathit{lb}, j)`$ for each wanted $`j`$ with its flag set.

**Table B.** The host goes first, beside Table A. The last rows change steps for the two forms with no proof, which are defined below.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| (V1), Check | suite byte, $`K`$, $`b`$, $`n_{\rm w}`$ | trusted | no option bits; a row of Table 1 of [Rime's specification](../specs/rime.md#3-parameters) for $`T`$ and $`N`$; $`T \lt K`$, $`b \ge 1`$, $`1 \le n_{\rm w} \le 4`$; $`Kb`$ is at most the $`K`$ of suite 1 on this row |
| Commit | handle, salt | as the base | |
| | role | picked | remote, or host in a form that has one; the state keeps it |
| Commit (host) | $`S`$ | picked | (V12); the state keeps it |
| Reveal | context, message | trusted | (V14); the party forms $`\mu`$ and ssid |
| Reveal (remote) | $`S`$, $`\mathsf{h}`$ | picked | (V12); $`\mathsf{h}`$ lies in $`S`$ and is not $`i`$ |
| | one $`\mathit{cm}_l`$ for each $`l \in S \setminus \mathsf{h}`$ | formed; free | (V13), at the rank of $`i`$ in this set; the others are free |
| | nm, $`\mathit{rt}`$, $`\mathit{sr}`$ | free | |
| Reveal (host) | $`S`$, $`\mathsf{h}`$, nm, $`\mathit{rt}`$ | formed | the kept $`S`$, $`\mathsf{h} = i`$, the own name and root |
| | the list of $`\mathit{cm}_l`$; the sum | free | |
| | $`\mathit{sr}`$ | formed | the root over the $`K`$ parts of this sum |
| Pick | all sd | tested | (V15), on the kept list; sum, cells, $`\alpha`$ and $`E`$ come from the state |
| Sign | $`K`$ values $`\tilde{c}_j`$ | free | flag $`j`$ is 0 unless the value is not zero and its challenge passes Filter; the state keeps values, lb and flags |
| Pick; Sign | lb; share, nonces | formed | from ssid and the $`K`$ values; from the kept $`S`$ and the state |
| Prove | the wanted set | picked | attempts below $`K`$, no two equal modulo $`n_{\rm w}`$; those with no firm leaf drop out; $`k_j`$, values, outcomes and lb come from the state |
| Respond | (H1) the wanted set | picked | as at Prove |
| | all sd | tested | (V15), on the kept list |
| | $`k_j`$ | picked | below $`b`$ |
| | $`\mathit{sum}_j`$; the cells of leaves 0 to $`k_j`$ | tested | Table A, under $`\mathit{sr}`$ at $`j`$ and under $`\mathit{rt}`$ at $`(j, k)`$ for the party $`\mathsf{h}`$ |
| | (H2) picks | formed | Steer on these leaves; no challenge input occurs at two leaves of an attempt; leaf $`k_j`$ has a pick, with the value $`\tilde{c}_j`$ that Sign kept |
| | (H3) addresses, values, verdicts | formed | for all wanted $`j`$: no at each leaf before $`k_j`$ that has a pick, and yes at $`k_j`$ unless $`k_j = b - 1`$, on the own picks |
| | digest, rule leaves, proof | tested | Table A, with ssid as the view; an empty list takes none |
| | flags, values, lb | formed | those that Sign kept |
| *both forms with no proof* | the wanted set | picked | (V17); no digest, rule leaf or proof comes |
| *two leaves:* (V1), Check | $`b`$, row | trusted | $`b = 2`$ and $`M \gt 2`$ |
| Pick | none | formed | coins from tk, ssid, $`j`$ and $`k`$ in place of $`\alpha`$ and $`E`$ |
| Prove; Respond | | | a flag 1 counts as firm; only leaf $`k_j`$ opens, and (H1) and (H2) read this leaf |
| *sent challenges:* (V1), Check | $`b`$ | trusted | $`b = 1`$ |
| Reveal; Respond | | | no $`\mathsf{h}`$, nm, $`\mathit{rt}`$, $`k_j`$ or cells come; the list covers $`S`$; (H2) runs Steer on the opened $`\mathit{sum}_j`$ |

The coordinator wants attempts that all remote signers flagged, one for each residue modulo $`n_{\rm w}`$ at most (four in the forms with no proof). The host names the attempts that it keeps, with their $`k_j`$, and Respond asks for these. The coordinator then combines as in Rime. With no host, steps 2, 4 and 6 without leaves and proof are Rime *with sent challenges*, as [in Glaze](../ideas/test-hidden/glaze-cheaper-parts.md#recomputing-the-challenge-from-one-sum). An input is *released* once it is the pick of a leaf of some attempt $`(\mathit{ssid}, j)`$, by Steer on the pads, sum and cells under the digests and roots of ssid, and each honest signer of that session has sent the flag 1 on its value at $`j`$. The host's flag is its $`\tilde{c}_j`$. Let $`\epsilon`$ and $`\epsilon'`$ be Rime's $`\epsilon_{\rm flag}`$ at $`\nu_{\max}`$ for $`M`$ and for $`M' = Me^{-\mathsf{t}_2}`$, put $`\epsilon'' = (e^{\mathsf{t}_2}\epsilon' + \epsilon)/(e^{\mathsf{t}_2} - 1)`$, and

```math
\Gamma_3 = \frac{a^2}{2}\Big(\frac{\epsilon^2}{M} + \frac{e^{\mathsf{t}_2} - 1}{M}\epsilon''^2 + \frac{\epsilon'^2}{M'(M' - 1)}\Big)e^{a\max(\epsilon, \epsilon'', \epsilon'/(M' - 1))} .
```

**Premise on draws.** The two thresholds are passed with chances in $`[\min(1, e^{\theta + \mathsf{t}}) - d_0, \min(1, e^{\theta + \mathsf{t}})]`$ for $`\mathsf{t} = \mathsf{t}_1, \mathsf{t}_2`$, and surely if $`\theta + \mathsf{t} \ge 0`$ and $`\lvert\langle c, \alpha\rangle\rvert \le 3`$, for $`d_0 = 2^{-58}`$. [A program](../code/calc/variants/glaze_menu_host_integers.py) meets it on the five rows with a host in Table U2 of [Glaze on a menu](glaze-menu.md#9-the-join), at the thresholds and the cut of section 8 there. On the rows of this file it is a premise on the sampler of $`E`$. As in that program, the test and the rule read one drawn value $`E \ge 0`$, and the test compares $`\theta + E`$ exactly. Lemma 1 reads nothing else of $`E`$, so it holds for such a sampler.

**Theorem 1.** Take the premise on draws. Let $`M' \gt 1`$ and $`\nu_{\max} \le 0.2`$, and let the row meet the premises of Rime's Lemma 10, which give $`\ln M \le 2`$. Each row that (V1) admits meets these, with $`M' \gt 1.59`$, $`Me^{\nu_{\max}^2} \lt 2.4`$ and $`\nu_{\max} \lt 0.113`$.<sup>[computed](../code/calc/terms/joint_seeds.py)</sup> Rime's Theorems 1 to 3 and Corollary 1 hold for this protocol with $`Q_a = Q_sKb`$ and these changes. $`\Lambda`$ gains $`Q_a\Gamma_3`$, $`\varepsilon_{\rm once}`$ gains $`\varepsilon_{\rm P}`$, $`\varepsilon_1`$ gains $`\varepsilon'_{\rm P} + Q_h2^{-255} + 2Q_sQ_h2^{-512}`$, and $`\varepsilon_2`$ gains $`Q_a(2e_{\rm s}e^{-4.5/\nu_{\max}^2} + 8T2^{-384})`$. Further $`\varepsilon_3 = Q_a2^{-415}`$, and $`b\varepsilon_4`$ stands for $`\varepsilon_4`$. A pair $`(\mathit{ssid}, j)`$ takes at most $`2{,}331b`$ trials of $`b`$ calls of Steer, so the solver for ST makes $`Q_h + 37{,}296bQ_a`$ queries. The instances and rungs stay.<sup>sketch: a proof as changes to Rime's games</sup> With sent challenges alone the theorems hold with $`2Q_h^22^{-512}`$, $`Q_sQ_h2^{-512}`$ and $`8TQ_a2^{-384}`$ added to $`\varepsilon_{\rm once}`$, $`\varepsilon_1`$ and $`\varepsilon_2`$, on the same instances.<sup>proof, as changes to Rime's games</sup>

On the rows of Table 2, at $`2^{64}`$ sessions, the solver for ST adds $`2^{85.4}`$ to $`2^{89.2}`$ queries to $`Q_h`$, and a reduction makes under $`2^{85.2}`$ calls of Steer, where suite 1 makes under $`2^{83.2}`$. Beside a corrupt host it also reads one block from the log for each session. This tests up to $`2^{14}`$ leaves at about $`2^{13}`$ products in $`\mathbb{F}_P`$ each, or about $`2^{91}`$ products in all.<sup>[computed](../code/calc/terms/joint_seeds.py)</sup>

With every advantage at zero, with $`Q_h = 2^{128}`$ and with Rime's values for the other counts, the bound comes to about $`2^{-62}`$. $`\varepsilon_{\rm P}`$ dominates it; Rime's bound is $`2^{-101}`$. If the proofs have 228 bits, the bound on the stock rows of Table 2, which have $`\nu_{\max}`$ under 0.12, is below $`2^{-97}`$. With the same 228 bits and $`\nu_{\max} = 0.2`$, the $`\nu_{\max}`$ term would take over as the dominant one from $`Q_a = 2^{40}`$ upwards.<sup>[computed](../code/calc/variants/kept_pieces_costs.py)</sup> At $`2^{64}`$ sessions with the $`K`$ and $`b`$ of Table 2 it would give $`2^{-68.7}`$ to $`2^{-65.6}`$. On all ten rows, for each $`K`$ and $`b`$ that (V1) admits, $`\Lambda`$ stays under 1,638 at $`2^{64}`$ sessions, so Rime's factors 1.51 and 4.1 stand.<sup>[computed](../code/calc/terms/joint_seeds.py)</sup>

*Proof. Games 1 to 7.* Late preimages now include those under $`\mathit{rt}`$ and $`\mathit{sr}`$. In Lemma 2 (b), ssid fixes the parts of the sum, and lb fixes the values $`\tilde{c}_j`$. Parts (c) and (d) stand, since Pick tests a leaf once, Sign reads each piece once, and Prove and Respond use up their states. In Game 5 the leaves of an honest host are uniform strings. Its cell leaves are set when they open, and its block, rule leaves and proof are simulated by Lemma 2 (c). All this programs cSHAKE256 alone, so the extraction and Rime's Corollary 1 meet no such input. Its statements are true by construction, and its draws have distinct labels, as Game 6 asks. The games also abort if (H3) passes, in a complete session, on a verdict that the log does not give (Lemma 2 (b), (d)), and these aborts count the queries for honest leaves as made at Commit. From here on only the outcomes read $`\alpha`$, $`\Xi`$ and $`E`$. Game 7 drops the two extra rules for soft, the first at $`2e_{\rm s}Q_ae^{-4.5/\nu_{\max}^2}`$ and the second by Lemma 1 on a checked key. A Sign before completion names the value of the later choice only by a guess. Lemma 5 stands, as a label $`(\mathit{lb}, j)`$ still serves one response of each party.

*Game 9, flags.* A remote flag stands on any value that passes Filter, so it costs $`\Gamma_{\rm flag}`$ at $`\nu_{\max}`$, as Lemma 10 charges it already. An outcome of the host has the ideal masses $`1/M`$, $`(e^{\mathsf{t}_2} - 1)/M`$ and $`1 - 1/M'`$. Lemma 8 (b) at $`M`$ and at $`M'`$ bounds the three ratios by $`\epsilon`$, $`\epsilon''`$ and $`\epsilon'/(M' - 1)`$, and Taylor's theorem gives $`\Gamma_3`$. We draw the outcome at Pick, though only Prove tells firm from soft. A firm piece has the weight of Lemma 8 (c).

*An honest host.* Its Pick passes (V15) only after all honest signers on ssid have opened. So on a session that all honest signers bind, the proof reads this Pick as the completion and the host as $`l_\ast`$. Its image is drawn at Pick, when sums and pads are fixed, so Lemma 6 holds for each leaf with no extraction. Draw the remote coins of $`j`$ at Pick, and run Game 11 on the leaf with a firm outcome. A remote signer passes (H3) only on the host's own statement.

*A corrupt host.* Now $`l_\ast`$ is the last remote honest signer to bind. At completion the log gives the pads, $`\mathit{sum}_j`$, the cells and the rules. If $`\mathit{sum}_j`$ or the cells of leaf 0 are missing, (H1) never passes. A trial is an image of $`l_\ast`$ and $`8b`$ values. Call a leaf *cut* if its cells are missing, one of its inputs occurs at an earlier leaf, or an earlier leaf is cut. This reads the image and no value, and leaf 0 is not cut. The *choice* of a trial is the pick of the first uncut leaf that has a pick and a verdict other than no, or else the pick of the last uncut leaf, if it has one. So a trial has a choice with chance $`p_1' \ge p_0 - 2^{-71}`$, whatever the rules are. By (H1) to (H3) and the aborts, a response leaves only on the choice.

Game 8 fixes the values at the inputs of the uncut leaves, which are distinct and new. In Lemma 10, $`W`$ is at most the sum over the leaves of Rime's term, and Lemma 9 (c) bounds each, which gives $`Q_a = Q_sKb`$. In Game 11 a simulated trial draws its index among $`8b`$, and ends the loop if the choice is the drawn index. An outcome with a choice gets $`1/8b`$ of its uniform mass, so the proof stands with $`p_1'/8b`$ for $`p_1/8`$.

*The flip.* Let an honest remote signer use the coin $`b_i`$ of the trial only if Sign names the value of the choice, and a fresh coin else. Take a programmed input that is not released. Some honest $`i`$ never sent 1 on this value. Its coin is 1, so it was never asked on this value. Then $`b_i`$ is unread, $`i`$ sends no response that (H2) lets through, and Lemma 12 applies. An honest host has sent its flag on each programmed input, so $`i`$ is remote. The other inputs of a trial are forwarded, as in Rime.

*Sent challenges alone.* Put $`b = 1`$ and drop the host, with its leaves, rules and proofs. Three things then differ from suite 2: ssid binds the root $`\mathit{sr}`$ over the parts of the sum, Sign takes the values $`\tilde{c}_j`$ from the request and binds them in lb, and (V15), Open and Steer run at Respond, by (H1) and (H2). Game 1 also aborts at collisions under $`\mathit{sr}`$ and lb, and if a new output equals a string that an earlier query holds as a child of a node. A query holds at most two such strings, so this costs under $`2Q_h^22^{-512}`$. Game 5 also aborts at a late preimage of $`\mathit{sr}`$, one root of 64 bytes for each session, at $`Q_sQ_h2^{-512}`$, which stands in $`\varepsilon_1`$. So at completion the log gives $`\mathit{sum}_j`$, or (H1) never passes, and the choice of a trial is Rime's pick. A Sign before completion names the value of this pick only by a guess: each of at most $`T`$ signers names one value of 48 bytes for an attempt, against eight values that Game 8 draws later, at $`8TQ_a2^{-384}`$. Game 9 charges a flag on any value that passes Filter, as above, and (H2) lets a response leave only on the pick. Games 10 to 12 are Rime's, and the flip is the one above.

*Free fields.* The salt and the role enter beside a fresh handle, which serves one Commit. Foreign digests, nm and both roots enter ssid, and each later value is tested against them, so it is the one in the log. The sum at the host is a shift that is fixed before its images. Game 9 bears any value at Sign, and (H2) ties a response to the choice. Cells and rules under a cheater's root are those that the proof reads from the log, whatever they are. The wanted set and $`k_j`$ only pick among bound values. The role, $`S`$ and the own root tie the test of the host to the share on which it responds and its flags to the roots of ssid. ∎

Three checks carry the proof, and dropping any one of them breaks it:

- If the proof is omitted, a corrupt host may release on whichever of the $`b`$ leaves it likes, and [Proposition B3](rime-variants.md#93-several-challenges-on-one-nonce) accommodates that only for $`b \le M`$.
- When proofs cover refusals but not acceptances, the host can accept at a leaf that its rule refuses.
- With no test on repeated inputs, equal leaves share a value, and the image is read twice by the choice.

**Two leaves with no proof.** This form has $`b = 2`$ and needs $`M \gt 2`$. Of the stock rows for ML-DSA-65 this leaves 3 of 5, 4 of 5 and 5 of 5 (3 of 4 has $`M = 1.985`$). The host has no rule, block or proof, and its test is Rime's, on coins whose label holds tk, ssid, $`j`$ and $`k`$. Its root covers the cell leaves alone. (H3) falls away, and Table B has the other changes.

**Corollary 1.** Rime's Theorems 1 to 3 and Corollary 1 hold for this form with $`Q_a = 2Q_sK`$, with $`2Q_h^22^{-512}`$ added to $`\varepsilon_{\rm once}`$, $`2Q_sQ_h2^{-512} + Q_h2^{-255}`$ to $`\varepsilon_1`$ and $`8TQ_a2^{-384}`$ to $`\varepsilon_2`$, with $`\varepsilon_3`$, $`\varepsilon_4`$, trials and queries as in Theorem 1 at $`b = 2`$, and with $`M - 2`$ for $`M - 1`$ in the factor of the released win.<sup>proof, as changes to Rime's games</sup>

*Proof.* This follows [Proposition B4](rime-variants.md#93-several-challenges-on-one-nonce) at $`J = 2`$, where inputs may now repeat and signers may be shown different values. An honest host is treated as above, and (H1) passes only on the leaf that it opened. Beside a corrupt host, a trial is an image and one value for each distinct input of the two leaves, and a leaf with missing cells has no pick. Game 8 fixes these values, at new inputs. The members of a set $`X`$ are pairs of a leaf and an index among its eight inputs: the pair of the pick of leaf 0, and that of leaf 1 if its value differs. Each honest signer has a coin of bias $`1/M`$ for each member. These are independent, except that the coins of one fixed signer $`i^\circ`$ are never both 1, which needs $`M \ge 2`$. A signer shows the coin of the member whose value Sign names, and a fresh coin on any other value or before completion. So the coins that show are those of Game 9.

A member is *armed* if all its coins are 1. Each member is armed with chance $`M^{-h}`$, and at most one is. A release needs one lb at all honest signers, so by (H2) it falls on the value of the armed member, and Lemma 10 sums Rime's term over the two leaves. If the uniform trial arms a member, Game 11 repeats simulated trials. Each draws one pair among 16, sets its drawn value at the input of this pair, and ends the loop if the pair itself lies in $`X`$. The game then arms this pair and draws the other coins given that. An input may stand at two pairs, but at most one of them lies in $`X`$, since members differ in value. So an outcome with a named member gets $`1/16`$ of its uniform mass. The uniform trial arms with chance $`M^{-h}\mathbb{E}\lvert X\rvert`$, and a simulated one ends the loop with chance $`\mathbb{E}\lvert X\rvert/16`$ within $`e_{\rm s}`$. So the kept masses are within $`e_{\rm s}^2`$ of those of Game 10. Further $`\mathbb{E}\lvert X\rvert \ge p_1`$ if $`\mathit{sum}_j`$ and the cells of some leaf are in the log, and else nothing arms.

In the flip the forged input is that of the armed member. Some honest $`i`$ never sent 1 on its value, so that coin is unread. Put it to 0. Then no member is armed, since the other coin of $`i^\circ`$ is 0, and the masses are at least $`1 - 2/M`$ against $`1/M`$. ∎



## 3. With no proof, a signer gains one factor at most

Proposition 3 is purely a bound. As it defines no protocol steps, it comes without a table of inputs.

**Proposition 3 (a bound on proofs).** Take the premises of [Proposition B3](rime-variants.md#93-several-challenges-on-one-nonce). Let an honest signer $`j`$ open a piece, which it tests once, on one of $`J`$ challenge inputs. Let unproved messages of the other signers, and coins that show after them, decide which. (A message is unproved if $`j`$ goes on whatever a cheater sends.) Let a pass at input $`k`$ need the yes of each other signer there, which comes in honest play with chance at most $`p_{\rm o}`$ given all before it and all other words, and apart from the coins and the verdict of $`j`$. Then a piece of $`j`$ ends in a pass with chance at most $`p_{\rm o}(1 + (J + 1)\iota + \binom{J}{2}\mathsf{Adv})`$, with $`\iota`$ and $`\mathsf{Adv}`$ as in Proposition B3.<sup>sketch</sup>

*Reason.* Let $`p_k`$ be the chance that $`j`$ accepts at $`k`$ when cheaters play honestly up to $`k`$ and say yes there. They reach $`k`$ whenever honest play does, so honest play passes at $`k`$ with chance at most $`p_{\rm o}p_k`$. B3 bounds the sum of the $`p_k`$. Its two runs branch at the cheaters' word at $`k`$, so it also covers inputs that read a late coin. Proofs of refusals alone do not lift the bound. ∎

Take words in order, a yes of one bit, challenges known at each input, $`p_{\rm o}`$ taken given also the state and coins of $`j`$, and an additive error $`\iota`$ on each test. Then a piece that opens with chance $`p_0`$ passes, on a challenge that no earlier input had, with chance at most $`p_{\rm o}(p_0 + (J + 1)\iota + \binom{J}{2}\mathsf{Adv})`$.<sup>[proof](lower-bounds/reject-talk-steps.md#4-unproved-words)</sup> This $`p_0`$ is not the chance of a choice in the proof of Theorem 1. The bound does not bind a proof that loses a factor, such as Rime's.

When the tests are equal, $`p_{\rm o} = M^{1 - T}`$. Such a signer thus opens $`M^{T - 1}`$ pieces for each pass. With whole attempts the figure is $`M^T`$. One signer can stand outside at each input. It builds the challenge from what the others opened, runs its test last, and only after that does it open. A second signer cannot follow suit if the hash is computed in the clear. The hash is computed by a party that has read the sum, and when the others are corrupt the sum shows the honest image.

In [the Gaussian model](lower-bounds/reject-talk.md#what-follows) at $`T = 17`$ and error $`2^{-64}`$, the counts for 16 signers are 31,500 on equal pieces and 22,900 on any split, so the mean over all 17 drops from 60,000 by a factor of 2.0 or 2.8 at most. These counts take that the others test unread pieces, and that their key parts keep densities within a factor $`1 + 2^{-20}`$ of the first ones given the past.<sup>[proof](lower-bounds/reject-talk-steps.md#4-unproved-words); computed: [pieces](../code/calc/bounds/reject-pieces.py), [attempts](../code/calc/variants/reject_talk.py)</sup> The plain cut misses the premise on densities at rare long key parts, so for it the counts are a sketch. With both widths free and no steering the count is 2,600, on the premise for hints.<sup>[computed](../code/calc/bounds/reject-pieces.py), by [the count on unproved words](lower-bounds/reject-talk-steps.md#4-unproved-words)</sup> It reads the widths as those of the 16 and counts the verifier's refusals in $`p_{\rm o}`$, since the response of $`j`$ only shifts the sum. Steering lowers it. All counts hold if the error of the proof is bounded for each attempt given its past. At 2,600 pieces for each of 16 signers beside an outside one, this is 1.8 MB in the mean over all 17 at 750 bytes, where [fresh pieces](lower-bounds/reject-counts.md#2-the-bytes-of-an-attempt) take 3.7.<sup>sketch; computed: [kept](../code/calc/bounds/reject-pieces.py), [fresh](../code/calc/bounds/reject-counts.py)</sup> The mean over signers stands if the outside place rotates.<sup>[proof](lower-bounds/reject-talk-steps.md#4-unproved-words)</sup> For an error that is bounded only over a whole run, that file proves about half of its counts of challenges, and this step is not carried to the pieces of one signer.

A late coin, an open idea, is the closest candidate. The first group tests two leaves, both under one tuple of kept pieces. If the group rejects the first leaf, a coin keeps the tuple for the second with chance $`\min(1, M - 1)`$, so that the chances $`1/M`$ and $`\min(1, M - 1)/M`$ with which a simulator would arm the two leaves add up to at most 1; the coin is drawn from seeds that were bound earlier and are opened only then. Before the first kept piece opens, both leaves and all seeds are bound, and a signer that has opened its seed rejects the first leaf. Only Rime's weak win is in view, and neither written steps nor a proof exists for this form.

## 4. Rows

[A script](../code/calc/variants/kept_pieces_costs.py) produces the figures in this section.

| Slots | 1 | 4 | 8 | 16 | 32 | 64 | 128 |
|-|-|-|-|-|-|-|-|
| kB | 20.6 | 26.8 | 32.9 | 40.9 | 54.0 | 76.6 | 111 |
| entries in a row; layers; opened leaves of $`2^{14}`$ | 11; 3; 20 | 22; 3; 21 | 44; 2; 22 | 32; 4; 22 | 44; 4; 23 | 96; 3; 24 | 128; 3; 26 |
| points; combinations; degree tests | 8; 7; 21 | 8; 7; 23 | 8; 7; 26 | 8; 7; 27 | 8; 7; 31 | 9; 7; 35 | 9; 7; 42 |

**Table 1.** A proof in the long form at 192 bits, with 12 bits of work, by the count that gives 49.8 kB for Glaze's statement. Each opened rule leaf adds 1.03 kB. At 228 bits, with digests of 48 bytes and 25 to 31 opened leaves, a proof is 14 to 25% longer (the script prints its counts).

| ML-DSA-65 | Plain: $`K`$ | Two leaves: $`K`$; bits of the flip | Host first: $`b`$, $`n_{\rm w}`$, $`K`$ | $`\Lambda`$ |
|-|-|-|-|-|
| 3 of 3 | 12 | | 3, 2, 8 | 1,258 |
| 3 of 5 | 28 | 18; 2.2 | 5, 3, 14 | 1,527 |
| 4 of 5 | 78 | 49; 2.0 | 5, 4, 39 | 1,475 |
| 5 of 5 | 89 | 58; 5.4 | 4, 4, 52 | 1,381 |

**Table 2.** Parameters on the stock rows of ML-DSA-65, for $`2^{64}`$ sessions: $`K`$ of the plain form; $`K`$ and the bits that the flip costs with two leaves; $`b`$, $`n_{\rm w}`$ and $`K`$ with the host first; and $`\Lambda`$. Stock rows keep their $`M`$, since $`Kb`$ stays within the $`K`$ of the two-round form, and $`\Lambda`$ includes $`Q_a\Gamma_3`$. Two leaves need $`M \gt 2`$, so 3 of 3 has no such row.

### What dropped rules give away

[A first toy](../code/calc/variants/kept_pieces_toy.py) runs variants of section 2 and of [lanes](../ideas/test-split/kept-pieces.md#lanes), on the core of each protocol and on its simulator, with an ideal proof, at 3 of 3 and 5 of 5. All $`T`$ parties respond in the clear there, each host session consists of one attempt, and lanes have one variance. Its results were these:

- In lanes, a simulator without a key part gets challenges it has no answer to if proofs are absent, if a piece has two rule leaves, if repeats are not tested, if an anchor lacks the indices of the pieces, or if the wait is not tested.
- In lanes, two responses on pieces of one number in two lanes give the key part in 12 of 12 pairs if the labels of draws lack the lane, and when a first signer tests a challenge sent to it, a forgery on another message results in 8 of 8 runs. Both counts are 0 when the rules are followed.
- In the variant with two leaves and no proof, the simulator's flags retain their rate on either leaf. That rate is lost with four leaves, or when the loop ends on inputs instead of pairs.
- When an honest host has two nonces with the same label, its responses carry about 0.3 of the shift.<sup>[measured](../code/calc/variants/kept_pieces_toy.py) on a toy</sup>

Table 3 shows what dropped rules of section 2 (Tables A and B) give away. An entry drops one rule, or two where it says *together*. These attacks are run in [a second toy](../code/calc/variants/kept_pieces_inputs.py), with dealt keys and an ideal proof on blocks of masks. The game there reads the honest party's true values. It derives the proof's choice from the log in the state it had when the honest piece opened.<sup>[measured](../code/calc/variants/kept_pieces_inputs.py) on a toy</sup>

| What showed | Rules of section 2, each dropped alone |
|-|-|
| a forgery at the stock verifier | approval; $`\mu`$ is formed; the pick has the value of Sign |
| the share or key part | Sign and Respond come once, together; lb is formed (the share modulo $`L`$) |
| a difference of two rules | Prove comes once; wanted attempts differ modulo $`n_{\rm w}`$ |
| a nonce was tested twice | Commit, Sign and the host's Reveal each come once; labels hold the leaf |
| a response that no test covers | a firm leaf; the own flag; the kept $`S`$; (V12) at the host (a shift over $`\nu_{\max}`$) |
| a response off the choice | $`b = 2`$; $`M \gt 2`$; the form; Reveal comes once; the wanted set and (V15) at Respond; paths of sums, cells, rule leaves and the digest; positions; the party in a leaf (on two leaves); slots; counts of a proof; the proof; $`k_j \lt b`$ and the range of addresses, together; no repeated input; no before $`k_j`$; yes at $`k_j`$; the own picks |
| a response at an input known ahead | (V13) |
| a signature at an input that is not released | at the host: $`\mathsf{h} = i`$, the own root, $`\mathit{sr}`$, (V15) |

**Table 3.** Moves of a lying coordinator with two cheaters at 3 of 5 (one for lb, and 3 of 4 for $`M`$) and with four at 5 of 5. In the second toy each move works with the rule, or both rules, of its entry dropped. The ideal proof reads the last of two leaves on one slot, and the moves on the wanted set at Respond and on distinct slots rest on this.

Beyond Table 3, Filter at Sign bounds $`\nu`$ in the proofs. Lemma 2 reads address and nm in a leaf, the view in a statement and distinct pieces at Prove, and extraction reads $`\mathsf{h}`$ in $`S`$.

## 5. Limits

- The sampler for $`E`$ is the premise on draws of section 2. It is met by a program on the rows with a host of Glaze on a menu and assumed on the rows of this file.
- Theorem 1 and Lemma 2 are sketches, with classical oracles. Lemma 2 takes Lemma P to hold for a different field and statement, and these statements were never put through a proof system. Apart from Table 1, the count lists appear only in the output of [the script](../code/calc/variants/kept_pieces_costs.py).
- The set at 228 bits is sized for classical queries. It keeps digests of 48 bytes, where Glaze takes 64 at this level. In [Glaze's bound for quantum queries](glaze-quantum.md#2-the-theorem) a false proof is paid at $`DQ`$, for $`Q`$ queries in $`D`$ layers, in place of $`Q_h`$, and extraction on digests of 48 bytes [makes that bound void](glaze-quantum.md#7-what-the-proof-depends-on-and-its-limits) from about $`2^{144}`$ queries at small depth.
- The host is honest only if it is isolated from the coordinator in the way section 2 states.
- A cloned state is more harmful than it is in the base. Two sums result in two responses on one nonce. Two proofs on one block show differences of rules; those differences are linear in the nonces and the key part. Table B refuses Rime's options, so bound sessions do not guard these forms.
- There is no identifiable abort.
- The released and the strong win count an input at the flags, as in [Rime's Corollary 2](rime.md#4-the-theorems), so they give no level at release. On the rows of Table 2 a host that is the only honest signer flags about $`K(1 - (1 - 1/M')^b)`$ attempts of a session, or 7.4, 13, 37 and 49, and responds to $`n_{\rm w}`$ at most. In suite 2 a lone signer flags 6.9, 12, 33 and 44.<sup>[computed](../code/calc/terms/joint_seeds.py)</sup> [The count by responses](rime-answered.md#1-wins-and-theorems) is proved for suite 2 and is not carried to the forms of this file.
- B3 is the basis of Proposition 3; it is a bound for straight-line reductions that open the image before the pick. For proved verdicts, [the count on unread pieces](lower-bounds/reject-talk.md#talk-across-attempts) is available. Moves have [a sketch](lower-bounds/reject-kept.md#4-pieces), which works only with exact keeps.

## 6. Credit

The protocol is Rime's, which is structured like [Mithril](../references.md#mithril). [The bound on talk](lower-bounds/reject-talk.md#talk-across-attempts) contributes three elements: the run in turn, the need for proved bits that are bound ahead, and a first signer that stays silent on refused pieces. In the model of that bound, opened pieces come to about 3 MB at $`2^{64}`$ and the reference widths, under these assumptions:

- the first signer, which opens last, holds a tenth of an equal share;
- the spectrum is flat;
- a piece costs 750 bytes;
- proofs are ideal;
- any number of rounds is allowed.

Sent challenges are taken over from Glaze, as are the blocks of masks, the leaves and Lemma P, all built on the first version of [SmallWood](../references.md#smallwood). Committing first and then proving each message is the classical compiler against malicious parties ([Goldreich](../references.md#coin-well), section 2.3.1). In this setting a forced coin is unnecessary for a rule, and so is a tie to the key.

The order of the tests in turn is taken from [delayed acceptance](../references.md#delayed-acceptance), in which the first refusal throws out the whole proposal.

- [Sprenkels and Westerbaan](../references.md#sw20) hold the untested part of one signer's nonce over for a new challenge (Appendix A), and say that they have no proof of this step. Their main change, in section 3, receives its proof in section 4.
- After a refusal, partial rejection sampling ([Guo, Jerrum and Liu, 2017](https://arxiv.org/abs/1611.01647), section 2) redraws some of the variables and leaves the others as they were. Building on Moser and Tardos and on Wilson, its proof also reads values drawn ahead, with a pointer for each variable.
- [Alkeilani Alkadri, El Bansarkhani and Buchmann](../references.md#aeb20) place many nonces of one party under a tree and try them one after another, against one challenge and with their own verifier. They reuse nonces not consumed by any test (sections 3.2 and 4).
- [Boudgoust and Takahashi](../references.md#bt23-seq) have each signer add its commitment to the sum so far and redraw without the others, on an individual challenge (section 3.1).
- [Phalakarn, Suppakitpaisarn and Hasan](../references.md#psh25) likewise let a signer redraw by itself, via an honest server holding a trapdoor.
- [Alkadri, Döttling and Pu](../references.md#adp24) bring the tree to the setting of several signers, sharing one challenge across all combinations (section 1.2).
- In [Rückert's blind signature](../references.md#ruckert10), a failed test is shown in the clear by the user (section 3.1).

[Espitau et al.](../references.md#efgt17-bliss) express the norm of the shift as a linear form in the autocorrelation of the key (section 3.2). In [CoSi](https://arxiv.org/abs/1503.08768) the leader sends the challenge in place of the commitments (sections III-D and III-E). [Drijvers et al.](../references.md#drijvers19) note that this leaves signers with no way to be sure of what they sign. They describe a variant that sends the joint commitment instead (section 2.5), which they go on to attack (section 4.2). In this protocol a remote signer does no more than test on a sent challenge, and it checks the challenge before it responds.
