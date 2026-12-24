# Rime in turns: protocol and proof

[Rime in turns](../ideas/test-split/rime-in-turns.md) is specified and proved secure here. In that scheme, $`f + 1`$ workers run Rime's session, and the remaining members of a signer set of size $`T`$ approve with a single short message each. The file's games and lemmas are based on those of [Rime's proof](rime.md), cited by the numbers they carry there, and the suites are the ones from [Rime's specification](../specs/rime.md). Results from this file are used in the proofs of [Ogive](ogive.md), [Pingo](pingo.md), [Pingo's keys](pingo-keys.md), [its wider check](pingo-wider-check.md), [helpers ahead](pingo-helpers-ahead.md) and [packed responses](packed-responses.md), and Ogive's proofs additionally use Lemma 1, the ideal key on a cover.

By Theorem 1, a signature requires $`T`$ parties that approve the message or are corrupt. The proof covers static corruption (with key generation inside the game and no dealer) and classical oracle queries, and the theorem reduces to the MLWE and ST terms of Rime's bound. Corollary 2 extends it to adaptive corruption without erasure. For each step, Tables A and B give the inputs together with their tests. The parameter rows on covers that Theorem 1 uses appear in Table 2 of section 5, and section 6 uses a toy model to show what each rule of Tables A and B prevents.

*Words.* The *host* is the machine or program, with its store and all processes on that store, that runs a party.

## 1. Setting and keys

There are $`N`$ parties, at most $`f`$ of them corrupt, and an untrusted coordinator. A signer set $`S`$ has $`T \ge f + 1`$ parties. The $`f + 1`$ *workers* $`W \subseteq S`$ run Rime's session, and the others in $`S`$, the *approvers*, send one short message.

**Cover keys.** A *block* is a set of parties. Each block $`U`$ of a public family indexes a piece $`\mathbf{s}_U`$, which the parties outside $`U`$ hold. The key is the sum of all pieces. The family is a *cover* if each set of $`f`$ parties lies inside some block. A set $`W`$ of $`f + 1`$ parties that lies inside no block holds every piece, and worker $`i`$ takes the even split

```math
\mathbf{s}^{(i)} = \sum_{U \not\ni i} \mathbf{s}_U / \lvert W \setminus U \rvert, \qquad m(W, i) = \sum_{U \not\ni i} 1/\lvert W \setminus U \rvert^2 .
```

The number $`m(W, i)`$ is the squared length of the share in pieces. The description names a bound on it, as a fraction of integers, and a *worker set* is a set of $`f + 1`$ parties, inside no block, whose shares all meet the bound. $`L`$ is the least common multiple of the counts $`\lvert W \setminus U \rvert`$ over worker sets. Rime's own key for $`f + 1`$ of $`N`$ is the cover by all sets of $`f`$ parties.

**Teams.** Parties that lie in the same blocks hold the same pieces, and we call them a *team*. Each keeps its own seed, root key and pair keys. A cover on $`n`$ points gives a cover of $`N`$ parties by placing a team on each point, since $`f`$ parties touch at most $`f`$ points. A worker set then has its parties in different teams, and the key check has the shares of the $`n`$ points.

**Load.** The coordinator picks a worker set inside $`S`$ for each message. The *load* is the share of messages at which the busiest party of $`S`$ works, under the best choice of frequencies and for the worst $`S`$. It is at least $`(f+1)/T`$. [Naor and Wool, 1998](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/quor.pdf) define this load for quorum systems, whose sets all meet. Worker sets need not meet, so their lower bound of $`1/\sqrt{T}`$ does not apply. Nothing in the protocol counts turns, so a coordinator may load any party.

**Table 1.** Covers. [Lean checks](../lean/Rime/Turns/Main.lean "Rime.Turns.Main.covers") the counts on points, and that teams keep a cover. Points are numbered from 0.<sup>[computed](../code/calc/variants/rime_turns_rows.py)</sup>

| Cover | $`f`$ | Blocks | Worker sets; $`L`$ | $`m`$ |
|-|-|-|-|-|
| four blocks | 2 | 012, 013, 014, 234 | 6; 2 | 5/4 |
| Fano plane | 2 | 013, 026, 045, 124, 156, 235, 346 | 28; 6 | 29/18 = 1.61 |
| the same on teams of 3, 3, 4, 3, 4, 4, 4 | 2 | | | 29/18 |
| affine plane | 2 | 013, 027, 048, 056, 124, 158, 167, 235, 268, 346, 378, 457 | 72; 6 | 7/3 |
| six blocks | 2 | 01346, 02358, 04789, 12457, 15689, 23679 | 30; 2 | 3/2 |
| affine space on teams of 4, 3, 3, 3, 3, 3, 3, 3 | 3 | the 14 planes of $`\mathbb{F}_2^3`$ | 56; 6 | 25/12 |
| $`n \ge 3`$ single points | 1 | 0, 1, ..., $`n - 1`$ | $`\binom{n}{2}`$; 2 | $`1 + (n-2)/4`$ |

Four blocks serve 5 of 5 at the load 2/3, the Fano plane 5 of 7 and the affine plane 5 of 9 at 3/5, and six blocks 7 of 10 at 1/2. With teams, the Fano plane serves 17 of 25 at 3/17, the affine space 17 of 25 at 1/4, and three points with teams of 2, 2 and 1 serve 4 of 5 at 1/2. In the Fano plane with teams, the three teams of three lie on a single line. Placing them on points 4, 5 and 6 gives a load of 1/5.<sup>[computed](../code/calc/variants/rime_turns_rows.py)</sup>

On covers, any $`f + 1`$ parties forming a worker set hold the key, because such a set holds every piece. Hence a single corruption beyond $`f`$ exposes the entire key, regardless of $`T`$. With Rime's ramp, one additional corruption reduces the hidden part of the key but does not expose it.

## 2. The protocol

All steps, checks and encodings are Rime's, in suite 1 or suite 2, with $`f + 1`$ for its $`T`$ and $`W`$ for its signer set, apart from the changes below. The description names the form (gates or tags), the schedule (masked or flags) and the distribution of pieces (stock, gauss or estimates). These three words, joined by hyphens after "turns", are the form in the prefix of H for the life of a key, as in turns-gates-flags-stock. Rime's suite byte and its option bits are absent. A set of parties takes $`\lceil N/8 \rceil`$ bytes. Places in the list of digests are ranks in $`W`$. Any message may come from a cheater, so a party reads each field as Tables A and B say, by [the rule for tables of inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets). These steps take no state and answer a request as often as it comes: the start of a run, acknowledge, take a key, verify, Offer, Check, Recover, Request, Help (but for the host's mark of section 4 of the variants), Restore and, with gates or tags, Approve. A step that takes a state answers a repeated request with its stored bytes or not at all. A refusal closes the run or the session whose state the step has taken, as in the base, and elsewhere it closes nothing, but for the host's stop of Help after a failed (V27). *The base* is Rime's specification with its variants. [What the caller must ensure](../specs/rime.md#10-what-the-caller-must-ensure) there binds here too, and its duties on approvals hold for Approve as for Reveal. The duties in the variants on [repair](../specs/rime-variants.md#4-keys-from-seeds-and-repair) and on [the schedule for two signers](../specs/rime-variants.md#7-two-signers-save-a-round) bind as well.

**Description and key generation.** The description has the version 2, which Rime's (V1) refuses. Then come form, schedule and distribution, each by its place in the lists above, $`f`$, $`T`$, $`N`$, the number of a row and the length of a name, in one byte each. The numerator and the denominator of the bound on $`m`$, in lowest terms, and the number of blocks take two bytes each. The blocks in increasing order, the name and the identity keys follow. Rows are numbered through Table 2, where a line counts twice (stock, then Gaussian), and then through Rime's Table 1, suite 2's larger groups, suite 5 and suite 7. No other suite serves. The places of words and the numbers of rows count from 0. Pieces, deals and images run over the blocks, and the least holder of a piece deals it. Roots and pair keys come from key generation, as in Rime's suites 1, 2 and 5. The distribution with estimates takes [keys from seeds, repair and suite 7's steps](../specs/rime-variants.md#5-estimates-of-the-share). Stored state and recovery data are Rime's.

**Table A.** The description, key generation, the store and outsiders.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| form a description | all fields | trusted | from the group, which chooses $`f`$ and $`T`$ and, for progress alone, tests that each set of $`T`$ parties holds a worker set; keys have their one length, none is [blank](../specs/definitions.md#blank-keys), and counts fit their fields, as in the base |
| start a run | seed, 32 fresh bytes | trusted | the own store and the own source; the seed serves this description only |
| | description, own place | trusted | from the caller, over a channel that all parties trust; it decodes in one way: version 2, three listed words, a listed row, a bound in lowest terms with a denominator above 0, increasing blocks with no bit above $`N`$ |
| | $`f`$, $`T`$, $`N`$, row | tested | (V1): $`f \lt T \le N`$, $`f \le 4`$, $`N \gt f + 1`$ on Gaussian pieces, and the row has the $`f`$, $`L`$ and distribution of the description |
| | blocks, bound | tested | (C1), a part of (V1): the blocks are distinct, they form a cover, and a worker set exists, so that each piece has a holder |
| | the same, with estimates | tested | (C2), a part of (V1): the blocks are all sets of $`f`$ parties, the row is that of suite 7 for $`f + 1`$ of $`N`$, and the schedule is flags |
| | identity keys | as the base | $`N`$ distinct keys, with the own key at the place that the caller expects |
| | holders, dealers, worker sets, $`L`$, lengths, the prefix of H | formed | from the description |
| replies 1 to 4 | entries, signatures | as the base | (V2) to (V4) and (V7), with blocks for sets |
| reply 2 | pieces that it deals | formed | (V5) |
| reply 3 | one private message from each party below | as the base | (V6), also where the deal is empty, since the pair key carries approvals; with estimates the message gives no key |
| Load | identifiers, images | as the base | (V8), on the root key, all pair keys and all held pieces |
| | the same, with estimates | as the base | (V8) of keys from seeds, on each held seed and its piece; a coin has a digest of 96 bytes in (V4) |
| | keys and estimates, with estimates | formed | from the seeds and sid, after (V8); a failed draw aborts |
| | shares | formed | (V9): KeyCheck on the share of $`i`$ in each worker set that holds $`i`$, or on the residual with estimates |
| Check | recovery data | tested | (V10): gid is formed, and each of the $`N`$ places has signed its box; last, (V1) but for the own place, after Recover has tested its mac or another caller pid, since (C1) walks all sets of $`f + 1`$ parties |
| Recover, also after a restart | seed, description; after a repair also place and box | trusted | the own store, which holds no run, offer or state of a session |
| | recovery data | as the base | from anyone; they hold the stored description; Check, the place of the own key or the stored place, the mac, Load |
| | published gid, expected place | trusted | from the group and the caller; compared before the party approves or helps, and the place before it acknowledges |
| acknowledge | gid | formed | the key that it has recovered from data that it has stored; rnd from fresh bytes |
| take a key, at a coordinator or a relying party | pid, gid | trusted | from the group, over a channel that it trusts |
| | confirmed data | as the base | Check, all $`N`$ acknowledgements, this pid and gid; $`f`$ and $`T`$ come from this description |
| verify | context, message, signature | as the base | ML-DSA.Verify under the key that it took |
| Request, with estimates only, as the next two | pid, gid, place, a new seed | trusted | from the owner; the seed serves one place |
| | confirmed data | as the base | Check, all $`N`$ acknowledgements, this pid and gid |
| Help | gid, $`p`$, ek | as the base; trusted | (V19), and $`1 \le p \le N`$, as at each step of repair; the caller confirms (gid, $`p`$, ek) |
| Restore | at most $`N`$ messages | as the base | each seed has its listed identifier; any $`f + 1`$ honest helpers serve |
| | recovery data; gid, place, dk | as the base; formed | Check, and the gid is that of Request; dk follows from the new seed, gid and place, also after a restart |

**Sessions.** Table B gives the tests. The Commit request names a number $`K`$ of attempts, up to the row's $`K`$. On Rime's own rows this cap is the $`K`$ at which $`\Lambda`$ is printed, in its Table 1 that of suite 1. The purpose byte APPROVE = 15 of F is new.

```text
Commit(hd, salt, le(K, 2)):   (V11), (C3), then as in Rime;   keep K

Approve(W, ctx, msg), at party p, in a process that passed Recover on gid:
 1  (A1)
 2  (A2)
 3  mu as in step 9 of Rime's Reveal;   ap = H("approval", [gid, mu])
 4  send ak_pi = F(kappa_pi, APPROVE, p, ap)[0..32] for each i in W

Reveal(hd, S, W, cm_l for l in W, sum, ctx, msg), at worker i:
 6  (V12)
 7  (V13), (V14), then mu as in Rime
10  ssid = H("session", [gid, mu, W, the joined cm_l, sum]);   keep the state as in Rime, with S
11  gate = H("gate", [gid, mu, ssid, i, S, W, the joined ak_pi for p in S outside W], 48), where i derives each ak_pi itself
12  send sd xor gate
```

The coordinator sends Approve to the approvers in the round of the first Reveal, forms each gate from their replies, removes it, and goes on as in Rime. Approve takes no handle, draws no byte and keeps nothing, so an approver that is cloned or restarted repeats its bytes. A worker never sends a key that it derives in step 11: the counter of F names the sender, so $`\mathit{ak}_{pi}`$ and $`\mathit{ak}_{ip}`$ differ. Cells, sd, pads, the gate and the derived keys stay secret until (V15) passes, and they are erased with the state. In the form with tags Reveal skips step 11 and sends sd in the clear, Sign tests the keys, and the derived keys stay secret until this test passes.

**Table B.** Sessions with gates or tags.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| each step | gid | picked | a process that passed Recover on it |
| | form, schedule, $`f`$, $`T`$, row, keys, pieces | formed | from the description and Load; no request names them |
| Offer | 48 fresh bytes | trusted | the own source |
| Commit | hd | picked | an offer of this gid and party, used up in this act (V11) |
| | salt | free | 32 bytes |
| | $`K`$ | tested | (C3): from 1 to the row's $`K`$; the state keeps it |
| | 48 fresh bytes for the next handle, and 32 for a hedged salt | trusted | the own source |
| | tk, nonces, sd, cm, next handle | formed | steps 1 to 5 of the base; a failed draw aborts, and a next handle that equals hd drops the reply and the states |
| Approve | $`W`$ | picked | (A1): all lengths are exact, and $`W`$ is a worker set that does not hold $`p`$ |
| | ctx, msg | trusted | (A2): the caller has approved this pair under this gid, by a word under [rule (W)](second-committees-rime-nunatak.md#11-games-premises-and-counts), and with no approval a host does not call the step; ctx has its length in one byte |
| | $`\mu`$, ap, keys | formed | steps 3 and 4 |
| Reveal | hd | picked | the state that Commit left (V11) |
| | $`W`$, $`S`$ | picked | (V12): all lengths are exact, $`W`$ is a worker set that holds $`i`$, and $`S`$ is a set of $`T`$ parties among 1 to $`N`$ that holds $`W`$ |
| | own cm | formed | (V13): the list has it at the rank of $`i`$ in $`W`$ |
| | other digests, sum | free | $`f`$ digests, and $`1920K`$ bytes for the kept $`K`$ |
| | ctx, msg | trusted | (V14): as in Approve, and for these $`S`$ and $`W`$ |
| | $`\mu`$, ssid, keys, gate | formed | steps 7, 10 and 11 |
| Sign | hd | picked | the state that Reveal left (V11) |
| | $`\mu`$, $`S`$, $`W`$, $`K`$, list, sum, ssid | formed | kept; share, residual, weights of estimates and masks read $`W`$, and Open reads $`f + 1`$ |
| | sd of each worker | tested | (V15), on the own sd too, which the request must carry; ssid names the session, since it hashes each cm |
| | with tags, $`\mathit{ak}_{pi}`$ for each $`p`$ of $`S`$ outside $`W`$ | tested | equal to the key that $`i`$ derives, compared in constant time before step 12 of the base; it names no session (below) |
| | pads, picks, lb, coins, flags | formed | steps 11 to 15 of the base: the filter, an abort with no pick, (V16) |
| Respond | hd, want | picked; as the base | under flags only; (V11), (V17), and a response needs its own flag |
| [two workers save a round](../specs/rime-variants.md#7-two-signers-save-a-round), at the remote one | Reveal request, local sd, keys | as the rows above | with tags and $`f = 1`$ only, since the own sd does not come from the request; the last $`48 + 32(T - 2)`$ bytes are cut off |
| coordinator | ctx, msg | trusted | its caller |
| | lists of entries, recovery data, $`S`$, $`W`$, $`K`$, salt, sum, ssid, gates, picks | formed | one $`K`$ for a session; a handle serves one Commit; after a failed session it tries another $`S`$ |
| | entries, signatures, private messages, certifications, acknowledgements, handles, cm, sw, responses | free | lengths and ranges, as in the base |
| | approval keys | free | kept by gid, $`\mu`$, sender and receiver for later sessions, and dropped after a failed opening or a silent Sign |
| | sd | tested | it opens cm; a failure names nobody, since a false key or a change on the way gives it too |
| | flags, signature | as the base | no flag without a pick; ML-DSA.Verify |

An approval key is a function of the group, the message, the sender and the receiver, not of the session. It protects no nonce, and so needs none. Reveal is the one step that fixes $`\mu`$, $`W`$, all digests and the sum in ssid, stores them and hides sd under keys for the same $`\mu`$, and Sign reads nothing but the stored values. As a result, a nonce cannot be opened under one message and answered under another, and its single use depends on (V11) and ssid, as it does in Rime. An approval can be used in every later session on its message. Binding it to a signer set would put $`S`$ into the Approve request, (A2) and ap, and would require a separate word in the description.

An approver withholds nothing but a gate. Its consent is binding provided that each session has an honest worker, a condition met whenever at most $`f`$ parties are corrupt.

## 3. The model and the theorems

**The game** is [Rime's Definition 1](rime.md#3-the-model) with a corrupt set $`C`$ of at most $`f`$ parties. The game fixes form, schedule, distribution, $`f`$, $`T`$, $`N`$, the blocks, the bound on $`m`$ and the row before $`C`$, and the adversary names the rest of the description. It may also send any Approve request to any process that passed Recover, and the request counts as the approval. An honest party *approves* a pair (ctx, msg) under gid when it replies to a Reveal or an Approve on it.

- *Quorum win.* Fewer than $`T`$ parties lie in $`C`$ or approved the forged pair under gid.
- *Released* and *strong* wins are Rime's, with $`W`$ as the signer set of a session.

It follows that a signature on a pair requires approvals from at least $`T - f`$ honest parties. Security against the quorum win implies the notion of [Shoup, 2000](https://doi.org/10.1007/3-540-45539-6_15) (section 1), which counts the bound $`f`$, and is structured like TS-UF-1 of [Bellare, Tessaro and Zhu](../references.md#btz22), except that at most $`f`$ parties are corrupt whereas that game allows $`T - 1`$, matching part (a) of Rime's Theorem 3. In [the definitions](../specs/definitions.md#forgery) this is level 1 at approval for one description, by [Lemmas 1 and 2 (a) on levels](levels.md#1-the-bridge) in the reading of Rime, where a host calls Approve only under a command on its gid, context and message. Level 2 fails, since an approval key names no set. On Rime's key for 2 of 5 with $`T = 4`$ and party 5 corrupt, let party 2 approve under a command for the set $`\lbrace 1, 2, 3, 4 \rbrace`$, and party 3 under one for $`\lbrace 1, 3, 4, 5 \rbrace`$. Their keys for party 1 open its gate in a session of the workers 1 and 5 on the set $`\lbrace 1, 2, 3, 5 \rbrace`$, though each of the three requests reached one honest party. The counts all follow Rime's, with $`Q_a = Q_s K`$ for the row's $`K`$, and in suite 2 $`Q_h`$ includes $`K(f+1)`$ additional queries per commitment under any key, as Rime's Corollary 2 does.

**Theorem 1 (static corruption, the form with gates).** Let $`f \le 4`$, and let the row meet the two conditions of Rime's Lemma 10, the ranges of its Appendix C, $`\zeta \le 1/2`$ (Lemma 3), $`M \gt 1`$ (Lemma 8), a tilt of at most 64 with a budget under four times the tilt (Appendix B), and the sampler's $`2^{-92.43}`$ at $`V`$ and $`32V`$ (Lemma 4). The rows of Table 2 do (section 5), and so do Rime's rows of suites 1, 2 and 5, by [its proof](rime.md#4-the-theorems) and [that of its variants](rime-variants.md#3-gaussian-pieces). Read each term of [Rime's Theorem 1](rime.md#4-the-theorems) with $`f + 1`$ for $`T`$, $`\lvert C \rvert`$ for $`f`$, $`h_{\max} = f + 1`$ and $`p_{\rm pass} = 1`$.

- (a) A quorum win has probability at most that bound with $`Y = \mathsf{Adv}_{\rm ST}`$ and $`\varepsilon_1 = Q_cQ_h2^{-384} + Q_h2^{-256}`$.
- (b) The released and the strong win have Rime's bounds, as in its Theorems 1 and 2 and Corollary 2.

Both parts hold in suites 1 and 2, and Rime's Corollary 1 carries over.<sup>proof; [Lean](../lean/Rime/Turns/Main.lean "Rime.Turns.Main.numbers") on Rime's own keys up to five parties, in the masked schedule, with larger terms for the machinery</sup>

On stock pieces (unmodified FIPS 204), the core, meaning the distribution of the signature itself, relies on rung 2 (ML-DSA-65's lattice problems), and the machinery that computes it relies on rung 1 (the standards). At $`Q_c = 2^{68}`$ and $`Q_s = 2^{64}`$, the rows of Table 2 and those of Rime itself up to five parties have $`\Lambda \le 1{,}643`$ (1,635 on stock pieces) and $`\Lambda_{\rm s} \lt 0.01`$, and part (a) becomes

```math
\Pr[\text{quorum win}] \le Q_g \big( 1.51\, \mathsf{Adv}_{\rm MLWE}^{\,0.9996} + 1.51\, \mathsf{Adv}_{\rm ST}^{\,0.9996} \big) + \text{rest},
```

which coincides with Rime's bound for its weak notion. The machinery's terms grow with $`N`$ as stated there. With all advantages at zero, and at $`Q_h = 2^{128}`$, $`Q_{\rm run} = Q_g = 2^{24}`$ and $`Q_{\rm off} = 2^{92}`$, the rest is under $`(N + 2.02)2^{-104}`$: $`2^{-101}`$ at $`N = 5`$, $`2^{-99}`$ at $`N = 25`$, and $`2^{-91}`$ there under Corollary 2 at $`f = 2`$. At $`N = 25`$ the advantages against ML-DSA-87, ML-KEM-1024 and the PRF carry factors up to 25, $`24Q_{\rm run}`$ and $`326Q_g`$. Priced at a search for a 32-byte key in $`2^{128}`$ calls, the PRF terms come to $`2^{-95.7}`$ and lead.<sup>[computed](../code/calc/terms/rime_earned_b.py)</sup> For [Gaussian pieces](rime-variants.md#3-gaussian-pieces) without redraw, the theorem holds under MLWE at their widths (rung 3, MLWE at other distributions), because the proof admits pieces of any distribution. On Rime's own key with [share estimates](rime-variants.md#5-estimates-of-the-share), it holds in the form of Theorem V4, under the repair model given there: Lemma S1 provides the pair keys, and Lemma E1 accounts for the estimates at the row's $`N`$. Lemma S1 does not hold on the other covers of Table 1, and on every cover except Rime's, (C2) rejects estimates and seed-derived keys.

**Corollary 1 (tags in place of gates).** In the form with tags a quorum win is a released win or a guessed tag. Its bound is that of the released win with $`Q_h2^{-256}`$ more in $`\varepsilon_{\rm run}`$, so the ST term gains the factor $`1 + e_{\rm s}^2/(M-1)`$: 2.2 at 2 of 5, and on two teams 2.7 with stock pieces and 3.5 with Gaussian pieces, and at most 2.2 and 2.7 on the stock and Gaussian rows of Table 2. (Here $`e_{\rm s}^2`$ ([defined there](rime.md#4-the-theorems)) is under $`1 + 2^{-107}`$, and $`M`$ is 1.864 and 1.594 on the rows for 2 of 5 and 2 of 2 in [Rime's Table 1](../specs/rime.md#3-parameters), and 1.404 for 2 of 2 in [suite 5](../specs/rime-variants.md#3-gaussian-pieces).) A worker then sees which key is false, though not who changed it, and each Sign request grows by $`32(T - f - 1)`$ bytes. [Proposition V8](rime-variants.md#8-two-signers-save-a-round) carries the bound to the schedule for two workers. There the keys travel with the remote Reveal, so a round is saved only where the coordinator already holds them, and an honest local worker needs a memory, a store, a source of fresh bytes and approvals that the coordinator can neither read nor write.<sup>proof</sup>

**Corollary 2 (adaptive corruption, no erasure).** Let the adversary corrupt up to $`f`$ parties at any time, give it, for each party it corrupts, the party's seed and every fresh byte that the party ever drew, let more than $`f`$ parties make at most $`Q_g`$ runs, let the other counts cover all parties' work, and read each win with the final set $`C`$. The bound for the quorum win gains the factor $`\binom{N}{f}`$: 2.33 bits at $`N = 5`$, $`f = 1`$, 4.40 at $`N = 7`$, $`f = 2`$, and 8.23 at $`N = 25`$, $`f = 2`$. The released and the strong win gain $`\sum_{j \le f}\binom{N}{j}`$: 2.59, 4.86 and 8.35 bits.<sup>proof</sup>

## 4. Proof

**Lemma 1 (ideal key on a cover).** Fix a block $`U^\ast \supseteq C`$. Rime's Lemma 1 holds with its terms, where (d) and (g) range over worker sets.

*Proof.* The block exists by (C1), and all holders of its piece are honest. Rime's Appendix A reads the sets that index pieces in three places. The seed of $`U^\ast`$ goes from its least holder to its other holders alone. The dealers' images are fixed before $`\mathbf{t}_\ast`$ shows, whoever deals them. And for (g), $`W \setminus U^\ast`$ is not empty, consists of honest parties, and splits $`\mathbf{s}_\ast`$ evenly. No step asks that two parties hold different pieces, so teams are covered. Pair keys are made and tested for all pairs, also where a deal is empty. The programmed inputs keep the lengths 202 and $`144 + 32N`$, which are never 48 or 832. $`\square`$

**Lemma 2 (small sessions).** Rime's lemmas hold for each $`K`$ from 1 to the row's, named at Commit.

*Proof.* Rime's proof reads $`K`$ through $`Q_a`$, and through a count in Lemma 4: the lists that honest states bind hold at most $`Q_h`$ digests. A state that binds has made $`K + 4`$ queries or more (token, nonce labels, commitment, $`\mu`$, ssid) and binds $`f + 1 \le 5`$ digests. States with different $`K`$ accept sums of different lengths, so they bind different sessions. Game 5 programs the first $`64 + 1920K`$ bytes of a stream and leaves the rest uniform. $`\square`$

**Free and picked fields.** The salt enters only tk, beside a handle that serves once. Foreign digests and a false sum are those that Rime's Lemmas 4 to 6 bear, Lemma 2 bears $`K`$, and Rime's Corollary 2 bears want. In Approve, $`W`$ only picks the receivers of keys, and the game counts the reply as an approval whatever $`W`$ is. In Reveal, $`W`$ is a worker set, as Lemma 1 asks, and two workers that are told different sets $`S`$ on one ssid each wait for their own approvers. The fields at a coordinator touch progress only. The game allows each repeat and each refused try of a step that takes no state, with each run counted in $`Q_g`$, and a repeated Approve sends the same keys on the same $`\mu`$.

**Part (b).** From Game 3 on, the approval keys of honest pairs are values of random functions (Lemma 1(f)) at a purpose that nothing else uses, and the game knows all others. They read neither nonces nor shares. So we hand them all to the adversary, gates then hide nothing, and Rime's games run as written on Lemmas 1 and 2.

**Part (a).** Games 1 to 4 are Rime's, with ap, and $`\mu`$ as Approve forms it, among the values of event B1. A state *binds* ssid when it replies to Reveal. It *opens* at the first moment at which it has bound and each honest approver $`p`$ in its $`S`$ has sent $`\mathit{ak}_{pi}`$ on its $`\mu`$. States that open in one step are taken in a fixed order. A session is *complete* once all honest workers have opened on it, and $`l_\ast`$ is the last of them.

*Game 5.* Abort at a query on $`(\mathit{gid}, i, \mathit{sd})`$ before that state opens, except Commit's own. Abort also at a *bad* query under gate: one for the guessed gid and an honest $`i`$, not made by step 11 at $`i`$, at a time when some honest party of its $`S`$ outside its $`W`$ has not sent its key on its $`\mu`$, and which holds all such keys. An unsent key enters only inputs of gate, so up to the first bad query it is uniform given the view, and bad queries cost $`Q_h2^{-256}`$ in all. Two states of $`i`$ with one input of gate have one ssid, so one cm (V13) and one sd, at which the game aborts as in Lemma 2(d) of Rime. Hence until a state opens its gate is an oracle value that nobody else has read, its reply is uniform, and sd is uniform and unseen, at $`Q_h2^{-384}`$ for a state. Its Sign needs its own sd in (V15), so nothing reads its nonces before it opens. The game draws them at the opening, and programs $`H(\mathit{gid}, i, \mathit{sd})`$ then.

*Games 6 to 12.* Lemmas 2 and 5 of Rime read "sends sd" as "opens". On a session that completes no Sign passes earlier, since it needs the sd of $`l_\ast`$. Late preimages are still counted from the binding, which comes first. At a completion the image of $`l_\ast`$ is drawn after $`\mu`$, the list, the sum and all other pads are fixed, which is the premise of Lemma 6. One reply to Approve may complete many sessions. Each has its own last state, and the games treat them in order. Lemmas 7 to 11 read shares through the key check and Lemma 1(d, e, g) alone. The reductions draw the approval keys themselves and test the new abort and the win from the log.

*The end.* Trials run, and inputs are programmed, only at complete sessions. Take one on $`\mu`$. All honest workers have bound it, and $`l_\ast`$ has opened, so each honest party of its $`S`$ outside $`W`$ has sent a key on $`\mu`$. By (V12) this $`S`$ has $`T`$ parties, and each is corrupt or has approved a pair with this $`\mu`$. Outside the collisions of Game 1, a quorum win therefore has no complete session on $`\mu^\dagger`$, no trial holds $`\mu^\dagger`$, and Lemma 12(a) gives $`Y = \mathsf{Adv}_{\rm ST}`$. For suite 2 the reduction of Rime's Corollary 2 applies, since the quorum win reads no release. $`\square`$

*Corollary 1.* After Game 3 abort if an honest Sign accepts a key that its honest owner has not sent. Each Sign uses up a state whose Commit made queries, which gives $`Q_h2^{-256}`$. At a released attempt all honest workers have bound and answered, and one of them tested the keys of all its approvers. $`\square`$

*Corollary 2.* For the quorum win guess a set of $`f`$ parties that holds $`C`$ and is filled first from the parties that approved, as in part (a) of Rime's Theorem 3. This set and the approving parties together still number under $`T`$. For the other wins guess $`C`$ exactly, as in its part (b). $`\square`$

## 5. Rows

**Table 2.** New rows for accept bits first (Rime's weaker notion, in which an announced attempt counts as signed), in the columns of [Rime's Table 1](../specs/rime.md#3-parameters). After the semicolon are the rows for Gaussian pieces of variances 16377/256 and 599/256, the widest of suite 5. Each $`V`$ is one that a row of Rime uses, so the figures on its sampler serve ([sampler.py](../code/calc/rime/sampler.py), [variant_sampler.py](../code/calc/rime/variant_sampler.py), [larger_groups.py](../code/calc/rime/larger_groups.py)). The values of $`f`$ and $`L`$ are those of Table 1. Each row meets the conditions of Theorem 1, and 57 to 60 of 60 fresh keys passed the key check.<sup>[computed](../code/calc/variants/rime_turns_rows.py)</sup>

| Cover | $`K`$ | $`V/10^5`$ | lnMZ/10<sup>6</sup> | nom/10<sup>3</sup> | tilt | −off | nb | $`M`$ | $`\Lambda`$ |
|-|-|-|-|-|-|-|-|-|-|
| four blocks | 18; 11 | 1567; 1502 | 25420; 18530 | 98850; 50660 | 32; 36 | 31893353399; 40585293464 | 6; 8 | 1.885; 1.619 | 1,606; 1,604 |
| six blocks | 21; 13 | 1618; 1514 | 28830; 20530 | 118700; 60790 | 30; 36 | 30658550301; 41000831550 | 7; 8 | 2.006; 1.698 | 1,628; 1,571 |
| Fano plane | 23; 13 | 1618; 1514 | 270500; 192400 | 1147000; 587600 | 28; 34 | 28336046736; 38949984666 | 8; 10 | 2.066; 1.736 | 1,603; 1,595 |
| affine plane | 36; 19 | 1707; 1612 | 338400; 240300 | 1661000; 851000 | 28; 36 | 28669980443; 41547366138 | 9; 10 | 2.364; 1.910 | 1,598; 1,627 |
| affine space | 125; 45 | 1339; 1280 | 288600; 205700 | 1545000; 759800 | 30; 32 | 29759828394; 36839008240 | 9; 10 | 2.548; 2.009 | 1,608; 1,605 |
| 10 points | 13; 9 | 2309; 2184 | 48390; 34590 | 247200; 121600 | 32; 36 | 31579820786; 40804336796 | 8; 8 | 2.267; 1.856 | 1,608; 1,612 |
| 13 points | 17; 10 | 2364; 2255 | 55350; 39410 | 296600; 152000 | 30; 36 | 31175020119; 40947144459 | 8; 9 | 2.496; 1.979 | 1,619; 1,615 |
| 25 points | 30; 15 | 2364; 2364 | 74470; 54410 | 533800; 273600 | 30; 38 | 30640296690; 43177306227 | 9; 9 | 3.423; 2.457 | 1,626; 1,605 |

Table 2 leaves out the column hid of [Rime's Table 1](../specs/rime.md#3-parameters), which is the root of $`(f+1)(V + 5{,}592{,}406)`$, rounded down. Other settings use Rime's printed rows. On the rows of suite 5 with as many signers as parties, Rime's dealer draws again until its piece passes. Here $`N \gt f + 1`$, so a piece is drawn once. On $`f + 1`$ teams each share is a whole piece, so at [the rates of one draw](../code/calc/rime/_variant_rates.txt) a key passes the key check with chance 0.82 on two teams, and 0.72, 0.67 and 0.42 on three to five.<sup>[measured](../code/calc/rime/variant_rates.py)</sup> The chances are powers of these rates.<sup>[computed](../code/calc/terms/rime_earned_b.py)</sup> The failed runs count in $`Q_g`$.

## 6. What dropped rules give away

[A toy model](../code/calc/variants/rime_turns_toy.py) runs the moves of Table 3. It treats its KEM and identity signatures as ideal, instantiates F with SHAKE256, and computes the samplers, the accept test and the key check in floating point. It leaves out Request, Restore, (V27), the hedge, the expected place and a host's counts; its approvals name neither $`S`$ nor $`W`$; and a key is considered in use once a relying party adopts it. With all rules enforced, in runs at 3 of 5 on five points with sessions of eight attempts, a worker copied after Commit revealed the piece missing from the corrupt party in 3 of 3 plays, both with gates and with tags.<sup>[measured](../code/calc/variants/rime_turns_toy.py)</sup>

**Table 3.** Moves of a lying coordinator beside $`f`$ corrupt parties, each with the rule of its row dropped. A *forgery* passed the stock verifier with fewer than $`T - f`$ honest approvals. *The piece* is the first part of the piece that the corrupt parties lack, tested on its public image, or modulo 2 on its true value.<sup>[measured](../code/calc/variants/rime_turns_toy.py)</sup>

| Table | Rule dropped | What showed or passed |
|-|-|-|
| A | the blocks form a cover | two parties hold all pieces, on the Fano plane less one line |
| A | a worker set exists; $`f \lt T`$; $`T \le N`$ | a key was certified on which no session signs |
| A | the row's $`L`$; the row's $`f`$ | a key was certified that signed in none of 12 sessions |
| A | distinct keys | a forgery, if the caller of one party starts runs at both places and the party recovers at both |
| A | pid before (V1) in Check; the mac before (V1), with the test of Recover that the data hold the trusted description | data of a foreign group cost a walk over all its sets; the party held a stored place and box, as after a repair, since otherwise the search for its own key refuses first |
| A | estimates on all sets of $`f`$ only; the same with the row's $`N`$, on five teams of two | a forgery on one honest approval, since the corrupt parties compute the keys of all parties in their block |
| A | both the tag and the identifier of a pair with an empty deal; all $`N`$ certifications, with all $`N`$ acknowledgements | a forgery, under a pair key of the coordinator |
| A | in Help, $`1 \le p \le N`$, where the caller confirms a number that names no party; the caller's word in (V19) | the piece, from one helper |
| A, B | (V9); $`W`$ is a worker set; estimates read $`W`$ | a worker tested or answered on a vector that fails the key check |
| B | approvals under gid; form and $`T`$ from the description; (A2); (V14); $`\mu`$ from the approved pair | a forgery |
| B | the gate; the sender in the counter of F; $`\mu`$ in ap | a forgery: with no approver, with the worker's own reply to Approve, with an old approval |
| B | $`S`$ has $`T`$ parties; each once; among 1 to $`N`$, where a missing key reads as zeros | a forgery |
| B | $`W`$ is a worker set, on a list that holds one party twice | the piece modulo 2 |
| B | (C3) | flags on 40 attempts, where the row prices 18 |
| B | (V11) | the piece |
| B | (V13); (V15) on the own sd; (V15) on other seeds; the kept list; the kept sum | an answer of the honest worker on a challenge that the coordinator knew ahead, with no approver (the first two), or fixed late (the others) |
| B | the kept $`\mu`$; the kept $`S`$; the kept $`W`$; tags in Sign and at a remote worker | a forgery |
| B | a response needs its flag | an answer on a rejected attempt |
| B | a failed opening names nobody, with gates and with tags | an honest worker was named |
| B | a coordinator drops kept keys, with gates and with tags | one false key stopped all later sessions on the message |

The toy model encodes sets as lists, so a party may appear twice. It also keeps every spent handle for good, which the specification does not require, so a worker whose bytes repeat is treated as a copy. Many moves that exploit a single dropped rule are caught by some other test. For instance, when the row's distribution or $`N`$ is dropped from Table A, the move ends at the key check or at a variance that the row does not hold, and when $`i \in W`$ is dropped at Reveal in Table B, it ends at a value that the party does not hold. On a key with gates, the flags of a remote worker read a challenge that no one else can form.

Most of these rules are used in the classical proofs. They do not read (A1), gid in ap, $`W \subseteq S`$, the identifiers of pair keys and the cap of four in (V17), which fix receivers, ranks, lengths and costs.

[Rime's crate](../code/rime/) implements the keys of Rime proper without gates, and on Rime's own keys and messages it checks decoding, lengths, order and the base's other tests.

## 7. Limits and open steps

[A separate file](rime-quantum.md#8-rime-in-turns) lifts the theorems to quantum queries.

**The Lean model.** [Lean](../lean/Rime/Turns/Statement.lean "Rime.Turns.Main.numbers, bounds") proves a form of Theorem 1 and of the bound of Corollary 1 on Rime's own keys for $`f + 1`$ of $`N \le 5`$, in the masked schedule and with one $`K`$ from $`f + 2`$ up to the row's, in the inner game of Rime's proof with key generation, typed oracles and typed requests. Its core terms contain the factor 1.51 and the power 0.9996 from section 3. The machinery contributes larger terms. Guesses of run secrets and IND-CCA appear inside the sum over runs, which puts the bound close to $`2^{-121}`$ at five runs, one of them by the honest party that the model fixes, with all advantages at zero, $`2^{128}`$ calls and $`2^{93}`$ messages. At $`2^{64}`$ runs the bound is trivial. The term for identity keys lets the adversary name the signer's randomness. For quantum calls an exact form holds, but it is given no numerical value. On other covers Lean has the counts of Table 1 on points, covers on teams and what Lemma 1 reads of a cover, but no game, and hence no row of Table 2 is reached. The form with numbers leaves out the Gaussian rows with $`f + 1 = N`$. The model does not cover accept bits first, Corollary 2, correctness or running time.

There is no proof for share estimates on covers other than Rime's, and (C2) rejects them there. Optimality of the covers of Table 1 is not shown.

The following limits of Rime remain:

- An abort does not identify any party, and a false approval key resembles a false opening.
- One approval can yield several signatures.
- There is no refresh and no resharing.
- With estimates, a repair needs no quorum, and a single wrong confirmation in addition to $`f`$ corrupt parties exposes the key.
- A clone of a worker's state, or fresh bytes that repeat at a worker, can reveal its share, and beside $`f`$ corrupt workers this is the key. Approvals do not prevent it, since an approval key names no session.

With four blocks, a piece has two holders. If both are corrupt, they can [spoil the key](rime.md#8-what-the-theorems-do-not-cover) during its generation. Having one copy of the run of the dealer of the piece that they lack, they could [plant a key](../security/randomness-local.md#rime) of their own, because key generation here has no locks. Rime's own key is open to both moves for $`N \le 2f`$, where a piece has at most $`f`$ holders, and so are $`f + 1`$ teams of which one is a single party. Every piece on the other covers of Table 1 has more than $`f`$ holders. On all covers the theorems take runs of key generation that are never copied and never repeat their bytes.
