# Glaze: a test against passing faults

Glaze's theorems are stated for honest parties whose steps all run on correct values. Any party struck by a fault [joins the corrupt set](../security/randomness-faults.md) for the lifetime of its share. Neither the specifications nor the crates test anything between Answer's final check and the response. If $`T - 1`$ signers were also corrupt, one wrong value in that gap was enough to recover the key from one release (Table 2). We adapt [Rime's test on each input](rime-faults.md) to Glaze. If all values are correct, the test refuses nothing (Theorem 1). Theorem 2 shows that, under Premise F, a wrong response goes out only if H collides. The test is part of no specification and no crate, and §3 tries it on a copy of two crates.

Glaze's test and Rime's differ in one row. Entries in Glaze hold no image of their share, so each share carries a digest and not a range and an image. The proof accordingly calls on no instance of MSIS and makes no use of the scale $`D`$, so it holds for all rows.

## 1. The test

It serves the session of [section 9](../specs/glaze.md#9-the-session) on all rows, with centred rows on which Score steers. With the changes below it serves the plain [joined form](../specs/glaze-joined.md#7-signing) and the plain forms on a lasting key ([rows](../specs/glaze-lasting.md#9-pool-and-signing), [samples](../specs/glaze-lasting-samples.md#8-pool-and-signing), [levers](../specs/glaze-lasting-levers.md#5-pool-and-signing)). It is not written for the tossed, bound, late, sealed, helped and pooled forms. A digest reads whole *words*, as memory holds them. *Formed again* means that the test computes the value itself and reads no copy that the step made. Attempt $`k`$ of block $`b`$ has the number $`a = bK_b + k`$.

```text
gk   = H_glaze/guard-key(words of all fields of the loaded key: share, D, rest, kappa, kappa^-1, phi, its record of the row, list, form, all N keys, set, party, g)
g1   = H_glaze/guard-first(words of y_1)        g2 = H_glaze/guard-second(words of y_2)
gn_a = H_glaze/guard-nonce(pool id, party, a, g1)
gc_a = H_glaze/guard-call(content, k, ctilde_k)
gp   = H_glaze/guard-asked(k, all listed scores)
gv_j = H_glaze/guard-view(j, V_j, gp) for j = 1, 2, on a lasting key
```

**Table 1.** The test. All rows of a test run, in constant time, and give one verdict, which is opened. Each digest is as secret as the values that it covers, and ends with them.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| set up | whether the party runs the test | trusted | the host's own setting; no request names it; steps that read one key run one at a time |
| load | gk | formed | the last act of a load; a pool holds the key that it took at Pool1 with its gk, and nothing writes this memory before the pool ends |
| all steps | values under a digest | kept once | from its digest on, each step and each test read a value in one memory; a step may move it, and keeps no second copy; the group and the set and place of the pool are values of their own |
| Commit | g1, g2, gn_a | formed | after step 5 of section 6 and before the image; gn_a stays beside $`\mathbf{y}_1`$ |
| test on a draw | nonce | tested | on each draw, once its cells are formed and before step 6 opens its event; it refuses unless both digests are g1 and g2 |
| | image, cells | formed again | from this nonce and $`\mathbf{A}`$; it refuses unless the cells and the event of step 6 are those of the step |
| Score | gc_a | formed | for each attempt, as Steer returns the pick and before step 10 reads it |
| Prove | gp | formed | its first act on the request, before (V10); the block keeps it only when step 11 makes it Proved |
| test on the key | key | tested | the last act of Commit, Score and Prove, and a row of the test at Answer; it refuses unless the digest is gk |
| test at Answer | $`k`$, listed scores | tested | as the block keeps them; it refuses unless the digest is gp |
| | $`\mathbf{y}_1`$ | tested | as step 12 read it, with $`a`$ formed again from this $`k`$; it refuses unless the digest is the kept gn |
| | content, $`\tilde{c}`$ | tested | the kept content, which masks, label or V1 read, and the hash in the pick that step 12 read; it refuses unless the digest is the gc_a that this $`k`$ names |
| | $`c`$ | formed again | SampleInBall on this hash; it refuses unless the $`c`$ that the product read equals it in each word |
| | response | formed again | all of step 12 on the tested values, with the set under gk: $`D^{-1}`$, product, masks, sum and packing; it refuses unless the bytes equal those that are to leave |
| reply | none | formed | no byte of the reply is stored or leaves before the verdicts of its step |
| a failure | none | formed | it spends the block, sends nothing and names nobody; no reply of the process leaves after it, and the host ends the process and loads again; a Score that stops on the size of $`\kappa c`$ counts as a failure |

The test at Answer stands after (V16), once step 12 has packed its bytes. In the other forms sid stands for the pool id, and step 12 runs from the forming of $`c`$ to the packed response. Score takes gc_a on the hash in its request before it forms $`c`$, and Prove compares this hash with Steer as specified. The joined form hashes the label of the masks before the tests of Answer, and again in the test. The forms on a lasting key take gv_1 and gv_2 as each view is formed, before a step reads it. The test refuses unless both digests are the kept ones, and it forms the label again from V2. It stands after the write of marks and writes no mark itself. The *name of the masks* is the content with $`a`$, the label, or V2.

**Premise F.** In the life of a process one fault strikes one value, by any function of the memory and of the adversary's view. The value is a *working value*, or only tests and digests read it. The working values are each value under gk after the load; $`\mathbf{y}_1`$ after g1; $`\mathbf{y}_2`$ after g2, the image, the event and the cells, up to the test on their draw; the kept content after the last gc_a of its block; $`\tilde{c}`$ and, in section 9, $`c`$ after their own gc_a; $`k`$ and the listed scores after gp; the label of the joined form once it is formed; each view after its gv_j; and each value that step 12 forms or copies, with the set of the pool as it reads it. A working copy that another step makes is no working value. The fault strikes no value while a test that reads it runs, nor from then to the reply of this step, but for $`\mathbf{y}_1`$ after the test on its draw. The value stays wrong until the next test that reads it has ended.

## 2. The theorems

**Theorem 1 (no fault).** With no wrong value the test passes. So each theorem on these forms, classical or quantum, holds unchanged for parties with and without it.<sup>proof</sup>

*Proof.* Each row computes one function twice on equal inputs. By (K3) no Score stops on $`\kappa c`$. No message reads a digest, and the labels are new, so a game may leave these calls out. A digest ends with its input, so a corruption that shows one shows the other. ∎

**Theorem 2 (wrong values).** Let Premise F hold, and let no two unequal inputs that steps and tests hash under one label of the test share their 64 bytes. (a) If a reply of Commit, Score, Prove or Answer leaves, this step read right values under gk. (b) If the reply of Commit leaves, each draw met the true event of step 6, and the step padded the cells of the nonces that it drew. (c) If the reply of Answer leaves, its bytes are those of step 12 on the nonce drawn for the attempt that Prove was asked for, the challenge of the hash under gc_a, the name of the masks as gc_a, Answer or gv_2 hashed it, and the share, scale, pair keys and set of the load. The kept $`k`$, listed scores and content, and the hash and in section 9 the $`c`$ of this attempt, were right whenever a step read them as working values.<sup>proof</sup>

*Proof.* If only tests and digests read the struck value, the steps ran on right values. Otherwise the kept digests are as they were formed, and the tests compute without error on what they read. A kept working value that is right at a test was right since the test before, or since it became a working value. (a) A wrong value under gk changes the input of gk. (b) A wrong nonce changes the input of g1 or g2. So the image that is formed again is the true one, and cells and event equal those of the step. (c) A wrong $`k`$ or score changes the input of gp, so $`a`$ is right, or it changes the input of gn. A wrong $`\mathbf{y}_1`$ changes the input of g1, and the nonce of another attempt comes with a digest on another number. A wrong content or hash, also the hash of another pick, changes the input of gc_a, and a wrong label or view meets its second forming or its digest. A wrong $`c`$ meets the comparison of words. With (a), all inputs of the second response are right, so its bytes are right, and they equal those that leave. ∎

A fault with unbounded work can find a second input for a kept digest. Let H be a random oracle and each fault a program whose calls count in $`Q_h`$ beside those of steps and tests, as in [Theorem 3 for Rime](rime-faults.md#2-the-theorems). Then two such inputs share a digest with chance under $`Q_h^22^{-513}`$ for classical queries. Beyond this the theorem bounds no advantage. Messages before the response and verdicts can show secrets under Premise F too (§4), so a party that meets a fault still counts as corrupt.

## 3. What each rule is for

[A play](../code/experiments/attacks-glaze/plays/answer_faults.rs) strikes one value at one honest signer, on a copy of [the crate](../code/glaze/core) at 8 of 8 and 5 of 7 and of [the crate on levers](../code/glaze/lasting-levers) at 5 of 5 on ML-DSA-87. Each attempt passes, by dealt coins or a wide window. The copy takes gk, without list and form, when the signer is made. It tests kept draws only. On the first crate it takes gc_a at the end of Score, and on levers gp once Prove has taken the block. With the test on, honest runs sign. The joined form, rows and samples have the same response and were not played, nor was a fault in $`k`$, in a view or in step 6.

**Table 2.** Each fault was refused under all rules. It worked with no test, as the crates are built, and with the rule of its row dropped. All other signers are corrupt, but in the row on 5 of 7.<sup>[measured](../code/experiments/attacks-glaze/variants/answer-faults.out)</sup>

| Rule dropped | Fault | What left with one release |
|-|-|-|
| gn_a; the response again | the kept nonce is wiped; the sum skips it | the share and a forgery, on both crates |
| $`c`$ again | bit 16 of one word of the kept $`c`$ flips after Prove; the statements read 8 bits of this word, and the product 64 | the share and a forgery at 8 of 8 |
| $`c`$ again; gc_a | $`c`$ after the checks, or on levers the kept hash during the write of marks, takes the value that Steer gives for another message | a signature on this message |
| gk | bit 6 of the scale flips at 8 of 8; bit 1 on levers | the share and a forgery; $`c\mathbf{s}_1`$ modulo 3 |
| gk | a bit of the share flips; the share is wiped | this bit; the nonce |
| gk; gk at Commit | one bit of $`\kappa^{-1}`$ is wrong from before Commit; during Commit alone | a response on a bent nonce, of which [16 show the line of the rest](../code/experiments/attacks-glaze/tests/loads.out) |
| gp | the own listed score changes after Prove | the response; no gain from it was played |
| the masks again; gc_a; gk | at 5 of 7 the sum skips the masks, or they take an old content, with no party corrupt; a pair key toward an honest signer is wiped | $`c`$ times the share modulo 6; for the old content $`c - c'`$ times it, beside the release on $`c'`$ under this content |
| the cells again; g1 and g2 on a draw | the image skips $`\mathbf{y}_2`$; $`\mathbf{y}_2`$ is wiped before the image | at 8 of 8 a signature, with noise of deviation 2,359 over $`c\mathbf{s}_2`$ in place of 7,144 |

## 4. Cost and limits

The test adds no bytes on the wire and no rounds. A draw on ML-DSA-65 hashes 45 kB more and repeats the multiplication by $`\mathbf{A}`$. The four steps each hash 55 kB and $`32N`$ bytes for the key. Answer also hashes 10 kB for the nonce, redraws 12.8 kB of masks for each other signer, and makes one more call to SampleInBall and one more product by $`c`$. On ML-DSA-87 the corresponding figures are 61, 72, 14 and 17.9 kB. Words are counted at their size in [the crate](../code/glaze/core/src/key.rs): 2,048 bytes for a polynomial of nonce, share, rest or $`\kappa`$, twice that for $`\kappa^{-1}`$ and $`\varphi`$, and 10 bytes for each value of a mask. A draw hashes both parts of the nonce twice, and share and rest have $`\ell + k`$ polynomials each. Each attempt keeps 128 bytes more, and each proved block 64 more, or 192 on a lasting key. The test on the key leaves the crates as they are: a host can read the key of its signer and withhold a reply. The other rows change the signers; the crates of the joined form and of the levers must also do without one of the two copies of $`k`$ that their Prove reads.

These faults remain.

- *Samplers and shell.* The direction, the indices, the shifts, the rotation, the radius inside its shell, $`\mathbf{n}_0`$, the centres and the rounding are produced before g1, and nothing tests the link from the latent to the nonce. When $`\mathbf{y}_1`$ was wiped before g1, an attacker got the share and a forgery from one release, with the whole test in place.<sup>[measured](../code/experiments/attacks-glaze/variants/answer-faults.out)</sup> Loading forms $`\kappa^{-1}`$ and $`\varphi`$ once, before gk.
- *Score.* Nothing tests the latent, the share of $`E`$, the dither, the challenges of other attempts, any $`c`$ that Score or a statement forms for itself, or the arithmetic of step 10 before the scores go out. Prove recomputes the score of its attempt in integers and refuses beyond the slack. Errors inside the slack get through.
- *The decision to release.* Tests (V1) to (V16), their verdicts and working copies, and whatever else they read: states of blocks, the approval, own score and link, set and place of the pool, roots, opened links, level and window, Check and marks. If a stored value is wrong, one of Answer's checks can name or mark an honest member before the test runs. Such a refusal is not a failure.
- *Values common to both computations.* The group (row, $`\mathbf{A}`$, tables), $`\mu`$, the opened sums, Steer, content and views before their digests, and the code. If a stored $`\mu`$ changes between Reveal and Steer, the resulting challenge is the one for a different message. Where the values are equal, a compiler can [merge two computations](../code/tools/machine-code.py).
- *Other messages.* Cells after their draw is tested, pads, pool rounds, scores, links, leaves, proofs, differences, messages of Check, and the bytes of a reply after the reply is tested. A wrong $`c`$, content, $`k`$, score or view prevents the response, but these messages may have gone out based on it, as may pool rounds on a wrong key. The engine, the keys that a session derives from pair keys, and [the lasting store](../specs/glaze-lasting.md#12-limits-costs-and-test-vectors) are out of scope.
- *Other faults.* A value that reverts before its test, a second fault (it can be consistent with the first the way a value is consistent with its digest), a skipped step or test, and a wrong index other than $`k`$.
- *Verdicts.* A refusal leaks whether the fault changed a value. After a bit of the share was cleared, 8 verdicts disclosed 8 bits.<sup>[measured](../code/experiments/attacks-glaze/variants/answer-faults.out)</sup> No step keeps a count of failures, and Premise F allows a fault in each new process, which lets the share be read with one session for each bit. A failure also puts an end to the pools of the process, and the new signer does not remember the last pool id.

The proofs are on paper. The test appears in no Lean file, and the refinement proofs cover the crates without it.
