# glaze-proof

This crate provides the prover and verifier for the argument in step 8 of [the Glaze protocol](../../../proofs/glaze.md#protocol). For the attempt that is to be released, each signer proves that the link values it sent derive from what it committed to before the toss. It further proves that the score it sent follows, up to a slack, from that same commitment at a hidden radius. [The page on Glaze](../../../ideas/test-hidden/glaze.md) describes the design. [Section 10 of the specification](../../../specs/glaze.md#10-the-argument) draws its parameters and formats from this crate.

## Statement and construction

The statement asserts that the party's opened leaf and its block's commitment contain a direction, two indices, shares and a key part such that:

- they yield the link values that the party sent;
- at a hidden radius in the named shell, they yield the score it sent, up to a slack.

For the argument we use SmallWood [Feneuil and Rivain, ePrint 2025/1085], working over the 44-bit field of the scores. There is one commitment per block, made before the toss. Every proof is run against it.

The block's commitment is made before the toss, along with its degree test. It contains one polynomial per witness row, plus the IOP's masking polynomials. The leaf's rows, and the rows that will be chosen after the toss, hold random masks there. The key's rows hold kappa and its digits.

Once the toss is done, a proof sends every entry chosen after the toss with its mask subtracted, then runs the IOP against the block's commitment.

## Assumptions

We model the hash functions (cSHAKE256) as random oracles and assume a classical prover. Soundness comes to 192 or 228 bits per hash call. Every bound is computed in `params.rs` from Theorems 1, 3 and 7 and Appendix B (grinding) of SmallWood's first version, published as part of CAPSS [Feneuil and Rivain, ePrint 2025/061 as posted in January 2025; the text now at that number only recalls it]. The crate is faithful to that version except that its global constraints can also include products of two entries, as permitted by section 5.1 of ePrint 2025/1085. For the opened positions, `params.rs` adds one point to Theorem 3's count as extra margin. Table 6 of [the proof](../../../proofs/glaze.md) uses the count exactly as the theorem gives it.

Callers are responsible for the following:

- Both a block's commitment and an attempt's leaf were fixed before the toss. `verify` does not check them against the pool's root, so the caller has to.
- The parameters are `Params::level192` or `Params::level228`. The calls that commit, form a leaf, prove or verify refuse any others, but `leaf_digest` reads the length of a digest from them with no test.
- Distinct blocks have distinct contexts (pool, party and block).
- Each block opens no more than one leaf, to no more than one proof.
- The block's seed is kept secret and used only once.
- Every leaf's salt is fresh, at least lambda bits long, and kept secret until its leaf is opened.
- A proof's seed is not derived from the witness. It may be made public, as its only role is to set where the proof of work begins, and the proof shows this.
- kappa does not change between the block's attempts.
- The rotation's entries each lie within 1.22 of an orthogonal matrix at scale 2^14, which puts its operator norm below 1.02 * 2^14. As a result, no sum in constraints 1 to 6 of the relation wraps around. Constraints 7 and 8 are to be read modulo P.

## Running

To run a demonstration, the tests, the benchmark of rows, and the mutation script without the test vectors:

    cargo run --release -p glaze-proof --example demo
    cargo test -p glaze-proof
    cargo bench -p glaze-proof --bench rows
    python3 tools/test-mutants.py glaze/proof --skip vectors

## Correspondence with the protocol

| Step of the protocol | Item |
|-|-|
| 2, the block and its commitment | `block_commit`, `pcs::commit` |
| 2, the leaf of an attempt | `leaf`, `leaf_digest` |
| 8, the relation in integers modulo P | `relation::system`, `relation::witness` |
| 8, the argument | `prove`, `verify`, `lppc`, `pcs`; the format in `proof::encode` and `vectors/` |
| parameters and soundness | `params::Params`, `params::soundness` |

## Formal verification

The verifier and the prover are translated into Lean; the refinement proofs are under lean/ties/Refine/GlazeProof. The theorems are listed in this table.

| Rust | Theorem | What it says |
|-|-|-|
| `verify` and all below it, `leaf_digest`, nine calls of `field` | refines | At both levels, with 64-bit words, proofs below 2^32 bytes, strings below 2^30 entries and elements as the crate makes them, `verify` never panics and gives the verdict and the kind of refusal of a Lean text of the verifier at cSHAKE256. It runs without end exactly where a challenge drawn by rejection does not exist, and it refuses all other parameters. |
| the constraints of `relation::system` | sound | For a well-formed statement under the bound on the rotation, a witness holds integers in their ranges, with no wrap up to the cut of the inner product, and true links. Under premises on the scale, B and the shells, which ownParts and listedParts in lean/ties/Refine/Glaze prove for the rows of glaze, its score modulo P lies within 0.0037 nat of the score that some radius in the named shell gives, for the rounded rotation. The relations of the IOP on the columns give the combined constraints, which at most one in P challenges meets for a false witness and a fixed sum of the mask of Q2. |
| `verify` against the model of the argument in Glaze's game | bridged | At 192 bits and at statements of the model's form, the constraints are the model's, and, under the premises of refines, the model's check passes wherever `verify` accepts, on the table that cSHAKE256 gives. The bound of Lemma P does not carry over, since that table does not have the laws of the model's oracles. |
| `block_commit`, `leaf`, `prove` and all below them | Laws.prover, in lean/ties/Refine/Glaze | At all parameters, on names of blocks of 36 bytes (for `prove`, strings below 2^30 entries) and elements as the crate makes them, these calls never panic. A leaf has 1,035 values and is given only for a direction within four digits, and a proof has under 2^24 bytes. It is left open where a call ends. |

The theorems do not state that a proof accepted by this code has a witness. Lemma P proves that, but for the model of the argument only (lean/Glaze/Game). In that model the proof of work makes at most 2^20 tries, and a prover whose tries all fail sends a proof that shows no position ([bounds](../../../lean/BOUNDS.md#s5)). Outside the theorems lie:

- the values that the prover gives, hence completeness and zero knowledge, and its calls with a kept top of the tree;
- the choice of parameters by floating-point arithmetic, which `tests/argument.rs` holds fixed;
- timing;
- wiping.

The script lean/ties/test/glaze-proof-run.sh plays the translated verifier and prover on records of the crate at both levels.

Every change that `mutants.tsv` or, for the prover, `mutants-prover.tsv` marks kill breaks a Lean proof; the harmless ones break none.

### Mutation tests

`tests/mutants.tsv` lists mutations, applied separately, that remove or alter the parts named by the tests below. If the test vectors are skipped, no row escapes the tests. Each row records a test, or a file of tests, that was observed to fail; the script counts a failure in any test as a catch. Five steps repeat the work of another step: hashing the block's context, commitment, root or degree test into the transcript, and the context into the degree test's challenge. Their rows fail where a test forms the same hash.

`tests/alone.rs` and `tests/slack.rs` test the relation. For each of the relation's 24 kinds of constraint, a cheating witness that violates only that kind is rejected, paired with a twin that passes. The tests assert how many constraints each kind has, and that each constraint of a kind has an entry that no other constraint of that kind tests. Each of the 14 one-constraint kinds reads all its entries (`tests/alone.rs`). In 23 of the kinds, the cheat claims something for which the honest prover has no witness. The two ranges of the pad imply the range of varsigma, so the cheat for it changes only its digits. `tests/slack.rs` tests the slack at both ends.

`tests/argument.rs` checks the order of the argument. It rejects a prover that:

- commits to its block, or runs its degree test, late;
- inserts a second mask into the block's tree;
- skips the proof of work;
- picks the score and links, the leaf, the later entries, Q or the evaluations after the challenges that test them.

A change in any value of the statement other than the block's name and commitment is seen to move the challenges. The transcript reads these two as well, but `verify` tests them first, at the block's digest. A flipped bit in each part of a proof gets it rejected.

The tests for binding are in `tests/binding.rs`. Each parallel constraint and each repetition receives a challenge of its own. The hash of a leaf in the block's tree includes its position, all its values and its salt. A root opens to one value only, and nodes and digests are hashed and compared in full. A proof is rejected if it contains:

- an extra node;
- a proof of work that falls one bit short.

No bit of a position goes unused, and evaluation points and positions are distinct.

The mask and parameter tests in `tests/argument.rs` and `tests/binding.rs` check that no mask, random value or salt is zero or repeated, that each row and each masking polynomial of the IOP has full degree at both security levels, that a block's values and salts come from the block's own random coins, and that the parameters are those of Table 6.

`tests/rank.rs` checks on small shapes that what a batch sends for polynomials vanishing at the evaluation points lies in the span of what its random coins alone produce.

## Limitations

### Zero knowledge

Zero knowledge hinges on Lemma P (c) of [the proof](../../../proofs/glaze.md#single-use-the-proofs-and-the-log). The tests show no more than that the masks are present. For each interactive part, honest-verifier zero knowledge follows from Theorems 2, 4, 6 and 8 in the first version of SmallWood. The standalone paper reports a proof of zero knowledge for the complete argument. Our departures from the first version are handled by Lemma P (c):

- a commitment that precedes the statement;
- entries sent with a mask subtracted;
- global constraints that contain products.

### Wiping

Wiping is best effort. At the 192-bit level, a heap block that the prover has freed contains none of these, excepting values the proof sends:

- a mask or random value;
- a polynomial;
- a table entry;
- a salt;
- a tree node;
- the challenge for the degree test;
- a row of the witness;
- a sum from the IOP.

`tests/wipe.rs` tests this, including after rejections. Six functions in `proof` handle secrets, and each overwrites 32 kB of stack as it returns (`tests/stack.rs`). Their tasks are committing to a block, forming or hashing a leaf, and proving. Functions in `pcs`, `relation` and `lppc` leave that overwrite to the code that calls them. `tests/mutants.tsv` deletes these wipes individually, and where a type enforces the wipe it frees a copy instead. Two wipes inside `lppc::prove`, of the remainder of a division and of a copy of Q2, have no row: for a true witness they hold zeros and public values. Values that a proof sends, and values derived from them, are left in freed blocks. The caller receives a leaf and a cap and is responsible for wiping both.

### Constant time

In the prover, `bash ct.sh glaze-proof` reports no branch, index or division that depends on a secret. The result holds for both security levels and for both x86-64 and x86-64-v3. Among the calls checked is a rejected one for each kind of rejection that reads a secret. These are public as far as the check is concerned:

- everything a proof sends;
- the outcomes of its range tests;
- whether its check on leaf, commitment and links passes;
- how many tries its draws need;
- where the proof of work starts.

The build for the check enables the feature lab, which brings in cheating provers and the honest calls at other parameters, and changes no step of an honest call.

### Cost

A block commitment evaluates all rows on the coset, about 7 MB of values at 2^13 points. Proving evaluates them a second time. Keeping the top of the block's tree lets a party prove in less than half the time. That top occupies 12 kB at 192 bits and 16 kB at 228 (`block_commit_with_cap`, `prove_with_cap`). glaze does not hold on to it.

At 192 bits, proofs measure around 50 kB. The size formula in the first version of SmallWood (section 3.4) predicts roughly 46 kB. Another 3.7 kB comes from the masked entries chosen after the toss. At 44 bits per element a leaf needs 5.7 kB. glaze sends it in 6.2 kB, and two paths of the pool's tree go with it.

## See also

- [Measured rows](../../../benchmarks/designs/glaze.md)
- Translations of [the verifier](../../../lean/ties/Rust/GlazeProof) and [the prover](../../../lean/ties/Rust/GlazeProver)
- [Refinement proofs](../../../lean/ties/Refine/GlazeProof)
