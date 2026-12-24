# Further tests of the lattice-node prototype

`bash tests.sh` builds these tests against the sources in [`../node`](../node/), runs them and writes the `.out` files. It takes a directory and the names of tests. `mldsa_interop` needs OpenSSL 3.5 or later, and `fuzz_seeds` starts 16 processes at once. Byte counts, restarts and the counts of `shared_tape` move with the build. The appendices are those of [the lattice-node design](../../../../notes/systems/lattice-node-design.md).

| Test | What it does | Appendix |
|-|-|-|
| `final_attacks` | Makes final proofs of honest releases, and of changed bytes, false statements, proofs that $\mathrm{Dec}$ refuses and provers who deviate in one message | A, B |
| `large_word` | Plants a key under which a chunk's commitment has a word near $p$, and names the chunk by each reading of the word | A |
| `simulator` | Forges releases under a key with planted short kernel vectors, as in Lemma Sim, and compares them with real ones | B |
| `steering` | Shapes inputs to make the blinding step refuse, without and with column pads | C |
| `pad_leaks` | Releases a step that reads a programmed set at a private point: with no pads, with pads after a failure, and with pads from the first try. [`../times`](../times/) has the times of the last two | C |
| `cap_attack` | Proves a step under challenges above the cap, with and without the check of the cap | C |
| `rank_tag` | Starts a stamp at a rank of its maker's choice in the ranked profile, and follows the rank through three releases | C |
| `signature_lemmas` | Checks Lemmas XR and UH on every value, and Lemma UC on every support of up to 20 positions | D |
| `signature_attacks` | Forces false statements through the step Sig, and proves each again with the violated checks deleted | D |
| `signer_builds` | Signs with five builds of the device's signer (`signer_build.cpp`), three of them faulty, with and without the firmware digest in the mask seed | D |
| `shared_tape` | Counts the words that two releases on one tape share, with and without the rule's witness in the seed | D |
| `mldsa_interop` | Compares keys and signatures with OpenSSL's ML-DSA-87, and proves OpenSSL's signatures in the steps Kec and Alg | D |
| `keccak_attacks` | Forces false statements through the steps Kec, Alg and the signer join | D |
| `sync_attacks` | Searches for a false witness against each check of the steps of residue evidence, and treats it as `signature_attacks` does | E |
| `file_attacks` | Spoils an evidence file in 35 ways and runs mode W's test on it | E, F |
| `refusals_nplus` | Counts refusals of honest releases in profile N+ | E |
| `attest` | Proves and checks the two attestations, forces three false ones, and forges one for a verifier that omits the fee root | F |
| `fuzz_seeds` | Runs the fuzzer of malicious disks and networks on 16 seeds, and counts the named retries that pay twice | F |
| `fuzz_deletions` | Runs the fuzzer of malicious hosts with each rule of the device deleted, numbered as in `../node/device.h`; `fuzz_deletions_kept.txt` has reasons for the deletions that it misses | F |
| `retry_pad` | Pays one debt twice from different notes under one pad | F |
| `deadline_range` | Mines two attempts under one pad and one deadline 4,097 blocks apart, with the wide and the narrow range of deadlines | F |
| `kernel_checks` | Compares the field with GMP and the kernels with plain loops, with and without IFMA | G |
| `sampler_checks` | Compares the samplers with their exact laws, runs the rejection step at its largest offset, and compares the filters, Adm and the joint test with explicit matrices | C, G |
| `release_counts` | Counts attempts, restarts, bytes and randomness over 3,600 honest releases, and measures the room under Adm and the joint test, with and without the challenge cap. It counts draws by wrapping OpenSSL's `EVP_EncryptUpdate` at link time | C, F, G |
| `slim_attacks` | Alters the bytes of a slim form, and slims under another nonce and over a child that is no release | G |
| `fold_forgeries` | Runs a deviating prover against 43 of the 45 checks that all rules share, with the check deleted and present, and puts the result in a final proof | G |
| `witness_leak` | Reads a secret of the rule from a proof in mode P with no children and no pads, and tries the same on its release | G |
| `shape` | Tests the hypotheses of clause B on both provers: true claims with each challenge set to 0, 1 and −1, clauses (t1) to (t5), and the ranks of the maps from the 146 masking values | G |
| `links` | Tries to link releases to one of two inputs, with all masks on and with each of eleven off, and tests the rejection step alone | G |
| `second_fold` | Makes and checks releases with the second fold of [the hiding lattice release](../../../../notes/zero-knowledge/hiding-lattice-release.md), Section F (`second_fold.h`), changes them, and forges one when the test of the high halves is off. [`../times`](../times/) has its times beside those of a plain release | |

In the attack programs and `attest`, a number after "without" is the position of a check in the step's source, in the order of evaluation. A forced proof of a false statement should be rejected, and accepted once its checks are gone. A verdict other than "accepted" names the check that refused. Check 19 is FIN2; "cells" is the last check in the final proof's sumcheck over the committed entries, where most false claims end up.

`kernel_checks` and `sampler_checks` end by running `planted_faults.py`, which first requires a run with no change to pass, then makes each change of `planted_faults.tsv` in a copy of the sources and expects the test to fail.

`fold_forgeries` runs each forgery where it applies: at the top or as child 0, as child 1, and in mode A under a release. It uses the prover of `forger.h`, which under `-DHOOKS` can alter what it has computed, and it registers the six rules of `test_rules.h` next to the design's. The same prover first releases a proof in mode P, because a final proof accepts only a release. Two forgeries, those against the test that $\mathrm{mb}$ is a bit and against the rule that the child of a release is not in mode B, are partial and are not put in a final proof. Since they change $\mathrm{mb}$ in a finished child and waive that child's FIN2, they show only that the tables hold the check. Two of the 45 checks have no forgery, the test that a flag is a bit and the row mask. Nor have two parts of other checks, the test that a release has a child and the shortness test in its form for mode B.

Five of the exact tests in `links` replay mode A on a candidate input, under the pads of the real run. The other six receive the inner proof and check whether it predicts an item of the release. The two statistical tests are weak, since the offset that rejection removes is around 13, against a standard deviation of thousands. So the rejection step is tested apart, on a magnified offset. `shape` hands given challenges to the verifier through the shifts. These programs, built with `-DHOOKS`, read and change the prover's state at the places that `../node/circuit.h` lists.

`sync_attacks` starts from the checks that a step has, so it cannot see one that is missing. Its lines "allowed" list the edits that pass and change the output. They are the freedoms that Appendix E gives a step.

With ideal objects an attacker can forge the tree of an evidence file, so the second half of `file_attacks.out` shows what the file's own tests catch. They accept a value moved to another bucket, which only the builder's proof refuses.
