# The logged design's block proof

This is the prover and verifier of the block proof in [the logged design](../../../../../notes/systems/logged-design.md), as Section S4 of [the soundness supplement](../../../../../notes/systems/logged-ledger-theorems-soundness.md) describes it. The code calls it a *seal*. For the first stage, its bytes and circuit files are those that [the validator in Lean](../../../../../lean/systems/lean-validator-trust) reads, and comments name the Lean file that each part follows. The second stage adds heads and tops.

`../build.sh` builds `libseal.so`, and the chain uses it when `REAL` holds the letter `s`. It needs g++ and AVX-512 with GFNI, VBMI and VPCLMULQDQ, or AVX2 under `AVX2=1`. With clang 18 it also needs `-fno-integrated-as`. A block proof hides nothing, so the prover takes no randomness and is not constant-time.

| Files | What they hold |
| --- | --- |
| `field.h`, `constants.h`, `oracle.h`, `shapes.h` | The field, the oracle $G'$ with the transcript, and the 105 shapes. `make_constants.py` writes `constants.h` from the Lean constants and `shared/logged-design/seal_shapes.txt` |
| `program.h`, `circuit.h` | An item type as data (calls, wires, constraints), and the choice and test of pivots |
| `files.h` | A branch's circuit files, their digests, and step 0 |
| `front.h`, `front_prove.h` | Steps 1 to 3: weights, products, the sum over sites |
| `back.cpp`, `stages*.h`, `levels_*.h`, `code.h` | Steps 4 and 5: the permutation's stages, the switch and the tower |
| `group.h`, `approval.h`, `full_item.h` and the files that they include | Full items: constraints, Derive, public words and calls. `full_fold.h` sums the words of a stacked class without forming them |
| `head.h`, `top.h`, `gates.h` | Heads and tops |
| `reader.h` | The reader of Theorem S4.3, for shapes of one level |
| `api.h`, `library.cpp`, `seal.h` | The C interface, and how the parts meet |

In the code a constraint is a *row*, the pivots of a type are its *cover*, challenges are *coins*, and a *late* word is one that depends on the challenges of step 1.

## Circuit files

`../seal_files.py` writes the files of a branch to `build/files/`. They depend on $\mathsf{pid}$, the stage and the capacities, and the branch record holds their digest `f0`.

- `fullS` and `pairS` are the programs for a group of the capacity numbered S, alone and with its approval proof. `headS-J` are the 16 heads, with $J=8p+(g\bmod 8)$. `topS-J` are the tops of four slots ($J<4$) and of one, for climbs of 0, 2, 4 and 8 steps.
- `tabs` holds the group proofs' tables, the approval proof's table and the covers. `entries` holds the shapes, `hm` the matrix, and `hashed` the digests that the first stage hashes but does not read. The digest of `approval`, an empty file, fills the place kept for a program of the approval proof alone.

A list is sorted by class number, which is 64 times the capacity's number plus 0 for a pair, 1 for a group alone, $2+J$ for a head and $18+J$ for a top. It has one table of subroots for each digest `nr`, which capacities share. In the second stage `f0` also covers the tops' programs, and the digest from which proofs start also covers the names of the merge types. On loading, the library requires the programs, the approval proof's table and the matrix to be those that its code builds from the group proofs' tables, which it takes on `f0` alone. It tests each cover when it first uses it: operands come before their uses, depths are at most 4, and the cover leaves weight on views and words only.

At capacity 256 a pair has 1,819 calls in the first stage and 1,769 in the second. Its products have depth 3, with 1,861, 1,600 and 2 pivots when thin, and 65,536 places, 1,600 and 100 when stacked. A top has 2,048, 1,920 and 3.

## Tests

Run them after `../build.sh`. Each `.out` file is the output of the script of that name. Device keys and the tests' random choices come from fixed seeds.

- `test.sh` runs steps 1 to 3 on random programs, where prover and verifier must reach the same claim unless a call is altered. It alters each number of a program's covers, and a cover that loads must still tell true claims from false ones. It breaks the rules for circuit files, statements, challenges and lists one at a time (`test_lists.cpp`). It then proves 19 lists of real payments, of every sort and across two capacities. All verify. No flipped bit, cut, other list or non-null pay field is accepted, and a proof forced on a false body, approval proof, head or top is refused.
- `test_back.sh` runs steps 4 and 5 on random calls, on shapes of one to three levels. It refuses flipped bits, other framings, and a prover that cheats in one place (`cheats.h`): a false claim, a changed message, the columns of another table, a folded row that still meets its claim, a nonce that does not grind or comes too late. It also tests that all 105 shapes give each byte of a state its own place, and that the reader recovers the calls from as many columns as the agreement.
- `test_items.sh` tests that the rows of a full item vanish exactly when Check and Tie pass, at four capacities and on the groups of the scripted suites.
- `test_rows.sh` forges items under fixed challenges, at capacity 64. Each of a pair's 15,631 constraints (15,545 in the second stage) is the only one to refuse some forgery. It alters one bit in every 16 of the calls' inputs, and a bit that none refuses is a bit of the body or of an absent group's sibling.
- `test_tops.sh` does what `test_items.sh` does for heads and tops, against Open and the merge proof's Check, at capacities 256 and 512. Given the body, the rows fix every bit of the calls' inputs, one call after another. A merge prover that lies (`node/lying.cpp`) makes tops whose digests fit and which fail one test of Check: that row fails alone, and a forced block proof is refused. The verifier sums a top's last row by blocks, and the test compares this with the plain sum. Heads are taken unpacked, so the siblings of absent groups and the second descriptor of a lone group, which a head as sent does not carry, are free.
- `python3 mutants.py` switches off the verifier's tests one at a time, and lists those that no case needs. Of 187, cases need 113. `mutants_kept.txt` says why each of the other 74 stays: most are bounds on circuit files, tests on the prover's side, or events too rare to bring about.

`../run.sh sizes` measures lengths over the shapes, and `../run.sh times` the bytes and times of whole blocks.
