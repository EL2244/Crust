# Test vectors for the hash definitions

Theorems about real hash calls name BLAKE3, BLAKE2b, Keccak and SHA-256. The last three come from [note 000014](../../../../000014-standards/), and a folder's definition merely puts its words or bytes into the form that the standard takes. Beside it is a form on machine words, proved equal, that compiled programs run. RFC 7693 lacks a personal string, so [Words/Blake2b.lean](../standards/Words/Blake2b.lean) adds it to the initial state. `blake2b_zero` shows the digest to be the RFC's when that string is all zeros. No standard of note 000014 defines BLAKE3, so its definitions are part of this note.

The tests compare the definitions of the table below with library code. For BLAKE3 they are the evidence that the definitions are the standard function; for the rest they check word and byte order, the personal strings and the text of note 000014. [OnBytes.lean](HashVectors/OnBytes.lean) reads each definition as a function from bytes to bytes, and puts the bare permutations in a sponge.

| Function | Definitions |
|-|-|
| BLAKE3, plain, keyed and for deriving keys | The ledger's hash, the digests of circuit files, the keyed hashes of proofs and headers, the hashes and domain keys of the leaf and cell relations, and the hashes of the hash-based signers in [recursive-ledger](../recursive-ledger/README.md); those of [the tower](../recursive-ledger/TowerProofs/), with the output blocks that its programs read; the keyed hash of [trie updates](../../systems/cell-design/CellSpec/UpdateRelation.lean) (random inputs; fixed vectors in its folder); those of [the validator's statement](../../systems/recursive-design-theorem/README.md); the compression in [the terminal verifier](../../short-proofs/recursive-backend-block-proof/); [the list of steps](../../systems/prime-lean-checks/LinkTest/Blake3Steps.lean) that the prime design's check is run with, [its signer's hash](../../systems/prime-lean-checks/LinkStatement/HashSignature.lean) and [the hash of its test runs](../../systems/prime-lean-checks/ExecutableRuns/Blake3.lean) |
| BLAKE2b with a personal string | The registry key, twice; the single blocks of the tower's block proof and of the terminal verifier |
| Keccak-f, as SHAKE128 and SHAKE256 | The tower's permutation; the validator's |
| SHAKE256, SHA3-256 (random inputs only) | The hash that derives the trapdoor's target; that of the word programs; that of the authority word; [the sponge](../../quantum-proofs/sponge-collapsing-bound/Fips202.lean) over the field of two elements |
| The last 12 rounds of Keccak-f, as TurboSHAKE | The epoch trees' hash; the child verifiers'; the validator's; [the logged validator's](../../systems/lean-validator-trust/). On random inputs, with fixed vectors in their own files: [the filing rules'](../../sets/pruned-epoch-nonspend/filing-rules/SpendWindowRules/TurboShake.lean) and [the ledger theorem's](../../systems/ledger-theorem-no-oracle/Concrete/TurboShake.lean) |
| SHA-256 | The transparent pool's; the form that the proofs on [the SLH-DSA circuit](../../systems/recursive-design-exchanged-parts/slh-dsa/) follow |

The designs call BLAKE3's compression directly, put labels in the upper bits of its counter and read all 64 bytes of output. Hence each compression is also tested on single calls, with any chaining value, counter and flags. The library reaches counters below $2^{58}$, with the flags of a keyed root block. Other calls are checked against a short compression in `cases.py`, itself checked against the library on the same key and block.

Circuit texts and verifier programs that write out the chaining of compressions themselves, for example [the child verifier](../recursive-ledger/LedgerRules/SpanChildVerifier.lean), are not in the table. Also left out are the identifiers of signature sets, [the wallet program's hash](../recursive-ledger/WalletProgram/StandardPrimitives.lean), which is compared with the ledger's beside its definition, and the copies of the header hash in [node programs](../../short-proofs/recursive-backend-block-proof/NodePrograms/ProgramSoundness.lean) and of the cell hashes in [keyed-data](../../systems/cell-design/keyed-data/). Their chaining has to be read.

[Ties.lean](HashVectors/Ties.lean) proves that on four words the hash of the authority word is that of the word programs, and that [the permutation over the field of two elements](../standards/Words/KeccakField.lean) is the one on lanes.

The two tests get their expected values from [cases.py](tools/cases.py), which computes them with Python's `hashlib`, `blake3` and `pycryptodome`, or with a compression it implements, as above.

- [Vectors.lean](HashVectors/Vectors.lean) has fixed vectors, which the kernel evaluates after rewriting a definition to its form on machine words. The messages follow the pattern of the vectors that BLAKE3's authors and RFC 9861 publish, with the key and context of the former where a definition takes them.
- [Compare.lean](HashVectors/Compare.lean) runs as compiled code on random inputs of many lengths. In [the output](tools/compare.out) every definition agrees on every input, and on none after one bit of the input is changed.

```sh
python3 shared/hash-vectors/tools/cases.py random | python3 build.py --exe shared/hash-vectors/HashVectors/Compare.lean
python3 shared/hash-vectors/tools/cases.py random wrong | python3 build.py --exe shared/hash-vectors/HashVectors/Compare.lean
```
