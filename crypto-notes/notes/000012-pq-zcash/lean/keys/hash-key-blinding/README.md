# Hash-based key blinding, linked to a hidden policy

Lean proofs for [the page on hash-based key blinding](../../../notes/keys/hash-key-blinding.md). A device's *key proof* opens a blinded hash key, and a host's *link proof* ties such keys to a hidden policy. Section 9 of the page says how these theorems relate to its own.

The files use shorter names than the page does.

| In Lean | On the page |
|-|-|
| row; L; V | key proof; link proof; spend proof |
| S side | a group's link proof and key proofs, with the SHA3 call for its message |
| `ask`, `tk`, `al` | the secret $a$, the public key $y$, the blinding word $\alpha$ |
| cell; place; form | group; seat; version of a transaction |
| shut; pressed | intact; approved |
| image; its test | circuit files; a mechanical check of them |
| leaf; top or seal; hidden child | wallet proof; block proof; history proof |

## The key proof

[`KeyProofInstance.lean`](WordProgramProof/KeyProofInstance.lean) states these theorems about the constraints in [`KeyProofProgram.lean`](WordProgramProof/KeyProofProgram.lean), which [`tools/program.py`](tools/program.py) copies from the files of the page's measurements. The last column lists the general form, stated for any constraints and sizes that pass the check `okZ` (`released` also fixes two sizes).

| Theorem | What it says | General form |
|-|-|-|
| `chain_ok`, `chain_faults` | The constraints and sizes pass `okZ`, evaluated in the kernel for the chain identifier of the test ledger. Six altered ones fail its parts. | |
| `key_ho`, `keyG_ok` | The sizes meet what hiding and completeness read, and the signer and the format meet the premises of `stepT` on the device's side. | `ho`, `sgnE_ok` |
| `key_safe` | As an interactive proof, the key proof is knowledge sound with error $2^{-132}$ per challenge, and its constraints imply the two compressions. | `row_safe`, `Prog.check_sound` |
| `key_hide` | For any witness that meets the constraints and any choice of challenges from the earlier messages, each view that passes the prover's test has the same probability under the prover and under a simulator, and one unopened column is uniform beside it. | `row_hide` |
| `key_stops` | On uniform challenges the prover's test fails with probability at most $64/2^{128}$. | `Fr.stops` |
| `key_released` | Unless the signer refuses, the compiled verifier accepts some proof on the calls of its run. | `released`, `row_complete` |
| `key_euf` | For uniform secrets and mask keys, with SHAKE128 a random function, and except with the stated probability, every statement with an accepted key proof has one that decodes to a witness, and never to the secret of an intact device that did not sign its message. | `row_euf`, where a circuit runs the verifier |
| `two_keys` | Two openings of one blinded key to different secrets give a collision of BLAKE3 on named inputs. | |
| `key_unl` | In the same model, key proofs with a fresh secret word in their masks cannot be told from those of a simulator that is given only the public words, up to the stated advantage. The request names the other two words of the mask calls, $o$ and $d$ (`keyU_mask`). | `row_unl` |

[`KeyProofRun.lean`](WordProgramProof/KeyProofRun.lean) is a test, not a proof. It runs the verifier of these theorems on the hash calls of real key proofs, which [`tools/calls.py`](tools/calls.py) generates with the page's reference prover, and its verdicts are in [`runs/KeyProofRun.out`](../../runs/KeyProofRun.out).

Where a round asks for $b$ zero bits, the signer tries $2^{b+7}$ nonces and then takes the last answer. An answer with $b$ zero bits stays the same at larger counts (`srch_more` in `WordProgramProof/StepBounds.lean`). With SHAKE128 a random function and $b\le 25$, a program of $Q$ calls asks the first point of a search that runs out with probability at most $Q/2^{184}$, even if it chooses the messages (`srch_rare` in `NonceSearch.lean`). In the game of `key_euf`, whose calls include the signer's, that is $Q/2^{180}$ over all rounds (`key_search`). `key_unl` holds for every function on the searched points, since signer and simulator run the same search.

## The link, and three levels

| Theorem | What it says |
|-|-|
| `stepT` | Except with the stated probability, spend, link and key proofs all decode from one random function while devices sign, and no key proof decodes to the secret of an intact device that did not sign its message. |
| `link_sound`, `link_fills` | The link's circuit is sound and complete for its relation. |
| `eu_full` | In the page's format, where the link does not read the transaction id, a witness of the link serves every id, so it can be made first. `Blake3Sha3Tests.lean` evaluates an honest range of a 2-of-3 account on real hashes, and a list of thefts that each break a named check. |
| `setR_T` | Given the check `setR`, the calls that compute the three format constants lie off the slice, the inputs of Keccak-f that the model makes random, as `stepT` asks. |
| `AccF.pays_end` | If the node also runs the transparent pool's checks, identifiers are not reused, up to a collision or a preimage of zero in SHA-256. |
| `cv_hash`, `main_E` | Counterparts of Lemma 2 and Theorem 4, in Lean's own model of the ledger. `main_E` takes the witnesses of every group as given, assumes that transparent identifiers are not reused and that each run of an honest device passed the device's checks, and holds up to a collision or a preimage of zero. |
| `FinE`, `imageE_end`, `imageE_theft` | Extraction at each of three levels and for the history proof, and the passage from a block's bytes to supply integrity and spend authority. That passage holds if all extractions succeed, up to a collision or a preimage of zero, and if transparent identifiers are not reused. For spend authority it also needs that each run of an honest device passed the device's checks. |

Among the hypotheses of the circuit theorems is a mechanical check of those circuits. In the end theorems, that hypothesis is `imageE`. [The page's code](../../../code/keys/hash-key-blinding/circuits/) derives the circuit files and runs the checks `imageE`, `imageS`, `imageW` and `okPF` on them as compiled code. Each level gets a separate bound, in which one primitive is ideal, and only the page's heuristics join the levels. Calls in the games with signers are classical and forward. One step of `imageE_end` is bounded against quantum queries too. The model does not include key derivation or running time.

## Two levels

The folder `two-level` puts wallet proofs directly under one block proof. It uses the variant of Section 5, with a binding key and a link that is stated on both ends of the chain.

| Theorem | What it says |
|-|-|
| `imageS_end`, `imageS_theft` | The end theorems for two levels. |
| `imageW_end`, `imageW_theft` | The same variant under three levels. |
| `whole_L` | Supply integrity without reading any key proof, given witnesses, up to a collision or a preimage of zero, and if transparent identifiers are not reused. |
| `whole_K`, `link_sound_bind` | What the binding key guarantees if it is not forged, and the soundness of the link's circuit with it. |
| `OkS.hid` | The link meets the premises of the hiding theorems for a wallet proof. |
| `hideZ` | As an interactive proof, the block proof is perfectly zero-knowledge up to the first opened columns, if a stopped attempt shows nothing. `released` and `complete` of [the masked seal](../../recursion/masked-wallet-aggregation/) apply to the same statement. |
| `okPF_end`, `stepTP` | Single steps for the variant of Section 8 with no link, where the key proofs chain to the group word. |

As elsewhere, the mechanical checks are taken as hypotheses, and the levels are bounded separately. The games with signers are in the classical random-function model, and the host's prover, not a device's code, is the signer.
