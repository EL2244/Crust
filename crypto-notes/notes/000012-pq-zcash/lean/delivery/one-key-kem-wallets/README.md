# The one-key memo and its shared trial

Lean for [Three wallets that issue fresh addresses without a counter](../../../notes/delivery/one-key-kem-wallets.md). A wallet with several accounts runs a cheap first stage on each memo entry for every account, selects one account, and re-encrypts only for that one. These files compare that *shared trial* with a full trial for every account. Names in the source call it the fast scan.

| File in `SharedTrial/` | Theorem | What it says |
| --- | --- | --- |
| `FastScan.lean` | `scanF_eq` | Lemma 1(a), for one bundle. With any selector, the shared trial finds nothing that full trials would not. If the selector picks a passing account whenever there is one, it finds everything, unless an entry is valid for the account and a second key also passes (`Twin`). |
| | `pre_free` | The first stage uses neither address derivation nor encryption. |
| `TwinMasks.lean` | `PD.twin_masks` | In `Twin`, for fewer than $2^{12}$ actions, the two keys' masks for the position agree in their top 116 bits. Each mask is written out as a hash of the decoded seed and index, the address word and the ciphertext. |
| | `PS.twin_masks` | The same for the eight-key memo, where the masks agree in 124 bits, as in Theorem 1(c) of [trial decapsulation](../../../notes/delivery/trial-decapsulation.md). |
| `HashScan.lean` | `foundHOneKey_eq` | The same comparison for a whole chain, selecting the first key that passes. The chain may also carry eight-key memos, for which the key computed before re-encryption is assumed to be the decapsulated one on valid ciphertexts. |
| `FullTrial.lean` | `gated_eq` | Finishing the trial for every account that passes gives exactly the results of full trials. |
| `StaticMemoLengths.lean` | `wideOneKey` | The one-key memo (`vsDv`, memo version 3) has the eight-key memo's lengths: entries of 57 words, and keys and ciphertexts of 49. |
| | `ends_oneKey` | The wallet program meets six of [the specification's wallet games](../../../notes/systems/recursive-design-specification.md#wallet-games), LOSS, SHOW, KEYS, CONSENT, ONCE and TOLD, on this memo, given that the KEM derives keys of 48 words (49 with the address word). |
| | `games_oneKey` | At the specified history settings, the net of these games also meets the specification's conditions on a setup (`Setup.Ok`, `Setup.Real`). |
| | `run_oneKey` | The premises hold on the row of the scanning wallet, for BLAKE3 and a stand-in for the KEM under which no decryption fails. |
| `ToyDemo.lean` | `fast_ok` | On a toy KEM with three accounts, the shared trial finds a payment, and a selector that picks the wrong account loses it. |
| | `no_twinD` | `Twin` is false on that chain. |

The memo itself is defined in [DiversifiedKemMemo.lean](../../shared/recursive-ledger/LedgerRules/DiversifiedKemMemo.lean). The theorems on funds, `whole_paid`, `press_live` and `whole_seed`, are in [DefaultMemoEnds.lean](../../shared/recursive-ledger/LedgerRules/DefaultMemoEnds.lean), and cover both kinds of memo under full trials.

The KEM is left abstract. The wallet games take it and the hashes of headers and of the host as parameters, while the hashes of the two pools are the real ones. The games treat proofs and signatures as ideal, and hold unless a listed set of calls contains a *clash*, for instance a hash collision or a failed decryption. That list has been computed on [plays](../../../code/systems/recursive-design-specification/wallet-games/) with the eight-key memo only. The model has no probabilities or timing, so the bound on `Twin` is proved on the page. `gated_eq` skips the accounts that do not pass, which constant-time code must not do.
