# Code for four wallet options

These programs go with [Four options for stateful wallets](../../../notes/wallets/wallet-options.md). Run a script in its own folder with `python3 NAME.py`. Its output is saved as `NAME.out`.

Outside `cut-kem`, the models have ideal signatures, proofs and proof of work, so they test rules and say nothing of security levels. Most run once with all the rules (`none`), and then once for each *variant*, which deletes or changes a rule to show what it is for.

## cut-kem (Section 1)

- `reference.py` implements the cut KEM and masked openings. It checks sizes, noise and the decoder's bound, and that tampered openings are rejected. It has no bundles or address strings, so the note commitment stands for the descriptor, and the fingerprint for the string.
- `lift_noise.py` checks two steps of Lemma 1.1: that the errors of rounding and decompression are jointly uniform, and that the noise has the predicted variance.
- `failure_bound.c` computes the bounds of Lemma 1.1 in floating point, and those for three shorter ciphertexts. It takes a few core-minutes.
- `shared_trial.c` tries a ciphertext under 8 or 64 keys with one re-encryption, with ML-KEM's rounding and with ours. The fastest of 300 timings goes to `shared_trial_times.out`, under the name of the processor. Its 16-bit tag can select a wrong key, so a few records are missed at 64 keys. The signed Montgomery reduction is [Seiler](https://eprint.iacr.org/2018/039)'s. Barrett reduction uses the multiplier closest to $2^{26}/q$, as CRYSTALS-Kyber does.
- `bound_terms.py` values the factor that Theorem 1.3 loses, the search for a seed, and the term for delivery in Theorem 2.4.

The first two Python scripts need numpy. `sh build.sh` builds and runs the two C programs, which need AVX2 and OpenMP. This KEM code has its own byte layout and is not constant time.

## shared-accounts (Section 2)

- `setup_sittings.py` searches over what malicious hosts can do in two attempts to join, with three to five members.
- `setup_calls.py` models the device's calls more closely, with the stored bytes $X$ kept distinct from the roster $R$.
- `double_payment.py` checks Proposition 2.3 on small accounts, for every set of corrupt members.
- `posted_approvals.py` runs posted approvals, and the reduction of Theorem 2.4, against 14 attacks. Thirteen are refused. The other plants a forged signature, which the reduction finds. The model has one branch and one type of payment.
- `seat_prices.py` computes the upload of a flat payment with posted approvals, and with one to four signatures in every proof.

The two setup searches report `theft`, `policy` (the account has the wrong threshold or members), and `strand` or `burn` ($t$ honest members cannot spend). With all the rules they find none of these. They do not model transparent inputs, or addresses issued by a host.

| Variant of the setup | What changes |
| --- | --- |
| `tag_first`, `cmp_once` | The join tag is stored without a comparison, or on the strength of an earlier one |
| `image` | A device displays the check word of a roster that lacks its own entry |
| `no_store`, `store_after` | The roster is never stored, or stored only after "equal" |
| `overwrite`, `write_once`, `drop_on_no` | The store keeps only the last roster, keeps only the first, or drops one after "no" |
| `sign_tag`, `sign_tau` | Sign also requires the join tag, in `setup_sittings.py` and in `setup_calls.py` |
| `show_no_tag`, `show_free` | Show does not require it, in the same two scripts |
| `no_X`, `word_no_part`, `word_short` | The check word omits $X$, the members' parts, or the entries altogether |
| `user_skip_t`, `user_skip_n` | The user does not check $t$, or $n$ |
| `no_cap` | The device accepts a threshold that the ledger does not admit |
| `no_t_test`, `nodistinct` | The device does not check the range of $t$, or that keys are distinct. Neither causes a loss alone |

Eight variants of `posted_approvals.py` allow a theft, two (`no_w3` and `no_ptr`) hide a planted forgery from the reduction, and the last freezes an approved payment.

| Variant of posted approvals | What changes |
| --- | --- |
| `po_no_t` | The account's key digest omits the threshold |
| `no_neq`, `no_rise` | The signer's seat, or another seat, can count twice |
| `ap_free_kd` | A carrier's leaf may name a key digest other than its signer's |
| `ap_no_kd`, `ap_no_m` | The leaf omits the key digest, or the txid |
| `ap_tag` | The leaf is hashed in the domain of notes |
| `dev_blind` | The device makes a leaf without showing the shared payment |
| `no_w3` | The carrier's extra port is not checked |
| `no_ptr` | The proof does not check that the shared payment encrypts its pointers to the carriers |
| `ka_free` | The device draws $ka$ at random, so the host cannot find the carrier |

## either-order (Section 3)

In this code a *row* is an outer signature, a *press* is an approval, and a *tail* is the chance to refill after one. As on the page, `cid` identifies the branch and the option's parameters, and `kd` is the digest of an outer key.

- `authority.py` searches for thefts under stocked keys.
- `route_hiding.py` tests whether the mempool can tell the stocked route from the direct one. The variants alter the way a route anchors, keeps or resends a payment. Rule H2 keeps the dummy row with the plan, but `coins` draws a new one instead.
- `key_reuse.py` counts repeated keys and missed payments after crashes, wipes, rollbacks and clones. Its variants change how the host names, draws and discards keys.
- `hidden_marks.py` does the same for rollbacks and clones when a server hides the marks of used keys, at three batch sizes. It also tests a remedy, replacing the whole stock after each restart, which trades repeated keys for refills.
- `dated_stock.py` counts missed payments and refills when keys expire. It has its own refill schedule, and runs with and without firmware updates.
- `stock_prices.py` computes the table of costs, and the cost of a token in Section 4, from figures on other pages and outputs of other programs, which it lists at the top.

| Variant of `authority.py` | What changes |
| --- | --- |
| `key_avk`, `key_cid`, `key_window` | A key's name omits the account, `cid` or the window |
| `ct_avk`, `ct_cid` | The certificate omits the account, or `cid` |
| `leaf_window`, `dev_window` | The proof, or the device, does not check the window |
| `hostroot` | The host can put its own key under the certified root |
| `tx_memo`, `tx_kd` | The txid omits the memo, or the key digest |
| `msg_tx`, `row_tx` | The direct signature, or the row, omits the txid |
| `dcell` | The device approves groups whose descriptors name another account |
| `whole`, `dev_kd` | The device approves part of a bundle, or another key's digest |
| `lohi`, `lohi_gated` | The proof does not check the signed range of groups, at all or on the stocked route |
| `tie`, `tie_first` | The certified leaf is not tied to the row's key, or only in the first group, as when later groups do not read $D_0$ |
| `norow` | The row is not checked |
| `distinct` | One seat can count twice |

## checked-tips (Section 6)

- `bounds.py` computes the bounds of Theorem 6.1, the bytes read, and how often an honest chain is refused (the lines `voids`, for a falling hash rate and for back-dated headers). Its lines `dropped` are part (ii), with $\mathrm{CP}(j)$ estimated from a simple race, and its lines `run of 32` are the second case of part (iv).
- `client.py RUNS SEED MODE` tries a list of lies on the client, and most of them again with one rule switched off. The saved outputs are for 100 runs and seed 7.
- `shaped_forks.py MODE` tries forks shaped to suit the sampler, false starting points, withheld blocks and back-dated headers.

`MODE` is `full` or `sampled`, and the output is saved as `NAME_MODE.out`.
