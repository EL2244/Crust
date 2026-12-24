# Programs for the scanning wallet

These programs go with [A scanning wallet built on a standard KEM](../../../notes/wallets/scan-stateless-wallet.md).

## The envelope and the scan on ML-KEM

The file `scan/scan.c` follows the formulas of Section C to implement the keys beneath the view seed, the addresses, the envelope, the outputs and the trials In, Own and Out. It uses eight keys, and SHAKE256 is the hash throughout. ML-KEM and SHAKE256 are taken from the library of [note 000003](../../../../000003-fast-mlkem-mldsa/code/), which comes with vector code as well as a portable version. Running `sh scan/run.sh test` checks the sizes and verdicts for honest, copied, spliced and altered cells, deletes each check of the trials in turn, and writes `test.out`. Of the two comparisons after re-encryption, of the key and of the ciphertext, each makes the other redundant, since ML-KEM's decapsulation re-encrypts too. Seeds come from a counter. Running `sh scan/run.sh time` measures the times and writes `time.out`, which records the machine used. Building requires gcc and make.

`python3 costs.py` computes the tables of Section G from these times and the page's formulas (`costs.out`). The timed trials leave out the reading of the memo, which the script estimates from its count of Keccak permutations. `python3 limits.py` computes the shares of the block proof, the limits of the KEM term of Theorem 3, and the effect of honest scans on the failure terms (`limits.out`).

## A model with mutants

The Python model in `model/` shows what the wallet's rules are for: a *mutant* removes or alters a rule, and the tests look for what then goes wrong. Run a script there as in `python3 attacks.py`. The `.out` file of the same name holds its output.

| File | Contents |
|-|-|
| `model.py` | Keys, addresses, notes, building, the device's approval, the chain, the scan and the cache. Each name in the set `MUT` switches on a mutation |
| `properties.py` | Thirteen property tests, a table of what each revealed key opens, and 40 mutants |
| `attacks.py` | 20 attacks on this wallet, each of which fails under the full rules and succeeds under some mutant. In `account_overlap` and `salt_reuse` the envelope ignores its label throughout. The script then prints what happens in further cases: a host that reuses a nonce or marks its own ciphertexts, a new anchor, a mint copied to another output, cells funded by a link, a reorganization at another fee, short fingerprints, and decoy or twin address bodies |
| `walks.py` | 3,600 random steps with dropped transactions, reorganizations, lost disks, clones and rollbacks |

The property tests catch 38 of the 40 mutants. The other two, `k_no_ad` and `no_rho`, each remove one of two ways in which a note is bound to the nullifier beside it; the tests catch the mutant that removes both.

Proofs, signatures and the KEM are ideal, and what a key reveals is computed as a symbolic closure over hash calls. Keys, addresses, the envelope, outputs, trials and rules D0 to D3 follow Section C. The model is simpler than the page in these ways.

- **Ledger.** A version is checked as a whole, with no links, salts or runs: each action needs $t$ signatures under its policy. The key tree and the note tree are lists. An anchor may be up to 6 blocks old, the deadline has no upper limit, and the pool is not tracked.
- **Build and Prove.** A build has one account, mints keep their order, and filler is a random string. Prove only changes the anchor.
- **Device.** The dust threshold is 0, and the screen has no remainder. The device also signs transparent inputs, which the page leaves out.
- **Disk.** The cache holds the results of every block under its hash, and the log is a set of notes in use.
- **Sizes and time.** Memos have 48 bytes, and KEM keys and ciphertexts 16. Running time is outside the model.
