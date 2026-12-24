# Models of channel memos and a stateful wallet on the flat ledger

These programs go with [Sending the KEM ciphertext once](../../../notes/systems/flat-ledger-memos.md). Two scripts compute sizes and bounds, and three small models test the rules: a symbolic one for privacy, one on real hashes and bytes for funds and for the flat wallet's sender, and a symbolic one for the flat wallet's reader. In the models the proofs, signatures and KEM are ideal, and epochs and other windows are a few blocks long. So the runs test the logic of the rules, and say nothing about security levels.

Everything needs only Python 3 and its standard library. `J` in the environment sets the number of processes. Each `NAME.out` is the output of the program or script of that name. A *mutant* is the scheme with one rule removed or weakened, run to see whether the tests notice.

The models have a few words of their own. A *form* is a version of a payment, an *era* is an epoch, a *file* of names is an epoch tree or span tree, a channel's *opening* is a first contact, a *goal* is a precondition, and a *press* is an approval. Meet, Parent and Wipe are the flat wallet's rules for sending, in Section 6. The ledger `plain` is that of Section 3. The ledger `key` is the variant of Section 7 in which each proof carries its witness, encrypted for the extractor of the quantum proof.

## Sizes and bounds

- `python3 prices.py` computes the figures of Sections 1 and 8: bytes on chain, posts, reads, span trees and floods. It reads the sizes of block proofs and uploads from [the measured figures](../../shared/flat-oracles/), and interpolates between them. It prices private lookups with [the model for stateful wallets](../../wallets/file-keeping-wallet/), tests their shapes with [the noise estimates of the checked pass](../../sets/pruned-epoch-nonspend/noise.py), and prices Tachyon's payments with [the model of its sizes](../../shared/tachyon-sizes/).
- `python3 bounds.py` evaluates the bounds of the theorems at the base page's parameters, the KEM's terms for ML-KEM-768, the probability of a false hit in Theorem 5, and the work to force a hit.

## Privacy: `real-ideal/`

This is a symbolic model of Section 5. The real world (`real.py`) runs in lock step with the ideal one (`func.py` and `sim.py`: functionality, leak and simulator). The malicious environment of `env.py` drives both and tests that they are statically equivalent. `term.py` and `pub.py` hold the terms and the public functions. The model has no probabilities, running times or game hops, and it cannot see a leak in anything that the functionality copies from the real run.

`sh run.sh` runs random scripts on the intact scheme, and `run.py` does a single run. The script then makes 95 changes, one at a time: a mutant, or the removal of an item of the leak, a clause of the functionality, a table of the simulator or an arm of a halt. Each is a word in the source, at the line that it changes. The change `kdeposit` has the simulator treat the key $k$ of an open deposit as closed, after which it has no witness to prove with. The seven changes in the table show no mismatch within 100 scripts. `python3 aimed.py` breaks two of them, `nokpopen` and `leaf`, by scripted attacks. Other rules cover the remaining five, which fall once those rules are also removed. `aimed_kept.txt` says why.

| Change | The rule that it weakens |
|-|-|
| `rc.noa`, `rc.noj` | A payee's $rcm$ reads the plan's name; the output's index |
| `nodg` | The channel key reads the digest of address, label and ciphertext |
| `padconst` | The pad on the change's value reads the plan's name |
| `nokpopen` | The functionality runs the trial under an open key that only a post lists |
| `leaf`, `rplan` | Stray halts at an input that is not a leaf; at a plan mined twice |

`sh pairs.sh` runs 40 scripted pairs of worlds, and compares the leak and the wallet's answers within each. It then lists the pairs whose results change under mutants. `ERROR` there means that a script stopped under that mutant, at a mismatch between the two worlds or at a refused block. Some pairs illustrate a wallet policy that the script itself supplies, such as which addresses a rescan covers.

Some calls read `ek` beside its digest `sa`. They need `sa` only as a uniform prefix for the PRF step of the proof, which free terms cannot test.

## Funds: `bytes/`

This model uses the memo layout of Section 3, with SHAKE256 as the hash, ciphertexts of 48 bytes, texts of 4 bytes and eight channels from an account to a string. `sh funds.sh` runs `funds.py`, which looks for lost outputs and false credits under malicious hosts, forks, lies, wipes and clones, first on the intact scheme and then on these mutants.

| Mutant | The rule that it weakens |
|-|-|
| `noopen`, `openflag`, `openother` | (Cov) is tested; by a path, not from memory; under the proof's own root |
| `jobfin`, `jobnofin`, `ancdep` | A loan inherits its first contact. These accept a final one; any one with a path; a maker with no real input |
| `nolam`, `nohead` | The second leaf hashes the part; $\lambda_0$ covers the shape and the transparent part |
| `dvchk`, `dvpw`, `dvtag`, `dvct`, `dvlb` | The device computes the four bytes, the encrypted $w$, the tag, the ciphertext, the label |
| `fpshort` | The fingerprint covers the whole string |
| `ordered`, `nokp`, `creditnoopen` | Resync ignores order; lists the keys in posts; (Cr) asks for the listing pair |
| `rcmnolam`, `etanopost`, `noa` | $rcm$ reads the whole part; $\eta$ reads the seal; pads and $rcm$ read the plan's name |
| `sealnoz`, `sealnodg`, `sealnosalt` | The seal holds $z$; the fingerprint; $\zeta$ |

Every mutant shows a fault except `nokp`. The mutant `jobfin` is what Section 6 allows under (Ag), and it loses an output only in a fork deeper than finality. The intact random runs never mine a loan that pays a repeat, so `funds.sh` also runs `ancestors.py`, which aims at that case and tests the second row and the last. Its `deposit` trace hides an output with no mutant set. That trace inherits from a payment with no real input, which the rule of Section 6 forbids. Finally, `values.py` tries a negative value, a value with no output and a deposit replayed with its identifier written as bytes. The relation refuses each; the mutants `norange`, `nocount` and `notype` accept them.

`wallet.py` holds the flat wallet's rules for sending. It reads by a true scan, each account has a wallet of its own, and a post is only a length. As accounts share no wallet, the pair `second_account` of `pairs.py` cannot show what two accounts on one host would leak. Parent asks that plans whose number on the channel is lower by 8 or more be mined or dead. The model tests this when a plan is drawn, and Parent's other conditions at each proof. A number for each debt stands for the user's answer to the list of earlier plans. `python3 pairs.py` runs 74 scripted pairs of worlds on it. `python3 play.py` runs undisturbed pairs, random pairs and random play, in which it checks for paying twice (`TWICE`), hidden payments (`STRAND`) and stalls (`FROZEN`). `python3 aimed.py` runs traces aimed at single rules, with controls.

## The reader: `reader.py`

`python3 reader.py` tests part 4.2 of Theorem 4. A payer follows Parent on one channel, a miner withholds versions and forks, and a reader keeps needs and their heights. After each session it checks that every note below the previous tip has been seen. Each further line of the output removes the rule that it names, and all but the last then miss notes.
