# Code for the quantum privacy reductions

These programs go with [Quantum reductions for the privacy of a shielded ledger](../../../notes/quantum-proofs/quantum-ledger-privacy.md). Run the first two with `python3 NAME.py`. Each `.out` file is the stored output of the program of the same name.

## The figures

[`readings/later_readers.py`](readings/later_readers.py) computes the figures of Section 4: the count of keys in Proposition P5, the terms of Theorems B1 and B2 at the values of a random function, the terms for the cipher's tag and for a 16-byte signing seed, and the classical bound at $T=2^{73}$ and $2^{80}$, which it takes from [the flat ledger's script](../../systems/flat-ledger-theorems-details/sizing/payment_proof.py).

## Hidden points

[`toys/hidden_points.py`](toys/hidden_points.py) needs NumPy. It runs small query algorithms exactly, and compares their trace distance with the bound of Lemma P1, wherever that bound is below 1. A line gives the number of points, the number marked, the number of queries, the algorithm, the distance and the bound. One Grover query comes within 1% of the bound on 256 points. The last figure on the line is the distance when the marked set is revealed at the end, which the lemma does not cover and which often exceeds the bound.

## The symbolic model

[`models/symbolic/`](models/symbolic/) runs Real and Ideal in lock step on random malicious scripts, with hashes as formal expressions, and counts the scripts on which the environment can tell them apart. It has no game hops, no event Seed and no quantum queries. It covers three ledgers: `base`, the flat ledger, and the two modified ledgers of Section 3, `pins` and `key`, in which a proof carries part of its witness encrypted under a key $ke$. Memos are `plain`, or bound to their payment by a `seed` $ns$.

Run `bash pins.sh > pins.out` and `bash memos.sh > memos.out` in that folder; each takes ten to twenty minutes on two cores. The first serves Section 5. The second serves S17 of [the supplement on memos](../../../notes/quantum-proofs/quantum-ledger-reductions-memos.md). A run prints its ledger, memo and options, the number of scripts and of mismatches, and below that the mismatches by kind.

With `halt=1` the model tests for halts, and while proofs are sound a halt counts as a mismatch. With `uns=1` any transaction passes as proved, and a block at which the game halts is withdrawn, so that the rule for stray chains alone keeps the worlds in step. `var=plainF off=plainF` selects the functionality and simulator for plain memos.

Each output opens with runs that should show no mismatch. Most later runs check the test itself, by one of these changes.

| Option | Value | Change |
| --- | --- | --- |
| `mut`, pins | `akclear`, `fill0` | $ak$ is sent with no pad; a filler's $ow$ is zero |
| | `padconstN`, `Done`, `padconst` | One pad serves all pins of $nk$; all inputs in $B$; all change of an account |
| | `rvisrc`, `pvtv`, `kxN` | $rv$ is the part ky of $rcm$'s hash, not sp; the value's pad comes from $tv$; $kx$ comes from the pin of $nk$ |
| | `xorfee` | The value is padded by XOR in place of addition |
| | `rvconst`, `thconst`, `r0const` | An account has one $rv$ for fillers; one $\theta$; one $rcm_0$ |
| | `cknozid`, `noint`, `nobl` | $ck_1$ omits $zid$; $ck_0$ omits the intent; the wrapped key omits $bl$ |
| | `nozid` | The ledger has no $zid$, which is a variant and no fault |
| `mut`, memos | `noa`, `noj`, `noek`, `nolm` | $rcm$ omits $a$; $j$; the payee's key. $ck_0$ omits the last anchor |
| | `tellns`, `nsconst` | Tell discloses $ns$; a payer has one $ns$ for each payee |
| | `keplan`, `keconst`, `kek`, `kenu` | $ke$ is fixed for a plan; fixed for an account; equal to $k$; derived from the public nonce $\nu$ |
| | `keyclear`, `nonu` | The first word of the witness is not encrypted; the pads under $ke$ omit $\nu$ |
| | `longkey`, `throwm` | Variants: long signer keys; throwaway keys drawn under $hk$ |
| `drop` | `zid`, `r.zid` | The leak omits $zid$ from the numbers; from the symbol of a release |
| | `o.chg`, `out.note`, `chg.note`, `in.note` | It omits an open plan's change address; an open output, change or input |
| `uns`, after `1,` | `show`, `name` | The rule no longer stops a term shown as $a$ or $cm$; as a nullifier |
| | `dev`, `leaf` | A departure from an open plan; an input that is no leaf |
| | `rcm`, `rspend` | A repeated $cm$; a repeated spend |
| | `twreal`, `twid`, `twcap`, `twchg` | A twin, which shares an open plan's $a$ and not its $m$, with a real input; another transparent input; a fee or anchor out of range; other change |
| | `trial` | The $cm$ of a trial under a closed $ns$ |
| `var`, `off` | `nochg`, `nopad`, `keep` | $\mathcal{F}$ refuses copies of change; Sim runs no trial for change; Sim reports no output that a twin keeps |
| `opt` | `noluck`, `guess` | The script never guesses the seven-byte pad of change; it is handed the $cm$ of a trial on a copied entry |
| | `nonleaf`, `respend` | It mines a lent plan on a fork that gets the input only in a later epoch; it mines two lent plans on one note |

Random scripts do not reach the clauses `leaf`, `rspend`, `twchg` and `trial`. The last runs of each output aim at them, and notice each deletion. The changes `keplan` and `keconst` show no mismatch on their own, since the fresh $\nu$ still makes every pad new. Nor does `nonu`, since $ke$ is fresh. Together, `keconst` and `nonu` show on every script.
