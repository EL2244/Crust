# Directed transitive signatures: plaintext models

These Python programs test the combinatorial parts of [stateless and private directed transitive signatures from LWE](../../../notes/signing/directed-transitive-signatures.md). They work on plaintexts, with small ranks and short counters, and replace encryption and proofs by ideal objects. The proofs must hold for all valid inputs, so most programs also build malicious inputs, which pass verification but need not come from any honest run.

`sh run.sh` rewrites every `.out` file, and shows the arguments of each program.

| Program | Section | What it tests or computes |
|-|-|-|
| `stateful.py` | 3 | The stateful signer, verification and composition, on honest and malicious signatures |
| `checks/graphs.py` | 3 | Lemma 6, by finding the longest reduced walks in random graphs |
| `checks/compositions.py` | 3 | Malicious compositions, and the tests on profiles |
| `no_key_cycle.py` | 5 | Lemma 9, on abstract tapes |
| `checks/tapes.py` | 5 | Lemmas 8 and 9, on nested tapes and stacks. The ideal cells of `checks/cells.py` check every read against the order of the keys |
| `checks/tape_steps.py` | 5 | Lemma 7, and Lemmas 8 and 9 again on longer tapes |
| `anchors.py` | 6, 8 | Merges of anchored messages. On the resulting walks it then runs the rounds of Theorem 11, granting that each round's guess is right |
| `checks/anchor_merges.py` | 6 | Malicious merges of anchored messages |
| `registers.py` | 7 | The states, their join and their tests |
| `register_tests.py`, `checks/register_joins.py` | 7, 8 | Lemma 10 and the rounds of Theorem 11, on malicious states |
| `prices.py`, `key_sizes.py` | 9 | The losses, the sizes of cells, tapes and keys, and the wires of a bootstrapping, from their formulas |

In `checks/tapes.py`, the fields `Y`, `P` and `S` are $Y_k$, $\Phi_k$ and $\Psi_k$, the link `J` is $\Lambda_k$, and the counters `b` and `u` are $\gamma$ and $\gamma_0$.

## Controls

The schemes as specified show no failures. To show that the tests can fail, the programs also run *controls*, each of which drops or changes one rule. Every control fails. Failures are counted under `fail`, under names that start with `F` or end in `fail`, and in `register_tests.py` under `cf` (joins), `sf` (rounds), `ef` (the end) and `gf` (edges). A control of `anchors.py` stops at its first failed assertion.

| Program | Control | What changes |
|-|-|-|
| `stateful.py`, `checks/graphs.py` | `small` | The representative of the smallest component survives. In `graphs.py`, `k>0` counts cycles among hubs of one rank, and `inf` unbounded reduced walks |
| `stateful.py` | `nodrop` | Composition never drops a loop |
| `stateful.py`, `checks/compositions.py` | `low`, `lowest` | It drops the loop at the lowest $k$ with $\omega_k^L=\varphi_k^R$, not the highest |
| `checks/compositions.py` | `no-iff` | A profile may have $\varphi_k$ without $\omega_k$, or the reverse |
| | `no-end` | An end of rank at least $k$ need not be the entry at $k$ |
| | `no-endor` | Such an end may be either entry |
| | `nopart` | A part need not have the profile of its two ends |
| | `anycuts` | The ranks of the cuts are free, so the number of parts is unbounded |
| | `adjacent` | The merge test is run on neighboring shown messages, without merging them |
| | `partsonly` | The merge test is run between parts only |
| | `byname` | Composition keeps cuts by the name of the hub, not by position |
| `no_key_cycle.py`, `checks/tapes.py` | `nodrop` | $\Lambda_k$ is not the unit when $\omega_k^L=\varphi_k^R$ |
| | `nomask` | Unused stacks are not muted |
| | `norule` | There is no token rule |
| | `usedonly` | The token rule reads used fields only. The suffix `.tU` makes the test latch unused fields |
| | `noweight` | A short layer needs no weight |
| `checks/tapes.py` | `iff` | As `no-iff`, for rows |
| | `rankj` | The entry at $j$ may have a rank below $j$ |
| | `cutin` | A row must have the profile of its two ends, as a part does |
| | `norank` | A short layer may show a rank above $k$ |
| | `k+1` | The tests on ranks read the entries at $k+1$ only |
| | `nofill` | The hub at the end of a tape need not fill the entries above $k$ |
| | `nopass` | A join that makes a pass does not store it as a token |
| | `noverify` | Products keep tokens that do not verify |
| | `notidy` | The decider does not ask for tidy stacks |
| | `latnotidy` | A stack can be latched without being tidy |
| | `fewtiers` | A stack has three tiers fewer |
| | `stepunused` | $\Phi_k$ steps from $\Phi_k^R$ even if that is unused |
| | `noPK` | There is no field $\Phi_\lambda$ |
| `checks/tape_steps.py` | `wrapdrop` | The token of a pair is lost at a wrap |
| `anchors.py` | `nocopy` | Equal tags fold instead of copying |
| | `low` | The higher tag is folded under the lower |
| `checks/anchor_merges.py` | `mut 1` | Tags are compared by their prefixes only. The last column counts failures |
| `register_tests.py` | `nofill` | A join leaves $x$ at None in the entries of the right input |
| | `notail`, `noseen` | K2 without one of its clauses on entries: an edge that starts at a landmark starts at $x$; $x$ is None, $s_j$ or listed earlier |
| | `nook`, `nolast` | K2 without one of its clauses on $\mathsf{last}$: it is a landmark, or None with $s_j\notin H$; it is None, $s_j$ or listed |
| | `notin` | K2 without the clause that $t_j$ is listed |
| | `nos1`, `nomiss` | K3 without $s_{j+1}=x$, or without its last clause |

Some details have no control, because changing them makes no test fail. Four are free choices: composition may cut $L$ at the first visit to the shared hub instead of the last, since the part before it shows no higher rank; a fresh stack that holds a token or is unused may be void; rule 3 may step every tier of $Y_k$, since only the tiers up to its height are read; and unused fields may be fresh instead of stepped, since the token rule latches the later fields. The verifiers check five consequences of well-formedness. Three have controls (`no-iff` or `iff`, `no-end` and `rankj`), and no test depends on the other two: an entry at $k$ implies one at $k-1$, and an entry of rank above $k$ recurs at $k+1$.
