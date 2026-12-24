# Code for piles, sorted covers and shorter histories

These programs go with [the additions to the logged design](../../../notes/zero-knowledge/logged-design-hiding-proofs.md), whose terms and section numbers we use below. Run each in its own folder with `PYTHONHASHSEED=0`. The file `NAME.out` is the stored output of `NAME`. The scripts need Python 3 with numpy and scipy. The two prototypes need g++ and a processor with AVX-512 and GFNI, and are built on [the group proof](../../shared/group-proof). `times.sh` times them both. Their data and keys come from fixed seeds.

A *toy* is a small ledger with ideal parts. Hashes are symbolic terms, a proof exists exactly when its relation holds, and the chain starts with a few notes already issued. Most toys attack the rules as stated, and then remove rules to see which attacks appear. Simulations take their times from assumed unit costs, such as 0.25 s per merge proof, and assume parallel proving.

The code uses shorter names than the text: *seal* for a block proof, *closer* for its prover, *node* for a merge proof, *maker* for a merger, *form* for a bundle, *file* for an epoch tree, *joiner* for a new validator, *piler* for a server that makes a pile, *tuple* for a batch, *page* for the facts under one stub, *lane* for a column of reads, and *zero bits* for grinding bits.

## Piles (Sections 1 and 2)

| Program | What it does |
|-|-|
| `pile-proof/run.sh N LIVE REPS SW1 [CONTROLS JOBS]` | The prototype, for N groups of which LIVE are in use. SW1 = 1 selects a switch of one row, which takes one more gate. The stored runs are `128 120 3 0 200 3`, `256 228 2 0`, `512 455 2 0`, `1024 910 2 0` and `128 120 3 1 200 2` |
| `swap_networks.py` | Routes random permutations by the looping algorithm, and models the proof's size with switches of one row |
| `pile_price.py` | Computes on-chain bytes and models the block prover's work. Its `sites of P` are the hash calls that a block proof of the first stage spends on pile proofs, with the encrypted witness of Section 1.2 |
| `pile_crowds.py` | Simulates crowds and waits with servers that pile batches (its *stems*), and computes what small blocks and repeated payments reveal |
| `pile_ledger.py WORLDS` | A toy with swap networks and piles of piles, on random blocks (stored: 48). The output counts accepted blocks by the generator's case, and in cases 6 to 8 a ring is cut |
| `pile_traces.py` | Crafted blocks against that toy |
| `pile_terms.py`, `pile_rules.py` | A second toy, with approvals, forks and a symbolic observer. It matches words to entries by selection, without networks. Both take an optional number of worlds, and the first is slow |
| `quantum_bits.py JOB` | Computes the first stage's quantum bounds from the formulas of S9, leaving out the time spent on approvals. It is slow. The stored jobs are `base`, `lift`, `piles` (Section 1.2), and `capped` and `wide`, which vary the number of groups and of pile proofs |
| `checks/quantum_bits.sh` | Computes them again from the same formulas, with another optimizer |

The prototype proves the relation of Section 1.1 in its second-stage form, without the first stage's encrypted witness, for payments mined in their anchor's epoch, with two networks. A wire that no payment uses carries a fixed word, whose name the statement lists like any other, and the eighth word under $pt$ is free. A run does three things.

1. `relation.h` checks the constraint tables against the relation, for all statements and witnesses of the size. With CONTROLS above 0, it repeats the check on changed tables: each family of equations, term, linear read and constant left out in turn, each piece of a read shortened by a bit, and CONTROLS random changes to the equations that join distant rows. These reruns take about an hour of processor time.
2. `main.cpp` makes and verifies honest proofs, on data from `generate.py`, which shares no code with the circuit.
3. It then makes false witnesses and statements, twenty of each kind for the constraint checker and one for the prover and verifier. With CONTROLS above 0 and N = 128, it also sends every source of the first network to every entry. The checker accepts exactly the tries that leave the routing as it was, one in 240.

Both toys also model piles of piles, for the servers of Section 1.3. An *inner* pile proof serves one epoch index $e$. In place of piles it has salted ports over its sorted lists of words, which exactly one pile proof above opens and feeds into its own networks. Only the outermost proof has piles. An inner proof has its inner parent's $e$, and carries the words $y^1$ if that parent does or if it is mined at the seam. Each occurrence of a ring in this tree is live, dead or cut as a whole, and the live ones match the block's records, apart from open rings, one to one.

- A *dead* ring is removed with its tickets. One proof above has a *negative line* for each of its groups, which climbs to the same $d_1$ and takes the same words back out of the networks. A negative line answers one occurrence, uses that occurrence's seam bit, and opens $Y_1$ wherever $y^1$ is carried.
- A *cut* ring was mined before, and is removed without its tickets. Each network of the outermost proof gets as many unconstrained output wires as the ring has words in it. The validator allows this only if the ring's digests $d_1$ stood on a live record of the current epoch's index in recent blocks, the inner proof has that index, and no $\psi$ in the pile appeared in those blocks. It would refuse the ring's words in a pile, so they fill those wires.

In the outputs of the second toy, `alias` is not a violation. That toy gives the attacker free collisions of 32-byte names inside witnesses, and `alias` counts the worlds in which one reached a port, where the reduction would see it.

Each line of the quantum outputs has four fields: the logarithm of the number of queries at which the bound reaches 1/2, $2^{-10}$ and $2^{-20}$, and the logarithm of the bound's least value. Each field lists four ideal models of the hash function, and the text takes the least favorable.

## Sorted covers (Section 3)

| Program | What it does |
|-|-|
| `sorted_covers.py` | Simulates bytes, waits and work for sharded sorted covers, beside one tree over the same blocks |
| `arrival_leak.py` | Estimates what batch boundaries and sizes reveal about arrival times |
| `checks/cover_shape.py`, `checks/shard_traces.py` | Toys of the rules for runs and batches |

## Half steps and facts (Section 4)

| Program | What it does |
|-|-|
| `half-step-proof/run.sh` | The prototype of a group proof with half steps, on statements and tables from its own generator. It is slow |
| `half_step_fit.py`, `half_step_shares.py`, `other_age_fits.py`, `fixed_lanes.py` | Uploads, and the share of payments that do not fit, for each distribution of note age |
| `checks/half_step_cover.py` | Checks the half-step rule exhaustively up to $K=5$ |
| `lane_rule.py`, `fact_pages.py WORLDS` (stored: 300), `fact_edges.py`, `fact_reach.py` | Toys and counts for columns and facts |

Three of the four distributions of note age are published fits (LN, LG and PA: log-normal, log-gamma and Pareto). The log-uniform one (LU) is our assumption. All are defined, with their sources, in Section 4.1.

Finally, `checks/rule_controls.py` tests a few rules of piles and of half steps.
