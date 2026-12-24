# Programs for approvals that expire

These programs accompany [Approvals that expire without a clock or log](../../../notes/keys/expiring-approvals.md), whose terms they use: an approval names a block, its class is quick or slow, $L$ is the life of a version and $P$ the slow period. There are three parts: the cell circuit with the new rule, two models that search random histories for faults of the rules, and two scripts for the page's arithmetic.

## The circuit

The Rust crate [`named-cell`](named-cell/) extends [the prototype of the cell design](../../shared/cell-prototype/) with the rule of Section 3, and its requirements match that prototype's. It reuses the prototype's objects, signatures, proof system and ledger, with $L=64$ and $P=1{,}024$.

| File | What it holds |
|-|-|
| `src/relation.rs` | The cell relation. It follows the prototype's relation check by check, and the lines that differ are marked `named` |
| `src/chain.rs` | Block tags, the device's message, witnesses, and a validator that computes the four digests from its own chain |
| `src/bin/counts.rs` | Hash calls, room and proof lengths under both rules, and times |
| `tests/rules.rs` | The windows of Theorem 1 and Proposition 6 at their edges, lists of proofs of the wrong form, and ten attacks. Each attack must fail, and must succeed once the check that stops it is deleted |

    cd named-cell
    sh run.sh         # rewrites counts.out and tests.out, in about a minute
    sh run.sh time > time.out    # the times in time.out

The test suite runs in two configurations: native checking of the relation, and real signatures and proofs. There is no model of the device's screen or of its refusals; a test produces whatever signatures it requires. The prover draws its randomness from a fixed seed.

## The models

The models look for a payment that executes too late, or for two attempts at the same payment that are both able to execute. For most searches there is a repeat with a rule deleted or weakened, which shows what that rule prevents. The models treat hashes, signatures and proofs as ideal, and the consensus branch stays the same throughout.

They need Python 3 and no packages. Run each from this folder. Seeds are fixed, and `NAME.out` is the output of `NAME.py`. All but `scenarios.py` use every core. In the code an approval is a `press`, and a pair of attempts that can both execute is a `double`.

### The block-tree model

`tree_model.py` is a library that grows random trees of blocks. It has two settings. The setting `small` has an anchor at every second block, $L=6$ and $P=8$. The setting `life48` has an anchor at every eighth block, $P=128$ and $L=48$, the shorter of the two lives in the table of Section 8.

`horizon.py` runs two searches.

- The `horizon` lines illustrate Theorem 1. For random sets of approvals, `late` counts those that execute more than $W_0$ above every block that a quick approval names. In some sets one member has leaked (`corrupt`), and `past long horizon` counts those that execute after the slow window $W_1$. The flags drop the quick signature (`noquick`, `nocls`), sign no hash (`nohash`) or no class (`xcls`), or offer a third quick block (`third`). A leaked member supplies its own quick signature, so only `nohash` is expected to raise the second count.
- The `exclusion` lines illustrate Theorem 2. The flags sign no hash (`nohash`), run the retry test at the tip (`attip`), wait one anchor too little (`short`), or drop the comparison of heights from condition (iii) (`noheight`).

`retry_lines.py` follows lines of up to four attempts. Its first line of output, `waits`, uses the rules of Lemma 5, and the next five weaken them. `named pairs` are neighbors in a line, and `lost ancestors` counts all other pairs. Those that can both execute are split into `double`, where the later attempt's chain holds every intermediate block, and `off the line`, where it does not. The `reblock` lines are the attack after Theorem 2, in which a leaked member has the retry approved up to 0, 1 or 2 anchors lower.

### The wallet model

`wallet_model.py` walks at random through a wallet's retry rules, with forks, clones, lost logs and restores. It has an anchor at every eighth block, $L=64$ and $P=128$, and it runs with named blocks or with a hidden deadline. `python3 wallet_model.py RUNS RULE:KIND:FLAGS` runs one job, and the comment at the top of the file explains the flags and the output. Its hosts follow more rules than Theorem 2 needs, and the rules overlap, so deleting one often changes nothing. A zero on such a line does not show that the rule can go. The counts for deleted entries in Section 5 are sums over the `single` and `joint` lines with `restore`, without and with `keep`.

`scenarios.py` runs three scripted scenarios on the wallet model: a revived session, a stale view and a lost entry. It also prints the numbers of blocks from an honest build until a payment expires or can be retried, for comparison with the table in Section 8.

## The arithmetic

`heights.py` computes the table of Section 8, the waits after Theorem 3 and the sizes outside the circuit from their formulas. `bounds.py` evaluates the error terms of Lemma 1(b), Lemma 4 and Proposition 7, and the numbers of queries at which they reach 1/2.
