# A prototype of the twice-shifted key under recursion

This crate runs [signing and proving in either order under recursion](../../../../notes/keys/either-order-under-recursion.md) with real proofs. It joins [the recursive design's prover and ledger](../../../shared/recursive-proof), [the ring proofs](../../../shared/ring-proofs) and [the signer](../../../shared/shifted-keys). The fold is split, and outputs are typed.

## The circuits

There are 21. Thirteen keep [the recursive design's names and relations](../../../../notes/systems/recursive-design-specification.md#the-cycles-circuits), in a frame whose accumulator has two more values, one for each ring matrix. The three that check hash-based signatures are gone, and these are new.

| Circuit | Children | What it does |
|-|-|-|
| `link` | | The link equation for two shifted keys. It outputs a hash of their seat words and digests |
| `row2`, `row4`, `row32` | | The row relation for 1, 2 or 16 payments. It outputs the join of their row facts |
| `lk` | a step, `link` | The link relation for up to 16 groups: it joins a link fact to each value fact. With no group selected it lifts or rerandomizes, on any link proof |
| `rj2`, `rj4` | a step, `row2` or `row4` | Opens the row facts, and joins them to the child's word |
| `rq` | four `row32` | Opens 64 row facts, and outputs their join or a chain. It has the shape of `dn`, and `imp` takes it |

The extra words end the memo field, as in Appendix A of [the specification](../../../../notes/systems/recursive-design-specification.md). The *core* of a transaction is the join of its value facts and link facts. An unmerged transaction is a proof by `lk` of its core, with its rows. An aggregate is a proof by `mv` of a chain with two words for each transaction, the core and the row fact, so `mv` and `wc` handle half as many transactions as in the recursive design.

`relations.rs` states the new steps once, and `alg.rs` runs them on values or lays them out as constraints. `host.rs` has the sequences of proofs and the validator.

## Running it

    cargo test --release   # the relations: each planted fault fails one check, and passes without it
    sh run.sh DIR          # about 20 minutes, 1.2 GB of files and 4 GB of memory
    sh checks.sh DIR       # with Lean

| File | What it holds |
|-|-|
| `circuits.out` | Hash calls of each circuit |
| `flows.out` | The proofs and bytes of each flow: six orders, many groups, lifts, fee bumps, a new memo, merges, cuts and blocks |
| `attacks.out` | Thefts against all checks and with one removed, and five ways of minting against a validator that does not evaluate the ring matrices |
| `times.out` | Times beside the recursive design's, on one core of a Xeon Platinum 8375C |
| `checks.out` | Lean's check of the frame and slots of each step but `rq`, and of the relations of `pay`, `mg`, `mv`, `wr` and `wc`, by the tool of [the debt prototype](../../deferred-authorization-debts/prototype) |

Lean does not check the relations of the new steps against these files. The device here has no enrollment tags, and plans are not saved: [the model of the hosts](../hosts) covers those.
