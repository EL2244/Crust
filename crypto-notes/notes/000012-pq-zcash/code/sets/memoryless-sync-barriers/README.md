# What a stateless wallet must read and reveal to sync

These programs go with [the page of the same name](../../../notes/sets/memoryless-sync-barriers.md). Run a script as `python3 NAME.py` in its own folder; `NAME.out` holds the output.

`forward_tags.py` computes the figures of Part I: the constants of Proposition F, and the capacities, read counts, list sizes, error terms, validator state, hash calls and reach of forward tags. It takes the sizes of the cell circuit and of a child proof's verifier from [the cell prototype](../../shared/cell-prototype/counts.out).

`keyed_reads.py` computes the figures of Parts II and IV: the download bounds of Theorem 1, the failure rates of batching and of decoding, the block size of PL's LWE instance (with [the shared script](../../shared/lattice_size.py)), the traffic of REP and LC, and the least bytes per input that a transaction must take (F3 in Part IV).

`epoch-filter` has a toy model of the rules for forward tags, with ideal hashes and proofs, and an implementation of the lists, which it calls filters.

- `ledger_model.py` looks for double spends that span reads, child proofs, forks and an upgrade that changes the tags. It does so first with every rule in place, then under each of nine mutations. It makes sure that the lists a session reads cover its range. It also counts the sessions in which a note hits a list: a wallet that met a hit with a fetch would give away every such session.
- `import_rule.py` checks the rule for importing a child proof across a fork, with and without the lookup of the child's root.
- `filter` is a Rust program with the list's builder, a one-pass client and the relation that checks a read, as ordinary code and with one record type. Run it as `cargo run --release -- test`, `build N` or `client N M`; `sh filter.sh` prints `filter.out`. The builder counts false matches only for its shortest fingerprints (`c=12`), since at the other two sizes none would be expected in the sample.
