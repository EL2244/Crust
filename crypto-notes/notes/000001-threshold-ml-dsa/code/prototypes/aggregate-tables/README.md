# The tables of the outer prover

This patch makes a copy of [the provers](../../aggregate/prove) write the table of each outer proof, up to its last committed word. It changes no step of a proof. It also adds a program that makes aggregates of four two-layer forms on fixed keys: the module digest, the ring digest, the form near category 3 and unregistered keys. Each has 2 to 4 signers, at the least size class, and is made under both parameter sets. For the fast set the program writes the aggregate, its header, and the verifier's key and term list of the system.

[A script of the Lean folder](../../../lean/run/aggregate-forms.sh) applies the patch and tests the files of the fast set, and [its report](../../../lean/run/aggregate-forms.last) holds their sums. [Another](../../../lean/run/aggregate-sample.sh) has the kernel check three of the tables. To write the files alone, run this in a copy of the folder code:

    patch -p1 < prototypes/aggregate-tables/tables.patch
    TABLES=FOLDER cargo run --release -p aggregate --example dump-tables
