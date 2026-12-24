# Graupel without a key cycle: a measuring replay

This patch makes a copy of [graupel-fhe](../../graupel/fhe) into a replay of Graupel without a key cycle, in the version set out in [the page](../../../ideas/test-hidden/graupel-seed.md#assumptions-closer-to-ml-dsa). The replay tests the circuit and measures its running time and memory use. The protocol itself is not implemented. Keys and rows are all dealt, and seeded generators substitute for the random oracle. Errors are binomial, and the seed rows have values uniform from -492 to 492.

## Structure

`calc/graupel/_acyclic_program.py` writes out the circuit as a list of calls. The replay deals the keys and rows and runs the calls, each under the key the list assigns to it. It carries the noise certificate key by key: a claim holds one term for each key, and each rule acts on these terms one by one. On 48 seed rows, each block must decrypt to the values the model computes in the clear, and the true noise must not leave its bounds. An unsound block makes the program exit with status 1.

A second program signs from blocks produced this way, with the parties and the coordinator of [graupel](../../graupel/core). Its signatures are fed to FIPS 204 verifiers left as they are. [check.sh](../../check.sh) tests, for graupel and graupel-fhe, whether the patch applies.

## Running

In a copy of the folder `code`, with memory in the region of 6 GB, run these commands. The patch adds `base_list.py` and the examples `keyed`, `whole_load`, `keyed_sign` and `clear_rate`.

    patch -p1 < prototypes/graupel-acyclic/keyed.patch
    python3 calc/graupel/_acyclic_program.py chain.txt
    python3 graupel/fhe/examples/base_list.py graupel/fhe/vectors > base.txt
    cargo run --release -p graupel-fhe --features keyed --example keyed -- base.txt retire=0     # the control: the crate's words and bounds
    cargo run --release -p graupel-fhe --features keyed --example keyed -- chain.txt keep blocks=4 check=25
    cargo run --release -p graupel-fhe --features keyed --example keyed -- chain.txt check=10 plant=1   # a fault: terms on earlier keys are left out
    cargo run --release -p graupel-fhe --features keyed --example keyed -- chain.txt check=1 plant=3   # a fault before the seed rows' term is bounded
    cargo run --release -p graupel-fhe --features keyed --example keyed -- chain.txt keep peak    # the memory of a party
    cargo run --release -p graupel --features keyed --example whole_load    # the crate's load from bytes
    cargo run --release -p graupel --features keyed --example keyed_sign -- chain.txt 1 6 17 25 21
    cargo run --release -p graupel --example clear_rate -- 48 20 150 10     # the rate of the test in the clear

The control comes first. It runs the crate's base list with the crate's words and bounds. Runs with `plant=` set contain a deliberate fault, which the checks must notice.

## Checks

Under `check=N`, the replay tests the true value of every N-th ciphertext with a claim attached, at all embeddings. There are 1,383 of these in the list. The selection advances by one place from block to block.

Certain values have their checks elsewhere:

- The 24 sums that come after the inner products with the seed rows are tested with their term on these rows left out. The list bounds that term a handful of steps later.
- Shifts, and leaves fused into the work of the operation that reads them, are checked when that operation is tested.
- Read-outs have no claim attached. They are checked when the block is opened against the model.

Remaining options:

- `errors=wide` sets all errors close to their bounds.
- `errors=aimed` does the same at one embedding.
- `wrong=NAME` deals one switching key under another key.

Faults that can be planted:

- `plant=1` removes the terms on earlier keys.
- `plant=2` passes another vector to the crate in the control.
- `plant=3` excludes the errors of the switching rows from the 16 sums under the second key. For 8 of the 24 sums, the bound is wide enough to hide a dropped error of the switching rows.

## Time and memory

The time of a block leaves out constants, the dealing and loading of rows, and tests, which are reported beside it. The load performs the crate's steps on each row, starting from both halves as words. The allocator gives the load most of the pages that the dealer has touched and freed, unless `MALLOC_MMAP_THRESHOLD_=1000000` makes it return them to the system. For this reason both times are reported.

The option `peak` drops the dealer and makes two blocks without tests, to measure the memory of a party. A single key switch runs in the same time as in the crate. Because its certificate and sums are less fused, the replay is about 8.5% slower than the crate on the base list (the median of five runs on a Xeon 8488C, which ranged from 7.7 to 9.4%). The reports are in [runs.txt](runs.txt); [runs.py](runs.py) patches a copy, builds it and regenerates them. Since blocks stall on memory, timings require a quiet socket. Signing produced 826 signatures from 1,736 attempts, a rate of 0.476 ± 0.012 compared with 0.504 by design. Every test value matched the model's, with each verdict following from it; in the clear, the model accepted 0.503 ± 0.004 of 21,000 attempts.

## Limitations

- This is a measuring tool. It does not check timing behaviour, and no refinement proof connects the code to the model.
- Keys pass through floating point in every run, and decrypted values and true noise are in floating point in the tests. With `errors=wide`, so are the errors and seed values that the option draws.
- All rows in the large ring, including those of the three switches to the opening key, remain in memory and are not part of the bytes of the table that the signing program loads.
- The last stage has no certificate. Its bound is the further terms of Table 7 in [the specification](../../../specs/graupel.md), computed for the chain by [acyclic_order.py](../../calc/graupel/acyclic_order.py); the replay checks this bound against the true noise.
