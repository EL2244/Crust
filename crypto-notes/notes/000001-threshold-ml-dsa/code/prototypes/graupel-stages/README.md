# Graupel's block by stages, and look-ups on cosets

This patch adds one test to a copy of [graupel-fhe](../../graupel/fhe). The test clocks each stage of a Graupel block. It checks the staged calls against the crate's built-in call, and two further forms of the block against a plaintext model.

## Checks

The test begins by making the calls of a block in sequence and clocking each stage. Its output words must coincide with those of the crate's built-in call.

Second, it runs the block of [power residues](../../../ideas/test-hidden/graupel-powers.md#costs). The units come out of eight look-ups on the four tables of [cosets.py](../../calc/graupel/cosets.py), and the signs out of two look-ups on four classes of cosets. All eight values and the four signed wires must decrypt to the plaintext model.

A third block works with [two residues from each inner product](../../../security/generator.md#the-reduction-to-lwe), and its six values must also decrypt to the model.

For each block, the noise bounds must be smaller than the caps in the crate's test, and the values' true noise smaller than their bounds. Two controls must fail. One is a table with no terms in $`u^{49} - u`$, the other a block with one changed residue.

## Scope

The test is there to measure. It makes no check on timing and is not tied to a proof. A seeded generator deals the keys and rows, errors are binomial, and decrypted values and true noise are computed in floating point.

The block on cosets works over the crate's chain of primes and computes sums of 62 and 86 units under the squares of $`E`$. It borrows its weights and its smoothing sum from the main form, so it measures time and noise and produces no signatures.

A timed report closes with two lines of counts on the timed stages. The first removes one inner product and one look-up, at the price of tables that are equal in all slots, and is therefore an upper bound on the saving with seven ciphertexts. The second scales the inner products by their primes, first for eight, then for seven.

## Running

Allow about 3 GB of memory, and run the test in a copy of the code folder:

    patch -p1 < prototypes/graupel-stages/stages.patch
    BLOCKS=7 cargo test --release -p graupel-fhe --lib circuit::stages -- --ignored --nocapture

BLOCKS is the number of blocks of each form to be timed. If it is unset, the test runs the checks and times nothing. [runs.txt](runs.txt) collects the reports.
