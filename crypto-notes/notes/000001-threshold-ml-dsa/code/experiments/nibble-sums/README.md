# nibble-sums

The benchmark in this directory times weighted sums of seed-expanded streams over nine slots. Its figures back the paragraph on keys and work in [section 5 of the file on spare parties](../../../proofs/seed-engine-packed.md#5-cost).

## Measurements

The measured setting is one holder of 25, with f = 8. It reads a stream from each of its 735,471 seeds and accumulates the stream multiplied by that seed's weight. The timed cases are:

- a bit;
- a value modulo 16 having eight coordinates in GR(16, 8);
- such a value, with a second sum modulo q alongside it;
- 25 blinds on one slot, and on nine.

A value consumes four bits of stream. Two values share one 16-bit product.

[seed_packed_work.py](../../calc/variants/seed_packed_work.py) converts the timings to costs per core, per attempt and per batch. [An example in the engine's crate](../../seed-engine/examples/slot_sums.rs) times the same draws with the engine's code. That code reads two bytes per value, as laid down in [the specification](../../../specs/serac.md#1-what-the-engine-adds).

## Running

Run from code/, on Linux with AVX-512. A run lasts two minutes or so:

    bash experiments/nibble-sums/run.sh
    cargo test -p nibble-sums

[runs.txt](runs.txt) holds the report for products on 256 bits and on 512 bits. The AES library decides on its instructions at run time.

## Testing

No Lean proofs cover this code. The tests compare the sums with directly computed ones, the largest weights included, and check that a changed weight is detected. run.sh tests both builds before it takes timings.

## Limitations

The values are all public. Stream keys and weights are random numbers given as input, four bytes per seed and slot. Bits go into one running sum, as happens when seeds are taken in order of weight. The 256 steps that add this sum into the planes are not part of the benchmark. Blinds over GF(2^256) are added up into one sum per slot and weight. The code erases no state.
