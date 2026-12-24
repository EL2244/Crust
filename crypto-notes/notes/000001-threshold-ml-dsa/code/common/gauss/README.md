# gauss

The crate samples vectors whose coefficients follow distributions close to discrete Gaussians, without rejection, at the variances that Rime's nonces and pieces have (the Sample section of the [specification](../../../specs/rime.md)). Random bytes come from the caller.

## Construction

A sampled value has two parts:

- a signed size, taken from an alias table and multiplied by 2^J;
- the ladder, sums of fair bits on J lower levels, added to the first part.

The sampler handles 64 random strings together in bit-sliced form, so no branch and no memory address depends on them.

Within a string, each of the L = 4(l + k) lanes has:

- 8 bits of the alias index;
- a sign bit;
- the 36 high bits of a threshold comparison;
- the fair bits of the ladder.

The string holds another 60 low bits, starting at bit 45L, shared by all lanes. Lane x XORs the shared bits with two pools:

- L + 59 bits starting at 45L + 60, read from offset x;
- 2L + 58 bits starting at 46L + 119, read from offset 2x.

The low bits decide a lane's value only if its high 36 bits tie with the threshold. That happens with probability 2^-36. If a string has three ties or fewer, they read the shared word XOR distinct pool windows, and the values read stay independent. Because a fourth tie could repeat a combination, a string with four ties makes the draw fail.

## Requirements on the caller

- The variance is public. The table is computed from it in variable time.
- The bytes are uniform and secret, and feed exactly one draw, of exactly one shape. Draws of two different shapes on the same bytes come out close to each other.
- If a party chose the bytes, a good flag proves nothing. A replay by others is therefore evidence only if the bytes are the output of a hash.
- A draw that fails writes the outputs anyway, and they must not be used. A draw fails with probability about 64 C(4(l + k), 4) 2^-144 per vector, and for every shape this is smaller than 2^-119.
- A draw wipes its working memory and 128 KiB of stack (256 KiB in builds with debug assertions enabled). In other builds, 128 KiB [is too small](tests/wipe.rs) at optimization levels 0 and z, and at level s with one codegen unit, fat LTO, `lto = "off"` or similar settings. The bytes and the outputs are the caller's to wipe.

## Tests

Run `cargo test -p gauss` and `bash ct.sh gauss`. `bash check.sh reference gauss-tables gauss-ties gauss-draws` makes the vector files again with [vectors/make.py](vectors/make.py), from the sampler of Rime's reference program.

## Source files

- `Shape::new` computes the ladder (width.rs), the weights (weights.rs, using the integers from ext.rs) and the alias table.
- `Shape::sample` performs the draw (sampler.rs).
- `Planes` draws one part from words already in bit-plane form, taking its values from a `Shape` with no second part.
- `alias_table` returns only the table.

## Verification

The refinement proof `Refine.Gauss.refines` (lean/ties/Refine/Gauss) covers the translation of all files but ext.rs, and proves that:

- `Shape` and `Planes` build their tables for all arguments within the limits below;
- they draw on all inputs of the right length without a panic or an overflow;
- every value lies inside the model's bound for its variance.

For 5 and 6 polynomials, the values and the flag match those of Rime's Lean model. At other sizes they follow the same rule, but this theorem relates them to no model; [the refinement proof of Rime at ML-DSA-87](../../../lean/ties/Refine/Rime87/Proof/Gauss.lean) joins the rule to its model at 7 and 8.

Of the source changes in mutants.tsv and in a sample from `python3 tools/mutants.py gauss Refine.Gauss.Main --auto 20 --seed 10`, the proof or the compiler rejects all but these:

- changes that widen the argument test of `Planes::new`;
- changes inside `alias_table`;
- changes that affect no verdict;
- changes that remove a wipe.

The theorem does not extend to:

- num-bigint, which is modelled as the integers and checked against them on the test cases of ext.rs;
- the compiler;
- the translators and their models;
- timing and wiping, because only the body of `ct::wiped!` is read by the translation.

The theorem says nothing about `alias_table`. A [test](src/tests.rs) compares it with the sampler's tables, which the test vectors pin down.

## Limits

- The sampler is made of two parts, for l + k between 11 and 15 polynomials.
  - The first variance can be anything from 1/4 up to 496 * 4^12.
  - The second variance runs from 1/4 up to 496 * 4^10, a span of at most ten levels.
  - A string must have room for the bits of both ladders. This breaks only when l + k = 11 and l is 8 or more, and then only for some of the widest ladders.
- The argument is σ², the parameter of the weights exp(-x²/2σ²). For arguments of 1 and above it differs from the variance by at most 10^-6, but an argument of 1/4 yields a variance of 0.215.
- The Rényi divergence of the sampler's distribution from the discrete Gaussian is small at Rime's variances ([proof](../../../proofs/rime.md)). The divergence in the other direction is infinite, because the sampler's support ends somewhere between about 10.3 and 12.2 σ.
- Pointwise, the two distributions are not close.
  - At the variances of Rime's nonces, the sampler's mass peaks between 9.1 and 9.7 σ at up to 1 + 2^-31.8 times the ideal ([script](../../calc/rime/sampler_tail.py), [output](../../calc/rime/sampler_tail.out)).
  - Beyond 9.9 σ, the sampler's mass is below the ideal.
  - This is why a proof must not use a pointwise bound to account for the sampler.

The Lean [translation](../../../lean/ties/Rust/Gauss) and the [refinement proofs](../../../lean/ties/Refine/Gauss) live in the lean folder.
