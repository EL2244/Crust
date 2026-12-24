# unit-times

The unit-times tool measures the units that the [calc](../../calc) scripts use to count work: bytes of keystream from AES and from Keccak, multiplications by constants in small fields, and multiplications modulo a 255-bit prime. Small kernels written for the tool and three libraries (OpenSSL, AWS-LC and the crate shake) are timed on one core. [unit_rates.py](../../calc/variants/unit_rates.py) places the scripts' units next to these timings, and other scripts load the timings via [_unit_times.py](../../calc/variants/_unit_times.py).

## Running

The commands below are run from code/, on x86-64 Linux with OpenSSL's command-line program, and a run lasts about three minutes:

```
bash experiments/unit-times/run.sh
cargo test -p unit-times
```

The script prints the report that [runs.txt](runs.txt) holds. The build shares its flags with the benchmarks. Kernels that use AES-NI, AVX-512, VAES or GFNI switch these instructions on themselves. If the processor lacks a kernel's instructions, the report marks that kernel as not run.

## Kernels

| Units | Code |
|-|-|
| Keccak on one state, and on four or eight side by side, at 24 and 12 rounds | keccak::one, wide::four, wide::eight |
| AES-256 in counter mode, written out, added to one sum, or added to the planes of bits that a weight in GF(32) names | wide::Schedule, wide::pour128, wide::pour512 |
| products by constants in fields of up to 256 elements, one byte for an element | wide::add_by_matrices, wide::add_by_tables |
| sums of products modulo 2^255 - 19, and of signed words | prime::dot_p, prime::dot_words |

## Testing

None of this code is verified in Lean. Each kernel is tested against a library or a simple reference program. On processors without a kernel's instructions, the tests pass but leave that kernel unchecked.

## Limitations

No value is treated as secret, and src/wide.rs is unsafe code. The kernels work on data already in cache and skip set-up, sampling, wiping and the transposition of lanes, so a protocol needs more time than its count of units suggests.

In the note's preprocessing mechanisms, seeds are taken in order of weight and each stream is added to one running sum; the lines of the report with `sum` in their names time this case. Those with `planes` are for seeds in arbitrary order, in which a stream is added on average to 2.6 of the five planes. For that case the library encrypts zeros, and a second pass adds the result. The kernels add directly from registers instead.
