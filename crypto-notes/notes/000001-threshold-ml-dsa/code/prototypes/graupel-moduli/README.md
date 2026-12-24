# Noise certification for Graupel with other moduli, key distributions and error widths

`moduli.patch` changes the `graupel-fhe` crate so that it certifies blocks as though the primes of the modulus chain had other sizes, the secret key `sk` had another distribution, or the errors had another width. The moduli of Table 1 in [security/generator-rings.md](../../../security/generator-rings.md) come from it. The patch is for measuring, and it generates no keys from any other distribution.

## Usage

```sh
patch -p1 < prototypes/graupel-moduli/moduli.patch
cargo test --release -p graupel-fhe --test block
cargo build --release -p graupel-fhe --example moduli
target/release/examples/moduli fifth=9.881 table=11 blocks=3
```

Run the commands from a copy of the `code` folder. A run of three blocks finishes in approximately two minutes on one core, with 3 GB of memory in use. `runs.txt` logs the runs, each beneath the command that produced it. [rings_moduli.py](../../calc/graupel/rings_moduli.py) works out the bounds that go on the command line and parses the reports.

## Options

| Option | Effect on the certificate |
|-|-|
| `shifts=9:1.5,21-27:0.6` | the listed primes of the chain grow by the given number of bits; primes 0 to 5, 29 and 30, the eight moduli under the opening key `ok`, take no shift |
| `fifth=9.881` | a fifth special prime, smaller by the given number of bits, in each key that covers level 19 |
| `key=1806,1.690e7,1.597e9` | these three bounds on `sk` |
| `errors=4.4` | the bounds on errors and seed values in the large ring are multiplied by this factor |

## Method

**Emulation.** The arithmetic runs on the crate's primes unchanged. The new sizes enter only into the noise bounds. Any chain with shifts has primes of between 30.2 and 35.1 bits, too large for the crate's 30-bit words. Fitting such primes into 30-bit words would mean splitting them or merging them with their neighbours, which can raise the number of bits needed, given that the smallest primes of the ring have 18.6 and 19.9 bits. For a control, prime 9 is swapped for a real prime of 27.9 bits (`sed -i s/1_001_566_721/243_640_321/ graupel/fhe/src/bgv.rs`), and the noise margins then differ from those at the emulated size by 0.03 bit or less ([runs.txt](runs.txt), *A real prime beside its emulated size*).

**Rows.** The certificate does not read any secret, so the two halves of each row are uniform. With no option given, the margins match those of dealt tables, and the crate's test on a dealt block passes with its pinned digests.

**Derived keys.** A derived key is bounded by the worst case in `keys/tests.rs`, evaluated at the new values. A derivation begins at its level in Table 5 of the specification and moves upward until either it satisfies the common bound or it reaches the level of its source key. A key switch uses, at minimum, the special primes that the crate uses.

**Last stage.** Nothing certifies the last stage. Its worst case, computed by the rule of `keys/tests.rs`, appears in the report twice: once for the crate as it stands and once with a copy of the Frobenius key derived at level 12.

## Choice of moduli

The moduli in the table below are sufficient for their rows but not minimal. When the key is denser, primes 18 through 27 each gain as many bits as the bound on the size of the key does. Chains tighter than these, which give those primes fewer bits, lose blocks on tables 11 and 12 ([runs.txt](runs.txt)). On those tables the bound at one embedding grows too large for them. Tables 21 through 24 play no part in the choice of any chain and serve for testing alone. Each chain that ran on all four lost no block out of 24, and at 95% confidence that places its loss rate below 12%.

Keys that cover level 19 have around ten bits to spare in their special primes, and keys below level 19 have none. A chain may leave those bits idle or spend them, either by taking a smaller fifth prime at the top or by adding fewer bits to primes 31 to 33. The table reports the total modulus in bits in both cases.

| Change | Bits left | Bits spent |
|-|-|-|
| none | 928.6 | 918.7, with a low Frobenius key |
| errors at the standard's width | 949.1 | 943.1 |
| Pr[0] = 1/2 | 962.1 | 955.5 |
| uniform ternary | 967.1 | 959.4 |
| uniform ternary at the standard's width | 987.6 | 979.9 |
| Gaussian, 3.19 | 1,024.0 | 1,015.0 |

## Scope

The patch does not address any security level, the constants of key generation and of the tails, or wider errors on the rows of the small ring, whose two special primes also appear in the modulus of `sk`.
