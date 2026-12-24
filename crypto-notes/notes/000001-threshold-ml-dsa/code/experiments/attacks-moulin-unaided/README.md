# attacks-moulin-unaided

The attacks in this crate target the streams and the [marks on stored shares](../../../specs/moulin-unaided.md#9-resharing) of [unaided Moulin](../../moulin/unaided) and [its core](../../moulin/core), and they are run against those crates. A signing key is taken as found if, for three off-the-shelf verifiers (`ml-dsa`, `fips204` and `aws-lc-rs`, through [the harness](../../common/harness/src/stock.rs)), it signs a message that nobody approved.

## Running

```
cargo test -p attacks-moulin-unaided
python3 tools/variants.py experiments/attacks-moulin-unaided
```

## Variants

Each file in `variants/` names the change it applies, and the adjacent file records the outcomes both without and with that change.

| Variant | Attack | Rules dropped | With the change | Engine |
|-|-|-|-|-|
| `streams-core` | two neighbouring vectors share two of four streams, in a conversion that the attack forms on the sampler of moulin-core | one; both runs draw two vectors where the specification has one | the key from 120 conversions | none |
| `streams-moves` | the same in moves of a key; `-first` and `-second` show that each rule alone stops it | two | the key from 120 moves | plain |
| `mark-tag` | in a move to 2 of 3, one honest party stores nothing, and a mark is written on the disk of the other, beside one cheater | the tag on a mark | a valid key file, with one honest holder at threshold 2 | plain |

The attack code lives in `tests/streams.rs` and `tests/marks.rs`. On the crates as they stand, all attacks fail.

## Limits

Nothing in the plain engine is hidden, and no attack reads its fields. In `marks.rs` the new hosts are a cut-down model of the rule for old shares, the erasure that a valid file sets off is not simulated, and the model of the specification does not extend to the write to a disk. The count of conversions is enough for elimination but not necessarily the smallest. The attacks run once each, from fixed seeds.
