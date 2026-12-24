# attacks-lists

This crate runs an attack on the key generation for threshold BLS in [the `yardsticks` crate](../../yardsticks). The attack is written against the public calls of that crate and has no access to its internals. It has an entry, next to the others, in [the list of attacks](../../../security/attacks.md). For attacks on the consensus crates, see [chain-attacks](../../../commonware/attacks).

## Model

Honest parties execute the calls the crate provides. The adversary has read access to all messages, all public values and the secrets of the corrupt parties.

## Attack

A dealer runs twice under the same number. Between the two runs, it changes its key for pads and swaps two commitments. This tests the rule that acknowledgements and logs bind the keys for pads; [the key generation](../../yardsticks/src/bls_keygen.rs) derives those keys by using the ceremony's identifier as the library's namespace.

| Attack | With all rules | With the rule removed |
|-|-|-|
| BLS, a dealer changes its key for pads and swaps two commitments between two runs under one number | all honest parties refuse its logs | acknowledgements bind no key for pads: honest parties end on two keys, and at 3 of 5 both keys sign |

The rule is therefore needed. Without it, acknowledgements leave the key for pads unbound, and the honest parties can end up with two keys, both of which sign at 3 of 5.

## Running

Run these from the `code` directory:

```
cargo test -p attacks-lists -- --nocapture
python3 tools/variants.py experiments/attacks-lists     # applies variants/bls-pads.toml to a copy
```

The attack lives in `tests/bls_pads.rs`. Its output, both with the change and without it, is in `variants/bls-pads.out`.

## Scope

This crate has no connection to Lean. When an attack fails, the one thing learned is that this attack fails.
