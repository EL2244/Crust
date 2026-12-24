# attacks-moulin-majority

The attacks in this crate target [majority Moulin](../../../specs/moulin-majority.md) at the ML-DSA-65 parameter set. They are run against [its crate](../../moulin/majority), and one test runs against [the larger library](../../moulin/majority-full). Honest parties run the crate's code. The only contact an attack has with them is through messages, approvals and named events, among them a copy, a repeated source, a fault and a read. A forgery is a signature that stock verifiers accept on a message that no party approved.

## Variants

A file `variants/NAME.toml` defines one change: it drops the rules it names, or it injects a fault. The companion file `NAME.out` lists the outcomes of the same attacks both without the change and with it. Files ending in `-events` change nothing. They record the outcomes of events next to those of their controls.

The indexing conventions are:

- places start at 0;
- indices in complaints and findings are counted from 1;
- reply 0 is the task or the request.

## Running

```
cargo test -p attacks-moulin-majority
python3 tools/variants.py experiments/attacks-moulin-majority
```

The tests finish in ten minutes on four cores, and the variants in about an hour.

| Tests | Attacks | Documentation |
|-|-|-|
| `rules`, `two_keys`, `shared_mask` | single rules on own points, tags, the commit point, tasks, dealing, phases, blinds, masks, $`\mu`$ and findings | [attacks](../../../security/attacks.md), [the specification](../../../specs/moulin-majority.md), [the signing layer](../../../specs/moulin-signing.md) |
| `repeats`, `stateless` | repeated sources and copies against batches and phases | [randomness](../../../security/randomness-moulin-majority.md), [stateless signers](../../../security/randomness-stateless.md) |
| `key_runs` | repeated sources and copies against key generation and resharing, later reads, blame, and hosts around a move | the same, and [adaptive attacks](../../../security/adaptive-attacks-majority.md) |
| `gate`, `foreign_file` | a resharing approved by too few holders, and a key file on the batch of another sharing | [section 11 of the specification](../../../specs/moulin-majority.md#11-resharing) |
| `full_mark` | on the larger library, a key file before all new parties have stored. As built, both honest holders refuse it. Without the check of the mark, the old hosts erase and no three honest parties sign. The same holds as built once marks, which carry no tag, are written to their disks | the same |
| `faults` | faults and unequal builds | [faults](../../../security/randomness-faults.md) |
| `rig` | honest sessions of the machines and the coordinator of this crate | |

## Scope

Committees range from three to seven parties. Of the checks that the specification leaves to callers, the hosts in `src/world.rs` perform only some. The opening lines of that file name which ones. In `full_mark`, the old hosts model the erasure rule in simplified form. The write to disks in that test is not part of the specification's model. Under the sealed layer, the coordinator in `src/desk.rs` opens and wraps messages with its own code. The attacks on blame are the only ones that use the crate's code for this. When an attack fails, that shows only that this particular attack fails. About other attacks it proves nothing.
