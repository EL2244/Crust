# attacks-general

## Purpose

The attacks in this folder target implementation faults, the class of faults that code introduces under the classification in [section 11 of the attack analysis](../../../security/attacks.md#11-faults-introduced-by-code). They are aimed at the crates of this workspace. An attack is first run against a crate as built. It is then repeated either with one protocol rule removed or after one host fault. For an attack that recovers a key, success means signing with that key a message that no party approved, in a form that unchanged verifiers accept. Other outcomes are stated in the table below.

A file in `variants` states a rule, the small change to the source that removes it, and the test that performs the attack. [tools/variants.py](../../tools/variants.py) executes that test on a copy of the code, once with the change and once without, and compares the two outcomes to the `.out` file next to it. Files in `plays` need to be located inside another crate, and the script puts them there.

## Threat model

In all attacks but those on cheater identification, the coordinator is corrupt. The attacker has read access to the messages and to the memory of corrupt parties. No component other than the test harness reads the state of honest parties. The security models of the designs do not cover fault injection, later reads of an honest party's memory, or writers of its store.

## Running

    cargo test -p attacks-general --all-features                 # attacks on the crates as built, ten minutes on twelve cores
    python3 tools/variants.py experiments/attacks-general        # all variants, about two hours; --only PATTERN selects some
    python3 experiments/attacks-general/compiled.py              # machine code and traces, half an hour; its header lists what it needs
    python3 experiments/attacks-general/slips.py nilas           # one-line slips in a crate, each under that crate's tests
    python3 experiments/attacks-general/plays/moved.py FOLDER    # shifted boundaries between replies, on a copy of the source in FOLDER

All commands are run from the folder `code`, and the seeds are fixed. Each test file builds under the feature that Cargo.toml names beside it.

## Contents

| Category and files | Crate | Rule removed or host fault | Outcome |
|-|-|-|-|
| Samplers: `rays`, `wide_gaussian` | leak-demo, with rejection | nonce pairs on 4,096 rays; a nonce x' + 64 x'' built from narrow draws | the key from 4 to 6 responses at 17 of 25; from 48 to 64 |
| Stores: `stores_moulin_majority`, `stores_blank` | moulin/majority | the closing hash; rejection of an all-zero KEM key; a writer alongside a host that reloads state; three rules on a mark | a forgery for each; blind writes take from 4,811 starts to 477,234 loads |
| `stores_crates` | nine stored forms | the same writer and host | 64 of 64 places, at about 128 loads each |
| Arguments: `arguments_*` | varve, rime, moulin/majority | setup from another epoch; an approval or a repair under a false key; a message that arrives twice or late; a string without framing | two seeds for a view; a signature or the key; an honest party blamed; a signature on another message |
| Joins: `joins_*`, `moved` | nilas, gyre, seed-engine, yardsticks, range-keys | a length check | a forgery; an honest party blamed; all keys of a holder; dealings that no party holds |
| Flags: `flags_*` | gyre, freshet, varve, nunatak-stateless, moulin/unaided, frazil, glaze, nilas | a loop keeps the last verdict or lets verdicts cancel; a weaker wipe, mark, type or refusal | the key, a second seed, a signature or an escape from blame; part of a key left on the dead stack |
| Guards: `guards_*` | rime, rime-earned, glaze/joined, two models | a second derivation, a MAC check or a mark check is omitted; a guard sits at only one call or role; a key list grows | the key; an honest party blamed; keys in freed memory and on the stack |
| Compilation: `compiled.py` | small functions, serac, moulin/core, common/mldsa, reshare-leak | a barrier, a compiler flag or an optimization level | an address, a branch or a division that depends on a secret |
| Faults in a batch: `entry`, `approvals` | moulin/majority, gyre | a cleared point of the key mask; one false approval at each of T members | the key; a signature |
| Terms: `terms_listings` | chain-epochs, chain-prepared | the check on the extra bytes of a turn | a seed opens at one honest field |

In the adversarial runs of the crates outside aggregate, experiments and prototypes, `moved` shifts the boundary that separates the replies of two neighbouring parties. `plays/moved.out` lists the shifts that no check detects. Only one of its tests fails, in freshet's `hostile_prepare`. That test asserts that no change is refused, a claim that is right for its own campaign and wrong for shifts. Those of its lines that end no campaign originate in files making no call to the harness's campaign. Run on a crate listed in `slips/crates.txt`, `slips.py` prints the one-line slips its tests miss, and with `--write` it saves them as slips/NAME.out. Each `flags-*.out` ends with a line listing the tests that catch the slip in that file.

## Formal status

No part of this folder is tied to Lean. An attack that succeeds demonstrates that the rule it targets is necessary. A control that fails demonstrates only that this particular move fails.

## Limitations

- Hosts, their marks and tags, and the bound transport exist only as models. The signer in leak-demo is a strawman equipped with an ideal rejection test.
- The counts apply to the keys that the attacks used. The unknown coefficients are found purely by linear algebra.
- `stores_crates` stops at comparing bytes and makes no attempt to recover keys. In a share of majority Moulin with the closing hash removed, one page of zeros exposes 744 coefficients, and the key takes two ([outcome](variants/stores-majority-hash.out)).
- `tests/guards/strike.rs` uses page traps to return different bytes to chosen reads. It depends on Linux on x86-64.
- `compiled.py` gives results that hold for the pinned compiler. Its running times vary from machine to machine, and AArch64 is examined from assembly.
- `moved` does not see joins of keys, lists and stores, since these joins pass through no meter. `slips.py` finds places by matching text patterns and makes no distinction between harmless and harmful slips. Adding a test to a crate changes the output of both.
