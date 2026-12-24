# fuzz

Coverage-guided fuzzing of the crates with libFuzzer. It covers the crates' outside inputs, namely signatures, aggregates, stored state and the messages of complete protocol runs. The [stored runs](#results) find no panic, no hang, no outsized allocation, no false signature and no difference from an independent verifier.

## Running

It needs Linux and cargo-fuzz, and builds on the pinned stable compiler.

    cargo install --locked cargo-fuzz@0.13.2
    bash run.sh targets 600             # seconds for each target
    bash run.sh campaigns 600 rime      # seconds for each campaign of the crate; with no crate, all of campaigns.txt
    bash run.sh control 600             # planted faults, each of which must be found

An input that fails stays in target/work/found, under the name of its target or campaign. Pass the file to the target's program to replay it, or for the campaign CRATE.FILE.TEST.N run

    FUZZ_CAMPAIGN=N FUZZ_ARGS=INPUT RUST_MIN_STACK=67108864 target/work/CRATE.FILE --exact TEST --nocapture

## Inputs

Valid strings are long; most of their bytes are values on which no parser branches. Hence an input is a short list of edits to one valid string: write, add, insert, delete, cut, extend, fill, resize a field with its length, or take bytes of another valid string ([edit.rs](src/edit.rs)). The fuzzer prefers small numbers, and places near an end or near an earlier edit.

## Targets

In each target honest bytes must pass and no bytes may cause a panic.

| Target | What it reads | What else must hold |
|-|-|-|
| [mldsa](fuzz_targets/mldsa.rs) | keys and signatures of the three sets; under a key with $`t_1 = 0`$ the hash is made to fit, so that the tests of form and size decide | the verdict of ml-dsa, fips204 and aws-lc-rs, and at ML-DSA-65 of aggregate/list |
| [header](fuzz_targets/header.rs) | headers of four forms of two-layer Moraine, under their own identifiers | the verdict and the refusal of the reference verifiers |
| [aggregate](fuzz_targets/aggregate.rs) | aggregates of these forms | one answer from the build with the feature vector and the portable build; the signers or the kind of refusal of the reference verifiers |
| [flat](fuzz_targets/flat.rs) | objects and headers of eight forms of flat Moraine | the signers or the kind of refusal of the reference verifier |
| [rime](fuzz_targets/rime.rs) | descriptions and recovery data of nine suites, confirmed data of one | only honest bytes give a group or a signer |
| [nilas](fuzz_targets/nilas.rs) | lists, certificates, credentials, statements and terms | only honest bytes certify a key; terms write the bytes from which they were read |
| [moulin](fuzz_targets/moulin.rs) | committees, shares, tasks, marks and key files of majority, helped and unaided Moulin | shares and keys write the bytes from which they were read; only honest marks and key files pass |
| [moulin_full](fuzz_targets/moulin_full.rs) | committees, stored keys, reports and tasks of moulin/majority-full | only the honest file gives a key |
| [frazil](fuzz_targets/frazil.rs) | profiles, orders, groups, shares and the stored keys of seed-engine | values write the bytes from which they were read; only the honest share fits its keys |

## Campaigns

The tests named hostile replay a run with one message changed, from a fixed list of changes ([harness](../common/harness/README.md)). Here libFuzzer replaces that list, and each campaign of these tests becomes a target. [run.sh](run.sh) copies the workspace and applies [copy.patch](copy.patch), which passes a campaign to [replay.rs](replay.rs). The honest run is played once and leaves paused copies of the process. For each input the nearest copy forks a worker, which edits the message, finishes the run and performs the checks of the test. An input may also make the same edits in the coordinator's later messages of that step, except in the crates that [campaigns.txt](campaigns.txt) marks single.

The patch loosens three checks, for changes that the fuzzer finds and the designs allow. Where a list for unregistered keys [repeats an entry](../../specs/unregistered-keys.md#8-what-the-caller-must-know), other bitmaps name the same entries. In moulin/majority-full a party whose complaint is converted into a message of the round may be found silent. In a resharing of moulin/unaided, a coordinator that gives all new parties the same false hash of unread fields in the signers' last reply alters only the name of the sharing. In frazil the patch also makes parties refuse a legal order for a larger batch than the caller's, since the bound on memory comes from the honest run.

## Results

| Run | Size | Outcome |
|-|-|-|
| [targets](runs/targets.txt) | 15 minutes each on x86-64 and 10 on AArch64; from 20,000 inputs (flat, aggregate, rime) to 57 million (header) | no failure |
| [campaigns](runs/campaigns.txt) | 268 campaigns of 48 crates (264 on x86-64, those of rime-earned on AArch64), 5 minutes each, 4.0 million inputs; the median campaign tries 6,035 inputs, and ten try fewer than 200. 96 of the 264 again on AArch64, 2 minutes each | no failure |
| [control](runs/control.txt) | 21 planted faults: ten in the crates under the targets, four under campaigns, and seven in [small runs](planted.rs) that need three changed bytes | all found; nothing found in the run with no fault |

The processors are named in the records. Each fault that [planted.tsv](planted.tsv) plants in a crate needs one edit. The search is random, and a control of ten minutes can miss one of the faults that need three bytes.

## Limitations

- An edit has no key. Since it does not pass a tag or a signature, what lies behind one is reached only with honest bytes. That part is covered by the plays with cheating parties in each crate's tests.
- A campaign tries hundreds of inputs per second on short runs and less than one on the longest, whose result is a small sample. A fault that needs several exact changes deep inside a string is likely out of reach. A campaign gets coverage counters but no record of comparisons; the counters omit the crates that [counters.sh](counters.sh) names and those from crates.io. Memory is compared with the bound when a run ends. The bound is four times that of the honest run.
- Excluded are the crates that campaigns.txt does not list (the provers, the experiments and the Commonware crates among them), ignored tests, and campaigns in files with other names.
- Some forms of Moraine accept [another value of the last nonce](../experiments/attacks-aggregates/README.md). A long run may find one, and if it does, it reports it as a failure.
- The builds use no sanitizer. Code that picks vector instructions at build time runs in its portable form.
