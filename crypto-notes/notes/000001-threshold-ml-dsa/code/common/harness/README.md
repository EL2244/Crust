# harness

The tests, demos and benchmarks take their shared tooling from this crate. Its centrepiece is a simulated network that counts rounds, bytes and processor time, applying the same rule to all designs so that their costs are comparable. It also contains three public ML-DSA verifiers, as well as the benchmark rows, seeds and vector files. Design libraries do not depend on it. [The benchmarks](../../../benchmarks/README.md) state the counting rules.

## Assumptions

A benchmark must pass every message that the coordinator reads through a round, unless it counts the message with `unasked`, and must check each signature before it counts it: `signed` checks nothing, and `signed_stock` checks with the stock verifiers first.

## Running

    cargo test -p harness
    cargo run -p harness --example list
    cargo run -p harness --example list -- rows quick
    cargo run -p harness --release --example calibrate    # how steady this machine's timings are

The example `planted` is a control that `ct.sh` runs.

## Interface

| Item | Use |
|-|-|
| `Meter` | `begin` a phase, then `round`, `deliver`, `local` and `coordinator`; `signed`, `attempts` and `store` log results; `tamper` edits or drops messages; `hosted_by` counts the coordinator's bytes and time to the party that runs it |
| `Meter`, for drivers whose messages or phases depart from what the rules count | `restart` begins a phase that adds no run, and `book` counts work under another phase (a late refill uses both); `unframe`, `unheard` and `unasked` correct bytes; `idle` keeps a party out of the mean time unless that party works in another stretch of the row's phases; `with_long_steps` runs each step in parallel at its first time |
| `meter` | `charge` adds time that the clock of a call does not see; `measured` gives the clocks' time for a call, without its charges, so that other calls can charge it; `thread_time` times a call outside a meter |
| `bench` | `report` prints the rows of several runs; `Row::time` and `Row::exact` add single figures; `cells` parses the arguments; `threads` is the size of rayon's global pool |
| `stock` | `assert_verifies` and `assert_refused` against `ml-dsa`, `fips204` and `aws-lc-rs`; `Signer` for ordinary keys |
| `hostile` | `campaign` replays a run for 20 seconds, altering one message at a time, and reports panics, large allocations and runs that never finish; `campaign_for` runs for a time that the caller gives, and `HOSTILE_SECONDS` overrides both; `altered` tells a run which message changes |
| `seed` | fresh seeds (the first draw and each panic print the value of `HARNESS_SEED` that gives them again), fixed seeds for tests, and names of temporary folders |
| `Vectors` | checks computed values against a file; `WRITE_VECTORS=1` writes the file anew |

## Verification

None of the code here is formally verified. The tests in [meter.rs](src/meter.rs) and [bench.rs](src/bench.rs) check how rounds, bytes and time are counted.

## Limitations

The network adds no delay or loss of its own.

Replays are faithful if the calls for fresh seeds that share a name arrive in the original order and the run consults no clock. Within a process, all calls of `fresh` use the same name, regardless of the test or thread that makes them. Each process gets the same fresh seeds whenever `HARNESS_SEED` is set to a non-empty string.

Bytes counted by `unasked` and `unheard` skip the rounds, which leaves those messages invisible to `tamper`, the transcript and a campaign. A campaign counts the memory used by the thread that runs the replay, and not that of threads that a party starts. A block that another thread allocated and this one frees lowers the count of bytes held, down to zero. The only unsafe code in the crate is the allocator `hostile::Watch`.

The `aws-lc-rs` interface is restricted to the empty context, so two verifiers check a signature under any other context.
