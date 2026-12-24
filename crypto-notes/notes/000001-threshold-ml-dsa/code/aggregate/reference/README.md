# aggregate-reference

## Overview

This crate is a straightforward verifier for two-layer Moraine, which aggregates ML-DSA-65 signatures. It is written from three specifications alone: [the scheme](../../../specs/moraine-two-layer.md), [the outer proof and shared tools](../../../specs/aggregate-proof-system.md) and [the inner proof](../../../specs/aggregate-inner-proof.md). A module follows one section of a specification and a function one step, with the names that the specifications use, so that text and code can be read in parallel. The [table below](#correspondence-with-the-specifications) spells out the correspondence.

No prover is part of this crate. Provers are found in [api](../api), and the repository's other verifier is [verify](../verify). Beyond the verification steps, the crate also tests what some of the fixed tables mean.

## Assumptions

Nothing in the crate runs in constant time, as all of its inputs are public. Callers must satisfy section 11 of the scheme.

The verifiers rely on fixed tables, which they never obtain except through `tables::load` and `inner::Tables::load`. These functions tie each file to the key or digest that the specifications print for it, and make no claim about what the tables state. `tables::load` ties the entries of a list and not its bytes: templates that no term names also load, up to $`2^{23}`$ entries in all templates.

Lean proves what the tables state, on copies of the tables held in Lean:

- the slot circuit, by [`Aggregate.Circuit.slot`](../../../lean/Aggregate/Circuit/Main.lean);
- the wirings, by [`Aggregate.InnerProof.rounds`](../../../lean/Aggregate/Inner/Main.lean);
- the outer circuit, up to a collision of the inner hash or a false fold, by [`fidelity`](../../../lean/Aggregate/Built/Main.lean).

The third theorem depends on [three premises](../../../lean/Aggregate/Built/Statement.lean): three tests on the term lists, distinct keys for the systems and a registration that runs ExpandA. [A script](../../../lean/run/aggregate-kernel.sh) proves the three tests in Lean's kernel on the bytes of the lists of all twelve systems ([its record](../../../lean/run/aggregate-kernel.last); see [premises tested by programs](../../../lean/BOUNDS.md#premises-that-a-program-tests)). Another script connects those lists with the files used by this crate. [`lean/ties/test/aggregate-unpack-run.sh`](../../../lean/ties/test/aggregate-unpack-run.sh) proves in the kernel that the packed lists of [verify](../verify), from which the tests of this crate take their files, decode to the lists read by the three tests. One of the three tests matches tables 8 to 13 against the slot circuit, wirings and omega defined in Lean. The slot circuit cuts SampleInBall in the way section 4 of the scheme does. On words that obey the cut, SampleInBall is done within 264 bytes of its stream, or within 136 if $`M'`$ has 72 bytes or more ([`capOf`](../../../lean/Aggregate/Circuit/Statement/SlotMeaning.lean#L26)). The verifier in the game places no bound on how much it reads, so the circuit does not capture a challenge that needs more bytes.

Two things are taken on trust: that Lean's copies of the inner proof's [`Kw` and `clear_at`](../../../specs/aggregate-inner-proof.md#1-parameters-and-round-forms) equal their files, and that `vk`, a constant here, is the hash of the data that [the specification](../../../specs/aggregate-inner-proof.md) names.

## Usage

    cargo run --release -p aggregate-reference --example demo   # verifies an aggregate and checks an inner proof
    cargo test -p aggregate-reference
    cargo test -p aggregate-reference -- --ignored              # long lists and sweeps
    cargo bench -p aggregate-reference --bench rows

An aggregate check takes 0.35 to 0.47 s with one inner proof and 0.66 to 0.91 s with four, varying with the size of the list (in [the measured rows](../../../benchmarks/rows/moraine-two-layer.jsonl), the rows with verifier = reference, and [the costs](runs/costs.txt) for four). A build for the Xeon 8488C checks an inner proof in 0.54, 0.60 and 0.84 s at $`2^8`$, $`2^{10}`$ and $`2^{12}`$ slots ([`reference-inner.rs`](../api/examples/reference-inner.rs) with [its run](../api/runs/reference-inner.txt)), and the default build checks one at $`2^8`$ in 0.53 s ([the costs](runs/costs.txt)). `tables::load` runs once for a given list and spends 0.6 to 1.0 s when the list is on one inner proof and 2.1 to 3.0 s when it is on four, using up to 0.4 GB of memory ([the costs](runs/costs.txt)).

The slowest step is Register. It is single-threaded and uses a number-theoretic transform, and a shard's key table has $`2^{22}`$ rows no matter which keys the shard holds. On one core of a Xeon 8488C, Register runs for 41 s in 0.55 GB of memory at $`2^8`$ slots, 50 s in 0.64 GB at $`2^{10}`$, and 84 s in 1.0 GB at $`2^{12}`$ ([the costs](runs/costs.txt), from [`examples/costs.rs`](examples/costs.rs)); the longest list, with four shards, also tops out at 1.0 GB.

## Correspondence with the specifications

| Step | Function |
|-|-|
| Register, Rebuild, Open (scheme 5) | `register::register`, `register::rebuild`, `register::open` |
| The key table and com (inner 3) | `register::key_rows`, `register::commit_shard` |
| Messages, code, md (scheme 4, 7) | `message::words`, `message::code`, `message::digest` |
| VerifyEach, Verify (scheme 9) | `aggregate::verify_each`, `aggregate::verify` |
| CheckInner (scheme 10), its pinned files (inner 12) | `inner::check_inner`, `inner::Tables::load` |
| Fields (tools 1) | `field` |
| Inner hash, transcript (tools 2) | `inner_hash::hash`, `inner_hash::Transcript` |
| Outer hash and the oracles (tools 3, scheme 3) | `oracle`, `outer_hash::Rounds` |
| The code (tools 4) | `code::enc`, `code::over` |
| Tab, term lists, a system's key (tools 6) | `tables::TermList::tab`, `tables::parse`, `tables::load` |
| OuterVerify, steps 1 to 8 (tools 7) | `outer::outer_verify` |
| Keccak by layers (tools 7.1) | `outer::keccak::keccak` |
| Points, Halves and Open (tools 7.3) | `outer::opening::points_and_halves`, `outer::opening::open` |
| Msg and MM (tools 8) | `message::msg`, `message::mm` |
| Round forms (inner 1) | `inner::rounds::Run` |
| The start, Sample (inner 4) | `inner::start`, `inner::opening::sample` |
| The ring check (inner 5) | `inner::ring::ring_check` |
| The arithmetic table, R0 to R8 (inner 6) | `inner::arithmetic::arithmetic` |
| The link and link 1 (inner 7) | `inner::link::link`, `inner::link::link_one` |
| The Boolean half (inner 8) | `inner::boolean::boolean` |
| The opening (inner 9) | `inner::opening::open` |
| The claims that leave (inner 10) | `inner::claims` |
| What omega and the wirings mean (inner 5 to 7) | `meaning::check_omega`, `meaning::check_program` |
| What T and Kc mean (inner 2, 8) | `circuit::Circuit::decode`, `circuit::Circuit::run` |

## Testing

The crate has no function with a refinement proof to a Lean model. The evidence for the code comes from its tests.

The tests work through [the shared vectors](../vectors) for this form case by case. When an aggregate is rejected, the check it fails must be the one at which [the other verifier](../verify) fails. Also covered are the specifications' known answers, the twelve keys, `meaning` on all six term lists, and `circuit`. In the other verifier the term lists are expanded into the plain form, and `tables::load` connects them to the printed keys.

## Limitations

- Table 0, the outer circuit, has no test in the crate. `circuit` executes T and Kc on sampled signatures and on altered copies of them, with FIPS 204 as the reference. A long test ([`tests/circuit.rs`](tests/circuit.rs)) takes out a tenth of the terms of T and all the terms of Kc, one after another. It fails unless fewer than 4% of these removals escape the checks (those acting on positions that SampleInBall cannot reach, or on bits that nothing reads). The terms that count hints are all necessary.
- The vectors store aggregates of systems 16, 18, 22, 24, 48, 50, 52 and 54, and one inner proof, which has $`2^8`$ slots. In AVX-512 builds, the tests of [the provers](../api) feed this verifier new aggregates under each of the twelve systems, and inner proofs at the three sizes.
- `meaning` exercises tables 10, 11, 12 and 13, together with Kw and clear_at, using random points and the slot counts it tries. The probability that a wrong table passes a trial is at most $`2^{-9}`$: four rows and two signs may match, each with chance at most the degree cap $`2^{10}`$ times the largest mass $`2^{-22}`$ of a drawn limb ([`meaning.rs`](src/meaning.rs)). By default, all counts are tried on one list at $`2^8`$ slots, and three counts on each of the others. A long test (`--test meaning -- --ignored`, 1.5 hours or so on one core) goes through all six lists and performs eight trials at each count.

See also the [page](../../../ideas/aggregate/moraine-two-layer.md) and the [measured rows](../../../benchmarks/designs/moraine-two-layer.md).
