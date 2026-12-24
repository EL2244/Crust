# reshare-leak

This crate demonstrates how, in one step of a resharing protocol, the public verdict of a consistency check can leak key bits. The leak is explained in [key leakage through check outcomes](../../../ideas/across/key-leaks.md). The crate traces one coefficient of a key through a 2-of-3 refresh. The code implements the faulty receiving step, a repair that does not stop the leak, the correct repair, the attack, and tests that distinguish the three. Signing is not part of it.

## The refresh

Party 1 and party 2 each deal a fresh sharing, defined by a polynomial of degree 1 modulo $`q`$. To each receiver, a dealer sends a masked share. This is the value of the dealer's polynomial at that receiver plus a secret mask that dealer and receiver both hold, modulo $`q`$. The coordinator sums the masked shares the dealers address to party 3 modulo a larger prime $`P`$, and party 3 subtracts the sum of its masks from the result. A check follows, and all parties see its outcome: whether party 3 refused the masked share and, if it did not, whether its point lies on the sum of the two polynomials. An approval is the application's consent to one resharing, which may run as many as 64 times.

## Receiving steps and the attack

In the faulty step, the masked share minus the masks is lifted to its centred value modulo $`P`$. The late-refusal step refuses if the masked share minus the masks is $`2q`$ or more. The repaired step refuses if the masked share itself, with no masks subtracted, is $`2q`$ or more.

The attack aims its masked share at the boundary of each step, so that in the two leaking steps the honest mask decides on which side of that boundary the value falls. In the faulty and late-refusal steps, that boundary is the largest value of the masked share minus the masks that the step handles like an honest value. In the repaired step, it is the largest masked share the step accepts.

## Tests

The correctness test checks that a sum shifted by a multiple of $`q`$ produces the honest point or a refusal. The linearity test fails unless the result is affine in the masked share and no refusal depends on the masks. The indistinguishability test feeds the same masked shares into two worlds that differ in their keys but agree on everything the adversary sees. A pair of worlds is distinguished if the verdict on some masked share differs between them. As boundary values, this test uses the endpoints of each tested range and the neighbours of the honest sum.

## Adversary model

Party 2 and the coordinator are corrupt. Party 2 picks its polynomial after it has seen the masked share from party 1. Masks are uniformly random modulo $`q`$. The check is ideal, and its only output is whether the receiver refused, failed or passed.

## Running

    cargo run --release -p reshare-leak --example demo
    cargo test -p reshare-leak

All seeds are fixed, and the tests check each entry in the table below.

| | faulty | late refusal | repaired |
|-|-|-|-|
| honest runs that keep the key, of 1,000 | 1,000 | 1,000 | 1,000 |
| attack: runs passed, of 20,000 | 10,138 | 10,138 | 0 |
| attack: parities right among them | 10,138 | 10,138 | |
| bits learned in an approval of 64 runs, mean of 2,000 | 4.31 | 4.31 | 0 |
| correctness test (honest point or refusal): faults in 1,200 masked shares | 504 | 0 | 0 |
| linearity test: results not affine, in 3,000 masked shares | 782 | 0 | 0 |
| linearity test: refusals that depend on the masks | 0 | 184 | 0 |
| indistinguishability test on boundary values: pairs distinguished, of 32 | 0 | 0 | 0 |
| indistinguishability test on all 1,966,080 masked shares equal to the honest sum modulo $`q`$: pairs distinguished | 14 | 14 | 0 |

With no shift, all runs pass and the guess is correct in half of them. Within each distinguished pair, the two worlds differ on the verdict for a single masked share. The late-refusal step slips past the correctness test and the boundary values, whereas the linearity test and the full indistinguishability test flag it.

## Code layout

| Step | Function |
|-|-|
| the three receiving steps | `receive::receive_faulty`, `receive_late_refusal`, `receive_fixed` |
| dealing, check and offsets | `refresh::Dealer`, `verdict`, `honest_run` |
| the simulator of the verdict | `refresh::simulated_verdict` |
| the attack | `attack::rushing_line`, `aimed_word`, `pad_less_half_key`, `guess_is_even` |
| the receiving rule encoded in types | `typed`, with three forms that must not compile, as doc tests in `src/typed.rs` |
| correctness, linearity and indistinguishability tests | `tests/common/mod.rs` |

## Scope

The key is represented by one coefficient, so the crate reports bits learned and does not recover a complete key. A [Lean model](../../../lean/Obstacles/ReshareLeak/Statement.lean) states the three steps, the verdict and the attack over the integers, with [its theorems](../../../lean/Obstacles/ReshareLeak/Main.lean); no refinement proof links the code to it. The crate claims nothing about timing, nor does it erase secrets from memory.
