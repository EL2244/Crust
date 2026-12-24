# One signer's proof per payment: the prototype

This implements the design from [the page with that title](../../../../notes/signing/signer-proof-payments.md), on top of [the prover of the recursive design](../../../shared/recursive-proof/) and [the key proof](../../../shared/key-proof/). The devices are implemented in software, and the chain is a toy.

| File | What it holds |
|-|-|
| `registry` | The 15 circuits. Thirteen have the baseline's relations. The link (id 11) and the merger (id 12) are new |
| `statement`, `validator` | The words that validators compute, rule (O), and the tests for riding payments, lists and blocks |
| `witness` | Witnesses of the link and the merger |
| `device`, `host`, `merge` | The device's rule, the plan's file with the host's rule and its cache of links, mergers and block provers |
| `world` | Wallets of each kind on a toy chain |
| `ideal` | A stand-in for the prover that only evaluates the relations, and names the rules that fail |

[A Lean program](../../../../lean/signing/signer-proof-payments/tools/) prints the relations of the link and the merger from the statements that the mechanical check looks for. These relations are stored in `parts.tar.xz`. Chk, the page's verifier of key proofs inside a circuit, is taken from the key proof's crate, and the check tests it against the text in Lean.

## Running it

You need AVX-512. `run.sh DIR` writes the circuits to `DIR` (1.5 GB with the baseline's) and all outputs but the last two, in about 20 minutes.

- `circuits.out`. Hash calls and rows of each circuit.
- `orders.out`. Proposition 1: every order of value steps, links and approvals for each kind of account, new versions without a new approval, and then merges, cuts and a block. All proofs are real.
- `cheats.out`. A forced prover breaks one rule at a time, mostly to steal. Each attempt is repeated on circuits laid out without that rule. The link's rules have their numbers in [`HeadGates.lean`](../../../../lean/signing/signer-proof-payments/RecursiveNode/HeadGates.lean) and [`LayoutGlue.lean`](../../../../lean/signing/signer-proof-payments/RecursiveNode/LayoutGlue.lean), and 0 is the lift, which moves the input proof to a later anchor.
- `properties.out`. (Z), (C) and (D), idle slots, repeats of dummies, the device's refusals and the validators' own tests. In the lines on validators, only the riding payment and the list should be accepted.
- `checks.out`. `checks.sh DIR/ours` runs the check in Lean on the 15 circuit files, and then on files with a rule left out. After that, Lean's validator judges a chain from genesis with payments of each kind, and the two forms in the pool.
- `times.out`. `times.sh DIR` on one core of a Xeon Platinum 8488C.

## Choices that the page leaves open

The plan word and the calls keyed by it use the ledger's hash under the tag 1075. The plan's random words and the steps' randomness are derived as in the baseline, as Section 5 of the page describes. Idle slots hold the key proof whose inputs are all zero. A block prover can take up to ten riding payments through the merger, `mg` and `mv`, and any number through the wide circuits, 320 to a pass. The timed blocks use the wide circuits from six payments up.

## Where it stops

There is no network, no wallet program and no persistent file. Transparent parts are reduced to a coin's name. The tests of (C) do not reach corner cases of the challenges.
