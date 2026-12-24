# The tower design's ledger

Code for [the tower design](../../../notes/systems/tower-specification.md): its rules as a Rust library with no dependencies, the circuits of the two statements, and programs that run wallets, devices, a miner and a validator on one chain.

    bash run.sh tests attacks payments    # a few minutes, Rust only
    bash run.sh compare                   # with Lean, after lake exe cache get in ../../../lean
    bash proofs/shared.sh                 # the provers and the circuit file
    bash run.sh chains blocks             # about 40 GB of memory
    bash lockstep.sh                      # with Lean
    bash times.sh                         # one-core times

## The library

The modules in `src/` follow the sections of the specification, and every check has its label there. A labeled check can be switched off for a negative test. All keys, coins and masks come from fixed seeds, apart from the salts and masks of batches and blocks, and nothing is constant-time.

| Module | Sections |
|-|-|
| `net`, `tree`, `blake3`, `keccak` | Notation, parameters, tags and the table of branches (0, 16, 18) |
| `statement`, `history` | Notes, descriptors, V, S, lifts, epoch trees and reads (1–6, 10, 13) |
| `device`, `signer` | Requests, accounts, quorums and [the signer](../../../notes/signing/stateless-hash-signer.md) (7, 15) |
| `bundle`, `wire` | Identifiers, stamps and bytes (8, 11, 17) |
| `state`, `node`, `tower` | Anchors, consensus rules, undo and the back end's Check (9, 12, 20) |
| `wallet`, `policy`, `archive` | Plan, Prove, Accept and the defaults (14) |
| `pool`, `lockstep` | The transparent pool as a slot, and two virtual actions (15) |
| `vars`, `backend`, `synthetic` | Witness files, provers, and chains from a seed |

At the standard parameters the slot for virtual actions is empty. So is the payment protocol: notes reach their owners through a common mailbox. The transparent pool meets the duties of Section 15 with coins locked to single keys of the signer, in a format of its own. A header is reduced to its three words for the ledger. A node and a device run one branch. `table_ok` tests a table's parameters, and the circuit digest is left to the block proof's loader. The feature `graded` switches to the parameters and the signer of [the graded tower](../../../notes/short-proofs/graded-tower-seal.md).

## Programs

- `tests` checks known answers for the hashes, the signer, wire sizes, size limits, the table of branches, the rule for a stamp and a light host. It tries every second spend and rolls back every block on small parameters, under both window rules of Section 13.
- `attacks` plays 173 traces against the statements, the rules, the device, the pool, the virtual actions and the spread rule of the graded tower, at the standard parameters and at two small sets. Each is refused with all checks on, and taken once the named checks are off. Here signatures in S are ideal. Most traces follow `AttackTraces.lean` in [the Lean model](../../../lean/shared/recursive-ledger/).
- `payments DIR` writes the witnesses of 6,144 distinct payments on one synthetic chain, with the list, the table of anchors and the block. Options are listed at the top of its source. A witness file has six 64-bit words for each index of Lean's variables: a word, a number and a bit.
- `altered DIR` writes true and false variants of these witnesses, with the library's verdicts, for the test of the circuits.
- `vectors` and `lean/Compare.lean` compare the library with the Lean model at the standard parameters: statements on honest witnesses, signatures, a chain of 12,888 blocks with its headers, plans, lifts, accounts, and verdicts on altered blocks.
- `chain` runs a chain from genesis. It covers deposits, withdrawals, old and new notes, shared accounts, raised fees, drops, reorganizations, restores and a light host, and it offers clones' spends, servers' lies, false witnesses and altered blocks. Blocks of filler, which fill the epoch trees, are taken without proofs. With `script=tower.sh` all other proofs are real, at four levels; without it they are ideal. The two saved runs span 9.9 and 13 years, each with one epoch at 80 payments a second.
- `lockstep.sh` compiles V with the actions LOCK and STEP of [the forgetful wallet](../../../notes/wallets/forgetful-wallet-payments.md), tests the circuit in Lean, and proves three payments that use them.

## Circuits and proofs

`circuits/` compiles and fills the circuits of V and S. `proofs/` proves payments with [the wallet proof](../../shared/wallet-proof/) and batches them. `proofs/relay.cpp` tests that a wallet proof's last five nonces are the least that win, and `blocks.out` has its verdicts beside the sizes of two blocks. `times.out` has one-core times, with epoch trees of a few hundred to a few thousand words. [The block proof](../../short-proofs/short-tower-block/) and [the circuit file](../proof-tower-machine-checks/) have their own folders.
