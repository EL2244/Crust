# The four proof systems: errors, and checks on the circuits

These programs go with [the four proof systems of the logged ledger](../../../notes/systems/logged-ledger-theorems-soundness.md). Each folder's `run.out` is the output of `bash run.sh` there.

`approval_errors.py` computes the rows, the three round errors and the size in wire form of the approval proof in Section S3. It needs only Python 3, and `approval_errors.out` is its output.

The two folders run the mechanical checks of Sections S2 and S3 on the circuits of [the chain](../logged-design/chain), at the capacities 128, 256 and 512. They need what the chain needs. Each check is also run on tables with planted faults, which it must refuse.

## `tables/`: the group and approval proofs

These checks read the tables that a type's digest covers, in both stages.

- The census, [`test_census.cpp`](../logged-design/chain/payment/test_census.cpp) of the chain, starts from the witness bits and shows that the equations fix every other bit that is read (Lemma S2.2). Leaving out a family of equations leaves bits unfixed.
- `group_tables.py` checks that the equations have distinct monomials and independent weights, that each polynomial has one position and one multiplier, and that no masked entry is read (Lemma S2.1). It also follows the AES rows symbolically against FIPS 197 (`fips197.py`).
- `approval_tables.py` checks that the approval proof's forms are the maps of FIPS 197, and checks the constants of its gate.

## `slots/`: Check in a slot of a merge proof

`slots.py K` lays each of the five kinds into a slot of each merge proof, and reads the slot's equations off the prover one monomial at a time (`probe.cpp`). Build the chain with `KS="128 256 512"` first.

- The gates equal the list of S2 (`gates.py`) at a random point, four rows hold a call, the packing is that of S2, and each symbol of the group's tables is a gate, which is condition (Al) of Lemma S2.4.
- The equations that carry a cell's coins are solved call by call. The symbols that stay free are as many as a body holds, with its hints and idle siblings, and those left as tests are the digests.
- On a random body, each remaining equation takes the value of exactly one test of Check. For groups and approvals the tests and hashed strings come from the chain's Python verifiers (`reference.py`). For merge proofs they come from the library's own Check.
- Each entry of the wide row is tied under a monomial of its own, and the idle ones are tied to 0.
- The cells and monomials are those of the Lean tables. Lean's concrete table for a group has columns of 8 blocks, which no capacity of the chain has, so there we compare with its rule. Lean also gives a monomial to the test that a record's depths and lengths are in range, which the chain's validators make on the log.

The gates, the packing and (Al) read no record. The other checks use one record of each kind. `calls.py` counts the calls of Check by capacity.
