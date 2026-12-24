# Real payments for the block prover

`releases.sh` makes distinct payments on one made-up chain, proves them with a wallet prover of the flat design, and writes the records that [the block prover](../keccak-block-proof/) and a validator read. For example,

    bash releases.sh w 256 32 out

writes 32 payments of set W with $K=256$ epochs. The parameter sets, which the provers' pages define, are `base` and `middle` ([prover](../../systems/flat-ledger-theorems/)), `w` and `pins` ([prover](../../quantum-proofs/quantum-ledger-reductions-set/)), and `a` and `a-s0`, which are set A with the standard signer and with ours ([prover](../../short-proofs/shorter-proofs-priced/)). Names such as `middle-key-wide` select [the six-round proof with the key or with pins](../../quantum-proofs/quantum-ledger-reductions-segments/). `BLAKE2B_CHAIN=1` selects the other build of [the oracles](../flat-oracles/), and `JOBS` sets the number of processes.

Each payment has two inputs, a payee, change and a memo of 1,168 random bytes. Keys and payments come from the payment's number as a seed, and every host has the same fixed key for its randomness. `release.c` calls the prover. The script compares every record with the weights of the prover's library and runs a direct Check on it. It needs what the provers need.
