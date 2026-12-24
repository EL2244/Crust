# The VOLECommit circuit

VOLECommit is the first step of FAEST signing. Nearly all of the work of presigning goes into it. It expands a secret root into a tree of AES keys, commits to the leaves, and derives from the leaves the VOLE correlation and the masks (with their tags) used by the proof.

The function `tf_circuit::vole::vole_commit` evaluates Fig. 6.2 of the FAEST v3 specification inside the arithmetic black box (the trait `tf_mpc::Abb`), starting from a root `r` sampled by the black box. It sets `u_hi = PRG(r, iv, 2^31 - 1)` just as a single signer does. Its outputs coincide with those of `faest::vole::commit` whenever `r` and `iv` are the same. It contributes no assumption and no error term beyond those of the backend, since it is built from the gadgets of the paper's section "The circuit and its listings", which meet its conditions on a valid listing; `tf-circuit/tests/vole.rs` tests the outputs and `tf-circuit/tests/masks.rs` the masks. When the [round price](fewer-rounds.md) is 0 it reveals nothing. When the round price is higher it reveals only uniformly masked values.

## The circuit

The non-linear components are the AES S-boxes and the 624 calls of `H_5` (`keccak.rs`). When Even-Mansour is not used, the hash in a leaf commitment is linear, because its key is public.

Each S-box is a tower-field inversion (Canright, CHES 2005) built from one GF(16) product, one GF(4) product, a GF(4) scalar times two elements and a GF(16) scalar times two elements. These give 18 output bits in all, at depth 4. [Masked layers](fewer-rounds.md#the-s-box) use a different S-box circuit.

The key schedule and the state are evaluated in parallel. Each level of the tree therefore needs 10 S-box layers, and the leaves need 10 more (20 in the sets without Even-Mansour). These layers are shared by the presignatures of a batch. If the shares of a layer exceed 64 MiB at a party, the layer is evaluated in several parts. Splitting it adds rounds.

Counter-mode blocks under a common key share every S-box in rounds 1 and 2 that receives the same input in both blocks. S-boxes that no output depends on are left out. The wiring is built from the actual public blocks. Carries in the counter or the tweak therefore need no special case, and the number of S-boxes varies slightly with the IV. The table lists the counts per presignature for an IV without carries. The test `sbox_counts` in `tf-circuit/tests/vole.rs` prints the S-boxes; `cargo run --release -p tf-cli --example counts` prints the rounds at a round price of 0, four per layer.

| Set | Layers | S-boxes |
| --- | ---: | ---: |
| EM-128f | 130 | 3,379,767 |
| 128f | 140 | 5,008,695 |
| EM-128s | 160 | 33,138,486 |
| 128s | 170 | 49,246,006 |
