# Code for the Keccak instance of merging and cutting proofs

These programs go with [A complete Keccak instance for merging and cutting proofs](../../../notes/recursion/merging-cutting-proofs-instance.md). Run them with Python from this folder. The output of `NAME.py` is stored in `NAME.out`.

Three of them compute the page's numbers.

- `counts.py` counts the hash calls that it takes to check a merge proof with two or four slots, and evaluates the round errors of the spend and approval proofs (Corollary S4).
- `four_slots.py` computes the round errors and log bytes of the four-slot merge proof, and the extraction bound with that type added, for classical attackers and ideal oracles. It also prints how many wrong columns each leaf's decoder can forgive. It imports [the shared bound](../../shared/merge-bound), which needs NumPy.
- `final_proof.py` counts the hash calls in the slot of a payment (Proposition S8). For each parameter set of the final proof, it computes the errors of Theorem S11, the bytes and the cost of Unseal.

The others test the constructions of Parts 1 to 6. Each test has a control, a deliberately weakened variant that should fail.

- `slot.py` is a library with one slot at full size: twelve-round Keccak, the 196 gates, the conditions E0 to E10, the predicate on anchors, and Check computed directly for comparison. The child's body is solved for from random data. Slots over proved bodies are tested in [the prototype](../oracle-free-merging).
- `slot_edits.py` runs that slot on two honest witnesses and 144 edited ones. Each line gives the edit, the equations that it breaks, and what Check and the predicate say of the word. The last line is the control: with one tie left out, an invalid word meets all the equations, and the line is marked `UNSOUND`. The full run is long and uses every core, and `slot_edits.py FIRST LAST` runs a range of cases.
- `eight_rounds.py` runs the eight-round merge proof of Theorem S5 with two slots, over fields of 16 and 256 elements. The cheating provers that it tries pass at a rate of at most 0.12, where the errors of rounds 2 to 7 sum to 0.127. The control sums check (4) over the slots, and a dead slot then forges almost every time.
- `size_rule.py` tests the size rule of Lemma S7 under all cuts, on trees up to height 2 and a sample at height 3. The control hashes sizes only inside names.
