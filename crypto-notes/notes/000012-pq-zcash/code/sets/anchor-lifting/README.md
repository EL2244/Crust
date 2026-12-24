# Hiding a payment's anchor without recursion

Programs for [the page of the same name](../../../notes/sets/anchor-lifting.md). They need Python 3 with numpy, and the prototypes need what [the group proof's prover](../../shared/group-proof) needs. Run each in its own folder with `PYTHONHASHSEED=0`. A file `NAME.out` is the stored output of `NAME`.

## The two prototypes

Both are circuits for the prover in `../../shared/group-proof`, with a group proof's parameters and grinding bits. They share `list_rows.h`, which holds the constraints for hash calls and a checker that tests all equations on a witness. In each folder, `generate.py` makes synthetic digests and slips with its own hash code. A run makes and checks honest proofs, and then tries false witnesses and statements against the constraints. It also proves the false witnesses, at 128 lines for the head proof, and checks that each proof is refused, and accepted once the constraints that catch it are left out.

| Program | What it does |
|-|-|
| `lift-proof/run.sh N LIVE REPS ENC` | The lift proof (Section 2) with `N` lines, of which `LIVE` are live. `ENC` 1 adds the first stage's encrypted witness (Section 6). The stored outputs are for `1024 910 3 0` and `1024 910 3 1` |
| `head-proof/run.sh N LIVE REPS` | The head proof (Section 9), without the seam type or long rings. The stored outputs are for `128 120 3` and `1024 910 3` |
| `times.sh` | Sizes, hash calls and times of both, at several sizes, on one core |
| `block_times.py` | Times of the logged design's second-stage block proof, over a top and up to 1,250 heads, on one core. It needs the libraries that `KS=256 bash build.sh` makes in `../../systems/logged-design/chain`, and a stack of 256 MB (`ulimit -s 262144`) |

The prover has room for only a few *ports*, the values that travel in a proof's body. So the encrypted lift proof takes its ciphertext, salt and tag as public inputs, and the run adds their bytes and hash calls to those of the body. Its statement leaves out the digest of the notes, which no constraint reads. Both provers draw their seed from a hash of the whole witness, and the generators use a fixed seed. The last line of a run names the constraints that no false witness fails alone. That is the parity of the one-hot vector: without it, a line could select no word of the table, but would need a hash call with output zero. At 128 lines the head proof's run also flips bits of the witness table and lists those that no constraint reads; the listed ones lie in unused parts of their rows.

## Prices and bounds

| Program | What it computes |
|-|-|
| `lift_price.py` | On-chain bytes per payment when lifted and when unlifted, and the extra work (Sections 6 and 7) |
| `late_names_price.py` | The saving from late nullifiers (Section 8) |
| `head_price.py` | Bytes and seconds with a head proof (Section 9) |
| `head_bits.py` | The bound on supply integrity with head proofs, in bits |
| `checks/head_bits_lagrange.py MODE CAP T PAIRS` | The same bound by another optimization, and the bound with no word item. The stored output is for `noword 999 1 "[(-2,0)]"` and `62 240 1 "[(6.5,350)]"` |
| `wait_bits.py` | A simulation of how much an anchor tells, with and without rounding (Section 4) |

The first three give changes against the logged design. They share `inputs.py`, which loads the byte model in `../../shared/logged-design`, the figures in `times.out` and `block_times.out`, and the times of merge proofs in `../../systems/logged-design/chain/times.out`. Block proofs grow in steps, so each change is averaged over neighboring block sizes. The quantum figures of Section 6 come from `quantum_bits.py lift` in `../../zero-knowledge/logged-design-hiding-proofs`.

## Toy models of the rules

These use ideal proofs, ideal hashes and small constants. They place their notes directly, with no coinbase. Each has controls, which drop one rule and search again.

| Program | What it searches |
|-|-|
| `respend_pairs.py`, `respend_branches.py` | All pairs of spends of one note under V2′ and the window rule, also for new validators and across upgrades |
| `anchor_binding.py` | All witnesses of a two-group octet, for a false or expired root (step (0)) |
| `checks/rule_controls.py` | Forged roots against the checks of a line, and a negative epoch index |
| `checks/cut_rules.py` | Cuts, pieces, padded windows and the reading of residues |
| `head_seam.py` | Pairs of spends around the seam |
| `head_covers.py NC PLACE` | Malicious blocks against V6″. The stored output is for `2 1`, `6 1` and `2 0` |
| `head_pieces.py`, `head_two_bundles.py` | Rings split over several head proofs, on the toy chain of `head_model.py` |
| `checks/border_layouts.py` | All small layouts of rings over head proofs, for a link that nothing checks |
