import Graupel.Flat.Tamper.Proof.Agrees
import Graupel.Flat.Tamper.Proof.Asked
import Graupel.Flat.Tamper.Proof.Blocks
import Graupel.Flat.Tamper.Proof.Counts
import Graupel.Flat.Tamper.Proof.Ending
import Graupel.Flat.Tamper.Proof.Fresh
import Graupel.Flat.Tamper.Proof.Join
import Graupel.Flat.Tamper.Proof.Known
import Graupel.Flat.Tamper.Proof.Last
import Graupel.Flat.Tamper.Proof.Locks
import Graupel.Flat.Tamper.Proof.Mirrors
import Graupel.Flat.Tamper.Proof.Mus
import Graupel.Flat.Tamper.Proof.Order
import Graupel.Flat.Tamper.Proof.Padded
import Graupel.Flat.Tamper.Proof.Parted
import Graupel.Flat.Tamper.Proof.Passes
import Graupel.Flat.Tamper.Proof.Public
import Graupel.Flat.Tamper.Proof.Ranged
import Graupel.Flat.Tamper.Proof.Rejects
import Graupel.Flat.Tamper.Proof.Rows
import Graupel.Flat.Tamper.Proof.Seals
import Graupel.Flat.Tamper.Proof.Unlock
import Graupel.Flat.Tamper.Proof.Waits
/-! # The top theorems on flat Graupel after a tampered or an ideal key generation -/
namespace Graupel.Flat
open _root_.Graupel.Flat.Tamper in
theorem Tamper.hops : Tamper.Hops :=
  ⟨outer_holds, mus_holds, mirrors_holds, ordered_holds, seals_holds, waits_holds, agrees_holds, drawn_holds, ranged_holds,
    asked_holds, known_holds, wide_holds, narrow_holds, parts_holds, blocks_holds, last_holds, keyed_holds, fresh_holds,
    locks_holds, unlock_holds, false_holds, early_holds, rejects_holds, ending_holds, through_holds, costs_holds,
    passes_holds, chosen_holds⟩
theorem unforgeable_after_tampering : Tamper.Unforgeable := Tamper.unforgeable_of Tamper.hops
theorem unforgeable_after_ideal_keygen : Tamper.Keygen.Unforgeable := Tamper.keygen_of Tamper.hops
theorem random_after_ideal_keygen : Tamper.Keygen.Random ∧ Tamper.Keygen.RandomCount :=
  ⟨Tamper.random_of Tamper.hops, Tamper.Padded.random_count⟩
theorem public_counts_after_change : Tamper.PublicCounts := Tamper.public_counts
theorem costs_after_change : Tamper.Costs ∧ Tamper.Chosen := ⟨Tamper.costs_holds, Tamper.chosen_holds⟩
end Graupel.Flat
