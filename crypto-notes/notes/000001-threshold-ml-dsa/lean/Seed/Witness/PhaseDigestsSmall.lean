import Seed.Witness.PhaseDigests
import Seed.Witness.PhaseKem
/-! # The small game makes progress and has places and labels -/
noncomputable section
namespace Seed.Witness.PhaseKem
open Classical Finset Seed.Phase Seed.Phase.Real Seed.Keys
variable {K Bs : Type} [Fintype Bs] [Fintype K] [Nonempty K] [Nonempty Bs]
local instance (priority := high) : DecidableEq Zp := fun a b => propDecidable (a = b)

theorem pick_reads {M : Type} [AddCommGroup M] [Module Zp M] : Host.Reads (F := Zp) (M := M) 1 pick :=
  fun W J hW hJ => by
    obtain ⟨J', h1, h2⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hJ)
    have c : ∃ W', Low 1 W' ∧ ∃ J' : Finset Zp, #J' = 2 * 1 + 1 ∧
        ∀ i ∈ J', (if i ∈ J then some (W i) else none) = some (W' i) := ⟨W, hW, J', h2, fun i hi => if_pos (h1 hi)⟩
    obtain ⟨k1, U, k2, k3⟩ := c.choose_spec
    rw [pick, dif_pos c]
    refine congrArg some (k1.ext hW (J := U) (by omega) fun i hi => ?_)
    have := k3 i hi
    split_ifs at this
    exact (Option.some.inj this).symm
/-- The game of four parties meets the premises of the honest batch and of the control, and of the translation. -/
theorem small_moves : Phase.Moves (plainKem K) (small K Bs) ∧ Nonempty (Code (small K Bs).toCore (Fin 3329)) := by
  have e : (small K Bs).base.committee \ (small K Bs).first = four := sdiff_empty
  refine ⟨⟨rfl, ⟨by rw [e, card_four.1]; decide, Nat.zero_le _, Nat.succ_pos 2,
    by rw [e, card_four.1]; exact Nat.le_succ 3, card_four.2⟩, fun M d i hi h => (kem_fits.1.streamed M d i hi h).2, fun _ _ => rfl, pick_reads, fun _ => pick_reads,
    low_const _, e.le⟩, Phase.code_exists _ card_four.2 ?_ ?_ ?_⟩
  · rw [ZMod.card]; exact lt_of_eq_of_lt (congrArg (2 * ·) card_four.1) (by decide)
  · simp [ZMod.card]
  · simp [ZMod.card]
end Seed.Witness.PhaseKem
