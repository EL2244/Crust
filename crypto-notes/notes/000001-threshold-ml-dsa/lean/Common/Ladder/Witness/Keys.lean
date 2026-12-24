import Common.Ladder.Proof.LowPart
import Common.Ladder.Proof.Shifts
/-! # Witnesses and controls for the claims on shifts and on the low part of a key -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function

/-- The test `Room` passes for some key and fails for another, and stock keys meet the premise on the size of shifts. -/
def RoomLives : Prop := Room 0 ∧ ¬ Room (fun _ => 4096) ∧ ∀ d ∈ Stock.key.support, size d.1 ≤ 4 ∧ size d.2 ≤ 4
theorem roomLives : RoomLives := by
  refine ⟨fun i I _ => ?_, fun h => ?_, fun d hd => Stock.key_short hd⟩
  · simp [low_form, modpm]
  · obtain ⟨I, -, hI⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 256))) (n := 49) (by simp)
    have := h 0 I (mem_powersetCard.2 ⟨subset_univ _, hI⟩)
    have v : ((4096 : Fq).val : ℤ) = 4096 := by
      rw [show (4096 : Fq) = ((4096 : ℕ) : Fq) from by norm_num, ZMod.val_cast_of_lt (by norm_num)]; rfl
    simp only [low_form, v, modpm, sum_const, hI] at this
    norm_num at this
/-- Filling the low part with zeros, in place of `refill`, does not give a uniform key. -/
def ZeroFillFails : Prop := (unif (Vec 6 Fq)).map (shown false) ≠ unif (Vec 6 Fq)
theorem zeroFillFails : ZeroFillFails := fun e => by
  have : (fun _ => 1 : Vec 6 Fq) ∈ ((unif (Vec 6 Fq)).map (shown false)).support := by
    rw [e]; exact PMF.mem_support_uniformOfFintype _
  obtain ⟨t, -, ht⟩ := (PMF.mem_support_map_iff _ _ _).1 this
  have h := val_scaleUp (high t) ⟨0, by norm_num⟩
  have one : (1 : Fq).val = 1 := by
    rw [show (1 : Fq) = ((1 : ℕ) : Fq) from Nat.cast_one.symm, ZMod.val_cast_of_lt (by norm_num)]
  rw [show scaleUp (high t) = fun _ => 1 from ht, one] at h
  omega
end Common.Ladder
