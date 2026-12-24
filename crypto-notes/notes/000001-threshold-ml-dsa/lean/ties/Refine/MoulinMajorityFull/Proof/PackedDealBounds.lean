import Refine.MoulinMajorityFull.Proof.PackedSumsNat2
import MoulinMajority.Proof.Packed.SizeBounds
open MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Packed
variable {G : Setup} {t : MoulinMajority.Task G}

theorem attempts_le (ht : Ok t) : 4 ≤ t.attempts ∧ t.attempts ≤ 32 := by
  obtain ⟨S, key, K, k, w, rfl⟩ := Task.packed ht.packed
  have := ht.task.2.2.2
  exact ⟨this.1, this.2.1⟩

theorem bounds (ht : Ok t) : 0 < Packed.width t ∧ Packed.width t ≤ 128 ∧ #t.parties ≤ 128 ∧ 1 ≤ t.f ∧ 2 ≤ t.slots ∧ t.slots ≤ 63 ∧
    1 ≤ polysPerUnit t ∧ polysPerUnit t ≤ 128 ∧ polysPerUnit t * t.slots < 256 + t.slots ∧ 4 ≤ t.attempts ∧ t.attempts ≤ 32 ∧ attemptGroups t ≤ 16 := by
  have h := seat_counts ht
  have hw := width_pos ht
  have htr := attempts_le ht
  refine ⟨hw, by show #t.parties - t.f ≤ 128; omega, h.2.2.2.2.1, h.1, h.2.1, h.2.2.1, ?_, ?_, ?_, htr.1, htr.2, ?_⟩
  · simp only [polysPerUnit, per_def]; exact Nat.le_div_iff_mul_le (by omega) |>.2 (by omega)
  · simp only [polysPerUnit, per_def]; exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by have := h.2.1; have := htr.2; omega))
  · simp only [polysPerUnit, per_def]
    have := Nat.div_mul_le_self (256 + t.slots - 1) t.slots
    omega
  · simp only [attemptGroups, per_def]; exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by have := h.2.1; have := htr.2; omega))

theorem cands_le (ht : Ok t) : t.candidates ≤ 40 := by
  have h := (bounds ht).2.2.2.2.2.2.2.2.2.2.1
  have hk : t.slots ≠ 0 := ht.packed
  simp only [Task.candidates, Task.audits, if_neg hk]
  have : t.attempts / 4 ≤ 8 := by omega
  omega

theorem mixing_le (ht : Ok t) : mixing t ≤ 128 * 352 := by
  have hb := bounds ht
  have hp : ceilDiv (11 * t.attempts) (Packed.width t) ≤ 11 * t.attempts := per_le_self _ _ hb.1
  show polysPerUnit t * ceilDiv (11 * t.attempts) (Packed.width t) ≤ 128 * 352
  exact Nat.mul_le_mul hb.2.2.2.2.2.2.2.1 (by omega)

theorem tied_le (ht : Ok t) : tied t ≤ 2 ^ 16 := by
  have hb := bounds ht
  have hc := cands_le ht
  have hp := per_le_self (11 * polysPerUnit t * t.candidates + 242 * attemptGroups t) (Packed.width t) hb.1
  show ceilDiv (11 * polysPerUnit t * t.candidates + 242 * attemptGroups t) (Packed.width t) ≤ 2 ^ 16
  have : 11 * polysPerUnit t * t.candidates ≤ 11 * 128 * 40 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hb.2.2.2.2.2.2.2.1) hc
  have := hb.2.2.2.2.2.2.2.2.2.2.2
  omega
end Refine.MoulinMajorityFull.Packed
