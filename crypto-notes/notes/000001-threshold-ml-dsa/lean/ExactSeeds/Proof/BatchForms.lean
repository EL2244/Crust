import ExactSeeds.Statement.Batch
import ExactSeeds.Proof.LinesNonce
import ExactSeeds.Proof.LinesRound
/-! # The circuits of the design are sound -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset ExactSeeds.Lines ExactSeeds.Batch
open Common hiding shown
open scoped BigOperators

namespace Batch
theorem val_lt_q (s : Fq) : s.val < 8380417 := ZMod.val_lt s
theorem draws_folded : Draws 8191 folded := by
  refine ⟨le_rfl, by norm_num, fun s => ⟨s.val, ?_, ZMod.natCast_zmod_val s⟩, fun (T : ℕ) s h => ?_⟩
  · have := val_lt_q s
    omega
  · obtain ⟨h, rfl⟩ := h
    exact (openTop T h).2.2
theorem rounds_one : Rounds roundedOne := by
  refine ⟨fun x => ⟨(0, x.val), by norm_num, val_lt_q x, by simp⟩, fun (V : ℕ × ℕ) w h => ?_⟩
  exact roundingOne V.1 V.2 w h.1 h.2.1 h.2.2
theorem rounds_rounded {k : ℕ} (h2 : 2 ≤ k) (h6 : k ≤ 6) : Rounds (rounded k) := by
  refine ⟨fun x => ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩, fun (T : ℕ) w h => rounding.1 k T w h2 h6 h.1 h.2⟩
  have := val_lt_q x
  rw [Nat.div_eq_of_lt (by omega)]
  positivity
theorem draws_rippled {f c : ℕ} (hc : c ≤ 20) (h : (f + 1) * 2 ^ c + 8191 * (f + 1) + (8192 + f) ≤ 2 ^ 20) :
    Draws (8192 + f) (rippled f c) := by
  refine ⟨Nat.le_add_right_of_le (by norm_num), (Nat.le_add_left _ _).trans h, fun s => ⟨(Fin.cons s.val 0, s.val / 2 ^ c, 0), ?_, ?_, ?_⟩, ?_⟩
  · have := val_lt_q s
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]
    omega
  · simp [Fin.sum_univ_succ]
  · simp [Fin.sum_univ_succ]
  · rintro ⟨V, R, x⟩ s ⟨h1, h2, rfl⟩
    exact (oneRipple f c R V x hc h1 h2 h).2
end Batch

theorem forms : Forms := ⟨Batch.draws_folded, Batch.rounds_one, fun _ => Batch.rounds_rounded, fun _ _ => Batch.draws_rippled⟩
end ExactSeeds.Proof
