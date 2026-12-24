import Rime.Estimates.Proof.High
import Rime.Estimates.Proof.Rest
import Rime.Proof.Figures.Bridge
import Rime.Proof.Strict.Mass
open Common
noncomputable section
namespace Rime.Estimates.Strict
open Classical Finset Function Real
open Shared.Games Shared.GamesRime
open Rime.Constants (avg chance avg_bind avg_map avg_pure avg_le_avg avg_const_mul)
open Rime.Strict (one chance_avg gauss_beside val_add each_all gauss₂_bind carry strings_le)
open Rime.Estimates.Figs (hi hi_close high_val)
open scoped ENNReal
variable {β : Type}
theorem window {V : ℕ} (h : 2 ^ 26 ≤ V) (c : Fq) (k : ℕ) : Constants.avg (gauss √V 0) (fun e => one (hi (c + e).val = k)) ≤ 2⁻¹ := by
  set I : ℤ → ℝ≥0∞ := fun e => one (hi (c + e).val = k)
  set p := gauss √V 0
  have up : ∑' e, p (e + 8192) * I e = ∑' e, p e * I (e - 8192) := by
    rw [← (Equiv.subRight (8192 : ℤ)).tsum_eq]; simp
  have down : ∑' e, p (e - 8192) * I e = ∑' e, p e * I (e + 8192) := by
    rw [← (Equiv.addRight (8192 : ℤ)).tsum_eq]; simp
  have apart (e : ℤ) : I e + (I (e - 8192) + I (e + 8192)) ≤ 1 := by
    have a := val_add c e; have b := val_add c (e - 8192); have d := val_add c (e + 8192)
    have far {x y : ℕ} (h : hi x = k) (h' : hi y = k) : x < y + 8185 ∧ y < x + 8185 :=
      ⟨hi_close (h.trans h'.symm), hi_close (h'.trans h.symm)⟩
    simp only [I, one]
    split_ifs with h₁ h₂ h₃ h₃ h₂ h₃ <;>
      first | (have := far h₁ h₂; omega) | (have := far h₁ h₃; omega) | (have := far h₂ h₃; omega) | simp
  have two : Constants.avg p I + Constants.avg p I ≤ 1 := calc
    _ ≤ Constants.avg p I + ∑' e, (p (e + 8192) * I e + p (e - 8192) * I e) :=
      add_le_add le_rfl (ENNReal.tsum_le_tsum fun e => by rw [← add_mul]; exact mul_le_mul_left (gauss_beside h e) _)
    _ = ∑' e, p e * (I e + (I (e - 8192) + I (e + 8192))) := by
      rw [ENNReal.tsum_add, up, down, Constants.avg, ← ENNReal.tsum_add, ← ENNReal.tsum_add]; simp only [mul_add]
    _ ≤ ∑' e, p e := ENNReal.tsum_le_tsum fun e => mul_le_of_le_one_right' (apart e)
    _ = 1 := p.tsum_coe
  rw [← two_mul] at two
  exact ENNReal.le_inv_iff_mul_le.2 (by rwa [mul_comm])
theorem boxes {V n : ℕ} (hV : 2 ^ 26 ≤ V) (p : PMF β) (c : β → Fin n → Fq) (k : Fin n → ℕ) :
    Constants.avg (p.bind fun y => (each n fun _ => gauss √V).bind fun e => .pure (y, e))
      (fun x => one (∀ i, hi (c x.1 i + (x.2 i : Fq)).val = k i)) ≤ 2⁻¹ ^ n := by
  rw [Constants.avg_bind]
  refine (avg_le_avg _ (g := fun _ => 2⁻¹ ^ n) fun y => ?_).trans (by simp [Constants.avg, ENNReal.tsum_mul_right])
  simp only [Constants.avg_bind, Constants.avg_pure]
  exact each_all _ (fun i (e : ℤ) => hi (c y i + (e : Fq)).val = k i) fun i => window hV _ _
theorem exact_light {V : ℕ} (hV : 2 ^ 26 ≤ V) (s : ℝ) (A : Mat) (h : High) :
    Constants.avg (gauss₂ s √V) (fun x => one (encodeHigh (Common.image A x) = h)) ≤ 2⁻¹ ^ (6 * 256) := by
  have := boxes hV (each (5 * 256) fun _ => gauss s) (fun y => A.app (modq y)) fun i => (h i).val
  rw [← gauss₂_bind] at this
  generalize (2⁻¹ : ℝ≥0∞) ^ (6 * 256) = z at this ⊢
  refine (avg_le_avg _ fun x => ?_).trans this
  by_cases k : encodeHigh (Common.image A x) = h
  · refine le_of_eq ((if_pos k).trans (if_pos fun i => ?_).symm)
    rw [← k, Figs.high_val]; rfl
  · exact (if_neg k).trans_le zero_le
end Rime.Estimates.Strict
