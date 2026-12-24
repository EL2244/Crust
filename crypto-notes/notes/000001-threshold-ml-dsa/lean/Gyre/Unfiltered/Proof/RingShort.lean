import Gyre.Unfiltered.Proof.Plan
import Common.Regularity.Proof.CellsBall
open Common Common.Regularity

noncomputable section
namespace Gyre.Unfiltered
open Classical Finset

variable {n : ℕ}

namespace Ring

def BallInv (s : (ℕ → ℤ) × ℕ) : Prop :=
  207 ≤ s.2 ∧ s.2 ≤ 256 ∧ (∀ k, s.2 ≤ k → s.1 k = 0) ∧ ∑ k ∈ range 256, |s.1 k| ≤ (s.2 : ℤ) - 207

theorem BallInv.step {c : ℕ → ℤ} {i j : ℕ} {x : ℤ} (h : BallInv (c, i)) (hi : i < 256) (hj : j ≤ i) (hx : |x| = 1) :
    BallInv (Function.update (Function.update c i (c j)) j x, i + 1) := by
  obtain ⟨h1, -, h3, h4⟩ := h
  simp only at h1 h3 h4
  refine ⟨by simp only; omega, by simp only; omega, fun k hk => ?_, ?_⟩
  · simp only at hk ⊢
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact h3 k (by omega)
  · have hc : Function.update c i (c j) j = c j := by
      by_cases hji : j = i
      · subst hji; exact Function.update_self ..
      · exact Function.update_of_ne hji ..
    simp only
    rw [sum_abs_update _ (by omega), sum_abs_update _ hi, hc, h3 i le_rfl, hx]
    push_cast
    simp only [abs_zero]
    omega

theorem sampleInBall_eq (o : Out) (k : Fin 256) : sampleInBall o k = ((ball o).1 k : Fq) := by
  unfold sampleInBall ball
  generalize (List.ofFn o).drop 8 = l
  rfl

theorem ballStep_inv (o : Out) (s : (ℕ → ℤ) × ℕ) (j : Fin 256) (hs : BallInv s) : BallInv (ballStep o s j) := by
  obtain ⟨c, i⟩ := s
  simp only [ballStep]
  split_ifs with h1 h2
  · exact hs.step h1.1 h1.2 (by simp)
  · exact hs.step h1.1 h1.2 (by simp)
  · exact hs

theorem ball_inv (o : Out) : BallInv (ball o) :=
  foldl_inv BallInv (ballStep o) (ballStep_inv o) _ _ ⟨le_rfl, by simp, fun _ _ => rfl, by simp⟩

theorem BallInv.sum_le {s : (ℕ → ℤ) × ℕ} (h : BallInv s) : ∑ k : Fin 256, |s.1 k| ≤ 49 := by
  obtain ⟨-, h2, -, h4⟩ := h
  rw [sum_range] at h4
  refine h4.trans ?_
  omega

end Ring

open Gyre.Unfiltered.Ring

theorem sampleInBall_int (o : Out) : ∃ z : Fin 256 → ℤ, (∀ k, sampleInBall o k = (z k : Fq)) ∧ ∑ k, |z k| ≤ 49 :=
  ⟨fun k => (ball o).1 k, Unfiltered.Ring.sampleInBall_eq o, (Unfiltered.Ring.ball_inv o).sum_le⟩

theorem ringMul_int {a : Fin 256 → Fq} {z : Fin 256 → ℤ} (ha : ∀ k, a k = (z k : Fq)) {s : Vec n Fq} {t : Vec n ℤ}
    (hs : ∀ i, s i = (t i : Fq)) {η : ℤ} (ht : ∀ i, |t i| ≤ η) (j : Fin n) (k : Fin 256) :
    ∃ m : ℤ, ringMul a s j k = (m : Fq) ∧ |m| ≤ (∑ e, |z e|) * η := by
  refine ⟨∑ e, (if e ≤ k then z (k - e) else -z (k - e)) * t (finProdFinEquiv (j, e)), ?_, ?_⟩
  · rw [ringMul, Int.cast_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [smul_eq_mul, ha, hs]
    split_ifs <;> simp
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← (Equiv.subLeft k).sum_comp fun e => |z e|, sum_mul]
    refine sum_le_sum fun e _ => ?_
    have : |if e ≤ k then z (k - e) else -z (k - e)| = |z (k - e)| := by split_ifs <;> simp
    rw [abs_mul, this]
    exact mul_le_mul_of_nonneg_left (ht _) (abs_nonneg _)

theorem scale_int_of_int (o : Out) {s : Vec n Fq} {t : Vec n ℤ} (hs : ∀ i, s i = (t i : Fq)) {η : ℤ}
    (ht : ∀ i, |t i| ≤ η) (i : Fin (n * 256)) :
    ∃ m : ℤ, scale (sampleInBall o) s i = (m : Fq) ∧ |m| ≤ 49 * η := by
  obtain ⟨z, hz, hsum⟩ := sampleInBall_int o
  obtain ⟨m, hm, hb⟩ := ringMul_int hz hs ht i.divNat i.modNat
  exact ⟨m, hm, hb.trans (mul_le_mul_of_nonneg_right hsum ((abs_nonneg _).trans (ht i)))⟩

theorem infNorm_le_iff {m : ℕ} {v : Fin m → Fq} {η : ℕ} : infNorm v ≤ η ↔ ∀ i, (v i).valMinAbs.natAbs ≤ η := by
  simp only [infNorm, Finset.sup_le_iff, mem_univ, forall_const]

theorem infNorm_le_iff_int {m : ℕ} {v : Fin m → Fq} {η : ℕ} :
    infNorm v ≤ η ↔ ∀ i, ∃ x : ℤ, v i = (x : Fq) ∧ |x| ≤ η := by
  rw [infNorm_le_iff]
  refine forall_congr' fun i => ⟨fun h => ⟨(v i).valMinAbs, (ZMod.coe_valMinAbs _).symm, ?_⟩, ?_⟩
  · rw [Int.abs_eq_natAbs]; exact_mod_cast h
  · rintro ⟨x, hx, hb⟩
    have h1 := ZMod.natAbs_min_of_le_div_two q (v i).valMinAbs x ((ZMod.coe_valMinAbs _).trans hx)
      (ZMod.natAbs_valMinAbs_le _)
    rw [Int.abs_eq_natAbs] at hb
    exact h1.trans (by exact_mod_cast hb)

theorem scale_int (o : Out) {s : Vec n Fq} {η : ℕ} (h : infNorm s ≤ η) (i : Fin (n * 256)) :
    ∃ m : ℤ, scale (sampleInBall o) s i = (m : Fq) ∧ |m| ≤ 49 * η := by
  choose t hs ht using infNorm_le_iff_int.1 h
  exact scale_int_of_int o hs ht i

theorem scaleShort : ScaleShort := fun _ o _ _ h =>
  infNorm_le_iff_int.2 fun i => by simpa using scale_int o h i

end Gyre.Unfiltered
