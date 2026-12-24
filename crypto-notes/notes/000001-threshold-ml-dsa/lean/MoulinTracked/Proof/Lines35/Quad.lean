import MoulinTracked.Proof.Lines35.Close
import MoulinTracked.Proof.Lines35.HighDefs
import MoulinTracked.Proof.Lines35.QuadHold
import MoulinTracked.Proof.Lines35.QuadNum
import MoulinTracked.Proof.Lines35.QuadTrace

open Finset
open scoped Classical

namespace MoulinTracked.Proof.Lines35.Quad

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names MoulinTracked.Proof.Lines35.Sharp MoulinTracked.Proof.Lines35.High

def qv (t : ℚ) (N : ℕ) : ℚ :=
  t ^ 2 * (89981 / 1000) + (2 * t) ^ 3 * (1060 / 1000) / 6 + c4 (2 * t * (39308 / 100000)) N * (2 * t) ^ 4 * (961 / 10000)

lemma corr_eq (l : Fin H) (ζ : Fin 93 → Bool) : corr l ζ = ∑ k, av l k * sgn ζ k := by
  rw [corr, sum_div]
  exact sum_congr rfl fun k _ => by unfold av aw; split_ifs <;> push_cast <;> ring

lemma uu_eq (l : Fin H) : uu l = us av l := by
  rw [uu, us, sum_div]
  exact sum_congr rfl fun k _ => by unfold av aw; split_ifs <;> push_cast <;> ring

theorem quadBound {t q : ℚ} (N : ℕ) (h0 : 0 ≤ t) (h1 : 2 * t * (39308 / 100000) < 1) (hq : qv t N ≤ q) :
    QuadBound t q := by
  have t0 : (0 : ℝ) ≤ t := by exact_mod_cast h0
  have t1 := rcl h1
  have t2 := rc hq
  simp only [qv, c4] at t2
  push_cast at t1 t2
  have := quad_gen Jm_symm (Jm_diag geo) (Jm_nonneg av_nn) (f := fun Q : Point => (ph Q.1 : ℝ))
    (fun Q => by exact_mod_cast (c_mu Q.1 Q.1.2).1) schur t0 le_rfl (by positivity) t1 N tr2 tr3 tr4
  simp only [qf_Jm] at this
  unfold QuadBound
  simp only [corr_eq, uu_eq]
  exact this.trans (Real.exp_le_exp.2 t2)

theorem prod_le {Δ : Fin H → (Fin 93 → Bool) → ℝ} {w κ q : ℝ} {f : ℕ} {Φ : ℕ → ℝ} (hf : 35 < f)
    (hQ : QuadBound (f / (f - 35) * κ) q) (hL : LineBoundW Δ w κ f Φ) :
    avg (fun ζ : Point → Bool => ∏ l, |1 + w * Δ l fun k => ζ (point l k)|) ≤
      Real.exp ((f - 35) / f * q + (407345 * Φ 0 + 0 * Φ 1 + 268495 * Φ 2) / f) := by
  rw [← sum_type Φ]
  refine split point (fun l : Fin H => dir l) (fun l k m j hd e => ?_) (fun l ζ => |1 + w * Δ l ζ|)
    (fun l ζ => corr l ζ ^ 2 - uu l) (fun _ _ => abs_nonneg _) hf hQ hL
  obtain rfl : k = j := geo.pos l m k j e
  exact ⟨dir_inj e hd, rfl⟩

theorem gen_le {n : Fin H → Finset (Fin 93) → ℝ} {w κ q : ℝ} {f : ℕ} {Φ : ℕ → ℝ} (hf : 35 < f)
    (hQ : QuadBound (f / (f - 35) * κ) q) (hL : LineBoundW (DeltaW n) w κ f Φ)
    (hG : genW n w = avg fun ζ : Point → Bool => ∏ l, (1 + w * DeltaW n l fun k => ζ (point l k))) :
    genW n w ≤ Real.exp ((f - 35) / f * q + (407345 * Φ 0 + 0 * Φ 1 + 268495 * Φ 2) / f) := by
  refine le_trans ?_ (prod_le hf hQ hL)
  rw [hG]
  exact div_le_div_of_nonneg_right (sum_le_sum fun ζ _ => (le_abs_self _).trans (le_of_eq (abs_prod _ _))) (by positivity)

theorem quad_B : QuadBound (209 / 300) (1106 / 25) := by
  simpa using quadBound (t := 209 / 300) (q := 1106 / 25) 20 (by norm_num) (by norm_num) (by decide +kernel)

end MoulinTracked.Proof.Lines35.Quad
