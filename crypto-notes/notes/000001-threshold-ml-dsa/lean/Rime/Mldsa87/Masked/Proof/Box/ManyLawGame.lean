import Common.Hops.Proof.LawVal
import Common.Hops.Proof.Renyi
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Common.Hop Common.Hop.Moment
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Many
open Classical Function Common
open scoped ENNReal
variable {I Q α Z σ : Type} {R : Q → Type} {V : Z → Type} {a : ℝ}

theorem avg_mul' {β : Type} (p : PMF β) (c : ℝ≥0∞) (f : β → ℝ≥0∞) : avg p (fun b => c * f b) = c * avg p f := by
  simp only [avg, ← ENNReal.tsum_mul_left, mul_left_comm]
theorem renyi_on (ha : 1 < a) (ν : (z : Z) → PMF (V z)) (first : Prog Z V (I × σ)) (h h' : (x : Q) → σ → Prog Z V (R x × σ))
    (last : α → σ → Prog Z V Bool) (F : σ → ℝ) (Inv : σ → Prop) (Λ : ℝ) (start : Leaves (fun y => Inv y.2 ∧ 0 ≤ F y.2) first)
    (keep : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h' x s))
    (hm : ∀ x s T, Inv s → moment a (lazyT ν (h x s) T) (lazyT ν (h' x s) T) (fun r => ex (F s - F r.1.2)) ≤ 1)
    (cap : ∀ t, Inv t → F t ≤ Λ) (A : I → Prog Q R α) :
    (Game.on ν first h last).chance A ≤ Real.exp (Λ / a) * (Game.on ν first h' last).chance A ^ (1 - 1 / a) := by
  have i0 : 0 < 1 - 1 / a := by rw [one_div]; linarith [inv_lt_one_of_one_lt₀ ha]
  have i1 : 1 - 1 / a ≤ 1 := by have : 0 < 1 / a := by positivity
                                linarith
  have key : lazy ν (play first h last A) (fun _ => none) true ≤
      ex (Λ / a) * lazy ν (play first h' last A) (fun _ => none) true ^ (1 - 1 / a) := by
    rw [play, play, lazy_bind, lazy_bind, bind_true, bind_true]
    simp only [lazy_run]
    refine le_trans (avg_mono_on fun y hy => ?_) ((avg_mul' _ _ _).le.trans (mul_le_mul_right (jensen _ _ i0 i1) _))
    have st := leaves_of_path start y hy
    refine ((renyi a ha).2.2.2.2 Q α (σ × Tab V) R _ _ (fun s => F s.1) (fun s => Inv s.1) (fun x s i r hr => ?_)
      (fun x s i => (moment_map ha _ _ _ _).trans (hm x s.1 s.2 i)) _ (A y.1.1) (y.1.2, y.2) (fun _ _ => PMF.coe_le_one _ _) st.1).2 Λ
      fun t ht => by linarith [cap t.1 ht, st.2]
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact leaves_of_path (keep x s.1 i) b hb
  rw [chance_on, chance_on]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg i0.le (PMF.apply_ne_top _ _))) key).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_rpow]
end Rime.Mldsa87.MaskedForm.Core.Many
