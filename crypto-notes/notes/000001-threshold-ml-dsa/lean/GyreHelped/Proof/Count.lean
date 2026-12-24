import GyreHelped.Proof.Backward
/-! # One law

For fixed masks and dither, both sides count the draws that give a result, and `ξ ↦ (⌊ξ/8⌋ - 523776 - m, ξ mod 8)` matches
the two sets of draws one to one, as in Gyre. The spaces of draws have `q^1280` and `(2^20 · 8)^1280` points. -/
noncomputable section
namespace GyreHelped
open Classical
open Finset hiding image
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (View Shown signature kappa cOf ctOf nonceOf lowOf passOut pass pass_eq Short pr_eq_law law_map
  law_bind law_pure mean_boxInt mean_unif_scale fromBox fromBox_injective fromBox_range exists_fromBox parts_injective
  cards)
open scoped BigOperators ENNReal

variable {A : Mat} {s e : Pair} {d : Vec 6 Fq}

/-- The count for fixed masks and dither. -/
theorem count {H mu u x σ} (hs : Short s) (hm : InRange e) :
    mean (unif (Vec 5 Fq)) (fun xi => ind (tryOut H A s d mu e xi u = (x, some σ))) = .ofReal kappa *
      mean (boxInt 5 (-524287) 1048575) fun y => mean (boxInt 5 0 7) fun l =>
        ind (passOut H A s mu (modq y) = some σ ∧ fitOut H A (image A s) d σ e l u = some x) := by
  simp only [mean_boxInt]
  refine Eq.trans ?_ (congrArg _ (mean_unif_prod fun p : Vec 5 (Fin (1048575 + 1)) × Vec 5 (Fin (7 + 1)) =>
    ind (passOut H A s mu (modq (fromBox (-524287) p.1)) = some σ ∧
      fitOut H A (image A s) d σ e (fromBox 0 p.2) u = some x)))
  refine mean_unif_scale (g := fun p : Vec 5 (Fin (1048575 + 1)) × Vec 5 (Fin (7 + 1)) =>
      (fromBox (-524287) p.1, fromBox 0 p.2)) (j := fun xi => (nonceOf xi e.1, lowOf xi))
    ((fromBox_injective _ _).prodMap (fromBox_injective _ _)) (parts_injective _) ENNReal.ofReal_ne_top cards ?_ ?_
  · intro xi h
    obtain ⟨h1, h2⟩ := forward hs hm h
    obtain ⟨v, hv⟩ := exists_fromBox (lo' := -524287) (w := 1048575) (y := nonceOf xi e.1) fun i => by
      have := nonce_range xi hm i; omega
    obtain ⟨v', hv'⟩ := exists_fromBox (lo' := 0) (w := 7) (y := lowOf xi) fun i => by unfold lowOf; omega
    exact ⟨(v, v'), by rw [hv, hv'], by rw [hv, hv']; exact ⟨h1, h2⟩⟩
  · rintro ⟨v, v'⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    obtain ⟨xi, e1, e2, e3⟩ := backward (d := d) hs hm (fun i => by have := fromBox_range (-524287) v i; omega)
      (fun i => by have := fromBox_range 0 v' i; omega) h1 h2
    exact ⟨xi, by rw [e1, e2], e3⟩

/-- `OneLaw` on masses: the form of `Wrapped.Prep.Fit`. -/
theorem oneMass (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) (x : Shown) (σ : Sig) (hs : Short s) :
    law (attempt (fixedHash H) A s d mu) (x, some σ) =
      .ofReal kappa * (pass H A s mu (some σ) * law (fit (fixedHash H) A (image A s) d σ) (some x)) := by
  rw [← mean_ind_eq, ← mean_ind_eq (pass ..), ← mean_ind_eq (law (fit ..)), law_attempt, pass_eq, law_fit]
  simp only [mean_bind, mean_pure]
  rw [← mean_mul, ← mean_mul]
  refine mean_congr _ fun e he => ?_
  rw [mean_comm, mean_comm (boxInt 5 0 7), ← mean_mul, ← mean_mul]
  refine mean_congr _ fun u _ => ?_
  rw [count hs (inRange_of_mem he), ← mean_mul_const]
  simp only [ind_and, mean_mul]

/-- **One law.** An accepted attempt shows what a stock pass that signs and fits shows, `κ` times as likely. -/
theorem oneLaw : OneLaw := by
  intro H A s d mu x σ h1 h2
  have hk : 0 ≤ kappa := by unfold kappa; positivity
  dsimp only
  rw [pr_eq_law, pr_eq_law, ← mean_ind_true, ← mean_ind_true, law_map, mean_map, mean_ind_eq,
    oneMass H A s d mu x σ ⟨h1, h2⟩, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk]
  simp only [law_bind, law_pure, mean_bind, mean_pure, ind_and, mean_mul, mean_mul_const, mean_ind_eq]
  rfl
end GyreHelped
