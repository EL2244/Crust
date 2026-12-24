import GyreHelped.Proof.Count
import Gyre.Online.Proof.LawView
/-! # A uniform sample gives a uniform view, and accepted attempts verify

As in Gyre, the proof maps the sample `b` and the dither `u` to `w₁` and `x`, and then shifts `ξ` and `x` by amounts that
`w₁` fixes. The challenge depends on `w₁` alone, so the shift is a bijection. -/
noncomputable section
namespace GyreHelped
open Classical
open Finset hiding image
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (View Shown signature kappa cOf ctOf nonceOf lowOf passOut Short pr_eq_law law_bind law_pure
  muOf passOut_valid)
open scoped BigOperators ENNReal

theorem scaled_sub (A : Mat) (xi : Vec 5 Fq) (b : Vec 6 Fq) (u : Vec 6 (ZMod 16)) (k) :
    scaled A xi b u k = scaled A xi 0 u k - 16 * b k := by
  simp only [scaled, Pi.zero_apply]; ring
/-- The value of `b` that gives `x`. It rests on `16 · 523776 = -1`. -/
def solve (A : Mat) (xi : Vec 5 Fq) (x : Vec 6 Fq) (u : Vec 6 (ZMod 16)) : Vec 6 Fq :=
  fun k => 523776 * (x k - scaled A xi 0 u k)
theorem scaled_solve (A : Mat) (xi : Vec 5 Fq) (x : Vec 6 Fq) (u : Vec 6 (ZMod 16)) :
    scaled A xi (solve A xi x u) u = x := funext fun k => by
  rw [scaled_sub, solve]
  linear_combination (scaled A xi 0 u k - x k) * q_zero
theorem solve_scaled (A : Mat) (xi : Vec 5 Fq) (b : Vec 6 Fq) (u : Vec 6 (ZMod 16)) :
    solve A xi (scaled A xi b u) u = b := funext fun k => by
  rw [solve, scaled_sub A xi b]
  linear_combination -b k * q_zero
/-- The map from `(b, ξ, u)` to `(w₁, ξ, x)` is a bijection. -/
def toParts (A : Mat) (d : Vec 6 Fq) : Vec 6 Fq × Vec 5 Fq × Vec 6 (ZMod 16) ≃ View where
  toFun p := (rounded d (scaled A p.2.1 p.1 p.2.2) p.2.2, p.2.1, scaled A p.2.1 p.1 p.2.2)
  invFun v :=
    let u : Vec 6 (ZMod 16) := fun k => v.1 k + lift (d k) (v.2.2 k)
    (solve A v.2.1 v.2.2 u, v.2.1, u)
  left_inv := by
    rintro ⟨b, xi, u⟩
    simp only [rounded, sub_add_cancel, solve_scaled]
  right_inv := by
    rintro ⟨w1, xi, x⟩
    simp only [scaled_solve]
    refine Prod.ext (funext fun k => ?_) rfl
    simp only [rounded, add_sub_cancel_right]

/-- On a uniform sample the view is uniform, beside `c~` and `c`, which it fixes. -/
theorem uniformView_full (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) :
    ((unif (Vec 6 Fq)).bind fun b => law (view (fixedHash H) A s b d mu)) =
      (unif View).map fun v => (v, ctOf H mu v.1, cOf H mu v.1) := by
  refine ext_mean fun g => ?_
  rw [mean_map, ← mean_unif_congr ((toParts A d).trans (Gyre.Online.shift (fun w => 8 • scale (cOf H mu w) (modq s.1))
    fun w => 16 • scale (cOf H mu w) (modq s.2))), mean_unif_prod, mean_bind]
  refine mean_congr _ fun b _ => ?_
  rw [mean_unif_prod, law_view]
  simp only [mean_bind, mean_pure]
  rfl

/-- **Uniform view.** On a uniform `b` the view is uniform, whatever the key, `D`, the hash and the message. -/
theorem uniformView : UniformView := by
  intro H A s d mu
  refine ext_mean fun φ => ?_
  have e := congrArg (mean · fun o : View × Bytes × (Fin 256 → ℤ) => φ o.1) (uniformView_full H A s d mu)
  simp only [mean_bind, mean_map] at e ⊢
  exact e

/-- **Signs.** Every accepted attempt gives a signature that the stock verifier accepts, since it is a stock pass that
signs (`forward`). -/
theorem signs : Signs := by
  intro H a s d m h1 h2
  dsimp only
  rw [pr_eq_law, ← mean_ind_true, show digest (fixedHash H) (PK.of a (image a.2 s)) m =
    pure (muOf H (.of a (image a.2 s)) m) from rfl, pure_bind, law_bind, law_attempt]
  simp only [mean_bind, mean_pure]
  rw [mean_congr _ (g' := fun _ => 1) fun ek he => ?_, mean_const, ENNReal.toReal_one]
  rw [mean_congr _ (g' := fun _ => 1) fun xi _ => ?_, mean_const]
  rw [mean_congr _ (g' := fun _ => 1) fun u _ => ?_, mean_const]
  rcases h : tryOut H a.2 s d (muOf H (.of a (image a.2 s)) m) ek xi u with ⟨x, _ | σ⟩
  · rw [Option.elim_none, law_pure, mean_pure, ind_true]
  · rw [Option.elim_some, passOut_valid ⟨h1, h2⟩ (forward ⟨h1, h2⟩ (inRange_of_mem he) h).1, law_pure, mean_pure,
      ind_true]
end GyreHelped
