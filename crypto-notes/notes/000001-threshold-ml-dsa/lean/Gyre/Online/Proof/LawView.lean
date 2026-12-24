import Gyre.Online.Proof.LawCount
/-! # A uniform sample gives a uniform view, and accepted attempts verify

The challenge depends on `w₁` through the hash. So the proof first maps the sample `b` and the digits `u` to `w₁` and `x`,
and then shifts `ξ` and `x` by the amounts that `w₁` fixes. -/
noncomputable section
namespace Gyre.Online
open Classical
open Finset hiding image
open Common hiding law
open Common.Regularity (hi lo hi_of lo_of centred_of cast16 dvd_of_cast hi_lo lo_range hi_add)
open LowerBounds.Exact (law fixedHash)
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
def toParts (A : Mat) (e d : Vec 6 Fq) : Vec 6 Fq × Vec 5 Fq × Vec 6 (ZMod 16) ≃ View where
  toFun p := (rounded d (scaled A p.2.1 (p.1 + e) p.2.2) p.2.2, p.2.1, scaled A p.2.1 (p.1 + e) p.2.2)
  invFun v :=
    let u : Vec 6 (ZMod 16) := fun k => v.1 k + lift (d k) (v.2.2 k)
    (solve A v.2.1 v.2.2 u - e, v.2.1, u)
  left_inv := by
    rintro ⟨b, xi, u⟩
    simp only [rounded, sub_add_cancel, solve_scaled, add_sub_cancel_right]
  right_inv := by
    rintro ⟨w1, xi, x⟩
    simp only [sub_add_cancel, scaled_solve]
    refine Prod.ext (funext fun k => ?_) rfl
    simp only [rounded, add_sub_cancel_right]
/-- A shift of `ξ` and `x` by amounts that depend on `w₁` alone is a bijection. -/
def shift (f : Vec 6 (ZMod 16) → Vec 5 Fq) (g : Vec 6 (ZMod 16) → Vec 6 Fq) : View ≃ View where
  toFun v := (v.1, v.2.1 + f v.1, v.2.2 - g v.1)
  invFun v := (v.1, v.2.1 - f v.1, v.2.2 + g v.1)
  left_inv v := by simp only [add_sub_cancel_right, sub_add_cancel]
  right_inv v := by simp only [add_sub_cancel_right, sub_add_cancel]

theorem uniformView : UniformView := by
  intro H A s e d mu
  refine ext_mean fun g => ?_
  rw [mean_map, ← mean_unif_congr ((toParts A e d).trans (shift (fun w => 8 • scale (cOf H mu w) (modq s.1))
    fun w => 16 • scale (cOf H mu w) (modq s.2))), mean_unif_prod, mean_bind]
  refine mean_congr _ fun b _ => ?_
  rw [mean_unif_prod, law_view]
  simp only [mean_bind, mean_pure]
  rfl

/-- The verifier's verdict under a fixed hash. -/
theorem accepts_fixed (H : Bytes → Out) (pk : PK) (m : Bytes) (σ : Sig) : accepts (fixedHash H) 55 pk m σ =
    pure ((size (centred σ.z) < 524288 - 196 ∧ σ.ct = ctOf H (muOf H pk m) fun i =>
      useHint (σ.h i) ((pk.A.app σ.z - scale (sampleInBall (H σ.ct)) (scaleUp pk.t1)) i)) ∧ weight σ.h ≤ 55) := rfl
/-- A stock pass that signs gives a signature that the verifier accepts. -/
theorem passOut_valid {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {m : Bytes} {y : Vec 5 Fq} {σ : Sig} (hs : Short s)
    (h : passOut H a.2 s (muOf H (.of a (image a.2 s)) m) y = some σ) :
    accepts (fixedHash H) 55 (.of a (image a.2 s)) m σ = pure True := by
  rw [accepts_fixed]
  generalize muOf H (.of a (image a.2 s)) m = mu at *
  unfold passOut at h
  dsimp only at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  obtain ⟨c1, c2, c3, c4⟩ := hc
  dsimp only
  refine congrArg pure (eq_true ⟨⟨c1, congrArg (ctOf H mu) ?_⟩, c4⟩)
  have hb : Bounds (cOf H mu (highBits (a.2.app y))) s (image a.2 s) := bounds _ hs _
  change _ = fun i => useHint _ ((a.2.app _ - scale (cOf H mu (highBits (a.2.app y))) (scaleUp (high (image a.2 s)))) i)
  generalize cOf H mu (highBits (a.2.app y)) = c at *
  rw [rounded_key, rest_eq, useHint_makeHint_vec ((size_neg _).trans_lt c3), add_neg_cancel_right]
  have h2 : size (centred (scale c (modq s.2))) ≤ 196 := by
    rw [← modq_scale]
    exact (size_centred_modq _).trans (size_le_iff_abs.2 hb.two)
  have := highBits_stable (w := a.2.app y - scale c (modq s.2)) (s := scale c (modq s.2)) (by omega)
  rwa [sub_add_cancel] at this

theorem signs : Signs := by
  intro H a s d m h1 h2
  dsimp only
  rw [pr_eq_law, ← mean_ind_true, show digest (fixedHash H) (PK.of a (image a.2 s)) m =
    pure (muOf H (.of a (image a.2 s)) m) from rfl, pure_bind, law_bind, law_attempt]
  simp only [mean_bind, mean_pure]
  rw [mean_congr _ (g' := fun _ => 1) fun mk hm => ?_, mean_const, ENNReal.toReal_one]
  rw [mean_congr _ (g' := fun _ => 1) fun xi _ => ?_, mean_const]
  rw [mean_congr _ (g' := fun _ => 1) fun u _ => ?_, mean_const]
  rcases e : tryOut H a.2 s d (muOf H (.of a (image a.2 s)) m) mk xi u with ⟨x, _ | σ⟩
  · rw [Option.elim_none, law_pure, mean_pure, ind_true]
  · rw [Option.elim_some, passOut_valid ⟨h1, h2⟩ (forward ⟨h1, h2⟩ (inRange_of_mem hm) e).1, law_pure, mean_pure, ind_true]
end Gyre.Online
