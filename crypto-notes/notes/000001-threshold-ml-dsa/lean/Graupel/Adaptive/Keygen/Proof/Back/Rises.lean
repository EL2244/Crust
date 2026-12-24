import Graupel.Adaptive.Keygen.Statement.Back
/-! # The way back: the bound for one cell rises and is concave in the share of the key-only term -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Finset Real
open Graupel.Keygen.Whole (price)

/-- On values from 0 on, f is not negative, rises and is concave. -/
structure Rises (f : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ x → 0 ≤ f x
  mono : ∀ x y, 0 ≤ x → x ≤ y → f x ≤ f y
  concave : ConcaveOn ℝ (Set.Ici 0) f
namespace Rises
variable {f g : ℝ → ℝ} {a b θ : ℝ}
theorem comp (u : Rises g) (v : Rises f) : Rises fun x => g (f x) :=
  ⟨fun x x0 => u.nonneg _ (v.nonneg x x0), fun x y x0 l => u.mono _ _ (v.nonneg x x0) (v.mono x y x0 l),
    convex_Ici 0, fun x x0 y y0 s t s0 t0 e => (u.concave.2 (v.nonneg x x0) (v.nonneg y y0) s0 t0 e).trans
      (u.mono _ _ (add_nonneg (mul_nonneg s0 (v.nonneg x x0)) (mul_nonneg t0 (v.nonneg y y0))) (v.concave.2 x0 y0 s0 t0 e))⟩
theorem line (a0 : 0 ≤ a) (b0 : 0 ≤ b) : Rises fun x => a + b * x :=
  ⟨fun x x0 => by positivity, fun x y _ l => by gcongr, convex_Ici 0, fun x _ y _ s t _ _ e => le_of_eq (by
    simp only [smul_eq_mul]; linear_combination a * e)⟩
theorem power (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Rises (· ^ θ) :=
  ⟨fun _ x0 => rpow_nonneg x0 _, fun _ _ x0 l => rpow_le_rpow x0 l h0, concaveOn_rpow h0 h1⟩
theorem plus (a0 : 0 ≤ a) (v : Rises f) : Rises fun x => a + f x := by simpa only [one_mul] using (line a0 zero_le_one).comp v
theorem add (v : Rises f) (a0 : 0 ≤ a) : Rises fun x => f x + a := by simpa only [add_comm] using plus a0 v
theorem times (a0 : 0 ≤ a) (v : Rises f) : Rises fun x => a * f x := by simpa only [zero_add] using (line le_rfl a0).comp v
theorem pow (v : Rises f) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Rises fun x => f x ^ θ := (power h0 h1).comp v
theorem same : Rises fun x => x := by simpa only [zero_add, one_mul] using line le_rfl zero_le_one
/-- The sum over T cells whose shares add up to at most x. -/
theorem sum_le {ι : Type} (u : Rises f) (s : Finset ι) (y : ι → ℝ) (y0 : ∀ i ∈ s, 0 ≤ y i) {x : ℝ} (l : ∑ i ∈ s, y i ≤ x) (pos : 0 < #s) :
    ∑ i ∈ s, f (y i) ≤ #s * f (x / #s) := by
  have p : (0 : ℝ) < #s := by exact_mod_cast pos
  have := u.concave.le_map_sum (t := s) (w := fun _ => (#s : ℝ)⁻¹) (p := y) (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ p.ne']) y0
  simp only [smul_eq_mul, ← mul_sum] at this
  rw [← inv_mul_le_iff₀ p]
  refine this.trans (u.mono _ _ (mul_nonneg (by positivity) (sum_nonneg y0)) ?_)
  rw [div_eq_inv_mul]; gcongr
end Rises
theorem rises_price : Rises price :=
  .times (exp_pos _).le (.pow (.times (exp_pos _).le (Rises.same.add (by positivity))) (by norm_num) (by norm_num))
theorem rises_rejection : Rises rejection :=
  .add (.times (by positivity) (.pow (.times (div_nonneg (by positivity) ENNReal.toReal_nonneg) .same) (by norm_num) (by norm_num))) (by positivity)
theorem rises_bound {n ε o m : ℝ} (n0 : 0 ≤ n) (ε0 : 0 ≤ ε) (o0 : 0 ≤ o) (m0 : 0 ≤ m) : Rises (bound n ε o m) :=
  .plus (add_nonneg o0 ε0) (.pow (.times (by norm_num) (.plus (by positivity) rises_rejection)) (by norm_num) (by norm_num))
theorem rises_back {a : ℝ} (a0 : 0 ≤ a) : Rises (back a) :=
  .plus (by positivity) (.times (by positivity) (.plus (by positivity)
    (.times (exp_pos _).le (.pow (.times (exp_pos _).le .same) (by norm_num) (by norm_num)))))
end Graupel.Adaptive.Keygen.Back
