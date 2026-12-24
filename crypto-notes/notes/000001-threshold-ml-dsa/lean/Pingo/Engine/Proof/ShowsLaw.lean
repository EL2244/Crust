import Pingo.Engine.Proof.Shift
/-! Uniform values through shifts, projections and products. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Function Classical
open scoped ENNReal
variable {W D Y Z : Type}

theorem unif_joint [Fintype W] [Nonempty W] [Fintype D] [Nonempty D] (R : W → Z) (Φ : W → Y) (e : D → W → W)
    (inv : ∀ δ, Involutive (e δ)) (hR : ∀ δ w, R (e δ w) = R w) (μ : PMF Y)
    (law : ∀ w, (unif D).map (fun δ => Φ (e δ w)) = μ) :
    (unif W).map (fun w => (R w, Φ w)) = ((unif W).map R).bind fun z => μ.map (z, ·) := ext_mean fun g => by
  have one : ∀ δ, mean (unif W) (fun w => g (R w, Φ (e δ w))) = mean (unif W) fun w => g (R w, Φ w) := fun δ => by
    have := mean_unif_equiv (inv δ).toPerm fun w => g (R w, Φ w)
    simpa only [Involutive.coe_toPerm, hR] using this
  rw [mean_map, ← mean_const (unif D) (mean (unif W) fun w => g (R w, Φ w)),
    mean_congr (unif D) fun δ _ => (one δ).symm, mean_comm, mean_bind, mean_map]
  exact mean_congr _ fun w _ => by rw [← law w, mean_map, mean_map]

theorem unif_of_shift [Fintype W] [Nonempty W] [Fintype D] [Nonempty D] (Φ : W → Y) (e : D → W → W)
    (inv : ∀ δ, Involutive (e δ)) (μ : PMF Y) (law : ∀ w, (unif D).map (fun δ => Φ (e δ w)) = μ) : (unif W).map Φ = μ := by
  have := congrArg (PMF.map Prod.snd) (unif_joint (fun _ => ()) Φ e inv (fun _ _ => rfl) μ law)
  simp only [PMF.map_comp, PMF.map_bind, comp_def, PMF.bind_const] at this
  exact this.trans (PMF.map_id μ)

theorem unif_proj [Fintype D] [AddCommGroup D] (π : D →+ D) (idem : ∀ x, π (π x) = π x) (f : D → D) (h : ∀ x, π (f x) = f x)
    (inj : ∀ x y, f x = f y → π x = π y) : (unif D).map f = (unif D).map π := by
  have key : ∀ x, π (f x + (x - π x)) = f x := fun x => by rw [map_add, map_sub, idem, sub_self, add_zero, h]
  have : Injective fun x => f x + (x - π x) := fun x y e => by
    have a : f x = f y := by rw [← key x, ← key y]; exact congrArg π e
    simp only [a, inj x y a, add_right_inj, sub_left_inj] at e
    exact e
  conv_rhs => rw [← unif_map_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 this)), PMF.map_comp]
  congr 1
  funext x
  exact (key x).symm

theorem given_prod (ρ : PMF Z) (μ : PMF Y) {y : Y} (hy : μ y ≠ 0) (C : Z → Prop) :
    (given (ρ.bind fun z => μ.map (z, ·)) fun p => p.2 = y ∧ C p.1).map Prod.fst = given ρ C := by
  have inner : ∀ g : Z → ℝ≥0∞, mean (ρ.bind fun z => μ.map (z, ·)) (fun p => if p.2 = y ∧ C p.1 then g p.1 else 0) =
      μ y * mean ρ fun z => if C z then g z else 0 := fun g => by
    rw [mean_bind, ← mean_mul]
    refine mean_congr _ fun z _ => ?_
    rw [mean_map, ← mean_ind_eq, ← mean_mul_const]
    refine mean_congr _ fun a _ => ?_
    by_cases h : a = y <;> simp [h, ind]
  have mass : (ρ.bind fun z => μ.map (z, ·)).toOuterMeasure {p | p.2 = y ∧ C p.1} = μ y * ρ.toOuterMeasure {z | C z} := by
    rw [← mean_ind, ← mean_ind]
    simp only [ind]
    convert inner fun _ => 1
  by_cases h : ρ.toOuterMeasure {z | C z} = 0
  · rw [given_of_null h, given_of_null (by rw [mass, h, mul_zero])]
    exact ext_mean fun g => by simp only [mean_map, mean_bind, mean_const]
  · refine ext_mean fun g => (ENNReal.mul_right_inj (mul_ne_zero hy h)
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (event_ne_top _ _))).1 ?_
    rw [mean_map, mul_assoc _ _ (mean (given ρ C) g), mul_mean_given, ← inner, ← mass, mul_mean_given]
    congr 1; funext p; congr 1

end Pingo.Engine.Proof
