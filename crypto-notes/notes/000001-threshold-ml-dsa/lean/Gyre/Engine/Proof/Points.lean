import Gyre.Engine.Proof.Steps
import Gyre.Circuit.Proof.Base
/-! # Points, the padded corrupt set and Vandermonde systems -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup}

theorem point_injective (hN : p.N ≤ 128) : Function.Injective (point (p := p)) := by
  intro i j h
  have h1 : ((i.val : ℕ) : Fq) = (j.val : ℕ) := by simpa [point] using h
  have hi := i.isLt; have hj := j.isLt
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rw [Nat.mod_eq_of_lt (by unfold q; omega), Nat.mod_eq_of_lt (by unfold q; omega)] at h1
  exact Fin.ext h1

theorem point_ne_zero (hN : p.N ≤ 128) (j : Party p) : point j ≠ 0 := by
  intro h
  have h1 : ((j.val + 1 : ℕ) : Fq) = 0 := by simpa [point] using h
  rw [ZMod.natCast_eq_zero_iff] at h1
  have := Nat.le_of_dvd (by omega) h1
  have hj := j.isLt
  unfold q at this; omega

theorem padded_spec (hp : p.Ok) : p.C ⊆ p.padded ∧ #p.padded = p.f := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have : ∃ C' : Finset (Party p), p.C ⊆ C' ∧ #C' = p.f := by
    obtain ⟨u, hu, -, hc⟩ := exists_subsuperset_card_eq (subset_univ p.C) h4 (by simp; omega)
    exact ⟨u, hu, hc⟩
  exact epsilon_spec this

/-- The polynomial with value 1 at 0 and value 0 at the padded corrupt set. -/
def offPoly (p : Setup) : Fq[X] := ∏ c ∈ p.padded, (1 - C (point c)⁻¹ * X)
def offCoef (p : Setup) : Poly p := fun k => (offPoly p).coeff k

theorem offPoly_natDegree (hp : p.Ok) : (offPoly p).natDegree ≤ p.f := by
  refine (natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ _c ∈ p.padded, 1 := sum_le_sum fun c _ => by compute_degree
    _ = p.f := by simp [(padded_spec hp).2]

theorem offCoef_at (hp : p.Ok) (j : Party p) : (offCoef p).at j = ∏ c ∈ p.padded, (1 - point j * (point c)⁻¹) := by
  have h := eval_eq_sum_range' (p := offPoly p) (Nat.lt_succ_of_le (offPoly_natDegree hp)) (point j)
  rw [Finset.sum_range] at h
  unfold Poly.at offCoef
  rw [← h, offPoly, eval_prod]
  exact prod_congr rfl fun c _ => by rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_comm]

theorem offCoef_padded (hp : p.Ok) (c : Party p) (hc : c ∈ p.padded) : (offCoef p).at c = 0 := by
  rw [offCoef_at hp]
  exact prod_eq_zero hc (by rw [mul_inv_cancel₀ (point_ne_zero hp.1 c), sub_self])

theorem offCoef_zero : offCoef p 0 = 1 := by
  simp [offCoef, offPoly, coeff_zero_eq_eval_zero, eval_prod]

theorem Poly.eval_zero_poly (c : Poly p) : c.poly.eval 0 = c 0 := by
  simp only [Poly.poly, eval_finsetSum, eval_monomial]
  rw [Fin.sum_univ_succ]; simp

theorem Poly.eval_poly (c : Poly p) (j : Party p) : c.poly.eval (point j) = c.at j := by
  simp [Poly.poly, Poly.at, eval_finsetSum, eval_monomial]

/-- A Vandermonde system on the points of `A` has an additive solution. -/
theorem exists_solve (hN : p.N ≤ 128) (A : Finset (Party p)) (d : ℕ) (hA : #A = d) :
    ∃ sol : (ℕ → Fq) →+ (Party p → Fq), ∀ e g, g < d → ∑ i ∈ A, point i ^ g * sol e i = e g := by
  let σ : A ≃ Fin d := A.equivFinOfCardEq hA
  let v : Fin d → Fq := fun i => point (σ.symm i).1
  have hv : Function.Injective v := fun i j h => σ.symm.injective (Subtype.ext (point_injective hN h))
  have hu : IsUnit (Matrix.vandermonde v).det := (Matrix.det_vandermonde_ne_zero_iff.2 hv).isUnit
  let a (e : ℕ → Fq) : Fin d → Fq := Matrix.vecMul (fun g : Fin d => e g) (Matrix.vandermonde v)⁻¹
  refine ⟨AddMonoidHom.mk' (fun e i => if h : i ∈ A then a e (σ ⟨i, h⟩) else 0) ?_, ?_⟩
  · intro e e'; funext i
    have : a (e + e') = a e + a e' := by
      simp only [a]; rw [← Matrix.add_vecMul]; rfl
    by_cases h : i ∈ A <;> simp [h, this]
  · intro e g hg
    have h1 : Matrix.vecMul (a e) (Matrix.vandermonde v) = fun g : Fin d => e g := by
      simp only [a, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
    have h2 := congrFun h1 ⟨g, hg⟩
    simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply] at h2
    rw [← h2, ← Finset.sum_coe_sort A, ← σ.symm.sum_comp]
    refine sum_congr rfl fun i _ => ?_
    simp [v, mul_comm]

/-- A bijection on values lifts along an additive section. -/
theorem exists_lift {Ω T Δ : Type} [AddCommGroup Ω] [AddCommGroup T] (val : Ω → T) (sh : T →+ Ω)
    (hv : ∀ ω e, val (ω + sh e) = val ω + e) (Θ : T × Δ ≃ T × Δ) :
    ∃ Λ : Ω × Δ ≃ Ω × Δ, ∀ ω δ, (val (Λ (ω, δ)).1, (Λ (ω, δ)).2) = Θ (val ω, δ) ∧ ∃ e, (Λ (ω, δ)).1 = ω + sh e := by
  let f (Θ : T × Δ ≃ T × Δ) (x : Ω × Δ) : Ω × Δ := (x.1 + sh ((Θ (val x.1, x.2)).1 - val x.1), (Θ (val x.1, x.2)).2)
  have hf (Θ : T × Δ ≃ T × Δ) (x : Ω × Δ) : (val (f Θ x).1, (f Θ x).2) = Θ (val x.1, x.2) := by
    simp only [f, hv, add_sub_cancel]
  have hinv (Θ : T × Δ ≃ T × Δ) (x : Ω × Δ) : f Θ.symm (f Θ x) = x := by
    have h1 := hf Θ x
    have h2 : val (f Θ x).1 = (Θ (val x.1, x.2)).1 := congrArg Prod.fst h1
    show ((f Θ x).1 + sh ((Θ.symm (val (f Θ x).1, (f Θ x).2)).1 - val (f Θ x).1), (Θ.symm (val (f Θ x).1, (f Θ x).2)).2) = x
    rw [h1, Θ.symm_apply_apply, h2]
    ext1
    · simp only [f]; rw [add_assoc, ← map_add]; simp
    · rfl
  refine ⟨⟨f Θ, f Θ.symm, hinv Θ, fun x => by simpa using hinv Θ.symm x⟩, fun ω δ => ⟨hf Θ (ω, δ), _, rfl⟩⟩
end Gyre.Engine
