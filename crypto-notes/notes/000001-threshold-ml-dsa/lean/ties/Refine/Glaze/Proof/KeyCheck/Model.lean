import Refine.Glaze.Proof.KeyCheck.Roots
import Refine.Glaze.Proof.Link
/-! # The check and the model -/
noncomputable section
namespace Refine.Glaze.KeyCheck
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical Finset Matrix
open Fips204 (R)
open Mldsa (intProduct)
open _root_.Glaze _root_.Glaze.Proof
open Nonce (adjoint get_fin ofFn_get sq_range)

theorem value_sum (s : Finset ℕ) (c : ℕ → ℝ) (G : ℕ → Elt) (j : Fin 256) :
    value (fun k => ∑ p ∈ s, c p * G p k) j = ∑ p ∈ s, c p * value (G p) j := by
  simp only [value]
  push_cast
  simp only [sum_mul, mul_sum, mul_assoc]
  exact sum_comm
/-- The weight of polynomial p, one over its variance. -/
def weight (ρ : Row) (p : ℕ) : ℝ := if p < ρ.l then ρ.v₁.2 / ρ.v₁.1 else ρ.v₂.2 / ρ.v₂.1
/-- Gamma in real numbers. -/
def exact (ρ : Row) (x : List R) (D : ℤ) : Elt :=
  fun k => ∑ p ∈ range (ρ.l + ρ.k), weight ρ p * Nonce.real (intProduct (adjoint x[p]!) x[p]!) (D * D) k
variable {ρ : Row} {x : List R} {D : ℤ} {κ : R} {S ω : ℝ}
theorem dev_sq (h : ρ.Plain) (p : Fin (ρ.l + ρ.k)) : ((model ρ x D κ S ω).dev p ^ 2)⁻¹ = weight ρ p := by
  obtain ⟨-, -, -, -, a, b, c, d⟩ := h
  have a : (0 : ℝ) < ρ.v₁.1 := by exact_mod_cast a
  have b : (0 : ℝ) < ρ.v₁.2 := by exact_mod_cast b
  have c : (0 : ℝ) < ρ.v₂.1 := by exact_mod_cast c
  have d : (0 : ℝ) < ρ.v₂.2 := by exact_mod_cast d
  simp only [model, weight]
  split_ifs <;> rw [Real.sq_sqrt (by positivity), inv_div]
theorem value_exact (h : ρ.Plain) (j : Fin 256) : value (exact ρ x D) j = (model ρ x D κ S ω).load j := by
  unfold exact Checked.load
  rw [value_sum, ← Fin.sum_univ_eq_sum_range (fun p => (weight ρ p : ℂ) * value (Nonce.real (intProduct (adjoint x[p]!) x[p]!) (D * D)) j)]
  push_cast
  refine sum_congr rfl fun p _ => ?_
  rw [value_norm, ← dev_sq (x := x) (D := D) (κ := κ) (S := S) (ω := ω) h p]
  push_cast
  rw [div_eq_mul_inv, mul_comm]
  rfl
theorem product_zero (a : R) : (intProduct (adjoint a) a)[(0 : Fin 256)] = Glaze.sq a.toList := by
  rw [sq_range, ← Fin.sum_univ_eq_sum_range (fun e => a[e]! ^ 2)]
  simp only [intProduct, Fin.getElem_fin, Vector.getElem_ofFn]
  refine sum_congr rfl fun e _ => ?_
  rw [← get_fin]
  by_cases h : e = 0
  · subst h; simp [adjoint, _root_.sq]
  · rw [if_neg (by simpa using h)]
    have := adjoint_neg a e h
    have z : (⟨(0 : Fin 256).val, (0 : Fin 256).isLt⟩ - e : Fin 256) = -e := zero_sub e
    simp only [z]
    rw [← Fin.getElem_fin, this, neg_neg, _root_.sq]; rfl
theorem load_mean (h : ρ.Plain) : avg (model ρ x D κ S ω).load = exact ρ x D 0 := by
  have e : ∀ j, (model ρ x D κ S ω).load j =
      ∑ p : Fin (ρ.l + ρ.k), weight ρ p * ‖value (Nonce.real x[p.val]! D) j‖ ^ 2 := fun j =>
    sum_congr rfl fun p _ => by rw [← dev_sq (x := x) (D := D) (κ := κ) (S := S) (ω := ω) h p, div_eq_mul_inv, mul_comm]; rfl
  unfold exact
  rw [← Fin.sum_univ_eq_sum_range (fun p => weight ρ p * Nonce.real (intProduct (adjoint x[p]!) x[p]!) (D * D) 0), avg]
  simp only [e]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum, mul_div_assoc]
  congr 1
  refine (avg_value_sq _).trans ?_
  rw [sq_real, Nonce.real, product_zero, _root_.sq]
theorem tdiv_near (a b : ℤ) (hb : 0 < b) : |(a.tdiv b : ℝ) - a / b| ≤ 1 := by
  have e : (a : ℝ) = b * (a.tdiv b : ℤ) + (a.tmod b : ℤ) := by exact_mod_cast (Int.mul_tdiv_add_tmod a b).symm
  have h1 : ((a.tmod b : ℤ) : ℝ) < b := by exact_mod_cast Int.tmod_lt_of_pos a hb
  have h2 : -(b : ℝ) < (a.tmod b : ℤ) := by exact_mod_cast Int.lt_tmod_of_pos a hb
  have hb : (0 : ℝ) < b := by exact_mod_cast hb
  have : (a.tdiv b : ℝ) - a / b = -((a.tmod b : ℤ) / b) := by rw [e]; field_simp; ring
  rw [this, abs_neg, abs_div, abs_of_pos hb, div_le_one hb, abs_le]
  exact ⟨h2.le, h1.le⟩
theorem root_add {ι : Type} (s : Finset ι) (a e : ι → ℝ) : √(∑ i ∈ s, (a i + e i) ^ 2) ≤ √(∑ i ∈ s, a i ^ 2) + √(∑ i ∈ s, e i ^ 2) := by
  have ha : 0 ≤ ∑ i ∈ s, a i ^ 2 := by positivity
  have he : 0 ≤ ∑ i ∈ s, e i ^ 2 := by positivity
  have c : ∑ i ∈ s, a i * e i ≤ √(∑ i ∈ s, a i ^ 2) * √(∑ i ∈ s, e i ^ 2) := by
    rw [← Real.sqrt_mul ha]; exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq s a e)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum, Real.sq_sqrt ha, Real.sq_sqrt he]
  linarith
theorem list_sum (g : R) (f : ℤ → ℤ) : (g.toList.map f).sum = ∑ k : Fin 256, f g[k] := by
  rw [← List.sum_ofFn]; congr 1
  exact List.ext_getElem (by rw [List.length_map, List.length_ofFn, Vector.length_toList]) fun i _ _ => by
    rw [List.getElem_map, List.getElem_ofFn, Vector.getElem_toList]; rfl

theorem fits : Fits := by
  intro ρ half h κ k1 k3
  have small : Small 31 κ := small_iff.2 fun j hj => by
    by_cases c : j = 0
    · subst c; exact k1.1.trans_lt (by norm_num)
    · exact (k1.2 ⟨j, hj⟩ fun e => c (congrArg Fin.val e)).trans_lt (by norm_num)
  refine ⟨small, fun u hu => ?_⟩
  have p := pads ρ [] 1 half 1 0 h one_pos
  have le : Glaze.sq (intProduct κ u).toList ≤ ρ.b ^ 2 := by
    have h1 := sq_times (Nonce.real κ 1) (Nonce.real u 1)
    have h2 := avg_admissible hu (model ρ [] 1 κ 1 0).kappaSq
    have h3 := p.2.1 k3
    rw [real_product, sq_real] at h1
    have ha : SelfAdjoint (Nonce.real κ 1) := p.1
    simp only [norm_sq_value ha] at h1
    rw [show Nonce.real u 1 = fun i => ((u[i] : ℤ) : ℝ) from funext fun i => div_one _] at h1
    have h4 : (Glaze.sq (intProduct κ u).toList : ℝ) / (1 * 1) ^ 2 ≤ (ρ.b / 1) ^ 2 := h1.trans_le (h2.trans h3)
    norm_num at h4
    exact_mod_cast h4
  refine ⟨le, ?_⟩
  rintro a y b ea rfl su eb hb
  rw [← ea] at small le
  exact spec_mono (pad_spec a y b su small (eb ▸ hb)) fun r hr => hr.1.2 (eb ▸ le)
theorem plain (d) (h : RowIn d) : (rowOf d).Plain := by
  obtain ⟨_, _, _, v⟩ := h
  have a := v (d.var1.1.val, d.var1.2.val) (by simp [pairs])
  have b := v (d.var2.1.val, d.var2.2.val) (by simp [pairs])
  simp only [Row.Plain, rowOf] at *
  refine ⟨by positivity, ?_, ?_, ?_, by omega, a.1, by omega, b.1⟩ <;> cases d.format <;> decide

end Refine.Glaze.KeyCheck
