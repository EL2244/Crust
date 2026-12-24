import Mathlib
open scoped RealInnerProductSpace BigOperators
namespace ProjectionBounds
section Hilb
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- orthogonal projection: symmetric and idempotent -/
def IsProj (P : V →ₗ[ℝ] V) : Prop := (∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫) ∧ ∀ x, P (P x) = P x

lemma amgm (a b : V) : ⟪a, b⟫ ≤ ‖a‖^2 + ‖b‖^2 / 4 := by
  have h := real_inner_le_norm a b
  nlinarith [sq_nonneg (‖a‖ - ‖b‖/2)]

lemma proj_sq {P : V →ₗ[ℝ] V} (h : IsProj P) (x : V) : ‖P x‖^2 = ⟪x, P x⟫ := by
  rw [← real_inner_self_eq_norm_sq, h.1, h.2]

lemma proj_pyth {P : V →ₗ[ℝ] V} (h : IsProj P) (x : V) : ‖x - P x‖^2 = ‖x‖^2 - ‖P x‖^2 := by
  rw [norm_sub_sq_real, proj_sq h]; ring

lemma step {P : V →ₗ[ℝ] V} (h : IsProj P) (v x : V) :
    ⟪v, x⟫ - ⟪v, P x⟫ ≤ ‖v - P v‖^2 + (‖x‖^2 - ‖P x‖^2) / 4 := by
  have h1 := amgm (v - P v) (x - P x)
  rw [proj_pyth h x] at h1
  have h2 : ⟪v - P v, x - P x⟫ = ⟪v, x⟫ - ⟪v, P x⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, h.1, h.1, h.2]; ring
  linarith

/-- apply the head of the list first -/
def run : List (V →ₗ[ℝ] V) → V → V
  | [], x => x
  | P :: l, x => run l (P x)

lemma tele (l : List (V →ₗ[ℝ] V)) (hl : ∀ P ∈ l, IsProj P) (v x : V) :
    ⟪v, x⟫ - ⟪v, run l x⟫ ≤ (l.map fun P => ‖v - P v‖^2).sum + (‖x‖^2 - ‖run l x‖^2) / 4 := by
  induction l generalizing x with
  | nil => simp [run]
  | cons P l ih =>
    have h1 := step (hl P (by simp)) v x
    have h2 := ih (fun Q hQ => hl Q (by simp [hQ])) (P x)
    simp only [run, List.map_cons, List.sum_cons]
    linarith

theorem union_bound (l : List (V →ₗ[ℝ] V)) (hl : ∀ P ∈ l, IsProj P) (v : V) :
    ‖v‖^2 - ‖run l v‖^2 ≤ 4 * (l.map fun P => ‖v - P v‖^2).sum := by
  have h := tele l hl v v
  rw [real_inner_self_eq_norm_sq] at h
  have h2 := real_inner_le_norm v (run l v)
  nlinarith [sq_nonneg (‖v‖ - ‖run l v‖)]

theorem palindrome (B Bs F : V →ₗ[ℝ] V) (hadj : ∀ x y, ⟪x, Bs y⟫ = ⟪B x, y⟫)
    (hB : ∀ x, ‖B x‖ ≤ ‖x‖) (hF : IsProj F) (v : V) (hv : F v = v) :
    ⟪v, F (Bs (B v))⟫ = ‖B v‖^2 ∧ ‖F (Bs (B v))‖^2 ≤ ‖B v‖^2 ∧
    ‖v - F (Bs (B v))‖^2 ≤ ‖v‖^2 - ‖B v‖^2 ∧
    ‖v‖^2 - ‖F (Bs (B v))‖^2 ≤ 2 * (‖v‖^2 - ‖B v‖^2) := by
  have h1 : ⟪v, F (Bs (B v))⟫ = ‖B v‖^2 := by
    rw [← hF.1, hv, hadj, real_inner_self_eq_norm_sq]
  have h2 : ‖Bs (B v)‖^2 ≤ ‖B v‖^2 := by
    have a : ‖Bs (B v)‖^2 = ⟪B (Bs (B v)), B v⟫ := by rw [← hadj, real_inner_self_eq_norm_sq]
    have b := real_inner_le_norm (B (Bs (B v))) (B v)
    have c := mul_le_mul_of_nonneg_right (hB (Bs (B v))) (norm_nonneg (B v))
    nlinarith [sq_nonneg (‖Bs (B v)‖ - ‖B v‖)]
  have h3 : ‖F (Bs (B v))‖^2 ≤ ‖B v‖^2 := by
    have := proj_pyth hF (Bs (B v))
    nlinarith [sq_nonneg ‖Bs (B v) - F (Bs (B v))‖]
  have h4 := norm_sub_sq_real v (F (Bs (B v)))
  refine ⟨h1, h3, by linarith, ?_⟩
  nlinarith [sq_nonneg ‖v - F (Bs (B v))‖]
end Hilb

section Complex
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
attribute [local instance] InnerProductSpace.complexToReal

/-- a complex linear map as a real one -/
def re (P : V →ₗ[ℂ] V) : V →ₗ[ℝ] V := ⟨⟨P, P.map_add⟩, fun r x => P.map_smul (r : ℂ) x⟩
lemma re_proj {P : V →ₗ[ℂ] V} (h : P.IsSymmetric ∧ ∀ x, P (P x) = P x) : IsProj (re P) :=
  ⟨fun x y => congrArg Complex.re (h.1 x y), h.2⟩
lemma run_re (l : List (V →ₗ[ℂ] V)) (v : V) : run (l.map re) v = l.foldl (fun x P => P x) v := by
  induction l generalizing v with
  | nil => rfl
  | cons P l ih => exact ih _

theorem union_bound_complex (l : List (V →ₗ[ℂ] V)) (hl : ∀ P ∈ l, P.IsSymmetric ∧ ∀ x, P (P x) = P x) (v : V) :
    ‖v‖^2 - ‖l.foldl (fun x P => P x) v‖^2 ≤ 4 * (l.map fun P => ‖v - P v‖^2).sum := by
  have := union_bound (l.map re) (fun Q h => by obtain ⟨P, a, rfl⟩ := List.mem_map.1 h; exact re_proj (hl P a)) v
  rwa [run_re, List.map_map] at this

theorem palindrome_complex (B Bs F : V →ₗ[ℂ] V) (hadj : ∀ x y, inner ℂ x (Bs y) = inner ℂ (B x) y)
    (hB : ∀ x, ‖B x‖ ≤ ‖x‖) (hF : F.IsSymmetric ∧ ∀ x, F (F x) = F x) (v : V) (hv : F v = v) :
    ‖v - F (Bs (B v))‖^2 ≤ ‖v‖^2 - ‖B v‖^2 ∧ ‖v‖^2 - ‖F (Bs (B v))‖^2 ≤ 2 * (‖v‖^2 - ‖B v‖^2) :=
  (palindrome (re B) (re Bs) (re F) (fun x y => congrArg Complex.re (hadj x y)) hB (re_proj hF) v hv).2.2
end Complex

section PlantedRow
open Matrix
variable {R : Type*} [CommRing R] {n t H : Type*} [Fintype n] [Fintype H]

theorem plant (A : Matrix n H R) (S : Matrix t n R) (E : Matrix t H R) (Δ : t → R) (a : H → R)
    (U1 : n → R) (U2 : t → R) (c c' : R) (z z' : H → R) (e e' : n → R) (f f' : t → R)
    (h1 : A *ᵥ z + e = c • U1) (h2 : (S * A + E + vecMulVec Δ a) *ᵥ z + f = c • U2)
    (h1' : A *ᵥ z' + e' = c' • U1) (h2' : (S * A + E + vecMulVec Δ a) *ᵥ z' + f' = c' • U2) :
    (a ⬝ᵥ (c' • z - c • z')) • Δ =
      -(E *ᵥ (c' • z - c • z') - S *ᵥ (c' • e - c • e') + (c' • f - c • f')) := by
  have hv : ∀ y : H → R, vecMulVec Δ a *ᵥ y = (a ⬝ᵥ y) • Δ := by
    intro y; ext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have g1 : A *ᵥ z = c • U1 - e := eq_sub_of_add_eq h1
  have g1' : A *ᵥ z' = c' • U1 - e' := eq_sub_of_add_eq h1'
  rw [add_mulVec, add_mulVec, ← mulVec_mulVec, g1, hv, mulVec_sub, mulVec_smul] at h2
  rw [add_mulVec, add_mulVec, ← mulVec_mulVec, g1', hv, mulVec_sub, mulVec_smul] at h2'
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul]
  simp only [mulVec_sub, mulVec_smul]
  ext i
  have p := congrFun h2 i
  have p' := congrFun h2' i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at p p' ⊢
  linear_combination c' * p - c * p'

theorem view (a W W' : H → R) (c c' : R) :
    a ⬝ᵥ (c' • (c • W) - c • (c' • W')) = c * c' * (a ⬝ᵥ (W - W')) := by
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
end PlantedRow

section Swap
open Classical
/-- a, b iid with weights p on a finite set s; x drawn from any kernel k(a+b, .) >= 0 on a finite set -/
theorem swap {G X : Type*} [AddCommGroup G] (s : Finset G) (p : G → ℝ) (hp : ∀ g, 0 ≤ p g)
    (xs : Finset X) (k : G → X → ℝ) (hk : ∀ g x, 0 ≤ k g x)
    (N : X → G → ℝ) (hN : ∀ x a b, N x (a + b) ≤ N x a + N x b) (r : ℝ) :
    ∑ a ∈ s, ∑ b ∈ s, ∑ x ∈ xs, p a * p b * k (a + b) x * (if 2 * r < N x (a + b) then 1 else 0)
    ≤ 2 * ∑ a ∈ s, ∑ b ∈ s, ∑ x ∈ xs, p a * p b * k (a + b) x * (if r < N x b then 1 else 0) := by
  have sym : ∑ a ∈ s, ∑ b ∈ s, ∑ x ∈ xs, p a * p b * k (a + b) x * (if r < N x a then (1:ℝ) else 0)
      = ∑ a ∈ s, ∑ b ∈ s, ∑ x ∈ xs, p a * p b * k (a + b) x * (if r < N x b then 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_
    rw [add_comm b a, mul_comm (p b) (p a)]
  rw [two_mul (∑ a ∈ s, _)]
  conv_rhs => lhs; rw [← sym]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun x _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (hp a) (hp b)) (hk _ _))
  have := hN x a b
  split_ifs <;> first | (exfalso; linarith) | norm_num
end Swap
end ProjectionBounds
#print axioms ProjectionBounds.union_bound
#print axioms ProjectionBounds.palindrome
#print axioms ProjectionBounds.union_bound_complex
#print axioms ProjectionBounds.palindrome_complex
#print axioms ProjectionBounds.plant
#print axioms ProjectionBounds.view
#print axioms ProjectionBounds.swap
