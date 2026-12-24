import Mathlib
import BalanceAlgebra
import BadOutputs
/-! Theorem 6: the algebra of digits. k is the prime field and F an extension of it. -/
open Finset

namespace FieldChallenge
variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Finite F]
local notation "Tr" => Algebra.trace k F

/-- a digit, like every k-linear function of a word, has the form Tr(λ μ) -/
theorem digit_trace (f : F →ₗ[k] k) : ∃ l : F, ∀ μ, f μ = Tr (l * μ) := by
  have : Finite k := Finite.of_injective _ (algebraMap k F).injective
  exact ⟨((Algebra.traceForm k F).toDual (traceForm_nondegenerate k F)).symm f, fun μ => by
    rw [← Algebra.traceForm_apply, LinearMap.BilinForm.apply_toDual_symm_apply]⟩

variable {R : Type*} [Fintype R]
/-- Ver's checks: with s_r = ⟨l_r, μ⟩ and h_b = m_b + ∑ γ_br s_r, the trace of h_b is T_b + ∑ γ_br U_r -/
def TraceChecks (s : R → F) (U : R → k) (m : Fin 2 → F) (T : Fin 2 → k) (γ : Fin 2 → R → k) : Prop :=
  ∀ b, Tr (m b + ∑ r, γ b r • s r) = T b + ∑ r, γ b r * U r

/-- Soundness: if some relation Tr s_r = U_r fails, the γ that pass both checks have density 1/p₀². -/
theorem trace_checks_sound (s : R → F) (U : R → k) (m : Fin 2 → F) (T : Fin 2 → k) (r0 : R) (h : Tr (s r0) ≠ U r0) :
    dens {γ | TraceChecks s U m T γ} = 1 / Nat.card k ^ 2 := by
  classical
  have : Finite k := Finite.of_injective _ (algebraMap k F).injective
  let f : (Fin 2 → R → k) →+ (Fin 2 → k) :=
    { toFun := fun γ b => ∑ r, γ b r * (Tr (s r) - U r)
      map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp [add_mul, sum_add_distrib] }
  have sj : Function.Surjective f := fun y => ⟨fun b => Pi.single r0 (y b / (Tr (s r0) - U r0)), funext fun b => by
    simp [f, Pi.single_apply, sub_ne_zero.2 h]⟩
  obtain ⟨γ0, h0⟩ := sj fun b => T b - Tr (m b)
  have e : {γ | TraceChecks s U m T γ} = (· + γ0) '' f.ker := by
    ext γ
    rw [Set.image_add_right, Set.mem_preimage, SetLike.mem_coe, AddMonoidHom.mem_ker, map_add, map_neg, h0,
      add_neg_eq_zero, funext_iff]
    refine forall_congr' fun b => ?_
    simp only [f, map_add, map_sum, map_smul, smul_eq_mul, mul_sub, sum_sub_distrib, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    constructor <;> intro h <;> linear_combination h
  have c := AddSubgroup.card_mul_index f.ker
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 sj, AddSubgroup.card_top, Nat.card_fun (β := k)] at c
  have k0 : (Nat.card k : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have n0 : (Nat.card f.ker : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [dens, e, Set.ncard_image_of_injective _ (add_left_injective _), ← c, ← Nat.card_coe_set_eq]
  simp only [SetLike.coe_sort_coe, Nat.card_eq_fintype_card, Fintype.card_fin]
  push_cast; field_simp

omit [Finite F] in
/-- Completeness: true relations pass for every γ. -/
theorem trace_checks_complete (s : R → F) (m : Fin 2 → F) (γ : Fin 2 → R → k) :
    TraceChecks s (fun r => Tr (s r)) m (fun b => Tr (m b)) γ := fun b => by simp

/-- Hiding: for uniform masks, the values (T_b, h_b) have the same law for any two word vectors that satisfy the
same relations, however γ is computed from T. -/
theorem trace_checks_hide [Fintype F] (s s' : R → F) (h : ∀ r, Tr (s r) = Tr (s' r))
    (γ : (Fin 2 → k) → Fin 2 → R → k) (D : (Fin 2 → k) × (Fin 2 → F) → ℝ) :
    ∑ m : Fin 2 → F, D (fun b => Tr (m b), fun b => m b + ∑ r, γ (fun b => Tr (m b)) b r • s r) =
    ∑ m : Fin 2 → F, D (fun b => Tr (m b), fun b => m b + ∑ r, γ (fun b => Tr (m b)) b r • s' r) := by
  let Φ : (R → F) → (Fin 2 → F) → Fin 2 → F := fun t m b => m b + ∑ r, γ (fun b => Tr (m b)) b r • t r
  have tr : ∀ t, (∀ r, Tr (t r) = 0) → ∀ m, (fun b => Tr (Φ t m b)) = fun b => Tr (m b) := fun t ht m => by
    ext b; simp [Φ, ht]
  have z : ∀ r, Tr ((s - s') r) = 0 := fun r => by simp [h]
  have inj : Function.Injective (Φ (s - s')) := fun m m' e => by
    have t := (tr _ z m).symm.trans (e ▸ tr _ z m')
    funext b
    have := congrFun e b
    simp only [Φ, t] at this
    exact add_right_cancel this
  refine Fintype.sum_bijective _ (Finite.injective_iff_bijective.1 inj) _ _ fun m => ?_
  rw [tr _ z]
  congr 2; ext b
  simp only [Φ, Pi.sub_apply, smul_sub, sum_sub_distrib]; ring

omit [Finite F] in
/-- Balance with digits. The pads p and the values z lie in k, the blinders ν and the challenges x in F, and z_i reads the first digit f of the word v*. A wrong sum forces x₀ or x onto its one root. -/
theorem digits_balance (p0 : ℕ) [CharP k p0] (hp : 2 ^ 64 ≤ p0) {n : ℕ} (hn : n ≤ 2 ^ 11) (f : F →ₗ[k] k)
    (hf : f 1 = 1) (v : Fin n → ℤ) (hv : ∀ i, v i ∈ Set.Ico (-2 ^ 51) (2 ^ 51)) (V : ℤ) (hV : |V| < 2 ^ 63)
    (w vs ws tag x0 : Fin n → F) (z : Fin n → k) (p P : Fin n → Fin n → k) (ν y x Υ : Fin n → Fin n → F)
    (early : ∀ i, tag i = w i + x0 i * v i) (hTag : ∀ i, tag i = ws i + x0 i * vs i)
    (hY : ∀ i j, i ≠ j → y i j = ν i j + x (min i j) (max i j) * algebraMap k F (p i j))
    (hZ : ∀ i, z i = f (vs i) + ∑ j with j ≠ i, p i j)
    (edge : ∀ i j, i < j → y i j + y j i = Υ i j + x i j * algebraMap k F (P i j))
    (total : ∑ i, z i - ∑ i, ∑ j with i < j, P i j = V) :
    ∑ i, v i = V ∨ (∃ i, vs i ≠ v i ∧ x0 i = (w i - ws i) / (vs i - v i)) ∨
      ∃ i j, i < j ∧ p i j + p j i ≠ P i j ∧
        x i j = (Υ i j - ν i j - ν j i) / algebraMap k F (p i j + p j i - P i j) := by
  have := charP_of_injective_algebraMap (algebraMap k F).injective p0
  by_cases h : ∃ i, vs i ≠ v i
  · obtain ⟨i, h⟩ := h
    exact .inr (.inl ⟨i, h, (BalanceAlgebra.tag_one _ _ _ _ h _).1 ((early i).symm.trans (hTag i))⟩)
  push Not at h
  have := BalanceAlgebra.balance_form p0 hp hn v hv V hV w vs ws tag x0 (fun i => algebraMap k F (z i))
    (fun i j => algebraMap k F (p i j)) ν y x (fun i j => algebraMap k F (P i j)) Υ early hTag hY
    (fun i => by rw [hZ, h, ← mul_one (v i : F), ← zsmul_eq_mul, map_zsmul, hf]; simp) edge
    (by simpa using congrArg (algebraMap k F) total)
  simpa only [← map_add, ← map_sub, (algebraMap k F).injective.ne_iff] using this

#print axioms digit_trace
#print axioms trace_checks_sound
#print axioms trace_checks_complete
#print axioms trace_checks_hide
#print axioms digits_balance
end FieldChallenge
