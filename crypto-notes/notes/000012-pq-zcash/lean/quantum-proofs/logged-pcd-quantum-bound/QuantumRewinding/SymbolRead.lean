import QuantumRewinding.OracleCells
import QuantumRewinding.TestSearch
/-! Reading a word from one symbol. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem read_core {Γ : Type} [Fintype Γ] {X Pl M : E →ₗ[ℂ] E} (S : F →ₗ[ℂ] E) (Φ : Γ → E →ₗ[ℂ] E)
    {κ τ : ℝ} (hκ : κ = Fintype.card Γ) (h1 : 1 < κ) (hτ : 0 < τ) (hX : Pos X) (hPl : Proj Pl)
    (hM : Proj M) (hΦ : ∀ γ, (Φ γ).IsSymmetric) (sum : ∑ γ, Φ γ = ((κ + 1 : ℝ) : ℂ) • M - 1)
    (dom : ∀ η, κ⁻¹ * ∑ γ, ‖S† (Pl (Φ γ η))‖ ^ 2 ≤ ev X η) (χ : E) (hχ : Pl χ = χ) :
    ev (ridge τ X) χ ≤ (κ + 1) / (κ - 1) * ‖(1 - M) χ‖ ^ 2 + ev (ridge τ (S ∘ₗ S†)) χ := by
  have k0 : 0 < κ := by linarith
  have k1 : 0 < κ - 1 := by linarith
  have kc : (κ : ℂ) ≠ 0 := by exact_mod_cast k0.ne'
  set c : ℝ := √κ⁻¹ with hc
  have c2 : c ^ 2 = κ⁻¹ := Real.sq_sqrt (by positivity)
  obtain ⟨ξ, hξ⟩ := ridge_attain hτ S χ
  set St : Reg Γ F →ₗ[ℂ] E := row fun γ => ((c : ℂ) • Φ γ) ∘ₗ Pl ∘ₗ S with hSt
  set ξ' : Reg Γ F := WithLp.toLp 2 fun _ => (c : ℂ) • ξ with hξ'
  have d : St ∘ₗ St† ≼ X := fun η => by
    refine le_trans (le_of_eq ?_) (dom η)
    rw [ev_gram, hSt, adj_row, col_norm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [adjoint_comp, adjoint_comp, sym_adj hPl.sym, sym_adj (sym_rsmul (hΦ γ) c)]
    simp only [comp_apply, LinearMap.smul_apply, map_smul, nsmul, c2]
  have n' : ‖ξ'‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [reg_norm]; simp only [hξ', nsmul, c2]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hκ]; field_simp
  set ψ := Pl (χ - S ξ) with hψ
  have eu : Pl (S ξ) = χ - ψ := by rw [hψ, map_sub, hχ]; abel
  have e1 : St ξ' = ((κ⁻¹ : ℝ) : ℂ) • (((κ + 1 : ℝ) : ℂ) • M - 1) (χ - ψ) := by
    rw [← sum, ← eu, hSt, row_ap, LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [hξ', comp_apply, LinearMap.smul_apply, map_smul, smul_smul]
    rw [← Complex.ofReal_mul, ← sq, c2]
  have e2 : χ - St ξ' = M ψ + (1 - M) (((1 + κ⁻¹ : ℝ) : ℂ) • χ - ((κ⁻¹ : ℝ) : ℂ) • ψ) := by
    rw [e1]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]
    push_cast
    match_scalars <;> field_simp <;> ring
  have h := ridge_le hX hτ St d χ ξ'
  rw [e2, hM.split, n', map_sub, map_smul, map_smul, nsub, nsmul, nsmul, re_smul_left, re_smul_right] at h
  have t := two_re ((1 - M) χ) (-(1 - M) ψ) k1
  rw [inner_neg_right, Complex.neg_re, norm_neg] at t
  have p := hM.pyth ψ
  have l := hPl.le (χ - S ξ)
  set x := ‖(1 - M) χ‖ ^ 2
  set y := ‖(1 - M) ψ‖ ^ 2
  set r := (⟪(1 - M) χ, (1 - M) ψ⟫_ℂ).re
  have t2 : (1 + κ⁻¹) * κ⁻¹ * (2 * -r) ≤ (1 + κ⁻¹) * κ⁻¹ * (x / (κ - 1) + (κ - 1) * y) := by gcongr
  have e3 : (1 + κ⁻¹) ^ 2 * x + (1 + κ⁻¹) * κ⁻¹ * (x / (κ - 1) + (κ - 1) * y) + κ⁻¹ ^ 2 * y
      = (κ + 1) / (κ - 1) * x + y := by field_simp; ring
  rw [hξ]; linarith

section char
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {ψ : AddChar K ℂ}
theorem char_sq (ψ : AddChar K ℂ) (x : K) : ψ x * ψ x = 1 := by
  rw [← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]
theorem char_real (ψ : AddChar K ℂ) (x : K) : starRingEnd ℂ (ψ x) = ψ x := by
  rcases mul_self_eq_one_iff.1 (char_sq ψ x) with h | h <;> simp [h]
/-- The nonzero elements γ. -/
abbrev Nz (K : Type) [Field K] := {γ : K // γ ≠ 0}
theorem card_nz : (Fintype.card (Nz K) : ℝ) = Fintype.card K - 1 := by
  have : Fintype.card (Nz K) + 1 = Fintype.card K := by
    have h := @Fintype.card_pos K _ _
    have : Fintype.card (Nz K) = Fintype.card K - 1 := by simp [Nz]
    omega
  rw [← this]; push_cast; ring
theorem char_sum (hψ : ψ ≠ 1) (x : K) :
    ∑ γ : Nz K, ψ (γ * x) = (if x = 0 then (Fintype.card K : ℂ) else 0) - 1 := by
  have h := AddChar.sum_mulShift x (AddChar.IsPrimitive.of_ne_one hψ)
  rw [Fintype.sum_eq_add_sum_subtype_ne _ 0, zero_mul, AddChar.map_zero_eq_one] at h
  rw [eq_sub_iff_add_eq', h]; split_ifs <;> simp
theorem char_dot {k : ℕ} (hψ : ψ ≠ 1) {γ : K} (hγ : γ ≠ 0) {Ω Ω' : Fin k → K} (ne : Ω ≠ Ω') :
    ∑ a : Fin k → K, ψ (γ * (a ⬝ᵥ Ω)) * ψ (γ * (a ⬝ᵥ Ω')) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  have d : Ω i + Ω' i ≠ 0 := fun h => hi (CharTwo.add_eq_zero.1 h)
  obtain ⟨x, hx⟩ := AddChar.ne_one_iff.1 hψ
  set s := ∑ a : Fin k → K, ψ (γ * (a ⬝ᵥ Ω)) * ψ (γ * (a ⬝ᵥ Ω')) with hs
  have : s = ψ x * s := by
    rw [hs, Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight (Pi.single i (x / (γ * (Ω i + Ω' i))) : Fin k → K))]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Equiv.coe_addRight, ← AddChar.map_add_eq_mul, add_dotProduct, single_dotProduct]
    congr 1; field_simp; ring
  have h2 : (1 - ψ x) * s = 0 := by rw [sub_mul, one_mul, ← this, sub_self]
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hx.symm)
end char

section avga
variable {W Rs : Type} [Fintype W] [Fintype Rs] [DecidableEq W] [DecidableEq Rs] [Nonempty W]
/-- P_a: the projector of the a-part of a cell on the uniform state. -/
def avgA : Matrix (W × Rs) (W × Rs) ℂ :=
  Matrix.of fun v v' => if v.2 = v'.2 then (Fintype.card W : ℂ)⁻¹ else 0
theorem avgA_ap (v v' : W × Rs) : avgA v v' = if v.2 = v'.2 then (Fintype.card W : ℂ)⁻¹ else 0 := rfl
theorem avgA_diag (f : W → ℂ) : (avgA : Matrix (W × Rs) _ ℂ) * Matrix.diagonal (fun v => f v.1) * avgA
    = ((∑ a, f a) / Fintype.card W) • avgA := by
  ext v v'
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single v.2 (fun r _ ne => by simp [Matrix.mul_diagonal, avgA_ap, ne.symm]) (by simp)]
  simp only [Matrix.mul_diagonal, avgA_ap, if_true]; ring
theorem avgA_avg (S : Finset (W × Rs)) (hS : ∀ a a' r, (a, r) ∈ S → (a', r) ∈ S) : avgA * avg S = avg S := by
  ext v v'
  have c : (Fintype.card W : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_congr rfl (g := fun _ => (Fintype.card W : ℂ)⁻¹ * avg S v v') fun a _ => ?_]
  · simp [← mul_assoc, c]
  · rw [Finset.sum_eq_single v.2 (fun r _ ne => by simp [avgA_ap, ne.symm]) (by simp)]
    have : (a, v.2) ∈ S ↔ v ∈ S := ⟨hS a v.1 v.2, hS v.1 a v.2⟩
    simp only [avgA_ap, avg_ap, this, if_true]
theorem avgA_proj {A Pt : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] (z : Pt) :
    Proj (cell z avgA : Sp A Pt (W × Rs) →ₗ[ℂ] _) := by
  refine ⟨cell_sym z fun v v' => ?_, ?_⟩
  · simp only [avgA_ap, eq_comm (a := v'.2)]; split_ifs <;> simp
  · have := avgA_diag (W := W) (Rs := Rs) fun _ => 1
    have c : (Fintype.card W : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [Matrix.diagonal_one, mul_one] at this
    rw [cell_mul, this]; simp [c]
end avga

end QuantumRewinding
