import Ml87.Glaze.Common.Regularity.Proof.Ring
import Ml87.Glaze.Common.Tools.GaussTheta
import Moulin.Proof.Circuit.Base1
-- A copy of `Moulin.Proof.Engine.HintSum`, cut to what is used here, with no constant changed.
open Common.Gauss
noncomputable section
namespace Moulin.Engine.Hint
open Classical Finset
open scoped ENNReal
open Matrix
variable {κ : Type} [Fintype κ] {n : ℕ}

def lattice (P : Matrix κ κ ℝ) (c : κ → ℝ) : ℝ≥0∞ :=
  ∑' z : κ → ℤ, .ofReal (Real.exp (-((fun i => z i - c i) ⬝ᵥ P *ᵥ fun i => z i - c i) / 2))
def schur (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => P i.succ j.succ - P i.succ 0 * P 0 j.succ / P 0 0

theorem form_cons {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hP : P.IsSymm) (h0 : P 0 0 ≠ 0) (x : ℝ) (y : Fin n → ℝ) :
    (Fin.cons x y : Fin (n + 1) → ℝ) ⬝ᵥ P *ᵥ (Fin.cons x y) =
      P 0 0 * (x + (∑ j, P 0 j.succ * y j) / P 0 0) ^ 2 + y ⬝ᵥ schur P *ᵥ y := by
  have hs : ∀ i : Fin n, P i.succ 0 = P 0 i.succ := fun i => hP.apply 0 i.succ
  have h1 : y ⬝ᵥ schur P *ᵥ y = (∑ i, y i * ∑ j, P i.succ j.succ * y j) -
      (∑ j, P 0 j.succ * y j) * (∑ j, P 0 j.succ * y j) / P 0 0 := by
    rw [sum_mul_sum]
    simp only [dotProduct, mulVec, schur, hs, sum_div, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, y i * (P 0 i.succ * x + ∑ j, P i.succ j.succ * y j) =
      (∑ j, P 0 j.succ * y j) * x + ∑ i, y i * ∑ j, P i.succ j.succ * y j := by
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h1]
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hs]
  rw [h2]
  field_simp
  ring

theorem lattice_succ {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hP : P.IsSymm) (h0 : 0 < P 0 0) (c : Fin (n + 1) → ℝ) :
    ∃ u : (Fin n → ℤ) → ℝ, lattice P c = ∑' y : Fin n → ℤ, .ofReal (theta (√(P 0 0))⁻¹ (u y)) * .ofReal (Real.exp
      (-((fun i => y i - c i.succ) ⬝ᵥ schur P *ᵥ fun i => y i - c i.succ) / 2)) := by
  refine ⟨fun y => c 0 - (∑ j, P 0 j.succ * (y j - c j.succ)) / P 0 0, ?_⟩
  have hs : (√(P 0 0))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr h0).ne'
  rw [lattice, ← (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  rw [← tsum_weights hs, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  have he : (fun i => (((Fin.consEquiv fun _ : Fin (n + 1) => ℤ) (x, y) i : ℤ) : ℝ) - c i) =
      (Fin.cons (x - c 0) fun i => y i - c i.succ : Fin (n + 1) → ℝ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.consEquiv]
  rw [he, form_cons hP h0.ne', ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, inv_pow, Real.sq_sqrt h0.le]
  congr 2
  field_simp
  ring

theorem lattice_near_fin {r : ℝ} (hr : 1 ≤ r) : ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ), P.IsSymm →
    (∀ x, x ≠ 0 → 0 < x ⬝ᵥ P *ᵥ x) → (∀ x, r ^ 2 * (x ⬝ᵥ P *ᵥ x) ≤ x ⬝ᵥ x) → ∃ K : ℝ≥0∞, ∀ c,
      .ofReal ((1 - delta r) ^ n) * K ≤ lattice P c ∧ lattice P c ≤ .ofReal ((1 + delta r) ^ n) * K
  | 0, P, _, _, _ => ⟨1, fun c => by simp [lattice, dotProduct]⟩
  | n + 1, P, hP, hpos, hup => by
    have he : (Fin.cons 1 0 : Fin (n + 1) → ℝ) ⬝ᵥ P *ᵥ (Fin.cons 1 0) = P 0 0 := by
      simp [dotProduct, mulVec, Fin.sum_univ_succ]
    have h0 : 0 < P 0 0 := he ▸ hpos _ fun h => one_ne_zero (congrFun h 0)
    have h1 : r ^ 2 * P 0 0 ≤ 1 := by
      have := hup (Fin.cons 1 0)
      rw [he] at this
      simpa [dotProduct, Fin.sum_univ_succ] using this
    have hq : 0 < √(P 0 0) := Real.sqrt_pos.mpr h0
    have hrs : r ≤ (√(P 0 0))⁻¹ := by
      rw [← one_div, le_div_iff₀ hq, ← sq_le_one_iff₀ (by positivity), mul_pow, Real.sq_sqrt h0.le]
      exact h1
    obtain ⟨K, hK⟩ := lattice_near_fin hr n (schur P)
      (IsSymm.ext fun i j => by rw [schur, schur, hP.apply i.succ j.succ, hP.apply 0 j.succ, hP.apply i.succ 0, mul_comm])
      (fun y hy => by
        have := hpos (Fin.cons (-((∑ j, P 0 j.succ * y j) / P 0 0)) y) fun h => hy (funext fun i => congrFun h i.succ)
        simpa [form_cons hP h0.ne'] using this)
      (fun y => by
        have := hup (Fin.cons 0 y)
        rw [form_cons hP h0.ne'] at this
        have h2 : (Fin.cons 0 y : Fin (n + 1) → ℝ) ⬝ᵥ (Fin.cons 0 y) = y ⬝ᵥ y := by simp [dotProduct, Fin.sum_univ_succ]
        have h3 : 0 ≤ r ^ 2 * (P 0 0 * (0 + (∑ j, P 0 j.succ * y j) / P 0 0) ^ 2) := by positivity
        rw [h2, mul_add] at this
        linarith)
    have hd : 0 ≤ 1 - delta r := by linarith [delta_lt_one hr]
    have hd' : 0 ≤ 1 + delta r := by linarith [delta_nonneg r]
    have hw : 0 ≤ (√(P 0 0))⁻¹ * √(2 * Real.pi) := by positivity
    refine ⟨.ofReal ((√(P 0 0))⁻¹ * √(2 * Real.pi)) * K, fun c => ?_⟩
    obtain ⟨u, hu⟩ := lattice_succ hP h0 c
    have ht := fun y => theta_mem (by linarith : 0 < r) hrs (u y)
    have key : ∀ e : ℝ, 0 ≤ e → ENNReal.ofReal (e ^ (n + 1)) * (.ofReal ((√(P 0 0))⁻¹ * √(2 * Real.pi)) * K) =
        .ofReal ((√(P 0 0))⁻¹ * √(2 * Real.pi) * e) * (.ofReal (e ^ n) * K) := fun e h => by
      rw [pow_succ, ENNReal.ofReal_mul (pow_nonneg h n), ENNReal.ofReal_mul hw]; ring
    rw [key _ hd, key _ hd', hu]
    constructor
    · refine (mul_le_mul_right (hK fun i => c i.succ).1 _).trans ?_
      rw [lattice, ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun y => mul_le_mul_left (ENNReal.ofReal_le_ofReal (ht y).1) _
    · refine le_trans ?_ (mul_le_mul_right (hK fun i => c i.succ).2 _)
      rw [lattice, ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun y => mul_le_mul_left (ENNReal.ofReal_le_ofReal (ht y).2) _

theorem form_equiv (e : Fin n ≃ κ) (P : Matrix κ κ ℝ) (x : κ → ℝ) :
    (x ∘ e) ⬝ᵥ P.submatrix e e *ᵥ (x ∘ e) = x ⬝ᵥ P *ᵥ x := by
  rw [submatrix_mulVec_equiv, comp_equiv_dotProduct_comp_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id]

theorem lattice_near (P : Matrix κ κ ℝ) (hP : P.IsSymm) (hpos : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ P *ᵥ x) {r : ℝ} (hr : 1 ≤ r)
    (hup : ∀ x, r ^ 2 * (x ⬝ᵥ P *ᵥ x) ≤ x ⬝ᵥ x) : ∃ K : ℝ≥0∞, ∀ c,
    .ofReal ((1 - delta r) ^ Fintype.card κ) * K ≤ lattice P c ∧
      lattice P c ≤ .ofReal ((1 + delta r) ^ Fintype.card κ) * K := by
  let e := (Fintype.equivFin κ).symm
  have hx : ∀ x : Fin (Fintype.card κ) → ℝ, x = (x ∘ e.symm) ∘ e := fun x => by
    rw [Function.comp_assoc, e.symm_comp_self, Function.comp_id]
  obtain ⟨K, hK⟩ := lattice_near_fin hr _ (P.submatrix e e) (hP.submatrix e)
    (fun x h => by rw [hx x, form_equiv]; exact hpos _ fun h' => h (by rw [hx x, h']; rfl))
    (fun x => by rw [hx x, form_equiv, comp_equiv_dotProduct_comp_equiv]; exact hup _)
  refine ⟨K, fun c => ?_⟩
  have : lattice P c = lattice (P.submatrix e e) (c ∘ e) := by
    rw [lattice, lattice, ← (e.symm.arrowCongr (Equiv.refl ℤ)).tsum_eq]
    exact tsum_congr fun z => by rw [← form_equiv e]; rfl
  rw [this]
  exact hK _
end Moulin.Engine.Hint
