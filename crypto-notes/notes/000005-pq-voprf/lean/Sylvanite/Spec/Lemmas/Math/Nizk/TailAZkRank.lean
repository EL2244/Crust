import Sylvanite.Spec.Lemmas.Math.Nizk.TailAZkCube
import Sylvanite.Spec.Lemmas.Math.Nizk.Prob
/-!
Schwartz–Zippel bound on the chance that a determinant with polynomial entries, nonzero at 0, vanishes at a uniform
point; facts on `dot`, coefficients and `tabA`.
-/
open Polynomial ENNReal Finset
namespace Sylvanite.Nizk.ZkA
open TailA
variable {K : Type} [Field K] {m k μ : ℕ}

/-- A determinant whose rows have degrees at most `d i` in `γ` and that is nonzero at `γ = 0` vanishes with probability
at most `∑ d i / |K|`. -/
theorem Pr_det_zero [Fintype K] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (Fin n → K) → Matrix ι ι K) (d : ι → ℕ)
    (h : ∀ i j, ∃ p : MvPolynomial (Fin n) K, p.totalDegree ≤ d i ∧
      ∀ γ, MvPolynomial.eval γ p = f γ i j) (h0 : (f 0).det ≠ 0) :
    Pr (U (Fin n → K)) (fun γ => (f γ).det = 0) ≤ (∑ i, d i : ℕ) / (Fintype.card K : ℝ≥0∞) := by
  classical
  choose p hd hp using h
  have he : ∀ γ, MvPolynomial.eval γ (Matrix.of p).det = (f γ).det := fun γ => by
    rw [RingHom.map_det]; congr 1; ext i j; exact hp i j γ
  have hne : (Matrix.of p).det ≠ 0 := fun e => h0 (by rw [← he, e, map_zero])
  have hdeg : (Matrix.of p).det.totalDegree ≤ ∑ i, d i := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine MvPolynomial.totalDegree_finsetSum_le fun σ _ => ?_
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    exact (MvPolynomial.totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ => hd _ _)
  have sz := MvPolynomial.schwartz_zippel_totalDegree hne (univ : Finset K)
  have hK : 0 < Fintype.card K := Fintype.card_pos
  rw [card_univ, div_le_div_iff₀ (by positivity) (by positivity), Fintype.piFinset_univ] at sz
  have sz' : #{γ : Fin n → K | (f γ).det = 0} * Fintype.card K
      ≤ (∑ i, d i) * Fintype.card K ^ n := by
    simp only [he] at sz
    refine le_trans (by exact_mod_cast sz) (Nat.mul_le_mul_right _ hdeg)
  rw [Pr_U, ENNReal.div_le_iff (by simp) (by simp), ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))]
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact_mod_cast sz'

theorem dot_congr (a : Fin k → K) {p p' : K[X]} (h : ∀ c < k, p.coeff c = p'.coeff c) :
    dot a p = dot a p' := sum_congr rfl fun c _ => by rw [h c c.2]

theorem dot_sum_right {ι} (s : Finset ι) (a : Fin k → K) (p : ι → K[X]) :
    dot a (∑ i ∈ s, p i) = ∑ i ∈ s, dot a (p i) :=
  map_sum (AddMonoidHom.mk' (dot a) (dot_add_right _)) _ _

theorem coeff_low {n : ℕ} (u : Fin n → K) (c : ℕ) :
    (∑ i, u i • (X : K[X]) ^ i.val).coeff c = if h : c < n then u ⟨c, h⟩ else 0 := by
  simp only [finsetSum_coeff, coeff_smul, coeff_X_pow, smul_eq_mul]
  split
  · rename_i h
    rw [sum_eq_single ⟨c, h⟩]
    · simp
    · intro b _ hb; rw [if_neg fun e => hb (Fin.ext e.symm), mul_zero]
    · simp
  · exact sum_eq_zero fun b _ => by rw [if_neg (by have := b.2; omega), mul_zero]

theorem tabA_zero_none {i : ℕ} (h : reserved μ i = none) :
    tabA μ (0 : Fin m → Fin k → K) i = 0 := by simp [tabA, h]

theorem tabA_some {i c : ℕ} (h : reserved μ i = some c) (a : Fin m → Fin k → K) :
    tabA μ a i = fun c' => if c'.val = c then 1 else 0 := by simp [tabA, h]

theorem prod_take_ne {rs : List K} (hr : ∀ r ∈ rs, r ≠ 0 ∧ r ≠ 1) (j : ℕ) :
    ((rs.take j).map (1 - ·)).prod ≠ 0 ∧ (rs.take j).prod ≠ 0 := by
  constructor <;> refine List.prod_ne_zero fun h => ?_
  · obtain ⟨r, h1, h2⟩ := List.mem_map.1 h
    exact (hr r (List.mem_of_mem_take h1)).2 (sub_eq_zero.1 h2).symm
  · exact (hr 0 (List.mem_of_mem_take h)).1 rfl

theorem tabA_affine {n : ℕ} (A : Fin n → Fin m → Fin k → K) (γ : Fin n → K) :
    tabA μ (fun i c => ∑ r, γ r * A r i c) =
      tabA μ (0 : Fin m → Fin k → K) +
        ∑ r, γ r • (tabA μ (A r) - tabA μ (0 : Fin m → Fin k → K)) := by
  funext i c
  simp only [tabA, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply]
  cases reserved μ i
  swap
  · simp
  · simp only [Finset.sum_apply, ite_apply, Pi.zero_apply, ite_self, sum_const_zero, sub_zero,
      zero_add, smul_eq_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    split <;> simp

end Sylvanite.Nizk.ZkA
