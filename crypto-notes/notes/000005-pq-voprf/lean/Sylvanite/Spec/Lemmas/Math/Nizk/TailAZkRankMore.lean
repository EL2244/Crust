import Sylvanite.Spec.Math.Nizk.TailAZkRank
/-!
Rank bound for `mat`: if `rs` has length μ and avoids 0 and 1, with 1 ≤ μ and 2μ ≤ k, its determinant is nonzero at γ
= 0 and vanishes for uniform γ with probability ≤ (2μ−2)/|K|.
-/
open Polynomial ENNReal Finset
namespace Sylvanite.Nizk.ZkA
open TailA
variable {K : Type} [Field K] {m k μ : ℕ}

theorem mat_mulVec (a : ℕ → Fin k → K) (rs : List K) (u : Fin (2 * μ) → K) (i) :
    (mat μ a rs).mulVec u i =
      dot (if i.val % 2 = 0 then pv μ a rs (i / 2) else nv μ a rs (i / 2))
        (∑ c, u c • (X : K[X]) ^ c.val) := by
  simp only [dot_sum_right, dot_smul_right, Matrix.mulVec, dotProduct, mat, mul_comm]

theorem mat_ker {a : ℕ → Fin k → K} {rs : List K} (hd : (mat μ a rs).det ≠ 0)
    {u : Fin (2 * μ) → K}
    (h : ∀ j < μ, dot (pv μ a rs j) (∑ c, u c • (X : K[X]) ^ c.val) = 0 ∧
      dot (nv μ a rs j) (∑ c, u c • (X : K[X]) ^ c.val) = 0) : u = 0 := by
  by_contra hu
  refine hd (Matrix.exists_mulVec_eq_zero_iff.1 ⟨u, hu, funext fun i => ?_⟩)
  have := h (i / 2) (by have := i.2; omega)
  rw [mat_mulVec]; split
  · exact this.1
  · exact this.2

/-- At `γ = 0` the matrix is triangular with nonzero diagonal. -/
theorem det_mat_zero (hμ : 1 ≤ μ) (hk : 2 * μ ≤ k) {rs : List K} (hl : rs.length = μ)
    (hr : ∀ r ∈ rs, r ≠ 0 ∧ r ≠ 1) : (mat μ (tabA μ (0 : Fin m → Fin k → K)) rs).det ≠ 0 := by
  intro hd
  obtain ⟨u, hu, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  set p := ∑ c, u c • (X : K[X]) ^ c.val with hp
  set a := tabA μ (0 : Fin m → Fin k → K)
  have hpv : ∀ j < μ, dot (pv μ a rs j) p = 0 := fun j hj => by
    have := congrFun h ⟨2 * j, by omega⟩
    rw [mat_mulVec] at this; simpa using this
  have hnv : ∀ j < μ, dot (nv μ a rs j) p = 0 := fun j hj => by
    have := congrFun h ⟨2 * j + 1, by omega⟩
    rw [mat_mulVec] at this
    simpa [show (2 * j + 1) / 2 = j by omega] using this
  have key : ∀ j < μ, p.coeff (2 * j) = 0 ∧ p.coeff (2 * j + 1) = 0 := by
    intro j hj
    cases j with
    | zero =>
      have h1 := hpv 0 hj
      have h2 := hnv 0 hj
      simp only [pv, nv, List.take_zero, foldAll_nil, Nat.sub_zero, a,
        tabA_some (reserved_zero μ), tabA_some (reserved_top hμ)] at h1 h2
      rw [dot_unit (by omega)] at h1 h2
      exact ⟨h1, h2⟩
    | succ j =>
      obtain ⟨ν, hν⟩ : ∃ ν, μ = j + (ν + 1) := ⟨μ - j - 1, by omega⟩
      have hν1 : 1 ≤ ν := by omega
      have hlen : (rs.take j).length = j := by simp; omega
      have e2 : μ - (j + 1) = ν := by omega
      have e3 : μ - j = ν + 1 := by omega
      have hrj := hr _ (List.getElem_mem (show j < rs.length by omega))
      have hne := prod_take_ne hr j
      have h1 := hpv _ hj
      have h2 := hnv _ hj
      have h3 := hpv j (by omega)
      have h4 := hnv j (by omega)
      have hpos : 0 < 2 ^ ν := by positivity
      simp only [pv, nv, foldAll_take_succ μ rs a (show j < μ by omega) (by omega), fold, e2,
        e3, Nat.add_sub_cancel, dot_add_left, dot_smul_left, dot_sub_left, zero_add] at h1 h2 h3 h4
      rw [show 2 ^ ν - 1 + 2 ^ ν = 2 ^ (ν + 1) - 1 by rw [pow_succ]; omega, h4] at h2
      rw [h3] at h1
      have l1 := foldAll_low (ν + 1) (rs.take j) a (2 ^ ν) fun b hb _ =>
        tabA_zero_none (hν ▸ reserved_above_unit hν1 hb)
      have l2 := foldAll_high (ν + 1) (rs.take j) a (2 ^ ν - 1) fun b hb =>
        tabA_zero_none (hν ▸ reserved_below_comp hν1 (hlen ▸ hb))
      rw [hlen, ← hν] at l1 l2
      have r1 := reserved_unit (μ := μ) (j := j + 1) (by omega) hj
      have r2 := reserved_compl (μ := μ) (j := j + 1) (by omega) hj
      have e4 : (2 ^ j - 1) * 2 ^ (ν + 1) + (2 ^ ν - 1) = 2 ^ μ - 1 - 2 ^ (μ - (j + 1)) := by
        have : 2 ^ (ν + 1) ≤ 2 ^ j * 2 ^ (ν + 1) := Nat.le_mul_of_pos_left _ (by positivity)
        have e5 : 2 ^ μ = 2 ^ j * 2 ^ (ν + 1) := by rw [hν, pow_add]
        have e6 : 2 ^ (ν + 1) = 2 * 2 ^ ν := pow_succ' ..
        rw [e2, Nat.sub_mul, one_mul]; omega
      rw [e2] at r1
      rw [l1, dot_smul_left, show a (2 ^ ν) = _ from tabA_some r1 _, dot_unit (by omega)] at h1
      rw [l2, e4, dot_smul_left, show a _ = _ from tabA_some r2 _, dot_unit (by omega)] at h2
      constructor
      · have : rs[j] * (((rs.take j).map (1 - ·)).prod * p.coeff (2 * (j + 1))) = 0 := by
          linear_combination h1
        exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hrj.1)).resolve_left hne.1
      · have : (1 - rs[j]) * ((rs.take j).prod * p.coeff (2 * (j + 1) + 1)) = 0 := by
          linear_combination h2
        simpa [sub_eq_zero, hrj.2.symm, hne.2] using this
  refine hu (funext fun c => ?_)
  have hc := key (c / 2) (by have := c.2; omega)
  have : p.coeff c = 0 := by
    rcases Nat.mod_two_eq_zero_or_one c with e | e
    · rw [show c.val = 2 * (c / 2) by omega]; exact hc.1
    · rw [show c.val = 2 * (c / 2) + 1 by omega]; exact hc.2
  rwa [hp, coeff_low, dif_pos c.2] at this

/-- The rank lemma: the minor vanishes with probability at most `(2μ - 2) / |K|`. -/
theorem Pr_rank [Fintype K] (hμ : 1 ≤ μ) (hk : 2 * μ ≤ k) {rs : List K} (hl : rs.length = μ)
    (hr : ∀ r ∈ rs, r ≠ 0 ∧ r ≠ 1) {n : ℕ} (A : Fin n → Fin m → Fin k → K) :
    Pr (U (Fin n → K)) (fun γ => (mat μ (tabA μ fun i c => ∑ r, γ r * A r i c) rs).det = 0)
      ≤ (2 * μ - 2 : ℕ) / (Fintype.card K : ℝ≥0∞) := by
  classical
  refine (Pr_det_zero _ (fun i => if i.val < 2 then 0 else 1) (fun i c => ?_) ?_).trans ?_
  · by_cases hi : i.val < 2
    · refine ⟨MvPolynomial.C (mat μ (tabA μ (0 : Fin m → Fin k → K)) rs i c), by simp, fun γ => ?_⟩
      simp only [MvPolynomial.eval_C, mat, show i.val / 2 = 0 by omega, pv, nv, List.take_zero,
        foldAll_nil, Nat.sub_zero, tabA_some (reserved_zero μ), tabA_some (reserved_top hμ)]
    · let φ : (ℕ → Fin k → K) →ₗ[K] K :=
        { toFun := fun a => mat μ a rs i c
          map_add' := fun a a' => by
            simp only [mat, pv, nv, foldAll_add]; split <;> exact dot_add_left ..
          map_smul' := fun s a => by
            simp only [mat, pv, nv, foldAll_smul]; split <;> exact dot_smul_left .. }
      refine ⟨MvPolynomial.C (φ (tabA μ (0 : Fin m → Fin k → K))) + ∑ r, MvPolynomial.X r *
        MvPolynomial.C (φ (tabA μ (A r) - tabA μ (0 : Fin m → Fin k → K))), ?_, fun γ => ?_⟩
      · rw [if_neg hi]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
        refine MvPolynomial.totalDegree_finsetSum_le fun r _ => ?_
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      · change _ = φ _
        rw [tabA_affine, map_add φ, map_sum φ]
        simp only [map_smul, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          smul_eq_mul]
  · have : (fun (i : Fin m) (c : Fin k) => ∑ r, (0 : Fin n → K) r * A r i c) = 0 := by
      funext i c; simp
    rw [this]; exact det_mat_zero hμ hk hl hr
  · gcongr
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < 2 then 0 else 1),
      show 2 * μ = 2 + (2 * μ - 2) by omega, sum_range_add]
    simp [sum_range_succ, show ∀ x, ¬ 2 + x ≤ 1 from fun _ => by omega]

end Sylvanite.Nizk.ZkA
