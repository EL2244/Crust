import Common.Smoothing.Proof.DualLattice
import Common.Smoothing.Proof.Average
import Common.Smoothing.Proof.Sound
/-! # Smoothing of the kernel of [A | I] at all centres -/
namespace Common.Smoothing
open Real Finset Matrix MeasureTheory

/-- The coordinates of `R^5 × R^6`. -/
abbrev Ix := (Fin 5 × Fin 256) ⊕ (Fin 6 × Fin 256)

/-- `barA A` is `[A | I]` on coefficient vectors. -/
theorem barA_mulVec (A : Mat) (x : Ix → Fq) (k : Fin 6) (i : Fin 256) :
    (barA A *ᵥ x) (k, i) =
      ((∑ l, rmul (A k l) (fun j => x (Sum.inl (l, j)))) + fun j => x (Sum.inr (k, j))) i := by
  have h := congrFun (Matrix.fromCols_mulVec
    (fun (p : Fin 6 × Fin 256) (l : Fin 5 × Fin 256) => nega (A p.1 l.1) p.2 l.2 : Matrix _ _ Fq)
    (1 : Matrix (Fin 6 × Fin 256) (Fin 6 × Fin 256) Fq) x) (k, i)
  rw [Matrix.one_mulVec] at h
  refine h.trans ?_
  rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply]
  refine congrArg₂ (· + ·) ?_ rfl
  exact Fintype.sum_prod_type (fun l : Fin 5 × Fin 256 => nega (A k l.1) i l.2 * x (Sum.inl l))

/-- The error term of `A` at the variances `v1` and `v2`. -/
noncomputable def epsA (A : Mat) (v1 v2 : ℝ) : ℝ :=
  epsM (barA A) (fun i => dualVar (blocks v1 v2 i))

theorem blocks_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : Ix) : 0 < blocks a b i := by
  rcases i with i | i <;> simpa [blocks]

theorem card_rows : Fintype.card (Fin 6 × Fin 256) = 1536 := by simp

/-- Each coset has a Gaussian mass within `1 ± ε` of `q^-1536`, at every centre and all larger variances. -/
theorem smooth_pointwise (A : Mat) {v1 v2 ε : ℝ} (h1 : 0 < v1) (h2 : 0 < v2) (hε : epsA A v1 v2 ≤ ε)
    (v : Ix → ℝ) (hv : ∀ i, blocks v1 v2 i ≤ v i) (μ : Ix → ℝ) (w : Fin 6 × Fin 256 → Fq) :
    |(q : ℝ) ^ 1536 * cosetSum (barA A) v μ w - 1| ≤ ε := by
  have hp : ∀ i, 0 < v i := fun i => (blocks_pos h1 h2 i).trans_le (hv i)
  have h := coset_bound (barA A) hp μ w
  rw [card_rows] at h
  exact h.trans ((epsM_mono _ (fun i => dualVar_pos (hp i))
    fun i => dualVar_anti (blocks_pos h1 h2 i) (hv i)).trans hε)

/-- The same for any mixture over centres. -/
theorem smooth_mixture (A : Mat) {v1 v2 ε : ℝ} (h1 : 0 < v1) (h2 : 0 < v2) (hε : epsA A v1 v2 ≤ ε)
    (w : Fin 6 × Fin 256 → Fq) (ν : Measure (Ix → ℝ)) [IsProbabilityMeasure ν] :
    |(q : ℝ) ^ 1536 * ∫ μ, cosetSum (barA A) (blocks v1 v2) μ w ∂ν - 1| ≤ ε := by
  have h := coset_bound_mix (barA A) (blocks_pos h1 h2) w ν
    (measurable_cosetSum _ _ _).aestronglyMeasurable
  rw [card_rows] at h
  exact h.trans hε

/-- Each value of `[A | I] r` has a probability within `(1 + ε)/(1 - ε)` of `q^-1536`. -/
theorem smooth_law (A : Mat) {v1 v2 ε : ℝ} (h1 : 0 < v1) (h2 : 0 < v2) (hε : epsA A v1 v2 ≤ ε)
    (hε1 : ε < 1) (v : Ix → ℝ) (hv : ∀ i, blocks v1 v2 i ≤ v i) (μ : Ix → ℝ)
    (w : Fin 6 × Fin 256 → Fq) :
    (1 - ε) / (1 + ε) ≤
        (q : ℝ) ^ 1536 * (cosetSum (barA A) v μ w / ∑ w', cosetSum (barA A) v μ w') ∧
      (q : ℝ) ^ 1536 * (cosetSum (barA A) v μ w / ∑ w', cosetSum (barA A) v μ w') ≤
        (1 + ε) / (1 - ε) := by
  have h := coset_law (barA A) v μ hε1
    (fun w => by rw [card_rows]; exact smooth_pointwise A h1 h2 hε v hv μ w) w
  rwa [card_rows] at h

theorem epsA_nonneg (A : Mat) {v1 v2 : ℝ} (h1 : 0 < v1) (h2 : 0 < v2) : 0 ≤ epsA A v1 v2 :=
  (abs_nonneg _).trans (coset_bound (barA A) (blocks_pos h1 h2) 0 0)

/-- The mean of the error term over uniform `A`. -/
theorem mean_eps_le {v1 v2 : ℝ} (h2 : 0 < v2) :
    (∑ A : Mat, epsA A v1 v2) / (Fintype.card Mat : ℝ) ≤
      avgBound (th (dualVar v1)) (th (dualVar v2)) := by
  have h := avg_le (th (dualVar v1)) (th (dualVar v2)) (th_nonneg _) (th_nonneg _)
    (one_le_th_zero (dualVar_pos h2))
  have e : ∀ A : Mat, epsA A v1 v2 = _ := fun A => epsM_blocks (barA A) v1 v2
  simp only [e]
  exact h

theorem pow_split : (1 / 2 ^ 440 : ℝ) = 1 / 2 ^ 200 * (1 / 2 ^ 240) := by
  rw [div_mul_div_comm, one_mul, ← pow_add]

open Classical in
/-- Markov's inequality: all but `2^-200` of the matrices have an error term of at most `2^-240`. -/
theorem eps_markov {v1 v2 : ℝ} (h1 : 0 < v1) (h2 : 0 < v2)
    (hb : avgBound (th (dualVar v1)) (th (dualVar v2)) ≤ 1 / 2 ^ 440) :
    (#{A : Mat | ¬ epsA A v1 v2 ≤ 1 / 2 ^ 240} : ℝ) / (Fintype.card Mat : ℝ) ≤ 1 / 2 ^ 200 :=
  markov_generic (fun A => epsA A v1 v2) (fun A => epsA_nonneg A h1 h2)
    (fun A => epsA A v1 v2 ≤ 1 / 2 ^ 240) (b := 1 / 2 ^ 240) (by positivity) (fun _ h => h)
    (((mean_eps_le (v1 := v1) h2).trans hb).trans_eq pow_split)

/-- Each coset, centre and diagonal covariance above the variances is within `2^-240` of uniform. -/
def Good (v1 v2 : ℝ) (A : Mat) : Prop :=
  ∀ v : Ix → ℝ, (∀ i, blocks v1 v2 i ≤ v i) → ∀ (μ : Ix → ℝ) (w : Fin 6 × Fin 256 → Fq),
    |(q : ℝ) ^ 1536 * cosetSum (barA A) v μ w - 1| ≤ 1 / 2 ^ 240

open Classical in
theorem good_of_avg {v1 v2 : ℝ} (h1 : 0 < v1) (h2 : 0 < v2)
    (hb : avgBound (th (dualVar v1)) (th (dualVar v2)) ≤ 1 / 2 ^ 440) :
    (#{A : Mat | ¬ Good v1 v2 A} : ℝ) / (Fintype.card Mat : ℝ) ≤ 1 / 2 ^ 200 :=
  markov_generic (fun A => epsA A v1 v2) (fun A => epsA_nonneg A h1 h2)
    (Good v1 v2) (b := 1 / 2 ^ 240) (by positivity)
    (fun A h v hv μ w => smooth_pointwise A h1 h2 h v hv μ w)
    (((mean_eps_le (v1 := v1) h2).trans hb).trans_eq pow_split)

theorem exists_of_frac {α : Type*} [Fintype α] [Nonempty α] (G : α → Prop) [DecidablePred fun x => ¬ G x]
    (h : (#{x | ¬ G x} : ℝ) / (Fintype.card α : ℝ) ≤ 1 / 2 ^ 200) : ∃ x, G x := by
  by_contra hn
  have hc : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  rw [Finset.filter_true_of_mem fun x _ hx => hn ⟨x, hx⟩, Finset.card_univ, div_self hc.ne'] at h
  norm_num at h

/-- The dual lattice is the set of `dualVec`, and each point is counted once. -/
theorem dual_barA (A : Mat) :
    (∀ ξ : Ix → ℝ, (∀ x : Ix → ℤ, barA A *ᵥ red x = 0 → ∃ n : ℤ, ∑ i, ξ i * x i = n) ↔
      ∃ p, ξ = dualVec (barA A) p) ∧ Function.Injective (dualVec (barA A)) :=
  ⟨mem_dual_iff _, dualVec_injective _⟩

end Common.Smoothing
