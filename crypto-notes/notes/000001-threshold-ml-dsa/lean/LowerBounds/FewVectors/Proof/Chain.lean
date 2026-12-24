import LowerBounds.FewVectors.Proof.Klein
/-! # The chain of entropies

The parties outside `y` are named one at a time. The node of a set `L` of names is the sum of the states of all `y` that avoid
`L`. Each step is Klein's inequality in tangent form, with one multiplier for each depth, so the bound stays linear in the
node. -/
noncomputable section
namespace LowerBounds.FewVectors
open Finset Module RCLike
open scoped InnerProductSpace

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {N q : ℕ}

/-- The projection on `P`, as a linear map. -/
abbrev proj (P : Submodule 𝕜 E) : E →ₗ[𝕜] E := P.starProjection

/-- The sum of the projections. -/
def tests (P : Fin N → Submodule 𝕜 E) : E →ₗ[𝕜] E := ∑ h, proj (P h)

/-- Positive operators of trace at most 1, each orthogonal to the spaces of the parties outside its set. -/
structure States (P : Fin N → Submodule 𝕜 E) (σ : Sets N q → E →ₗ[𝕜] E) : Prop where
  pos : ∀ y, (σ y).IsPositive
  tr_le : ∀ y, tr (σ y) ≤ 1
  orth : ∀ y, ∀ j ∉ y.1, ∀ u, σ y u ∈ (P j)ᗮ

/-- The sum of the states whose sets avoid `L`. -/
def node (σ : Sets N q → E →ₗ[𝕜] E) (L : Finset (Fin N)) : E →ₗ[𝕜] E := ∑ y with Disjoint L y.1, σ y

theorem split (g : Sets N q → ℝ) {L : Finset (Fin N)} {k : ℕ} (h : #L + k + q = N) :
    ∑ j ∈ Lᶜ, ∑ y with Disjoint (insert j L) y.1, g y = k * ∑ y with Disjoint L y.1, g y := by
  simp only [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : Disjoint L y.1
  · have e : {j ∈ Lᶜ | Disjoint (insert j L) y.1} = (L ∪ y.1)ᶜ := by
      ext j; simp [hy]
    have c : #(L ∪ y.1)ᶜ = k := by
      rw [card_compl, card_union_of_disjoint hy, y.2, Fintype.card_fin]; omega
    rw [← sum_filter, e, sum_const, c, if_pos hy, nsmul_eq_mul]
  · simp [hy]

theorem tr_nonneg {ρ : E →ₗ[𝕜] E} (h : ρ.IsPositive) : 0 ≤ tr ρ := by
  rw [tr_eq _ (stdOrthonormalBasis 𝕜 E)]
  exact sum_nonneg fun _ _ => form_nonneg h _

theorem tr_proj_zero {ρ : E →ₗ[𝕜] E} {Q : Submodule 𝕜 E} (h : ∀ u, ρ u ∈ Qᗮ) : tr (proj Q * ρ) = 0 := by
  have : proj Q * ρ = 0 := LinearMap.ext fun u => Q.starProjection_apply_eq_zero_iff.2 (h u)
  simp [this, tr]

theorem tr_tests (P : Fin N → Submodule 𝕜 E) (ρ : E →ₗ[𝕜] E) : tr (tests P * ρ) = ∑ h, tr (proj (P h) * ρ) := by
  rw [tests, sum_mul, tr_sum]

theorem Eigen.tr_orth {ι : Type} [Fintype ι] {ρ : E →ₗ[𝕜] E} {b : OrthonormalBasis ι 𝕜 E} {μ : ι → ℝ} (h : Eigen ρ b μ)
    (Q : Submodule 𝕜 E) : ∑ l, μ l * ‖Qᗮ.starProjection (b l)‖ ^ 2 = tr ρ - tr (proj Q * ρ) := by
  rw [h.tr_mul, tr_eq _ b, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  have e := Q.norm_sq_eq_add_norm_sq_starProjection (b l)
  rw [b.norm_eq_one] at e
  rw [h.form_self, form_proj]
  linear_combination (-μ l) * e

theorem tr_proj_mem {ρ : E →ₗ[𝕜] E} (h : ρ.IsPositive) (Q : Submodule 𝕜 E) :
    0 ≤ tr (proj Q * ρ) ∧ tr (proj Q * ρ) ≤ tr ρ := by
  obtain ⟨b, μ, hb⟩ := exists_eigen h.isSymmetric
  constructor
  · rw [hb.tr_mul]
    exact sum_nonneg fun k _ => mul_nonneg (hb.nonneg h k) (by rw [form_proj]; positivity)
  · rw [← sub_nonneg, ← hb.tr_orth]
    exact sum_nonneg fun k _ => mul_nonneg (hb.nonneg h k) (by positivity)

namespace States
variable {P : Fin N → Submodule 𝕜 E} {σ : Sets N q → E →ₗ[𝕜] E}

omit [FiniteDimensional 𝕜 E] in
theorem node_pos (H : States P σ) (L : Finset (Fin N)) : (node σ L).IsPositive :=
  LinearMap.isPositive_sum _ fun y _ => H.pos y

omit [FiniteDimensional 𝕜 E] in
theorem node_orth (H : States P σ) {L : Finset (Fin N)} {j : Fin N} (hj : j ∈ L) (u : E) : node σ L u ∈ (P j)ᗮ := by
  rw [node, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun y hy => H.orth y j (disjoint_left.1 (mem_filter.1 hy).2 hj) u

theorem seen_mem (H : States P σ) (y : Sets N q) : 0 ≤ tr (tests P * σ y) ∧ tr (tests P * σ y) ≤ q * tr (σ y) := by
  rw [tr_tests]
  refine ⟨sum_nonneg fun h _ => (tr_proj_mem (H.pos y) _).1, ?_⟩
  rw [← sum_subset (subset_univ y.1) fun j _ hj => tr_proj_zero (H.orth y j hj)]
  refine (sum_le_sum fun h _ => (tr_proj_mem (H.pos y) (P h)).2).trans_eq ?_
  rw [sum_const, y.2, nsmul_eq_mul]

theorem leaf (H : States P σ) {L : Finset (Fin N)} (h : #L + q = N) : Ent (node σ L) 0 := by
  obtain ⟨b, μ, hb⟩ := exists_eigen (H.node_pos L).isSymmetric
  have one : tr (node σ L) ≤ 1 := by
    rw [node, tr_sum]
    have c : #{y : Sets N q | Disjoint L y.1} ≤ 1 := card_le_one.2 fun y hy y' hy' => by
      have e (z : Sets N q) (hz : Disjoint L z.1) : z.1 = Lᶜ :=
        eq_of_subset_of_card_le (fun j hj => mem_compl.2 (disjoint_right.1 hz hj))
          (by rw [card_compl, z.2, Fintype.card_fin]; omega)
      exact Subtype.ext ((e y (mem_filter.1 hy).2).trans (e y' (mem_filter.1 hy').2).symm)
    refine (sum_le_sum fun y _ => H.tr_le y).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast c
  refine ⟨b, μ, hb, neg_nonneg.2 (sum_nonpos fun k _ => ?_)⟩
  have h0 := hb.nonneg (H.node_pos L)
  have h1 : μ k ≤ 1 := by
    refine le_trans ?_ one
    rw [tr_eq _ b]
    simp only [hb.form_self]
    exact single_le_sum (fun l _ => h0 l) (mem_univ k)
  exact mul_nonpos_of_nonneg_of_nonpos (h0 k) (Real.log_nonpos (h0 k) h1)

theorem step (H : States P σ) {L : Finset (Fin N)} {k : ℕ} (h : #L + (k + 1) + q = N) {A B s : ℝ} (hs : 0 < s)
    (ih : ∀ j ∉ L, Ent (node σ (insert j L)) (A * tr (node σ (insert j L)) + B * tr (tests P * node σ (insert j L)))) :
    Ent (node σ L) ((A + (Real.log s + 1 - s * (N - #L) / (k + 1))) * tr (node σ L) +
      (B + s / (k + 1)) * tr (tests P * node σ L)) := by
  obtain ⟨b, μ, hb⟩ := exists_eigen (H.node_pos L).isSymmetric
  refine ⟨b, μ, hb, ?_⟩
  have hk : (0 : ℝ) < k + 1 := by positivity
  have one (j) (hj : j ∈ Lᶜ) := klein (H.node_pos (insert j L)) (ih j (mem_compl.1 hj)) (P j)ᗮ
    (H.node_orth (mem_insert_self j L)) b μ (hb.nonneg (H.node_pos L)) (fun l hl => by
      refine le_antisymm ?_ (form_nonneg (H.node_pos _) _)
      rw [← hl, ← hb.form_self, node, node, form_sum, form_sum]
      exact sum_le_sum_of_subset_of_nonneg
        (monotone_filter_right _ fun y _ hy => hy.mono_left (subset_insert j L)) fun y _ _ => form_nonneg (H.pos y) _) hs
  have total := sum_le_sum one
  have e1 : ∑ j ∈ Lᶜ, tr (node σ (insert j L)) = (k + 1) * tr (node σ L) := by
    simp only [node, tr_sum]; exact_mod_cast split _ h
  have e2 : ∑ j ∈ Lᶜ, tr (tests P * node σ (insert j L)) = (k + 1) * tr (tests P * node σ L) := by
    simp only [node, mul_sum, tr_sum]; rw [← mul_sum]; exact_mod_cast split _ h
  have e3 : ∑ j ∈ Lᶜ, ∑ l, form (node σ (insert j L)) (b l) * Real.log (μ l) = (k + 1) * ∑ l, μ l * Real.log (μ l) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_mul, ← mul_assoc, ← hb.form_self l]
    simp only [node, form_sum]
    congr 1
    exact_mod_cast split _ h
  have e4 : ∑ j ∈ Lᶜ, tr (proj (P j) * node σ L) = tr (tests P * node σ L) := by
    rw [tr_tests]
    exact sum_subset (subset_univ _) fun j _ hj => tr_proj_zero (H.node_orth (by simpa using hj))
  have e5 : (#Lᶜ : ℝ) = N - #L := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (by omega)]
  simp only [hb.tr_orth, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, sum_neg_distrib, e1, e2, e3, e4,
    sum_const, nsmul_eq_mul, e5] at total
  refine le_of_mul_le_mul_left ?_ hk
  have e6 : (k + 1 : ℝ) * ((A + (Real.log s + 1 - s * (N - #L) / (k + 1))) * tr (node σ L) +
      (B + s / (k + 1)) * tr (tests P * node σ L)) = A * ((k + 1) * tr (node σ L)) + B * ((k + 1) * tr (tests P * node σ L)) +
      (k + 1) * tr (node σ L) * (Real.log s + 1) - s * ((N - #L) * tr (node σ L) - tr (tests P * node σ L)) := by
    field_simp; ring
  rw [e6]
  linarith

theorem descend (H : States P σ) (s : ℕ → ℝ) (hs : ∀ t, t + q < N → 0 < s t) (k : ℕ) : ∀ L : Finset (Fin N), #L + k + q = N →
    Ent (node σ L) ((∑ t ∈ Ico #L (N - q), (Real.log (s t) + 1 - s t * (N - t) / (N - q - t))) * tr (node σ L) +
      (∑ t ∈ Ico #L (N - q), s t / (N - q - t)) * tr (tests P * node σ L)) := by
  induction k with
  | zero =>
    intro L h
    rw [Ico_eq_empty (by omega)]
    simpa using H.leaf h
  | succ k ih =>
    intro L h
    have e : (N : ℝ) - q - #L = k + 1 := by
      have : (N : ℝ) = #L + (k + 1) + q := by exact_mod_cast h.symm
      linarith
    rw [sum_eq_sum_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (by omega : #L < N - q), e, add_comm (_ + _ - _),
      add_comm (s _ / _)]
    refine H.step h (hs _ (by omega)) fun j hj => ?_
    have := ih (insert j L) (by rw [card_insert_of_notMem hj]; omega)
    rwa [card_insert_of_notMem hj] at this

/-- The sum of all states, of trace `W`, has entropy at least `W ∑ ln((N - q - t)/(N - t - c))`. -/
theorem root (H : States P σ) (hq : q ≤ N) {c : ℝ} (hc : c ≤ q) (hg : tr (tests P * ∑ y, σ y) = c * tr (∑ y, σ y)) :
    Ent (∑ y, σ y) (tr (∑ y, σ y) * ∑ t ∈ range (N - q), Real.log ((N - q - t) / (N - t - c))) := by
  have pos (t : ℕ) (ht : t + q < N) : (0 : ℝ) < N - q - t ∧ (0 : ℝ) < N - t - c := by
    have : (t : ℝ) + q < N := by exact_mod_cast ht
    constructor <;> linarith
  have := H.descend (fun t => (N - q - t) / (N - t - c)) (fun t ht => div_pos (pos t ht).1 (pos t ht).2) (N - q) ∅
    (by rw [card_empty]; omega)
  have e : node σ ∅ = ∑ y, σ y := by simp [node]
  rw [e, hg, card_empty, ← range_eq_Ico] at this
  convert this using 1
  rw [← mul_assoc, ← add_mul, mul_comm]
  congr 1
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨h1, h2⟩ := pos t (by have := mem_range.1 ht; omega)
  field_simp
  ring

end States
end LowerBounds.FewVectors
