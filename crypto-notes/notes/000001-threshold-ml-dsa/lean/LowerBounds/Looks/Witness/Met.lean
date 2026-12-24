import LowerBounds.Looks.Witness.Keeps
import LowerBounds.Looks.Witness.Tight
/-! # Sharings that meet the premises of the bound under looks -/
noncomputable section
namespace LowerBounds.Looks.Witness
open Finset
open scoped BigOperators InnerProductSpace

/-- One coordinate for each copy and one for each noise. -/
abbrev Space (N T : ℕ) := EuclideanSpace ℝ ((Finset (Fin N) × Finset (Fin N)) ⊕ (Sets N T × Sets N (T - 1)))

theorem expect_le_of {ι : Type} {s : Finset ι} {f : ι → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ x ∈ s, f x ≤ a) : 𝔼 x ∈ s, f x ≤ a := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  exacts [by simpa using ha, expect_le hs h]

/-- A key on groups under the budget, with noise of any variances that the budget allows. -/
theorem exists_sharing {N T h : ℕ} {K : Numbers} {Λ v : ℕ → ℝ} (h1 : 1 ≤ h) (hT : 1 ≤ T) (hN : T ≤ N) (top : 1 ≤ K.top)
    (hB : K.Budget N T h Λ) (hv : ∀ t ∈ levels N T, 0 ≤ v t ∧ (K.gap N T h t = 0 ∨ sets N T t ≤ Λ t * v t)) :
    ∃ (X : Sharing (Space N T) N T) (n : _), K.Drawn h 1 n ∧ X.value = K.rest h n ∧
      (∀ S U, ‖X.noise S U‖ ^ 2 = v #(S.1 \ U.1)) ∧ X.Keeps 1 := by
  let n : Finset (Fin N) × Finset (Fin N) → Space N T := fun c => EuclideanSpace.single (Sum.inl c) √(K.α #c.1)
  let η : Sets N T → Sets N (T - 1) → Space N T := fun S U => EuclideanSpace.single (Sum.inr (S, U)) √(v #(S.1 \ U.1))
  have hn : K.Drawn h 1 n := fun c hc c' _ => by
    simp only [n, EuclideanSpace.inner_single_left, PiLp.single_apply, Sum.inl.injEq]
    split_ifs with e
    · rw [← e, conj_trivial, Real.mul_self_sqrt (hB.2.1 _ (mem_copies.1 hc).1).le, one_pow, mul_one]
    · exact mul_zero _
  have apart (S U c) : ⟪η S U, n c⟫_ℝ = 0 := by simp [η, n, EuclideanSpace.inner_single_left]
  have size (S U) : ‖η S U‖ ^ 2 = v #(S.1 \ U.1) := by simp [η, Real.sq_sqrt (hv _ (level_mem hT S U)).1]
  obtain ⟨k1, k2⟩ := keeps (w := 0) h1 hT hN top one_pos hn hB fun _ _ => inner_zero_right _
  let X : Sharing (Space N T) N T :=
    { key := key T n 0, view := view K h n 0, value := K.rest h n, noise := η
      value_seen := fun S U i _ => k1 S U i
      fresh_secrets := fun S U => ⟨by simp [key, inner_sum, real_inner_smul_right, apart], fun y hy => by
        rw [real_inner_comm, ← Submodule.mem_orthogonal_singleton_iff_inner_right]
        refine Submodule.span_le.2 ?_ hy
        rintro y ((⟨c, -, -, rfl⟩ | ⟨c, -, c', -, -, -, rfl⟩) | rfl) <;>
          refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_ <;> simp [inner_sub_right, apart],
        fun S' i _ => by simp [Numbers.rest, inner_sum, real_inner_smul_right, apart]⟩
      fresh_looks := fun S S' U c => by simp [η, EuclideanSpace.inner_single_left, c] }
  exact ⟨X, n, hn, rfl, size, k2 X rfl rfl rfl fun S U => by
    rw [show ‖X.noise S U‖ ^ 2 = _ from size S U, one_pow, one_mul]; exact (hv _ (level_mem hT S U)).2⟩

/-- **The premises of the bound under looks are met.** For each cell of the table on groups some sharing keeps a deviation of 1
under noise of variance `t r` on level `t`, or under no noise in the column for no count. Its mean variance lies at most 0.001
over this cell. At 17 of 25 on groups of nine this gives 2.398, 2.242, 1.636, 1.033 and 0.762, beside the lower values
2.210, 2.066, 1.511, 0.955 and 0.710 for all sharings. -/
theorem met : ∀ T N h fs, (T, N, h, fs) ∈ groupRows → ∀ r f, (r, f) ∈ columns.zip fs → ∃ X : Sharing (Space N T) N T,
    (∀ S U, ‖X.noise S U‖ ^ 2 = if r = 0.000001 then 0 else #(S.1 \ U.1) * (r : ℝ)) ∧
      (∀ t ∈ levels N T, X.blur t ≤ t * r * 1 ^ 2) ∧ X.Keeps 1 ∧ X.mean ≤ f + 0.001 := by
  intro T N h fs hrow r f hc
  obtain ⟨h1, hT, hN, hr, hf, -⟩ := keys_fit _ hrow _ hc
  obtain ⟨K, top, hB, exact, var⟩ := tight T N h fs hrow r f hc
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  have f0 : (0 : ℝ) ≤ f := by exact_mod_cast hf
  obtain ⟨X, n, hn, e, size, keep⟩ := exists_sharing (v := fun t => if r = 0.000001 then 0 else t * (r : ℝ)) h1 hT hN
    (by omega) hB fun t ht => by
      have : (0 : ℝ) < t := by exact_mod_cast (mem_Icc.1 ht).1
      split_ifs with c
      exacts [⟨le_rfl, Or.inl (exact c t ht)⟩, ⟨by positivity, Or.inr (div_mul_cancel₀ _ (by positivity)).ge⟩]
  refine ⟨X, size, fun t _ => expect_le_of (by positivity) fun p hp => ?_, keep, expect_le_of (by positivity) fun p hp => ?_⟩
  · rw [size, (mem_filter.1 hp).2]
    split_ifs
    exacts [by positivity, by simp]
  · simpa [e] using var _ 1 n p.1 p.2 (mem_filter.1 hp).2 hn

end LowerBounds.Looks.Witness
