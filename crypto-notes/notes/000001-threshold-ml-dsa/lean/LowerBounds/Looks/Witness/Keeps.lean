import LowerBounds.Looks.Proof.Groups
/-! # A key on groups under the budget is a sharing that keeps its deviation -/
noncomputable section
namespace LowerBounds.Looks.Witness
open Finset
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N T h : ℕ} {K : Numbers} {ρ : ℝ} {Λ : ℕ → ℝ}
  {n : Finset (Fin N) × Finset (Fin N) → E} {w : E}

/-- The key: the copies of single parties, summed over all parties and divided by `m`, plus a vector `w` such as a noise of
rounding. -/
def key (T : ℕ) (n : Finset (Fin N) × Finset (Fin N) → E) (w : E) : E := (1 / (N - T + 1 : ℕ) : ℝ) • ∑ i, n ({i}, {i}) + w

/-- What a coalition is given: each copy whose set meets it, the differences of all other copies, and `w`. -/
def view (K : Numbers) (h : ℕ) (n : Finset (Fin N) × Finset (Fin N) → E) (w : E) (U : Sets N (T - 1)) : Submodule ℝ E :=
  Submodule.span ℝ ({x | ∃ c ∈ K.copies N h, ¬Disjoint c.1 U.1 ∧ x = n c} ∪
    {x | ∃ c ∈ K.copies N h, ∃ c' ∈ K.copies N h, Disjoint c.1 U.1 ∧ Disjoint c'.1 U.1 ∧ x = n c - n c'} ∪ {w})

/-- The direction that a coalition lacks before its looks. -/
def lack (K : Numbers) (h : ℕ) (ρ : ℝ) (n : Finset (Fin N) × Finset (Fin N) → E) (U : Sets N (T - 1)) : E :=
  ∑ c ∈ K.copies N h with Disjoint c.1 U.1, (1 / (K.α #c.1 * ρ ^ 2)) • n c

theorem single_mem (h1 : 1 ≤ h) (top : 1 ≤ K.top) (i : Fin N) : (({i}, {i}) : Finset (Fin N) × Finset (Fin N)) ∈ K.copies N h :=
  mem_copies.2 ⟨by simpa using top, by simp [windows, h1]⟩

theorem outer_mem {U : Sets N (T - 1)} {c} (hc : c ∈ K.copies N h) (d : ¬Disjoint c.1 U.1) : n c ∈ view K h n w U :=
  Submodule.subset_span (Or.inl (Or.inl ⟨c, hc, d, rfl⟩))

theorem rest_mem {S : Sets N T} {U : Sets N (T - 1)} {i : Fin N} (hU : i ∈ U.1) : K.rest h n S i ∈ view K h n w U :=
  Submodule.sum_mem _ fun _ hc => Submodule.smul_mem _ _ <| outer_mem (mem_filter.1 hc).1 <| not_disjoint_iff.2
    ⟨i, (mem_windows (mem_copies.1 (mem_filter.1 hc).1).2).1 (mem_filter.1 hc).2.1, hU⟩

theorem lack_sum (hρ : 0 < ρ) (hn : K.Drawn h ρ n) (hα : ∀ z ∈ Icc 1 K.top, 0 < K.α z) (U : Sets N (T - 1))
    {B : Finset (Finset (Fin N) × Finset (Fin N))} (hB : B ⊆ K.copies N h) (v : Finset (Fin N) × Finset (Fin N) → ℝ) :
    ⟪lack K h ρ n U, ∑ c ∈ B, v c • n c⟫_ℝ = ∑ c ∈ B with Disjoint c.1 U.1, v c := by
  rw [lack, inner_copies hn (filter_subset _ _) hB]
  refine sum_congr (filter_congr fun c hc => by simp [hB hc]) fun c hc => ?_
  have := (hα _ (mem_copies.1 (hB (mem_filter.1 hc).1)).1).ne'
  field_simp

theorem lack_copy (hρ : 0 < ρ) (hn : K.Drawn h ρ n) (hα : ∀ z ∈ Icc 1 K.top, 0 < K.α z) (U : Sets N (T - 1)) {c}
    (hc : c ∈ K.copies N h) : ⟪lack K h ρ n U, n c⟫_ℝ = if Disjoint c.1 U.1 then 1 else 0 := by
  simpa [filter_singleton, apply_ite] using lack_sum hρ hn hα U (singleton_subset_iff.2 hc) fun _ => 1

/-- A vector with one product `a` on all copies that miss the coalition, and 0 on the others and on `w`, has the product `a` with
the key. -/
theorem inner_key (h1 : 1 ≤ h) (top : 1 ≤ K.top) (hT : 1 ≤ T) (hN : T ≤ N) (U : Sets N (T - 1)) {x : E} {a : ℝ}
    (hx : ∀ c ∈ K.copies N h, ⟪x, n c⟫_ℝ = if Disjoint c.1 U.1 then a else 0) (hw : ⟪x, w⟫_ℝ = 0) : ⟪x, key T n w⟫_ℝ = a := by
  have m : ((N - T + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [key, inner_add_right, hw, real_inner_smul_right, inner_sum, sum_congr rfl fun i _ => hx _ (single_mem h1 top i),
    ← sum_filter, sum_const, show #{i | Disjoint {i} U.1} = N - T + 1 by
      rw [← card_compl_coalition hT hN U]; congr 1; ext; simp, nsmul_eq_mul]
  field_simp
  simp

/-- **A key on groups is a sharing that keeps `ρ`.** Let the copies be drawn under the budget at `Λ`, and let `w` be orthogonal to
them. Then each rest lies in the view of each coalition that holds its signer. Let a sharing have this key, these views and
the rests as values, with any fresh noise whose variance on level `t` is at least `ρ² N_t / Λ_t`, unless `e_t = 0`. Then it keeps
`ρ`. -/
theorem keeps {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N T h : ℕ} {K : Numbers} {ρ : ℝ} {Λ : ℕ → ℝ}
    {n : Finset (Fin N) × Finset (Fin N) → E} {w : E} (h1 : 1 ≤ h) (hT : 1 ≤ T) (hN : T ≤ N) (top : 1 ≤ K.top) (hρ : 0 < ρ)
    (hn : K.Drawn h ρ n) (hB : K.Budget N T h Λ) (hw : ∀ c ∈ K.copies N h, ⟪n c, w⟫_ℝ = 0) :
    (∀ (S : Sets N T) (U : Sets N (T - 1)), ∀ i ∈ U.1, K.rest h n S i ∈ view K h n w U) ∧
      ∀ X : Sharing E N T, X.key = key T n w → X.view = view K h n w → X.value = K.rest h n →
        (∀ S U, K.gap N T h #(S.1 \ U.1) = 0 ∨ ρ ^ 2 * sets N T #(S.1 \ U.1) ≤ Λ #(S.1 \ U.1) * ‖X.noise S U‖ ^ 2) →
        X.Keeps ρ := by
  refine ⟨fun _ _ _ => rest_mem, fun X e1 e2 e3 hv U x hx => ?_⟩
  obtain ⟨-, hα, hB⟩ := hB
  let φ := lack K h ρ n U
  let η := fun S => X.noise S U
  let e := fun S : Sets N T => K.gap N T h #(S.1 \ U.1)
  have pos (S : Sets N T) : 0 < ρ ^ 2 * sets N T #(S.1 \ U.1) :=
    mul_pos (by positivity) (by exact_mod_cast sets_pos (level_mem hT S U))
  have φw : ⟪φ, w⟫_ℝ = 0 := by
    rw [show φ = _ from lack.eq_1 K h ρ n U, sum_inner]; exact sum_eq_zero fun c hc => by rw [real_inner_smul_left, hw c (mem_filter.1 hc).1, mul_zero]
  have φkey : ⟪φ, X.key⟫_ℝ = 1 := e1 ▸ inner_key h1 top hT hN U (fun _ => lack_copy hρ hn hα U) φw
  have ηview (S) {y} (hy : y ∈ view K h n w U) : ⟪η S, y⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (e2 ▸ hy) (X.fresh_secrets S U).2.1
  have ηφ (S) : ⟪η S, φ⟫_ℝ = 0 := by
    obtain ⟨i, hi⟩ : U.1ᶜ.Nonempty := card_pos.1 (by rw [card_compl_coalition hT hN]; omega)
    have d : Disjoint {i} U.1 := by simpa using hi
    have a : ∀ c ∈ K.copies N h, ⟪η S, n c⟫_ℝ = if Disjoint c.1 U.1 then ⟪η S, n ({i}, {i})⟫_ℝ else 0 := fun c hc => by
      split_ifs with c'
      · rw [← sub_eq_zero, ← inner_sub_right]
        exact ηview S (Submodule.subset_span (Or.inl (Or.inr ⟨c, hc, _, single_mem h1 top i, c', d, rfl⟩)))
      · exact ηview S (outer_mem hc c')
    have b := inner_key h1 top hT hN U a (ηview S (Submodule.subset_span (Or.inr rfl)))
    rw [← e1, (X.fresh_secrets S U).1] at b
    rw [show φ = _ from lack.eq_1 K h ρ n U, inner_sum]
    exact sum_eq_zero fun c hc => by rw [real_inner_smul_right, a c (mem_filter.1 hc).1, ← b, ite_self, mul_zero]
  have φmiss (S) : ⟪φ, X.miss S⟫_ℝ = e S := by
    have t : (#(S.1 \ U.1) : ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.1 (mem_Icc.1 (level_mem hT S U)).1
    have a : ∀ i ∈ S.1, ⟪φ, X.value S i⟫_ℝ = if i ∉ U.1 then (1 - e S) / #(S.1 \ U.1) else 0 := fun i hi => by
      rw [e3]
      split_ifs with c
      · refine (lack_sum hρ hn hα U (filter_subset _ _) _).trans (sum_eq_zero fun c' hc => absurd (mem_filter.1 hc).2 ?_)
        have := mem_filter.1 (mem_filter.1 hc).1
        exact not_disjoint_iff.2 ⟨i, (mem_windows (mem_copies.1 this.1).2).1 this.2.1, c⟩
      · refine (lack_sum hρ hn hα U (filter_subset _ _) _).trans ?_
        simp only [e, ← gap_eq h1 hi c]
        rw [sub_sub_cancel, mul_div_cancel_left₀ _ t]
        rfl
    rw [Sharing.miss, inner_sub_right, φkey, inner_sum, sum_congr rfl a, ← sum_filter, ← sdiff_eq_filter, sum_const, nsmul_eq_mul]
    field_simp
    ring
  have ηη (S S') : ⟪η S', η S⟫_ℝ = if S' = S then ‖η S‖ ^ 2 else 0 := by
    split_ifs with c
    exacts [by rw [c, real_inner_self_eq_norm_sq], X.fresh_looks _ _ _ c]
  have cancel (S) : e S / ‖η S‖ ^ 2 * ‖η S‖ ^ 2 = e S := by
    rcases hv S U with c | c
    · simp [e, c]
    · exact div_mul_cancel₀ _ fun c' => by rw [show ‖X.noise S U‖ ^ 2 = 0 from c', mul_zero] at c; exact (pos S).not_ge c
  let ξ := ∑ S, (e S / ‖η S‖ ^ 2) • η S
  have ξzero {y} (hy : ∀ S, ⟪η S, y⟫_ℝ = 0) : ⟪ξ, y⟫_ℝ = 0 := by
    rw [sum_inner]; exact sum_eq_zero fun S _ => by rw [real_inner_smul_left, hy, mul_zero]
  have ξη (S) : ⟪ξ, η S⟫_ℝ = e S := by
    simp only [ξ, sum_inner, real_inner_smul_left, ηη, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, cancel]
  have orth : X.view U ⊔ Submodule.span ℝ (Set.range fun S => X.miss S + X.noise S U) ≤ (ℝ ∙ (φ - ξ))ᗮ := by
    refine sup_le (fun y hy => ?_) (Submodule.span_le.2 ?_)
    · rw [e2] at hy
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, ξzero fun S => ηview S hy, sub_zero,
        ← Submodule.mem_orthogonal_singleton_iff_inner_right]
      refine Submodule.span_le.2 ?_ hy
      rintro y ((⟨c, hc, d, rfl⟩ | ⟨c, hc, c', hc', d, d', rfl⟩) | rfl) <;>
        refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
      · rw [lack_copy hρ hn hα U hc, if_neg d]
      · rw [inner_sub_right, lack_copy hρ hn hα U hc, lack_copy hρ hn hα U hc', if_pos d, if_pos d', sub_self]
      · exact φw
    · rintro _ ⟨S, rfl⟩
      refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
      have a : ⟪ξ, X.miss S⟫_ℝ = 0 := ξzero fun S' => by
        rw [Sharing.miss, inner_sub_right, (X.fresh_secrets S' U).1, inner_sum,
          sum_eq_zero fun i hi => (X.fresh_secrets S' U).2.2 S i hi, sub_zero]
      rw [inner_sub_left, inner_add_right, inner_add_right, φmiss, a, ξη, real_inner_comm, ηφ]
      ring
  have one : ⟪φ - ξ, X.key - x⟫_ℝ = 1 := by
    rw [inner_sub_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 (orth hx), inner_sub_left, φkey,
      ξzero fun S => (X.fresh_secrets S U).1]
    ring
  have n1 : ⟪φ, φ⟫_ℝ = (∑ z ∈ Icc 1 K.top, (N - T + 1).choose z * ω h z / K.α z) / ρ ^ 2 := by
    refine (lack_sum hρ hn hα U (filter_subset _ _) _).trans ?_
    rw [filter_filter, filter_congr fun c _ => and_self_iff, sum_hidden h1 hT hN U fun z => 1 / (K.α z * ρ ^ 2), sum_div]
    exact sum_congr rfl fun z _ => by ring
  have n2 : ⟪ξ, ξ⟫_ℝ ≤ (∑ t ∈ levels N T, Λ t * K.gap N T h t ^ 2) / ρ ^ 2 := by
    rw [inner_sum, sum_div, ← sum_fiberwise_of_maps_to (t := levels N T) fun S _ => level_mem hT S U]
    refine sum_le_sum fun t ht => ?_
    have st : (0 : ℝ) < sets N T t := by exact_mod_cast sets_pos ht
    refine (sum_le_card_nsmul _ _ (Λ t * K.gap N T h t ^ 2 / (ρ ^ 2 * sets N T t)) fun S hS => ?_).trans (le_of_eq ?_)
    · obtain rfl := (mem_filter.1 hS).2
      rw [real_inner_smul_right, ξη]
      rcases hv S U with c | c
      · simp [e, c]
      · have p : 0 < ‖η S‖ ^ 2 := (sq_nonneg _).lt_of_ne' fun c' => by
          rw [show ‖X.noise S U‖ ^ 2 = 0 from c', mul_zero] at c; exact (pos S).not_ge c
        rw [div_mul_eq_mul_div, div_le_div_iff₀ p (pos S)]
        nlinarith [mul_le_mul_of_nonneg_left c (sq_nonneg (e S))]
    · rw [card_level hT hN U ht, nsmul_eq_mul]
      field_simp
  have n3 : ‖φ - ξ‖ ^ 2 ≤ (1 / ρ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm ξ φ, ξzero ηφ, n1,
      one_div, inv_pow, ← one_div]
    have := div_le_div_of_nonneg_right hB (sq_nonneg ρ)
    rw [add_div] at this
    linarith
  have n4 := (real_inner_le_norm _ _).trans' one.ge
  have n5 := mul_le_mul_of_nonneg_right (abs_le_of_sq_le_sq' n3 (by positivity)).2 (norm_nonneg (X.key - x))
  rw [one_div, inv_mul_eq_div] at n5
  exact (one_le_div hρ).1 (n4.trans n5)

end LowerBounds.Looks.Witness
