import LowerBounds.Looks.Proof.JohnsonDefs
/-! # An invariant matrix acts on each eigenspace of the Johnson graph as a number -/
noncomputable section
namespace LowerBounds.Looks
open Finset Matrix

variable {N k : ℕ} {M M' : Matrix (Sets N k) (Sets N k) ℝ} {θ : ℝ}

/-- The matrix does not change under a permutation of the parties. -/
def Invariant (M : Matrix (Sets N k) (Sets N k) ℝ) : Prop := ∀ (σ : Equiv.Perm (Fin N)) U U', M (σ • U) (σ • U') = M U U'

theorem Invariant.exists_fun (h : Invariant M) : ∃ f : ℕ → ℝ, ∀ U U', M U U' = f #(U.1 \ U'.1) := by
  classical
  refine ⟨fun r => if h : ∃ p : Sets N k × Sets N k, #(p.1.1 \ p.2.1) = r then M h.choose.1 h.choose.2 else 0, fun U U' => ?_⟩
  have ex : ∃ p : Sets N k × Sets N k, #(p.1.1 \ p.2.1) = #(U.1 \ U'.1) := ⟨(U, U'), rfl⟩
  obtain ⟨σ, h1, h2⟩ := exists_smul ex.choose_spec
  beta_reduce
  rw [dif_pos ex, ← h σ ex.choose.1, h1, h2]

theorem Invariant.symm (h : Invariant M) (U U' : Sets N k) : M U U' = M U' U := by
  obtain ⟨f, hf⟩ := h.exists_fun
  rw [hf, hf, apart_comm]

theorem invariant_apart (r : ℕ) : Invariant (apart N k r) := fun σ U U' => by simp [apart, card_sdiff_smul]

theorem Invariant.mul (h : Invariant M) (h' : Invariant M') : Invariant (M * M') := fun σ U U' => by
  rw [mul_apply, mul_apply, ← Equiv.sum_comp (MulAction.toPerm σ)]
  exact sum_congr rfl fun V _ => by rw [MulAction.toPerm_apply, h, h']

theorem eq_sum_apart {f : ℕ → ℝ} (hf : ∀ U U', M U U' = f #(U.1 \ U'.1)) {n : ℕ} (hn : ∀ U U', n ≤ #(U.1 \ U'.1) → M U U' = 0) :
    M = ∑ s ∈ range n, f s • apart N k s := by
  ext U U'
  simp only [Matrix.sum_apply, Matrix.smul_apply, apart, of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
  split_ifs with h
  exacts [hf U U', hn U U' (not_lt.1 h)]

/-- The matrix acts as a number on the eigenvectors of the graph for `θ`. -/
def Scalar (θ : ℝ) (M : Matrix (Sets N k) (Sets N k) ℝ) : Prop :=
  ∃ c : ℝ, ∀ v : Sets N k → ℝ, apart N k 1 *ᵥ v = θ • v → M *ᵥ v = c • v

theorem Scalar.sum {f : ℕ → ℝ} {n : ℕ} (h : ∀ s < n, Scalar θ (apart N k s)) : Scalar θ (∑ s ∈ range n, f s • apart N k s) := by
  choose! c hc using h
  refine ⟨∑ s ∈ range n, f s * c s, fun v hv => ?_⟩
  rw [sum_mulVec, sum_smul]
  exact sum_congr rfl fun s hs => by rw [smul_mulVec, hc s (mem_range.1 hs) v hv, smul_smul]

theorem apart_zero : apart N k 0 = 1 := by
  ext U U'
  simp only [apart, of_apply, card_eq_zero, sdiff_eq_empty_iff_subset, one_apply]
  exact if_congr ⟨fun h => Subtype.ext (eq_of_subset_of_card_le h (U'.2.trans U.2.symm).le), fun h => h ▸ Subset.refl _⟩ rfl rfl

theorem step_far {r : ℕ} (U U' : Sets N k) (h : r + 2 ≤ #(U.1 \ U'.1)) : (apart N k 1 * apart N k r) U U' = 0 := by
  rw [mul_apply]
  refine sum_eq_zero fun V _ => ?_
  have : #(U.1 \ U'.1) ≤ #(U.1 \ V.1) + #(V.1 \ U'.1) :=
    (card_le_card (sdiff_triangle U.1 V.1 U'.1)).trans (card_union_le _ _)
  simp only [apart, of_apply]
  split_ifs <;> first | omega | simp

theorem step_near {r : ℕ} (U U' : Sets N k) (h : #(U.1 \ U'.1) = r + 1) : 0 < (apart N k 1 * apart N k r) U U' := by
  obtain ⟨x, hx⟩ := card_pos.1 (h ▸ Nat.succ_pos r : 0 < #(U.1 \ U'.1))
  obtain ⟨y, hy⟩ := card_pos.1 (((apart_comm U U').symm.trans h) ▸ Nat.succ_pos r : 0 < #(U'.1 \ U.1))
  obtain ⟨x1, x2⟩ := mem_sdiff.1 hx
  obtain ⟨y1, y2⟩ := mem_sdiff.1 hy
  have card : #(insert y (U.1.erase x)) = k := by
    rw [card_insert_of_notMem fun h => y2 (mem_of_mem_erase h), card_erase_of_mem x1, U.2]
    have := card_pos.2 ⟨_, x1⟩
    rw [U.2] at this
    omega
  have e1 : U.1 \ insert y (U.1.erase x) = {x} := by
    ext a; simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]; grind
  have e2 : insert y (U.1.erase x) \ U'.1 = (U.1 \ U'.1).erase x := by
    ext a; simp only [mem_sdiff, mem_insert, mem_erase]; grind
  rw [mul_apply]
  refine sum_pos' (fun V _ => ?_) ⟨⟨_, card⟩, mem_univ _, ?_⟩
  · simp only [apart, of_apply]
    split_ifs <;> simp
  · simp [apart, e1, e2, card_erase_of_mem hx, h]

theorem scalar_apart (θ : ℝ) (r : ℕ) : Scalar θ (apart N k r) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases r with _ | r
  · exact ⟨1, fun v _ => by simp [apart_zero]⟩
  by_cases ex : ∃ U U' : Sets N k, #(U.1 \ U'.1) = r + 1
  · obtain ⟨U, U', h⟩ := ex
    obtain ⟨f, hf⟩ := ((invariant_apart (N := N) (k := k) 1).mul (invariant_apart r)).exists_fun
    have pos : 0 < f (r + 1) := h ▸ hf U U' ▸ step_near U U' h
    have e := eq_sum_apart hf (n := r + 2) step_far
    rw [sum_range_succ] at e
    obtain ⟨c, hc⟩ := ih r (Nat.lt_succ_self r)
    obtain ⟨c', hc'⟩ := Scalar.sum (f := f) ih
    refine ⟨(c * θ - c') / f (r + 1), fun v hv => ?_⟩
    have a := congrArg (· *ᵥ v) e
    simp only [← mulVec_mulVec, hc v hv, mulVec_smul, hv, add_mulVec, hc' v hv, smul_mulVec] at a
    rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ pos.ne', sub_smul, mul_smul, a, add_sub_cancel_left]
  · refine ⟨0, fun v _ => ?_⟩
    have : apart N k (r + 1) = 0 := by
      ext U U'
      exact if_neg fun h => ex ⟨U, U', h⟩
    simp [this]

theorem Invariant.scalar (h : Invariant M) (θ : ℝ) : Scalar θ M := by
  obtain ⟨f, hf⟩ := h.exists_fun
  rw [eq_sum_apart hf (n := k + 1) fun U U' hn => by
    have := (card_le_card (sdiff_subset (s := U.1) (t := U'.1))).trans U.2.le
    omega]
  exact Scalar.sum fun s _ => scalar_apart θ s

end LowerBounds.Looks
