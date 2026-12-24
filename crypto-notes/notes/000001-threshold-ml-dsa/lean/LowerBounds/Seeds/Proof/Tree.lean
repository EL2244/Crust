import LowerBounds.Seeds.Proof.Atom
/-! # Decision trees, and redrawing the points that nobody has fixed -/
set_option linter.unusedSectionVars false

namespace LowerBounds.Seeds.Stock
open Finset Function LowerBounds.Entropy
open scoped Classical

variable {P Y A B : Type} [DecidableEq P]

def bind : Tr P Y A → (A → Tr P Y B) → Tr P Y B
  | .leaf a, k => k a
  | .node p c, k => .node p fun y => bind (c y) k

theorem eval_bind (k : A → Tr P Y B) (h : P → Y) : ∀ t : Tr P Y A, (bind t k).eval h = (k (t.eval h)).eval h
  | .leaf _ => rfl
  | .node p c => by simp only [bind, Tree.eval]; exact eval_bind k h (c (h p))

theorem reads_bind (k : A → Tr P Y B) (h : P → Y) : ∀ t : Tr P Y A,
    (bind t k).reads h = t.reads h ∪ (k (t.eval h)).reads h
  | .leaf _ => by simp [bind, Tree.reads, Tree.eval]
  | .node p c => by simp only [bind, Tree.reads, Tree.eval]; rw [reads_bind k h (c (h p)), insert_union]

theorem congr_tree (h h' : P → Y) : ∀ t : Tr P Y A, (∀ p ∈ t.reads h, h p = h' p) →
    t.eval h = t.eval h' ∧ t.reads h = t.reads h'
  | .leaf _, _ => ⟨rfl, rfl⟩
  | .node p c, hh => by
    have hp : h p = h' p := hh p (by simp [Tree.reads])
    have ih := congr_tree h h' (c (h p)) fun q hq => hh q (by simp [Tree.reads, hq])
    simp only [Tree.eval, Tree.reads]
    rw [← hp]; exact ⟨ih.1, by rw [ih.2]⟩

/-- The tree with the points fixed by τ answered without reading them. -/
def skip (τ : P → Option Y) : Tr P Y A → Tr P Y A
  | .leaf a => .leaf a
  | .node p c => match τ p with
    | some y => skip τ (c y)
    | none => .node p fun y => skip τ (c y)

theorem skip_spec (τ : P → Option Y) (h : P → Y) : ∀ t : Tr P Y A,
    (skip τ t).eval h = t.eval (ov τ h) ∧ (skip τ t).reads h ⊆ (t.reads (ov τ h)).filter fun p => τ p = none
  | .leaf _ => ⟨rfl, by simp [skip, Tree.reads]⟩
  | .node p c => by
    cases hτ : τ p with
    | some y =>
      have e : ov τ h p = y := by simp [ov, hτ]
      have ih := skip_spec τ h (c y)
      simp only [skip, hτ, Tree.eval, Tree.reads, e]
      exact ⟨ih.1, ih.2.trans (filter_subset_filter _ (subset_insert _ _))⟩
    | none =>
      have e : ov τ h p = h p := by simp [ov, hτ]
      have ih := skip_spec τ h (c (h p))
      simp only [skip, hτ, Tree.eval, Tree.reads, e]
      refine ⟨ih.1, insert_subset (mem_filter.2 ⟨mem_insert_self _ _, hτ⟩) ?_⟩
      exact ih.2.trans (filter_subset_filter _ (subset_insert _ _))

variable {M W : Type} [DecidableEq M]

/-- The parties of a list, one after another. -/
def allT (t : M → Tr P Y W) : List M → (M → Option W) → Tr P Y (M → Option W)
  | [], acc => .leaf acc
  | i :: l, acc => bind (t i) fun w => allT t l (update acc i (some w))

theorem allT_spec (t : M → Tr P Y W) (h : P → Y) : ∀ (l : List M) (acc : M → Option W),
    (allT t l acc).eval h = (fun i => if i ∈ l then some ((t i).eval h) else acc i) ∧
      ∀ p ∈ (allT t l acc).reads h, ∃ i ∈ l, p ∈ (t i).reads h
  | [], acc => ⟨by simp [allT, Tree.eval], by simp [allT, Tree.reads]⟩
  | i :: l, acc => by
    have ih := allT_spec t h l (update acc i (some ((t i).eval h)))
    simp only [allT, eval_bind, reads_bind]
    refine ⟨?_, fun p hp => ?_⟩
    · rw [ih.1]; funext a
      by_cases ha : a ∈ l
      · simp [ha]
      · by_cases hai : a = i
        · subst hai; simp [ha]
        · simp [ha, hai]
    · rcases mem_union.1 hp with hp | hp
      · exact ⟨i, by simp, hp⟩
      · obtain ⟨a, ha, hpa⟩ := ih.2 p hp; exact ⟨a, by simp [ha], hpa⟩

section resample
variable [Fintype P] [Fintype Y] {Bs : Type} [Fintype Bs] {m : ℕ}

/-- The weight of (coins, oracle): the oracle's answers are independent with distribution μ. -/
noncomputable def wt (wB : Bs → ℝ) (μ : P → Y → ℝ) (ω : Bs × (Fin m → P → Y)) : ℝ :=
  wB ω.1 * ∏ i, pw (X := fun _ => Y) μ (ω.2 i)

/-- Redraw the points of round j outside τ(ω). -/
def res (j : Fin m) (τ : Bs × (Fin m → P → Y) → P → Option Y) (ω : Bs × (Fin m → P → Y)) (ϖ : P → Y) :
    Bs × (Fin m → P → Y) := (ω.1, update ω.2 j (ov (τ ω) ϖ))

theorem resample (wB : Bs → ℝ) (μ : P → Y → ℝ) (hμ : IsProd (X := fun _ => Y) μ) (j : Fin m)
    (τ : Bs × (Fin m → P → Y) → P → Option Y) (h1 : ∀ ω p y, τ ω p = some y → ω.2 j p = y)
    (h2 : ∀ ω ϖ, τ (res j τ ω ϖ) = τ ω) (G : Bs × (Fin m → P → Y) → ℝ) :
    ∑ ω, wt wB μ ω * G ω = ∑ ω, wt wB μ ω * ∑ ϖ, pw (X := fun _ => Y) μ ϖ * G (res j τ ω ϖ) := by
  set Φ : (Bs × (Fin m → P → Y)) × (P → Y) → (Bs × (Fin m → P → Y)) × (P → Y) :=
    fun x => (res j τ x.1 x.2, fun p => if τ x.1 p = none then x.1.2 j p else x.2 p)
  have hinv : Involutive Φ := by
    rintro ⟨ω, ϖ⟩
    simp only [Φ, h2]
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · simp only [res, h2, update_idem]
      have : ov (τ ω) (fun p => if τ ω p = none then ω.2 j p else ϖ p) = ω.2 j := by
        funext p; cases hp : τ ω p with
        | none => simp [ov, hp]
        | some y => simp [ov, hp, h1 ω p y hp]
      have h2' := h2 ω ϖ
      simp only [res] at h2'
      rw [h2', this, update_eq_self]
    · funext p; cases hp : τ ω p with
      | none => simp [res, ov, hp]
      | some y => simp [hp]
  have hw : ∀ x, wt wB μ (Φ x).1 * pw (X := fun _ => Y) μ (Φ x).2 = wt wB μ x.1 * pw (X := fun _ => Y) μ x.2 := by
    rintro ⟨ω, ϖ⟩
    simp only [Φ, wt, res]
    rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ (fun i => pw (X := fun _ => Y) μ (ω.2 i)) (mem_univ j),
      prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)], update_self]
    have : pw (X := fun _ => Y) μ (ov (τ ω) ϖ) * pw (X := fun _ => Y) μ (fun p => if τ ω p = none then ω.2 j p else ϖ p) =
        pw (X := fun _ => Y) μ (ω.2 j) * pw (X := fun _ => Y) μ ϖ := by
      unfold pw
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun p _ => ?_
      cases hp : τ ω p with
      | none => simp [ov, hp, mul_comm]
      | some y => simp [ov, hp, h1 ω p y hp]
    linear_combination (wB ω.1 * ∏ i ∈ univ.erase j, pw (X := fun _ => Y) μ (ω.2 i)) * this
  have e1 : ∑ ω, wt wB μ ω * G ω = ∑ x : (Bs × (Fin m → P → Y)) × (P → Y),
      wt wB μ x.1 * pw (X := fun _ => Y) μ x.2 * G x.1 := by
    symm
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun ω _ => ?_
    simp only [mul_right_comm _ _ (G ω), ← mul_sum, pw_sum hμ, mul_one]
  rw [e1, ← Equiv.sum_comp (hinv.toPerm Φ) (fun x : (Bs × (Fin m → P → Y)) × (P → Y) =>
    wt wB μ x.1 * pw (X := fun _ => Y) μ x.2 * G x.1), Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun ϖ _ => ?_
  simp only [Involutive.coe_toPerm]
  rw [hw (ω, ϖ)]; simp only [Φ]; ring

theorem wt_mass (wB : Bs → ℝ) (hB : IsProb wB) (μ : P → Y → ℝ) (hμ : IsProd (X := fun _ => Y) μ) :
    IsProb (wt (m := m) wB μ) := by
  refine ⟨fun ω => mul_nonneg (hB.nonneg _) (prod_nonneg fun i _ => pw_nonneg hμ _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [wt, ← mul_sum]
  have := prod_univ_sum (fun _ : Fin m => (univ : Finset (P → Y))) (fun _ h => pw (X := fun _ => Y) μ h)
  rw [Fintype.piFinset_univ] at this
  rw [← this]; simp [pw_sum hμ, hB.sum_one]
end resample


end LowerBounds.Seeds.Stock
