import Sylvanite.Spec.Lemmas.Math.Oracle.Hidden
import Sylvanite.Proof.Math.Oracle.HiddenDefs
/-! The flag of the hidden-table game is raised with probability at most the weight of the bets. -/
open ENNReal
namespace Sylvanite.Hidden
open Privacy

theorem ex_add_le' {α} (p : PMF α) {f g : α → ℝ≥0∞} {c d : ℝ≥0∞}
    (h : ∀ a ∈ p.support, f a + c ≤ g a + d) : Ex p f + c ≤ Ex p g + d := by
  refine le_of_eq_of_le ?_ (ex_le_add p h)
  rw [ex_add, ex_const]

theorem ex_add_le {α} (p : PMF α) {f : α → ℝ≥0∞} {c d : ℝ≥0∞}
    (h : ∀ a ∈ p.support, f a + c ≤ d) : Ex p f + c ≤ d := by
  refine le_of_eq_of_le ?_ (ex_le_of_le p h)
  rw [ex_add, ex_const]

variable {J : Type} {M : J → Type}

theorem fill_of_some {ρ : Part M} {j : J} {v : M j} (h : ρ j = some v) (ω : ∀ j, M j) :
    fill ρ ω j = v := by simp [fill, h]
theorem fill_of_none {ρ : Part M} {j : J} (h : ρ j = none) (ω : ∀ j, M j) :
    fill ρ ω j = ω j := by simp [fill, h]
theorem fill_of_ne_none {ρ : Part M} {j : J} (h : ρ j ≠ none) (ω ω' : ∀ j, M j) :
    fill ρ ω j = fill ρ ω' j := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
  rw [fill_of_some hv, fill_of_some hv]
theorem cons_fill (ρ : Part M) (ω : ∀ j, M j) : Cons ρ (fill ρ ω) :=
  fun _ _ h => fill_of_some h ω
theorem Cons.fill_eq {ρ : Part M} {ω : ∀ j, M j} (h : Cons ρ ω) : fill ρ ω = ω := by
  funext j
  cases e : ρ j with
  | none => exact fill_of_none e ω
  | some v => rw [fill_of_some e, h j v e]
theorem fill_update [DecidableEq J] {ρ : Part M} {j : J} (h : ρ j = none) (ω : ∀ j, M j) (v : M j) :
    fill ρ (Function.update ω j v) = Function.update (fill ρ ω) j v := by
  funext i
  by_cases e : i = j
  · subst e; simp [fill, h]
  · simp [fill, Function.update_of_ne e]

variable [Fintype J] [DecidableEq J] [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]

set_option quotPrecheck false in
local notation "U" => PMF.uniformOfFintype (∀ j, M j)

open Classical in
theorem ex_piecewise (A : Set J) (f : (∀ j, M j) → ℝ≥0∞) :
    Ex U f = Ex U fun v => Ex U fun ω => f fun j => if j ∈ A then v j else ω j :=
  (ex_unif_pair (Function.Involutive.toPerm
    (fun p : (∀ j, M j) × (∀ j, M j) =>
      (fun j => if j ∈ A then p.1 j else p.2 j, fun j => if j ∈ A then p.2 j else p.1 j))
    fun p => by ext j <;> by_cases h : j ∈ A <;> simp [h]) f).symm

namespace Valid
variable {ρ : Part M} {φ ψ : (∀ j, M j) → Prop} {w w' : ℝ≥0∞}

theorem mono (h : Valid ρ ψ w') (hφ : ∀ ω, Cons ρ ω → φ ω → ψ ω) (hw : w' ≤ w) : Valid ρ φ w :=
  ((Pr_mono _ fun ω _ => hφ _ (cons_fill ρ ω)).trans h).trans hw

theorem of_not (h : ∀ ω, Cons ρ ω → ¬ φ ω) : Valid ρ φ w := by
  rw [Valid, pr_eq_zero fun ω _ => h _ (cons_fill ρ ω)]; exact zero_le

theorem of_point (j : J) (hj : ρ j = none) (h : ∀ ω, Pr (PMF.uniformOfFintype (M j))
    (fun v => φ (Function.update (fill ρ ω) j v)) ≤ w) : Valid ρ φ w := by
  rw [Valid, pr_eq_ex, ex_update j]
  refine ex_le_of_le _ fun ω _ => ?_
  have := h ω
  rw [pr_eq_ex] at this
  refine le_of_eq_of_le (ex_congr _ fun v _ => ?_) this
  rw [fill_update hj]

/-- At most one value of a hidden entry makes `φ` true. -/
theorem of_unique (j : J) (hj : ρ j = none) (h : ∀ ω, Cons ρ ω → ∀ v v',
    φ (Function.update ω j v) → φ (Function.update ω j v') → v = v') :
    Valid ρ φ (Fintype.card (M j) : ℝ≥0∞)⁻¹ :=
  of_point j hj fun ω => pr_unif_unique (h _ (cons_fill ρ ω))

theorem or (h : Valid ρ φ w) (h' : Valid ρ ψ w') : Valid ρ (fun ω => φ ω ∨ ψ ω) (w + w') :=
  (Pr_or _ _ _).trans (add_le_add h h')

theorem finset {ι} (s : Finset ι) {φ : ι → (∀ j, M j) → Prop} (h : ∀ i ∈ s, Valid ρ (φ i) w) :
    Valid ρ (fun ω => ∃ i ∈ s, φ i ω) (s.card * w) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_not (by simp)
  | insert a s ha ih =>
    refine ((h a (by simp)).or (ih fun i hi => h i (by simp [hi]))).mono (by simp) ?_
    rw [Finset.card_insert_of_notMem ha, Nat.cast_succ, add_mul, one_mul, add_comm]

theorem list {ι} (s : List ι) {φ : ι → (∀ j, M j) → Prop} (h : ∀ i ∈ s, Valid ρ (φ i) w) :
    Valid ρ (fun ω => ∃ i ∈ s, φ i ω) (s.length * w) := by
  induction s with
  | nil => exact of_not (by simp)
  | cons a s ih =>
    refine ((h a (by simp)).or (ih fun i hi => h i (by simp [hi]))).mono (by simp) ?_
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
end Valid

theorem bets_aux {α : Type} (c : Comp (BQ M) BR α) {W : ℝ≥0∞} (hW : W ≠ ∞) (ρ : Part M)
    (b : (∀ j, M j) → Prop) (wt : ℝ≥0∞)
    (h : ∀ ω, ∀ o ∈ (c.run (hb (fill ρ ω)) ⟨ρ, b (fill ρ ω), wt⟩).support, o.2.wt ≤ W) :
    (Ex U fun ω => Pr (c.run (hb (fill ρ ω)) ⟨ρ, b (fill ρ ω), wt⟩) fun o => o.2.bad) + wt
      ≤ Pr U (fun ω => b (fill ρ ω)) + W := by
  classical
  induction c generalizing ρ b wt with
  | pure a =>
    refine add_le_add (le_of_eq ?_) (h (Classical.arbitrary _) (a, ⟨ρ, _, wt⟩)
      ((PMF.mem_support_pure_iff _ _).2 rfl))
    simp only [Comp.run_pure, Pr_pure, pr_eq_ex U]
  | sample p k ih =>
    simp only [Comp.run_sample, pr_bind_ex]
    rw [ex_comm]
    exact ex_add_le _ fun x hx => ih x ρ b wt fun ω o ho => h ω o (by
      simp only [Comp.run_sample, PMF.mem_support_bind_iff]; exact ⟨x, hx, ho⟩)
  | query q k ih =>
    cases q with
    | reveal A =>
      simp only [Comp.run_query, hb, PMF.pure_bind] at h ⊢
      have e1 : ∀ v ω : ∀ j, M j, fill ρ (fun j => if j ∈ A then v j else ω j)
          = fill (show_ ρ (fill ρ v) A) ω := fun v ω => by
        funext j; by_cases hj : j ∈ A <;> simp [fill, show_, hj]
      have e2 : ∀ v ω : ∀ j, M j, show_ ρ (fill (show_ ρ (fill ρ v) A) ω) A
          = show_ ρ (fill ρ v) A := fun v ω => by
        funext j; by_cases hj : j ∈ A <;> simp [fill, show_, hj]
      rw [pr_eq_ex U, ex_piecewise A fun ω => if b (fill ρ ω) then 1 else 0, ex_piecewise A]
      refine ex_add_le' _ fun v _ => ?_
      have := ih _ (show_ ρ (fill ρ v) A) b wt fun ω o ho => h
        (fun j => if j ∈ A then v j else ω j) o (by rw [e1, e2]; exact ho)
      rw [pr_eq_ex U] at this
      simpa only [e1, e2] using this
    | bet φ w =>
      simp only [Comp.run_query, hb, PMF.pure_bind] at h ⊢
      by_cases hv : Valid ρ φ w
      · simp only [if_pos hv] at h ⊢
        have := ih () ρ (fun ω => b ω ∨ φ ω) (wt + w) h
        have hw : w ≠ ∞ := fun e => by
          rw [e, add_top, add_top, top_le_iff, ENNReal.add_eq_top] at this
          exact this.elim (ne_top_of_le_ne_top one_ne_top (Pr_le_one _ _)) hW
        rw [← ENNReal.add_le_add_iff_right hw, add_assoc]
        refine this.trans ?_
        rw [add_right_comm]
        gcongr
        exact (Pr_or _ _ _).trans (add_le_add le_rfl hv)
      · simp only [if_neg hv] at h ⊢
        exact ih () ρ b wt h

theorem betsLe : BetsLe M := by
  intro α c W h
  by_cases hW : W = ∞
  · simp [hW]
  have e : ∀ ω : ∀ j, M j, fill (fun _ => none) ω = ω := fun ω => rfl
  simpa [e, Pr_false] using bets_aux c hW (fun _ => none) (fun _ => False) 0 h

end Sylvanite.Hidden
