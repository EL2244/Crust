-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.ChainStage`.
import MoulinMajority.Adaptive.Static.Proof.FlowStStage
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset
variable {G : Setup}

theorem Stop.reach_wait_snoc {β : Type} (g : Got G) : ∀ (γ : List (Got G)) (p : Program Affine β) (n : Bool → ℕ)
    (seen : List OpenedRelation) x y, reach p n seen γ = some (.inr x) → reach p n seen (γ ++ [g]) = some (.inl y) → y.2.2 = []
  | [], p, n, seen, x, y, h, h' => by
    cases p with
    | done b => simp [reach] at h
    | fail => simp [reach] at h
    | step c k =>
      simp only [reach, List.nil_append] at h'
      cases hk : k (results c n ((List.range c.length).map fun j => (g.1.sum j).1)) with
      | done b => rw [hk] at h'; simp only [reach, Option.some.injEq, Sum.inl.injEq] at h'; subst h'; rfl
      | fail => rw [hk] at h'; simp [reach] at h'
      | step c' k' => rw [hk] at h'; simp [reach] at h'
  | g' :: γ, p, n, seen, x, y, h, h' => by
    cases p with
    | done b => simp [reach] at h
    | fail => simp [reach] at h
    | step c k =>
      simp only [reach, List.cons_append] at h h'
      exact Stop.reach_wait_snoc g γ _ _ _ x y h h'
theorem Stop.reach_suffix {β : Type} : ∀ (γ : List (Got G)) (p : Program Affine β) (n : Bool → ℕ) (seen : List OpenedRelation)
    (y : β × List OpenedRelation × List (Got G)), reach p n seen γ = some (.inl y) → ∃ m, y.2.2 = γ.drop m
  | [], p, n, seen, y, h => by
    cases p with
    | done b => simp only [reach, Option.some.injEq, Sum.inl.injEq] at h; subst h; exact ⟨0, rfl⟩
    | fail => simp [reach] at h
    | step c k => simp [reach] at h
  | g :: γ, p, n, seen, y, h => by
    cases p with
    | done b => simp only [reach, Option.some.injEq, Sum.inl.injEq] at h; subst h; exact ⟨0, rfl⟩
    | fail => simp [reach] at h
    | step c k =>
      simp only [reach] at h
      obtain ⟨m, hm⟩ := Stop.reach_suffix γ _ _ _ y h
      exact ⟨m + 1, by simpa using hm⟩

variable {P : Plan} {t : Task G}
theorem Stop.checkStage_lock_of_snoc {out : Outputs Affine} {r₃ : Broadcast G} {l : List OpenedRelation} {γ : List (Got G)} {g : Got G}
    {σ : Stage G} {κ : PrepResult G} (h1 : P.checkStage t out r₃ l γ = some (.inl σ))
    (h2 : P.checkStage t out r₃ l (γ ++ [g]) = some (.inr κ)) :
    P.checkStage t out r₃ l γ = some (.inl (.lock t.parties (P.ended t out r₃))) := by
  obtain ⟨g₀, g₁, g₂, g₃, g₄, g₅, γ'', e, hne, hok, -⟩ := checkStage_inr h2
  have hlen : 6 ≤ γ.length := by
    have := congrArg List.length e
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    have : γ''.length ≠ 0 := by simpa using hne
    omega
  obtain ⟨x₀, x₁, x₂, x₃, x₄, x₅, ρ', rfl⟩ := st_exists_six hlen
  simp only [List.cons_append, List.cons.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := e
  rw [checkStage_long, if_pos hok] at h1 ⊢
  split_ifs at h1 with hρ
  · simp [hρ]
  · simp at h1
theorem Stop.stage_lock_of_snoc {γ : List (Got G)} {g : Got G} {σ : Stage G} {κ : PrepResult G} (hn : t.receivers = ∅)
    (h1 : P.stage t γ = some (.inl σ)) (h2 : P.stage t (γ ++ [g]) = some (.inr κ)) :
    ∃ g₁ g₂ g₃ γ' out seen γc, γ = g₁ :: g₂ :: g₃ :: γ' ∧
      reach (P.program (signsOf g₃.1.sum) (candidateOf t g₃.1)) P.start (squares P g₃.1) γ' = some (.inl (out, seen, γc)) ∧
      P.checkStage t out g₃.1 seen γc = some (.inl (.lock t.parties (P.ended t out g₃.1))) := by
  rcases γ with _ | ⟨g₁, _ | ⟨g₂, γ⟩⟩
  · simp [Plan.stage] at h2
  · simp [Plan.stage, hn, Plan.engineStage] at h2
  simp only [Plan.stage, List.cons_append, if_pos hn] at h1 h2
  rcases γ with _ | ⟨g₃, γ⟩
  · simp only [List.nil_append, Plan.engineStage] at h2
    split_ifs at h2 with hs
    · split at h2
      · simp at h2
      · simp at h2
      · rename_i out seen γ' e
        have hw := Stop.reach_suffix [] _ _ _ _ e
        obtain ⟨m, hm⟩ := hw
        simp only [List.drop_nil] at hm
        rw [hm] at h2
        simp [Plan.checkStage] at h2
  simp only [Plan.engineStage, List.cons_append] at h1 h2
  by_cases hs : P.Squared t g₃.1
  · simp only [if_pos hs] at h1 h2
    rcases e : reach (P.program (signsOf g₃.1.sum) (candidateOf t g₃.1)) P.start (squares P g₃.1) γ with _ | ⟨⟨out, seen, γ'⟩⟩ | ⟨x⟩
    · rw [e] at h1; simp at h1
    · rw [e] at h1
      rw [reach_append_inl e] at h2
      exact ⟨g₁, g₂, g₃, γ, out, seen, γ', rfl, e, Stop.checkStage_lock_of_snoc h1 h2⟩
    · exfalso
      rcases e' : reach (P.program (signsOf g₃.1.sum) (candidateOf t g₃.1)) P.start (squares P g₃.1) (γ ++ [g]) with _ | ⟨y⟩ | ⟨y⟩
      · rw [e'] at h2; simp at h2
      · have := Stop.reach_wait_snoc g γ _ _ _ x y e e'
        obtain ⟨out, seen, γ'⟩ := y
        simp only at this
        subst this
        rw [e'] at h2
        simp [Plan.checkStage] at h2
      · rw [e'] at h2; simp at h2
  · simp [if_neg hs] at h1
end MoulinMajority.Adaptive
