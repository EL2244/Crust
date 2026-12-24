import QuorumLock.Proof.Hiding.Invariant
/-! # The coupling at a request for a tag -/
open Finset
open scoped BigOperators ENNReal
namespace QuorumLock
open Shared.QueryTrees

variable {P : Params} {c : Coins P} {seed : P.Honest → P.Seed} {ts : TreeState P} {ist : IdealState P}
  {D : P.Input → Option (P.Salt × P.Payload)} {U : P.Label → Bool} {log : List P.LockInput}

theorem mark_mz (ts : TreeState P) (s s' : P.Slot) (i i' : P.Honest) (k k' : P.Kind) :
    (ts.mark s i k).mz s' i' k' = if s' = s ∧ i' = i ∧ k' = k then true else ts.mz s' i' k' := by
  simp only [TreeState.mark]
  by_cases h1 : s' = s
  · subst h1
    by_cases h2 : i' = i
    · subst h2
      by_cases h3 : k' = k
      · subst h3; simp
      · simp [h3]
    · simp [h2]
  · simp [h1]

theorem Coupled.plant (h : Coupled c seed ts ist D U log) {s i g p sa u ψ k} (hψ : ts.ψ s = some ψ)
    (hv : ts.voted s i = some (g, p, sa, u)) (hu : u k = true) (log' : List P.LockInput) (hl : ∀ q ∈ log, q ∈ log') :
    Coupled c seed (ts.mark s i k) ist
      (Function.update D (.inr (cellOf c.φ c.H ψ s g sa i k)) (some (permK p k (c.e (s, i, some k)))))
      (Function.update U (s, i, some k) true) log' where
  ψ := h.ψ
  voted := h.voted
  pays := h.pays
  noψ := h.noψ
  salt := fun s' i' g' p' sa' u' hv' => by
    rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]; exact h.salt s' i' g' p' sa' u' hv'
  kp1 := h.kp1
  kp2 := h.kp2
  full := h.full
  mzT := by
    intro s' i' g' p' sa' u' ψ' k' h1 h2 h3 h4
    by_cases e : s' = s ∧ i' = i ∧ k' = k
    · obtain ⟨rfl, rfl, rfl⟩ := e
      have e1 : ψ' = ψ := Option.some.inj ((show ts.ψ s' = some ψ' from h1).symm.trans hψ)
      have e2 := Option.some.inj ((show ts.voted s' i' = _ from h2).symm.trans hv)
      simp only [Prod.mk.injEq] at e2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e2
      subst e1
      simp
    · rw [mark_mz, if_neg e] at h4
      rw [Function.update_of_ne (fun e' => e (by have := cellOf_inj (Sum.inr_injective e'); tauto)),
        Function.update_of_ne (fun e' => e (by simpa using e'))]
      exact h.mzT s' i' g' p' sa' u' ψ' k' h1 h2 h3 h4
  mzF := by
    intro s' i' g' p' sa' u' ψ' k' h1 h2 h3 h4
    rw [mark_mz] at h4
    by_cases e : s' = s ∧ i' = i ∧ k' = k
    · rw [if_pos e] at h4; cases h4
    · rw [if_neg e] at h4
      rw [Function.update_of_ne (fun e' => e (by have := cellOf_inj (Sum.inr_injective e'); tauto)),
        Function.update_of_ne (fun e' => e (by simpa using e'))]
      exact h.mzF s' i' g' p' sa' u' ψ' k' h1 h2 h3 h4
  unused := by
    intro s' i' l h1
    rw [Function.update_of_ne]
    · exact h.unused s' i' l h1
    · intro e
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact absurd ((show ts.voted s' i' = none from h1).symm.trans hv) (by simp)
  dLog := by
    intro q hq
    by_cases e : q = cellOf c.φ c.H ψ s g sa i k
    · subst e; exact Or.inr ⟨i.2, by show ts.voted s i ≠ none; rw [hv]; simp⟩
    · rw [Function.update_of_ne (fun e' => e (Sum.inr_injective e'))] at hq
      exact (h.dLog q hq).imp (hl q) id
  dVal := by
    intro q o hq
    by_cases e : q = cellOf c.φ c.H ψ s g sa i k
    · exact Or.inr ⟨s, i, g, p, sa, u, ψ, k, e, hψ, hv, hu⟩
    · rw [Function.update_of_ne (fun e' => e (Sum.inr_injective e'))] at hq
      exact h.dVal q o hq
  sVal := fun q o hq => h.sVal q o (by rwa [Function.update_of_ne (by simp)] at hq)
  sSeed := fun s' i' g' p' hq => h.sSeed s' i' g' p' (by rwa [Function.update_of_ne (by simp)] at hq)

theorem Coupled.plain (h : Coupled c seed ts ist D U log) (q : P.LockInput) (log' : List P.LockInput) (hl : ∀ q ∈ log, q ∈ log')
    (hq : q ∈ log' ∨ ∃ hi : q.2.2.2.1 ∉ P.Corrupt, ts.voted q.1 ⟨q.2.2.2.1, hi⟩ ≠ none)
    (hn : ∀ s i g p sa u ψ k, ts.ψ s = some ψ → ts.voted s i = some (g, p, sa, u) → u k = true → ts.mz s i k = false →
      cellOf c.φ c.H ψ s g sa i k ≠ q) :
    Coupled c seed ts ist (Function.update D (.inr q) (some ((D (.inr q)).getD (c.T (.inr q))))) U log' where
  ψ := h.ψ
  voted := h.voted
  pays := h.pays
  noψ := h.noψ
  salt := fun s' i' g' p' sa' u' hv' => by
    rw [Function.update_of_ne (by simp)]; exact h.salt s' i' g' p' sa' u' hv'
  kp1 := h.kp1
  kp2 := h.kp2
  full := h.full
  mzT := by
    intro s i g p sa u ψ k h1 h2 h3 h4
    have := h.mzT s i g p sa u ψ k h1 h2 h3 h4
    by_cases e : cellOf c.φ c.H ψ s g sa i k = q
    · subst e; simp [this.1, this.2]
    · rw [Function.update_of_ne (fun e' => e (Sum.inr_injective e'))]; exact this
  mzF := by
    intro s i g p sa u ψ k h1 h2 h3 h4
    rw [Function.update_of_ne (fun e' => hn s i g p sa u ψ k h1 h2 h3 h4 (Sum.inr_injective e'))]
    exact h.mzF s i g p sa u ψ k h1 h2 h3 h4
  unused := h.unused
  dLog := by
    intro q' hq'
    by_cases e : q' = q
    · subst e; exact hq
    · rw [Function.update_of_ne (fun e' => e (Sum.inr_injective e'))] at hq'
      exact (h.dLog q' hq').imp (hl q') id
  dVal := by
    intro q' o hq'
    by_cases e : q' = q
    · subst e
      simp only [Function.update_self, Option.some.injEq] at hq'
      cases hd : D (.inr q') with
      | none => rw [hd] at hq'; exact Or.inl hq'.symm
      | some o' => rw [hd] at hq'; exact h.dVal q' o (hd.trans (congrArg some hq'))
    · rw [Function.update_of_ne (fun e' => e (Sum.inr_injective e'))] at hq'
      exact h.dVal q' o hq'
  sVal := fun q o hq => h.sVal q o (by rwa [Function.update_of_ne (by simp)] at hq)
  sSeed := fun s' i' g' p' hq => h.sSeed s' i' g' p' (by rwa [Function.update_of_ne (by simp)] at hq)

theorem Coupled.mark (h : Coupled c seed ts ist D U log) {s i g p sa u k} (hv : ts.voted s i = some (g, p, sa, u))
    (hm : u k = true → ts.mz s i k = true) : Coupled c seed (ts.mark s i k) ist D U log :=
  { h with
    mzT := by
      intro s' i' g' p' sa' u' ψ' k' h1 h2 h3 h4
      refine h.mzT s' i' g' p' sa' u' ψ' k' h1 h2 h3 ?_
      rw [mark_mz] at h4
      by_cases e : s' = s ∧ i' = i ∧ k' = k
      · obtain ⟨rfl, rfl, rfl⟩ := e
        have e2 := Option.some.inj ((show ts.voted s' i' = _ from h2).symm.trans hv)
        simp only [Prod.mk.injEq] at e2
        obtain ⟨-, -, -, rfl⟩ := e2
        exact hm h3
      · rwa [if_neg e] at h4
    mzF := by
      intro s' i' g' p' sa' u' ψ' k' h1 h2 h3 h4
      refine h.mzF s' i' g' p' sa' u' ψ' k' h1 h2 h3 ?_
      rw [mark_mz] at h4
      split_ifs at h4
      exact h4 }

theorem Coupled.getT (h : Coupled c seed ts ist D U log) (q : P.LockInput)
    (hn : ∀ s i g p sa u ψ k, ts.ψ s = some ψ → ts.voted s i = some (g, p, sa, u) → u k = true →
      cellOf c.φ c.H ψ s g sa i k ≠ q) : (D (.inr q)).getD (c.T (.inr q)) = c.T (.inr q) := by
  cases hd : D (.inr q) with
  | none => rfl
  | some o =>
    rcases h.dVal q o hd with e | ⟨s, i, g, p, sa, u, ψ, k, e, h1, h2, h3⟩
    · exact e
    · exact absurd e.symm (hn s i g p sa u ψ k h1 h2 h3)

theorem same_vote {s s' : P.Slot} {i i' : P.Honest} {g g' p p' sa sa' u u' ψ ψ'} {k k' : P.Kind}
    (h2 : ts.voted s i = some (g, p, sa, u)) (h2' : ts.voted s' i' = some (g', p', sa', u'))
    (e : cellOf c.φ c.H ψ' s' g' sa' i' k' = cellOf c.φ c.H ψ s g sa i k) : s' = s ∧ i' = i ∧ k' = k ∧ u' = u := by
  obtain ⟨rfl, -, -, rfl, rfl⟩ := cellOf_inj e
  have e2 := Option.some.inj (h2'.symm.trans h2)
  simp only [Prod.mk.injEq] at e2
  exact ⟨rfl, rfl, rfl, e2.2.2.2⟩

theorem step_tag (h : Coupled c seed ts ist D U log) (s : P.Slot) (i : P.Honest) (j : P.Party)
    (k : Answer P → Alg (Query P) (Answer P) Bool) :
    ∃ ts' D' U', stopped c.T (fun l _ π => π (c.e l)) (realTree c.φ c.H seed (.ask (.tag s i j) k) ts) D U =
      stopped c.T (fun l _ π => π (c.e l)) (realTree c.φ c.H seed (k (idealStep c ist (.tag s i j)).1) ts') D' U' ∧
      Coupled c seed ts' (idealStep c ist (.tag s i j)).2 D' U' (logAdd (.tag s i j) log) := by
  rw [ideal_tag]
  have hvt := h.voted s i
  simp only [realTree, Coins.step, ← h.ψ, ← hvt]
  cases hp : ts.ψ s with
  | none => exact ⟨ts, D, U, rfl, h⟩
  | some ψ =>
    cases ht : ts.voted s i with
    | none => exact ⟨ts, D, U, rfl, h⟩
    | some x =>
      obtain ⟨g, p, sa, u⟩ := x
      simp only [Option.map_some]
      by_cases hu : u (.inl j) = true
      · cases hm : ts.mz s i (.inl j) with
        | false =>
          have h1 := h.mzF s i g p sa u ψ _ hp ht hu hm
          refine ⟨_, _, _, ?_, h.plant hp ht hu log fun _ hq => hq⟩
          simp only [hu, rdK, Bool.not_false, Bool.and_self, if_true, stopped, if_pos h1]
          rfl
        | true =>
          have h1 := h.mzT s i g p sa u ψ _ hp ht hu hm
          refine ⟨_, _, U, ?_, (h.plain (cellOf c.φ c.H ψ s g sa i (.inl j)) log (fun _ hq => hq)
            (Or.inr ⟨i.2, by show ts.voted s i ≠ none; rw [ht]; simp⟩) ?_).mark ht fun _ => hm⟩
          · simp only [hu, rdK, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false, stopped, h1.1, if_true]
            rfl
          · intro s' i' g' p' sa' u' ψ' k' _ h2 _ h4 e
            obtain ⟨rfl, rfl, rfl, -⟩ := same_vote ht h2 e
            rw [hm] at h4; cases h4
      · have hn : ∀ s' i' g' p' sa' u' ψ' k', ts.ψ s' = some ψ' → ts.voted s' i' = some (g', p', sa', u') → u' k' = true →
            cellOf c.φ c.H ψ' s' g' sa' i' k' ≠ cellOf c.φ c.H ψ s g sa i (.inl j) := by
          intro s' i' g' p' sa' u' ψ' k' _ h2 h3 e
          obtain ⟨rfl, rfl, rfl, rfl⟩ := same_vote ht h2 e
          exact hu h3
        refine ⟨_, _, U, ?_, (h.plain (cellOf c.φ c.H ψ s g sa i (.inl j)) log (fun _ hq => hq)
            (Or.inr ⟨i.2, by show ts.voted s i ≠ none; rw [ht]; simp⟩)
            fun s' i' g' p' sa' u' ψ' k' h1 h2 h3 _ => hn s' i' g' p' sa' u' ψ' k' h1 h2 h3).mark ht fun h' => absurd h' hu⟩
        have hu' : u (.inl j) = false := by simpa using hu
        simp only [hu', rdK, Bool.false_and, Bool.false_eq_true, if_false, stopped, h.getT _ hn]
        rfl

end QuorumLock
