import MoulinMajority.Proof.KeyConsistency.AboveKeepsLate
noncomputable section
namespace MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (ψ : ℕ → Party G → OutputShares)
namespace Key.KP

theorem take_bump (a : OnlineRun G) (v : OutputShares) tags apart (r : Broadcast G) (p : Private G) :
    Run.take { a with own := (a.own.1, v) } tags apart r p = a.take tags apart r p := rfl

theorem addKeep_tags (s : State G) : (s.addKeep ψ).tags = s.tags := rfl

theorem answer_addKeep (x : OnlineMove G) (s : State G)
    (hq : ∀ c r p, x = .next c r p → ∀ a ∈ s.runs[c]?, ψ a.own.1 a.party ≠ 0 →
      ∀ k, a.take s.tags (fun _ => False) r p ≠ some (.inr k))
    (hw : ∀ c ts msg, x = .sign c ts msg → ∀ a ∈ s.runs[c]?, ψ a.own.1 a.party ≠ 0 → ∀ pool, a.result ≠ some (some pool)) :
    State.answer realHooks x (s.addKeep ψ) = (fun r => (r.1, r.2.addKeep ψ)) <$> State.answer realHooks x s := by
  cases x with
  | ora z => simp [State.answer, realHooks, State.addKeep]
  | look => simp only [State.answer, map_pure, State.addKeep, List.map_map]; rfl
  | next c r p =>
    cases e : s.runs[c]? with
    | none => simp [State.answer, addKeep_get, e]
    | some a =>
      by_cases hψ : ψ a.own.1 a.party = 0
      · have calm : s.Calm ψ c := fun b hb => by rw [e] at hb; cases hb; exact hψ
        have e' := (addKeep_get_calm ψ calm).trans e
        cases ht : a.take s.tags (fun _ => False) r p with
        | none => simp only [State.answer, e, e', ht, addKeep_tags]; rfl
        | some y =>
          cases y with
          | inl x =>
            simp only [State.answer, e, e', ht, addKeep_tags, Sum.elim_inl, map_pure]
            congr 2
            simp [State.addKeep, List.map_set, hψ]
          | inr k =>
            simp only [State.answer, e, e', ht, addKeep_tags, Sum.elim_inr]
            convert settle_addKeep ψ c k _ ?_ using 2
            · simp [State.addKeep, List.map_set, hψ]
            · intro b hb'
              have hc : c < s.runs.length := (List.getElem?_eq_some_iff.1 e).1
              simp [hc] at hb'
              subst hb'; exact hψ
      · have e' : (s.addKeep ψ).runs[c]? = some { a with own := (a.own.1, a.own.2 + ψ a.own.1 a.party) } := by
          rw [addKeep_get, e]; rfl
        cases ht : a.take s.tags (fun _ => False) r p with
        | none => simp only [State.answer, e, e', ht, addKeep_tags, take_bump]; rfl
        | some y =>
          cases y with
          | inl x =>
            simp only [State.answer, e, e', ht, addKeep_tags, take_bump, Sum.elim_inl, map_pure]
            congr 2
            simp [State.addKeep, List.map_set]
          | inr k => exact absurd ht (hq c r p rfl a e hψ k)
  | sign c ts msg =>
    cases e : s.runs[c]? with
    | none => simp [State.answer, addKeep_get, e]
    | some a =>
      by_cases hψ : ψ a.own.1 a.party = 0
      · have calm : s.Calm ψ c := fun b hb => by rw [e] at hb; cases hb; exact hψ
        have e' := (addKeep_get_calm ψ calm).trans e
        cases hk : a.result with
        | none => simp only [State.answer, e, e', hk]; rfl
        | some o =>
          cases o with
          | none => simp only [State.answer, e, e', hk]; rfl
          | some pool =>
            simp only [State.answer, e, e', hk]
            have hl : (s.addKeep ψ).runs.length = s.runs.length := by simp [State.addKeep]
            have hm : (s.addKeep ψ).attemptsSpent = s.attemptsSpent := rfl
            rw [hl, hm]
            split_ifs
            all_goals first
              | rfl
              | (convert settle_addKeep ψ s.runs.length _ _ ?_ using 2
                 · simp [State.addKeep, List.map_set, hψ]
                 · intro b hb'
                   simp at hb'
                   subst hb'; exact hψ)
      · have e' : (s.addKeep ψ).runs[c]? = some { a with own := (a.own.1, a.own.2 + ψ a.own.1 a.party) } := by
          rw [addKeep_get, e]; rfl
        have hk := hw c ts msg rfl a e hψ
        cases hka : a.result with
        | none => simp only [State.answer, e, e', hka]; rfl
        | some o =>
          cases o with
          | none => simp only [State.answer, e, e', hka]; rfl
          | some pool => exact absurd hka (hk pool)
end Key.KP
end MoulinMajority
