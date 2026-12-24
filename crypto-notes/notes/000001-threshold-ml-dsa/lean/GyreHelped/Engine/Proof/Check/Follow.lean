import GyreHelped.Engine.Proof.Check.Join
/-! # A circuit's plan along inputs

`Circ.follow` reads the opened lanes of the circuit's rounds from the inputs, while the circuit asks, and gives its result, its
log and the rest of the inputs once it ends. The plan of the circuit runs along the inputs as the continuation runs on the rest.
If the circuit has not ended, the plan is at a round of shows or has stopped. -/
noncomputable section
namespace GyreHelped.Engine
open Common Classical Finset Polynomial Function
set_option linter.constructorNameAsVariable false

variable {κ : ℕ} {S α β : Type}

/-- The circuit followed along inputs. -/
def Circ.follow : Circ κ S α → List (Show S × (Fin κ → Fq)) → List (Input κ) →
    Option (α × List (Show S × (Fin κ → Fq)) × List (Input κ))
  | .ret a, log, V => some (a, log, V)
  | .ask v c, log, .shown o :: V => if o.length = v.length then (c o).follow (log ++ v.zip o) V else none
  | .ask _ _, _, _ => none

theorem follow_ask_nil (v : List (Show S)) (c : List (Fin κ → Fq) → Circ κ S α) (log : List (Show S × (Fin κ → Fq))) :
    (Circ.ask v c).follow log [] = none := rfl
theorem follow_ask_shown (v : List (Show S)) (c : List (Fin κ → Fq) → Circ κ S α) (log : List (Show S × (Fin κ → Fq)))
    (o : List (Fin κ → Fq)) (V : List (Input κ)) : (Circ.ask v c).follow log (.shown o :: V) =
      if o.length = v.length then (c o).follow (log ++ v.zip o) V else none := rfl

theorem run_plan_follow (k : α → List (Show S × (Fin κ → Fq)) → Plan κ S β) :
    ∀ (c : Circ κ S α) (log : List (Show S × (Fin κ → Fq))) (V : List (Input κ)) (a : α) (L) (W : List (Input κ)),
      c.follow log V = some (a, L, W) → (c.plan k log).run V = (k a L).run W
  | .ret a', log, V, a, L, W, h => by
    simp only [Circ.follow, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  | .ask v c, log, [], a, L, W, h => by simp [follow_ask_nil] at h
  | .ask v c, log, e :: V, a, L, W, h => by
    cases e with
    | shown o =>
      rw [follow_ask_shown] at h
      by_cases ho : o.length = v.length
      · rw [if_pos ho] at h
        rw [Plan.run_cons, Circ.plan, Plan.after_show_shown, if_pos ho]
        exact run_plan_follow k (c o) _ V a L W h
      · rw [if_neg ho] at h; simp at h
    | _ => simp [Circ.follow] at h

/-- A plan that is at a round of shows or has stopped. -/
def AtShow (c : Plan κ S β) : Prop := c = .stop ∨ ∃ v k, c = .show v k

theorem run_plan_none (k : α → List (Show S × (Fin κ → Fq)) → Plan κ S β) :
    ∀ (c : Circ κ S α) (log : List (Show S × (Fin κ → Fq))) (V : List (Input κ)),
      c.follow log V = none → AtShow ((c.plan k log).run V)
  | .ret a', log, V, h => by simp [Circ.follow] at h
  | .ask v c, log, [], _ => Or.inr ⟨v, _, rfl⟩
  | .ask v c, log, e :: V, h => by
    rw [Plan.run_cons, Circ.plan]
    cases e with
    | shown o =>
      rw [follow_ask_shown] at h
      rw [Plan.after_show_shown]
      by_cases ho : o.length = v.length
      · rw [if_pos ho] at h ⊢; exact run_plan_none k (c o) _ V h
      · rw [if_neg ho, Plan.run_stop]; exact Or.inl rfl
    | _ => simp only [Plan.after, Plan.run_stop]; exact Or.inl rfl

theorem AtShow.ne_pass {c : Plan κ S β} (h : AtShow c) (a : β) : c ≠ .pass a := by
  rcases h with rfl | ⟨v, k, rfl⟩ <;> intro h <;> cases h
theorem AtShow.budget {c : Plan κ (Fin κ → Fq) β} (h : AtShow c) (n : ℕ) : c.budget n = 0 := by
  rcases h with rfl | ⟨v, k, rfl⟩ <;> rfl

theorem follow_log : ∀ (c : Circ κ S α) (log : List (Show S × (Fin κ → Fq))) (V : List (Input κ)) (a : α) (L) (W : List (Input κ)),
    c.follow log V = some (a, L, W) → ∃ L', L = log ++ L'
  | .ret a', log, V, a, L, W, h => by
    simp only [Circ.follow, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], by rw [← h.2.1, List.append_nil]⟩
  | .ask v c, log, [], a, L, W, h => by simp [follow_ask_nil] at h
  | .ask v c, log, e :: V, a, L, W, h => by
    cases e with
    | shown o =>
      rw [follow_ask_shown] at h
      by_cases ho : o.length = v.length
      · rw [if_pos ho] at h
        obtain ⟨L', rfl⟩ := follow_log (c o) _ V a L W h
        exact ⟨v.zip o ++ L', by simp⟩
      · rw [if_neg ho] at h; simp at h
    | _ => simp [Circ.follow] at h

theorem follow_showCount : ∀ (c : Circ κ S α) (log : List (Show S × (Fin κ → Fq))) (V : List (Input κ)) (a : α) (L)
    (W : List (Input κ)), c.follow log V = some (a, L, W) → showCount V + log.length = showCount W + L.length
  | .ret a', log, V, a, L, W, h => by
    simp only [Circ.follow, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  | .ask v c, log, [], a, L, W, h => by simp [follow_ask_nil] at h
  | .ask v c, log, e :: V, a, L, W, h => by
    cases e with
    | shown o =>
      rw [follow_ask_shown] at h
      by_cases ho : o.length = v.length
      · rw [if_pos ho] at h
        have := follow_showCount (c o) _ V a L W h
        rw [showCount_cons, ← this]
        simp [Input.shows, List.length_zip, ho]
        omega
      · rw [if_neg ho] at h; simp at h
    | _ => simp [Circ.follow] at h

theorem follow_split : ∀ (c : Circ κ S α) (log : List (Show S × (Fin κ → Fq))) (V : List (Input κ)) (a : α) (L)
    (W : List (Input κ)), c.follow log V = some (a, L, W) →
      ∃ os : List (List (Fin κ → Fq)), V = os.map Input.shown ++ W ∧
        ∀ W₀, c.follow log (os.map Input.shown ++ W₀) = some (a, L, W₀)
  | .ret a', log, V, a, L, W, h => by
    simp only [Circ.follow, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨[], rfl, fun W₀ => rfl⟩
  | .ask v c, log, [], a, L, W, h => by simp [follow_ask_nil] at h
  | .ask v c, log, e :: V, a, L, W, h => by
    cases e with
    | shown o =>
      rw [follow_ask_shown] at h
      by_cases ho : o.length = v.length
      · rw [if_pos ho] at h
        obtain ⟨os, rfl, hos⟩ := follow_split (c o) _ V a L W h
        refine ⟨o :: os, rfl, fun W₀ => ?_⟩
        rw [List.map_cons, List.cons_append, follow_ask_shown, if_pos ho]
        exact hos W₀
      · rw [if_neg ho] at h; simp at h
    | _ => simp [Circ.follow] at h

/-- Each input that the circuit reads answers a round of shows whose pairs of show and lanes are in the final log. -/
theorem follow_shows (k : α → List (Show S × (Fin κ → Fq)) → Plan κ S β) (a : α) (L : List (Show S × (Fin κ → Fq))) :
    ∀ (c : Circ κ S α) (log : List (Show S × (Fin κ → Fq))) (os : List (List (Fin κ → Fq))),
      (∀ W₀, c.follow log (os.map Input.shown ++ W₀) = some (a, L, W₀)) →
      ∀ V₁ o, V₁ ++ [.shown o] <+: os.map Input.shown →
        ∃ v k', (c.plan k log).run V₁ = .show v k' ∧ o.length = v.length ∧ ∀ p ∈ v.zip o, p ∈ L
  | .ret a', log, os, h, V₁, o, hp => by
    have := h []
    simp only [Circ.follow, Option.some.injEq, Prod.mk.injEq, List.append_nil] at this
    have hos : os = [] := by
      cases os with
      | nil => rfl
      | cons x os => simp at this
    subst hos
    simp at hp
  | .ask v c, log, [], h, V₁, o, hp => by simp at hp
  | .ask v c, log, o₀ :: os, h, V₁, o, hp => by
    have h0 := h []
    rw [List.map_cons, List.cons_append, follow_ask_shown] at h0
    have ho : o₀.length = v.length := by
      by_contra hne; rw [if_neg hne] at h0; simp at h0
    have hrest : ∀ W₀, (c o₀).follow (log ++ v.zip o₀) (os.map Input.shown ++ W₀) = some (a, L, W₀) := fun W₀ => by
      have := h W₀
      rw [List.map_cons, List.cons_append, follow_ask_shown, if_pos ho] at this
      exact this
    rw [List.map_cons, prefix_cons_iff] at hp
    rcases hp with ⟨rfl, he⟩ | ⟨V₂, rfl, hp⟩
    · have ho' : o = o₀ := by injection he
      subst ho'
      refine ⟨v, _, rfl, ho, fun p hp => ?_⟩
      obtain ⟨L', hL⟩ := follow_log (c o) _ _ a L [] (hrest [])
      rw [hL]; exact List.mem_append_left _ (List.mem_append_right _ hp)
    · obtain ⟨v', k', h1, h2, h3⟩ := follow_shows k a L (c o₀) _ os hrest V₂ o hp
      refine ⟨v', k', ?_, h2, h3⟩
      rw [Plan.run_cons, Circ.plan, Plan.after_show_shown, if_pos ho]
      exact h1

/-- On lanes, a circuit that reads true answers follows its run in the clear. -/
theorem follow_result : ∀ (c : Circ κ (Fin κ → Fq) α) (log : List (Show (Fin κ → Fq) × (Fin κ → Fq))) (V : List (Input κ))
    (a : α) (L) (W : List (Input κ)), c.follow log V = some (a, L, W) → (∀ x ∈ L, x.2 = x.1.value) → a = c.run.2
  | .ret a', log, V, a, L, W, h, _ => by
    simp only [Circ.follow, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | .ask v c, log, [], a, L, W, h, _ => by simp [follow_ask_nil] at h
  | .ask v c, log, e :: V, a, L, W, h, hL => by
    cases e with
    | shown o =>
      rw [follow_ask_shown] at h
      by_cases ho : o.length = v.length
      · rw [if_pos ho] at h
        obtain ⟨L', hL'⟩ := follow_log (c o) _ V a L W h
        have htrue : o = v.map Show.value := by
          refine List.ext_get (by simp [ho]) fun i h1 h2 => ?_
          have hm : (v.get ⟨i, by simpa [ho] using h1⟩, o.get ⟨i, h1⟩) ∈ L := by
            rw [hL']; refine List.mem_append_left _ (List.mem_append_right _ ?_)
            rw [List.mem_iff_get]
            exact ⟨⟨i, by simp [List.length_zip, ho]; omega⟩, by simp [List.get_eq_getElem, List.getElem_zip]⟩
          have := hL _ hm
          simpa [List.get_eq_getElem] using this
        rw [follow_result (c o) _ V a L W h hL, htrue]
        rfl
      · rw [if_neg ho] at h; simp at h
    | _ => simp [Circ.follow] at h
end GyreHelped.Engine
