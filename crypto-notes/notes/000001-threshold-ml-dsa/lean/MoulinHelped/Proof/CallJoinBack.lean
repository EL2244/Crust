import MoulinHelped.Proof.CallSteps
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
open scoped ENNReal
variable {G : Setup} {g : Oracles} {s s' : State G} {z : MoulinHelped.St (later G g)}

theorem owns_refl (a : OnlineRun G) : Owns a a := ⟨rfl, fun _ _ => rfl⟩
theorem owns_trans {a b c : OnlineRun G} (h : Owns c b) (h' : Owns b a) : Owns c a :=
  ⟨h.1.trans h'.1, fun x hx => (h.2 x hx).trans (h'.2 x hx)⟩
def Back (s s' : State G) : Prop :=
  ∀ a' ∈ s'.runs, ∃ a ∈ s.runs, a'.party = a.party ∧ a'.transcript.task = a.transcript.task ∧ a.transcript.past <:+ a'.transcript.past ∧ Owns a' a
theorem Back.refl (s : State G) : Back s s := fun a m => ⟨a, m, rfl, rfl, List.suffix_refl _, owns_refl a⟩
theorem Back.trans {s'' : State G} (h : Back s s') (h' : Back s' s'') : Back s s'' := fun c m => by
  obtain ⟨b, mb, b1, b2, b3, b4⟩ := h' c m; obtain ⟨a, ma, a1, a2, a3, a4⟩ := h b mb
  exact ⟨a, ma, b1.trans a1, b2.trans a2, a3.trans b3, owns_trans b4 a4⟩
theorem Back.runs {s₁ s₁' : State G} (h : Back s s') (e : s₁.runs = s.runs) (e' : s₁'.runs = s'.runs) : Back s₁ s₁' := fun a m => by
  rw [e'] at m; rw [e]; exact h a m
theorem back_set {c : ℕ} {a b : OnlineRun G} (ha : s.runs[c]? = some a) (e : s'.runs = s.runs.set c b) (h1 : b.party = a.party)
    (h2 : b.transcript.task = a.transcript.task) (h3 : a.transcript.past <:+ b.transcript.past) (h4 : Owns b a) : Back s s' := fun x m => by
  rcases List.mem_or_eq_of_mem_set (e ▸ m) with m | rfl
  exacts [Back.refl s x m, ⟨a, List.mem_of_getElem? ha, h1, h2, h3, h4⟩]
theorem back_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) : Back s (eval g (State.settle realHooks c p s)).2 := by
  induction p generalizing s with
  | done b =>
    rcases e : s.runs[c]? with _ | a
    · intro x m
      have : x ∈ s.runs.modify c (·.ready b) := m
      rw [List.modify_eq_self (List.getElem?_eq_none_iff.1 e)] at this
      exact Back.refl s x this
    · refine back_set (b := a.ready b) e (by
        show s.runs.modify c _ = _
        rw [List.modify_eq_set_getElem?, e]; rfl) rfl rfl (List.suffix_refl _) ⟨rfl, fun x hx => ?_⟩
      cases b
      · rfl
      · exact Function.update_of_ne hx _ _
  | fail => exact .refl _
  | send f k =>
    rw [State.settle]
    rcases e : s.runs[c]? with _ | a
    · exact .refl _
    · simp only [Option.elim, realHooks, pure_bind, e, Option.getD_some]
      exact back_set e rfl rfl rfl (List.suffix_refl _) (owns_refl a)
  | ask x k ih =>
    rw [State.settle]
    cases s.runs[c]? with
    | none => exact .refl _
    | some a =>
      simp only [Option.elim, realHooks, id, eval_bind, eval_serve]
      exact fun b m => (served_spec (s := s) a x (x.at g)).1 ▸ ih (x.at g) (s.served a x (x.at g)) b m
theorem back_plain (x : OnlineMove G) (hx : x.Plain) (s : State G) : Back s (eval g (State.answer realHooks x s)).2 := by
  cases x with
  | ora z => exact .refl _
  | look => exact .refl _
  | fastSign => exact hx.elim
  | fastNext => exact hx.elim
  | peek c r =>
    have m : eval g (State.answer realHooks (.peek c r) s) ∈ (fixed g (State.answer realHooks (.peek c r) s)).support := by
      rw [fixed_eval g (noDraw_answer _ s hx)]; exact (PMF.mem_support_pure_iff _ _).2 rfl
    generalize eval g (State.answer realHooks (.peek c r) s) = u at m
    simp only [State.answer] at m
    split at m
    · rw [fixed_map, PMF.mem_support_map_iff] at m; obtain ⟨_, -, rfl⟩ := m; exact .refl _
    · rw [fixed_pure, PMF.mem_support_pure_iff] at m; subst m; exact .refl _
  | next c r p =>
    rw [answer_next]
    split
    · exact .refl _
    · rename_i a ha
      have put : Back s (s.put c (a.took r)) := back_set ha rfl rfl rfl (List.suffix_cons _ _) (owns_refl a)
      split
      exacts [.refl _, put, put.trans (back_settle _ _ _)]
  | sign c ts msg =>
    rw [answer_wave]
    split
    · exact .refl _
    · rename_i a ha
      split
      · split_ifs
        · refine Back.trans (fun b m => ?_) (back_settle _ _ _)
          rcases List.mem_append.1 m with m | m
          · exact back_set (s' := s.put c (a.left _ ts)) ha rfl rfl rfl (List.suffix_refl _) (owns_refl a) b m
          · exact ⟨a, List.mem_of_getElem? ha, by rw [List.mem_singleton.1 m]; exact ⟨rfl, rfl, List.suffix_cons _ _, owns_refl a⟩⟩
        · exact .refl _
      · exact .refl _
theorem padded_runs (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) :
    ∀ r ∈ (fixed g (State.padded a f x s)).support, r.2.runs = s.runs := by
  intro r hr
  unfold State.padded at hr
  split_ifs at hr
  · rw [fixed_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨v, -, hr⟩ := hr
    rw [fixed_pure, PMF.mem_support_pure_iff] at hr
    subst hr; rfl
  · rw [fixed_pure, PMF.mem_support_pure_iff] at hr
    subst hr; rfl
theorem back_brief (c : ℕ) (x : Vals) (p : PostCommit G Unit) (s : State G) :
    ∀ u ∈ (fixed g (State.fastSettle realHooks c x p s)).support, Back s u.2 := by
  induction p generalizing s with
  | ask z k ih =>
    intro u hu
    rw [State.fastSettle] at hu
    rcases e : s.runs[c]? with _ | a <;> simp only [e, Option.elim] at hu
    · rw [fixed_pure, PMF.mem_support_pure_iff] at hu; subst hu; exact .refl _
    · simp only [realHooks, id] at hu
      rw [fixed_bind, fixed_eval g (noDraw_serve' a z), PMF.pure_bind, eval_serve] at hu
      exact (ih _ _ u hu).runs (served_spec a z _).1.symm rfl
  | send f k =>
    intro u hu
    rw [State.fastSettle] at hu
    rcases e : s.runs[c]? with _ | a <;> simp only [e, Option.elim] at hu
    · rw [fixed_pure, PMF.mem_support_pure_iff] at hu; subst hu; exact .refl _
    · simp only [realHooks] at hu
      rw [fixed_map, PMF.mem_support_map_iff] at hu
      obtain ⟨r, hr, rfl⟩ := hu
      exact back_set (b := { a with log := (f, { sum := r.1 }) :: a.log }) e (by first | rfl | rw [padded_runs a f x s r hr])
        rfl rfl (List.suffix_refl _) ⟨rfl, fun _ _ => rfl⟩
  | done b =>
    intro u hu
    rw [show State.fastSettle realHooks c x (PartySteps.done b) s = pure (.quiet, s) from rfl, fixed_pure, PMF.mem_support_pure_iff] at hu
    subst hu; exact .refl _
  | fail =>
    intro u hu
    rw [show State.fastSettle realHooks c x PartySteps.fail s = pure (.quiet, s) from rfl, fixed_pure, PMF.mem_support_pure_iff] at hu
    subst hu; exact .refl _
theorem back_answer (x : OnlineMove G) (s : State G) : ∀ u ∈ (fixed g (State.answer realHooks x s)).support, Back s u.2 := by
  intro u hu
  cases x with
  | fastSign c ts msg v =>
    rw [answer_brief] at hu
    split at hu
    · rw [fixed_pure, PMF.mem_support_pure_iff] at hu; subst hu; exact .refl _
    rename_i a ha
    split at hu
    · split_ifs at hu
      · refine Back.trans (fun b m => ?_) (back_brief _ _ _ _ u hu)
        rcases List.mem_append.1 m with m | m
        · exact back_set (s' := s.put c (a.left _ ts)) ha rfl rfl rfl (List.suffix_refl _) (owns_refl a) b m
        · exact ⟨a, List.mem_of_getElem? ha, by rw [List.mem_singleton.1 m]; exact ⟨rfl, rfl, List.suffix_cons _ _, owns_refl a⟩⟩
      · rw [fixed_pure, PMF.mem_support_pure_iff] at hu; subst hu; exact .refl _
    · rw [fixed_pure, PMF.mem_support_pure_iff] at hu; subst hu; exact .refl _
  | fastNext c r v =>
    rw [answer_onward] at hu
    split at hu
    · rename_i a k ha _
      exact Back.trans (back_set (s' := s.onward c a r) ha rfl rfl rfl (List.suffix_cons _ _) (owns_refl a)) (back_brief _ _ _ _ u hu)
    · rw [fixed_pure, PMF.mem_support_pure_iff] at hu; subst hu; exact .refl _
  | _ =>
    rw [fixed_eval g (noDraw_answer ..), PMF.mem_support_pure_iff] at hu
    subst hu
    exact back_plain _ (by trivial) s
end MoulinHelped.ByteBlame.Road
