import Runs.CarryFacts
/-! What is shown before an event depends on the earlier events only. -/
namespace MlDsa.Processor.Ends
open Lang
variable {k : Nat} {t t' : Events}

theorem before_leak {e : Ev} (h : e.isLeak = true) : before k (e :: t) = e :: before k t := by cases k <;> simp [before, h]
theorem before_zero {e : Ev} (h : e.isLeak = false) : before 0 (e :: t) = [] := by simp [before, h]
theorem before_mark {e : Ev} (h : e.isLeak = false) : before (k + 1) (e :: t) = e :: before k t := by simp [before, h]
theorem before_nil : before k [] = [] := by cases k <;> rfl
theorem before_words (ls : List (List Nat)) : before k (ls.map .leak ++ t) = ls.map .leak ++ before k t := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [List.map_cons, List.cons_append, before_leak rfl, ih]; rfl
theorem before_cuts (u : Events) :
    (∀ k, (noLeak u).length ≤ k → before k u = u) ∧ ∀ e t, e.isLeak = false → before (noLeak u).length (u ++ e :: t) = u := by
  induction u with
  | nil => exact ⟨fun _ _ => before_nil, fun _ _ => before_zero⟩
  | cons x u ih =>
    cases z : x.isLeak
    · rw [show noLeak (x :: u) = x :: noLeak u by simp [noLeak, z]]
      exact ⟨fun | k + 1, h => by rw [before_mark z, ih.1 k (Nat.le_of_succ_le_succ h)],
        fun e t h => by rw [List.length_cons, List.cons_append, before_mark z, ih.2 e t h]⟩
    · rw [show noLeak (x :: u) = noLeak u by simp [noLeak, z]]
      exact ⟨fun k h => by rw [before_leak z, ih.1 k h], fun e t h => by rw [List.cons_append, before_leak z, ih.2 e t h]⟩
/-- Either both lists begin alike, or k = 0 and neither begins with leakage. -/
theorem before_cases (h : before k t = before k t') : (t = [] ∧ t' = []) ∨
    (∃ e r r' j, t = e :: r ∧ t' = e :: r' ∧ before j r = before j r' ∧ ∀ v, before k (e :: v) = e :: before j v) ∨
    k = 0 ∧ (∀ e ∈ t.head?, e.isLeak = false) ∧ ∀ e ∈ t'.head?, e.isLeak = false := by
  match k, t, t' with
  | _, [], [] => exact .inl ⟨rfl, rfl⟩
  | 0, [], e :: _ => cases z : e.isLeak <;> simp_all [before]
  | 0, e :: _, [] => cases z : e.isLeak <;> simp_all [before]
  | _ + 1, [], _ :: _ | _ + 1, _ :: _, [] => cases h
  | 0, e :: r, e' :: r' =>
    cases z : e.isLeak <;> cases z' : e'.isLeak <;> simp only [before, z, z', if_true, Bool.false_eq_true, if_false] at h
    · simp [z, z']
    · cases h
    · cases h
    · obtain ⟨rfl, y⟩ := List.cons.inj h
      exact .inr (.inl ⟨_, _, _, 0, rfl, rfl, y, fun _ => before_leak z⟩)
  | k + 1, e :: r, e' :: r' =>
    obtain ⟨rfl, y⟩ := List.cons.inj h
    exact .inr (.inl ⟨_, _, _, _, rfl, rfl, y, fun _ => rfl⟩)
theorem before_feed (T : Tr) (h : before k t = before k t') : before k (T.feed t).1 = before k (T.feed t').1 := by
  induction T generalizing k t t' with
  | done => rw [feed_done, feed_done]
  | put l g ih => rw [feed_put, feed_put, before_leak rfl, before_leak rfl, ih h]
  | get g ih =>
    rcases before_cases h with ⟨rfl, rfl⟩ | ⟨e, r, r', j, rfl, rfl, a, b⟩ | ⟨rfl, a, b⟩
    · rfl
    · rcases leak_or e with ⟨l, rfl⟩ | n
      · rw [before_leak rfl, before_leak rfl] at h
        exact ih _ (List.cons.inj h).2
      · rw [feed_mark _ n, feed_mark _ n, b, b, ih _ a]
    · have z : ∀ v : Events, (∀ e ∈ v.head?, e.isLeak = false) → before 0 ((Tr.get g).feed v).1 = [] := fun v h => by
        cases v with
        | nil => rfl
        | cons e v => have := h e rfl; rw [feed_mark _ fun l n => by subst n; cases this]; exact before_zero this
      rw [z t a, z t' b]
theorem before_sim (O : Oracle) (S : Lang.Sim) (h : t.take k = t'.take k) (a : ∀ e ∈ t, e.isLeak = false) (a' : ∀ e ∈ t', e.isLeak = false) :
    before k (S.feedO O t).1 = before k (S.feedO O t').1 := by
  induction S generalizing k t t' with
  | done => rw [feedO_done, feedO_done]
  | ask q g ih => rw [feedO_ask, feedO_ask]; exact ih _ h a a'
  | leak e g ih =>
    have z : e.ev.isLeak = true := by cases e <;> rfl
    rw [feedO_leak, feedO_leak, before_leak z, before_leak z, ih h a a']
  | mark g ih =>
    match k, t, t' with
    | _, [], [] => rfl
    | 0, [], e :: _ => exact (before_zero (a' e List.mem_cons_self)).symm
    | 0, e :: _, [] => exact before_zero (a e List.mem_cons_self)
    | 0, e :: _, e' :: _ => exact (before_zero (a e List.mem_cons_self)).trans (before_zero (a' e' List.mem_cons_self)).symm
    | _ + 1, [], _ :: _ | _ + 1, _ :: _, [] => cases h
    | k + 1, e :: r, e' :: r' =>
      obtain ⟨rfl, y⟩ := List.cons.inj h
      have z := a e List.mem_cons_self
      rw [feedO_mark_cons, feedO_mark_cons, before_mark z, before_mark z,
        ih e y (fun x m => a x (List.mem_cons_of_mem _ m)) fun x m => a' x (List.mem_cons_of_mem _ m)]
theorem before_replace (G) (t : Events) : ∀ k, before k (replace G t) = replace G (before k t) := by
  fun_induction replace G t with
  | case1 l d p n t ih => intro k; rw [before_words, ih, before_leak rfl, before_leak rfl, replace]
  | case2 e t hn ih =>
    have go : ∀ j, replace G (e :: before j t) = e :: replace G (before j t) := fun j => by
      rw [replace]
      intro l d p n u e1 e2
      match t, j with
      | [], _ => rw [before_nil] at e2; cases e2
      | y :: t, 0 =>
        rw [before] at e2
        split at e2 <;> cases e2
        exact hn l d p n t e1 rfl
      | y :: t, j + 1 => cases e2; exact hn l d p n t e1 rfl
    intro k
    cases z : e.isLeak
    · cases k
      · rw [before_zero z, before_zero z]; rfl
      · rw [before_mark z, before_mark z, ih, go]
    · rw [before_leak z, before_leak z, ih, go]
  | case3 => intro k; rw [before_nil]; rfl
end MlDsa.Processor.Ends
