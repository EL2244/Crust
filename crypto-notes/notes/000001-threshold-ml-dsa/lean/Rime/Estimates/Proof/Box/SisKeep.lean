import Common.Hops.Proof.Eval
import Rime.Estimates.Proof.Box.Base
import Rime.Estimates.Proof.Box.OneJoinBase
open Common.Hop
noncomputable section
namespace Rime.Estimates.Rest.Core
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {β : Type}
theorem leaves_any' {Q α : Type} {R : Q → Type} {E : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves E (f a)) :
    Leaves E (p >>= f) := leaves_bind (leaves_true p) fun a _ => h a
theorem leaves_weaken {Q : Type} {R : Q → Type} {E E' : β → Prop} {p : Prog Q R β} (h : Leaves E p) (i : ∀ a, E a → E' a) :
    Leaves E' p := by
  induction p with
  | ret a => exact i a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem support_fixed {Q : Type} {R : Q → Type} {E : β → Prop} (g : (x : Q) → R x) {p : Prog Q R β} (h : Leaves E p) :
    ∀ a ∈ (fixed g p).support, E a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask x k ih => exact ih _ (h _)
def Gives (c : Cover) (ok : Bool) (o : Option Kept) : Prop :=
  ∀ k ∈ o, ∀ x, k.set x ≠ none → c x ≠ none ∨ ok ∧ x.length = 832 ∧ ∃ p ∈ k.pick, p.point = x
theorem values_gives (g y J) (c : Cover) : Leaves (fun r => ∀ x, r.2 x ≠ none → c x ≠ none) (values g .called y J c) :=
  leaves_map _ fun o x h => by
    dsimp only [Cover.put] at h; split_ifs at h
    · exact (h rfl).elim
    · exact h
theorem again_gives (F A g star key a n) (c : Cover) : Leaves (Gives c true) (again F A g star key a .called n c) := by
  induction n generalizing c with
  | zero => exact fun k h => by cases h
  | succ n ih =>
    refine leaves_any' _ fun J => leaves_any' _ fun o => leaves_any' _ fun Z => leaves_bind (values_gives _ _ _ _) fun r hr =>
      leaves_any' _ fun cs => ?_
    generalize choose F.hidden key _ cs = ch
    generalize a.cells F A _ = C
    split_ifs
    · intro k hk x hx
      cases hk
      by_cases e : points a.mu C J.1 = x
      · exact .inr ⟨rfl, e ▸ length_points .., _, rfl, e⟩
      · dsimp only at hx
        rw [put_off fun j hj => by rcases hj with h | h; (· cases h); exact h ▸ e] at hx
        exact .inl (hr x hx)
    · exact leaves_weaken (ih r.2) fun k h k' hk x hx => (h k' hk x hx).imp_left (hr x)
theorem attempt_gives (F A g star key a ok) (c : Cover) : Leaves (Gives c ok) (attempt F A g star key a (.loop .called) ok c) := by
  refine leaves_any' _ fun w => leaves_bind (values_gives _ _ _ _) fun r hr => leaves_any' _ fun cs => ?_
  generalize Option.map _ (choose F.hidden key _ cs) = p
  have here (p Z) : Gives c ok (some ⟨w, r.1, p, Z, r.2.put (points a.mu (a.cells F A w)) (some <| r.1 ·) fun _ => Write.called = .kept⟩) := by
    intro k hk x hx; cases hk
    dsimp only at hx
    rw [put_none r.2 _ _ fun _ h => by cases h] at hx
    exact .inl (hr x hx)
  cases p <;> cases ok
  · exact here _ _
  · exact here _ _
  · exact here _ _
  · exact leaves_weaken (again_gives F A g star key a F.tries r.2) fun k h k' hk x hx => (h k' hk x hx).imp_left (hr x)
structure Solving (A : Mat) (t : Vec 6 Fq) (s : State) : Prop where
  g : s.g = none
  A : s.A = A
  set : ∀ x, s.set x ≠ none → x.length = 832 ∧ ∃ b ∈ s.atts, b.coins.all id ∧ ∃ p ∈ b.pick, p.point = x
  star : s.dealt = none → s.star = (t - ·)
  key : ∀ d ∈ s.dealt, d.2 = t
theorem answer_solving (F A t) (x : Call F.t) (s : State) (h : Solving A t s) :
    Leaves (fun r => Solving A t r.2) (answer F (.loop .called) x s) := by
  cases x with
  | f y => exact leaves_map _ fun _ => h
  | deal rest =>
    simp only [answer]; split_ifs with e
    · exact ⟨h.g, h.A, h.set, fun e => (by cases e), fun d hd => by cases hd; simp [h.star e]⟩
    · exact h
  | draw a =>
    simp only [answer]
    split
    · split_ifs
      · refine leaves_any' _ fun cs => leaves_bind (attempt_gives F _ _ _ _ a _ s.set) fun k hk => ?_
        cases k with
        | none => exact ⟨h.g, h.A, h.set, h.star, h.key⟩
        | some k =>
          refine ⟨h.g, h.A, fun x hx => (hk k rfl x hx).elim (fun o => ?_) fun ⟨o, l, p⟩ => ⟨l, _, List.mem_append_right _ (List.mem_singleton_self _), o, p⟩, h.star, h.key⟩
          obtain ⟨l, b, hb, r⟩ := h.set x o
          exact ⟨l, b, List.mem_append_left _ hb, r⟩
      · exact h
    · exact h
  | peek n i =>
    simp only [answer]
    split
    · rename_i b hb
      split_ifs
      all_goals first | exact h | skip
      all_goals
        refine ⟨h.g, h.A, fun x hx => ?_, h.star, h.key⟩
        obtain ⟨l, b', hb', r⟩ := h.set x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb'
        obtain ⟨hn, e⟩ := List.getElem?_eq_some_iff.1 hb
        by_cases c : j = n
        · subst c; exact ⟨l, _, List.mem_set hn _, e ▸ r⟩
        · exact ⟨l, _, List.mem_of_getElem (l := s.atts.set n _) (i := j) (h := by simpa using hj) (List.getElem_set_ne (Ne.symm c) _), r⟩
    · exact h
end Rime.Estimates.Rest.Core
