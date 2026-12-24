import Sylvanite.Spec.Traced.Says.Forms
import Sylvanite.Spec.Lemmas.Traced.DeclRules
import Sylvanite.TCB.Model.Public
/-! Rules for what a trace declassifies; the tactic `read_marks` applies them. -/
open Aeneas Aeneas.Std Result

namespace Sylvanite.Leak
variable {α β ε : Type}

theorem pubs_map (w : Pubs) : pubs (w.map .pub) = w := by
  induction w <;> simp_all [pubs]
theorem pubs_flatMap (l : List α) (f : α → Trace) : pubs (l.flatMap f) = l.flatMap (pubs ∘ f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
theorem each_iter {body : α → Result (ControlFlow α β)} {w x xs y} (h : Iter body x xs y) :
    each body w x = xs.flatMap w := by
  rw [each, h.tr, pubs_flatMap]; congr 1; funext s; exact pubs_map _

theorem loop_nil {body : α → Result (ControlFlow α β)} {x} (h : ∀ xs y, ¬ Iter body x xs y) (bt : α → Trace) :
    Tr.loop body bt x = [] := by
  unfold Tr.loop Tr.after; split
  · rename_i t ht
    obtain ⟨xs, hx⟩ := Iter.of_ok (Result.match.isOk.1 ht)
    suffices ∀ s : α × Trace, ∀ xs t, Iter _ s xs t → ∃ ys y, Iter body s.1 ys y by
      obtain ⟨_, _, i⟩ := this _ _ _ hx; exact (h _ _ i).elim
    intro s xs t hx
    induction hx with
    | done e =>
      obtain ⟨r, hr, e⟩ := bind_eq_ok e
      cases r <;> cases Result.ok_injective e
      exact ⟨_, _, .done hr⟩
    | cont e _ ih =>
      obtain ⟨r, hr, e⟩ := bind_eq_ok e
      cases r <;> cases Result.ok_injective e
      obtain ⟨_, _, i⟩ := ih
      exact ⟨_, _, .cont hr i⟩
  · rfl

namespace Mark
variable {t s : Trace} {v : Pubs} {n : ℕ}
theorem loop (body : α → Result (ControlFlow α β)) {bt : α → Trace} {w : α → Pubs} (x : α)
    (h : ∀ a, pubs (bt a) = w a) : pubs (Tr.loop body bt x) = each body w x := by
  by_cases c : ∃ xs y, Iter body x xs y
  · obtain ⟨xs, y, i⟩ := c
    rw [each_iter i, i.tr, pubs_flatMap]; congr 1; funext a; exact h a
  · push Not at c
    rw [each, loop_nil c, loop_nil c]
theorem pre (hp : Good true n s) (h : pubs t = v) : pubs (Tr.pre s t) = v := by simp [Tr.pre, hp.quiet, h]
theorem arm (i : ℕ) (h : pubs t = v) : pubs (Tr.arm i t) = v := h
theorem call (h : pubs t = v) : pubs (Tr.call t) = v := by rw [← h]; simp [Tr.call, pubs]
theorem ite (c : Prop) [Decidable c] {v'} (h : pubs t = v) (h' : pubs s = v') :
    pubs (ite c t s) = ite c v v' := by split <;> assumption
theorem seq (m : Result α) {u : α → Trace} {w : α → Pubs} (h : pubs t = v) (h' : ∀ a, pubs (u a) = w a) :
    pubs (Tr.seq t m u) = v ++ given m w := by
  simp only [Tr.seq, pubs_append, h, Tr.after, given]; split <;> simp_all [pubs]
theorem seqQ (m : Result α) {u : α → Trace} (h : pubs t = v) (h' : ∀ a, Good true n (u a)) :
    pubs (Tr.seq t m u) = v := by simp [Tr.seq, h, (Good.after m h').quiet]
theorem seqOk {m : Result α} (a : α) (e : m = ok a) {u : α → Trace} {w} (h : pubs t = v) (h' : pubs (u a) = w) :
    pubs (Tr.seq t m u) = v ++ w := by simp [Tr.seq, h, e, Tr.after_ok, h']
theorem seqTry (r : core.result.Result α ε) {u} {w : α → Pubs} {w' : ε → Pubs} (h : pubs t = v)
    (h1 : ∀ a, pubs (u (.Continue a)) = w a) (h2 : ∀ e, pubs (u (.Break (.Err e))) = w' e) :
    pubs (Tr.seq t (core.result.Result.Insts.CoreOpsTry.branch r) u) = v ++ either r w w' := by
  cases r
  · exact seqOk _ rfl h (h1 _)
  · exact seqOk _ rfl h (h2 _)
theorem iteN (c : Prop) [Decidable c] (h : pubs t = []) (h' : pubs s = []) : pubs (_root_.ite c t s) = [] := by
  split <;> assumption
theorem seqN (m : Result α) {u : α → Trace} (h : pubs t = v) (h' : ∀ a, pubs (u a) = []) : pubs (Tr.seq t m u) = v := by
  rw [seq m h h', given]; split <;> simp
theorem loopN (body : α → Result (ControlFlow α β)) {bt : α → Trace} (x : α) (h : ∀ a, pubs (bt a) = []) :
    pubs (Tr.loop body bt x) = [] := by
  by_cases c : ∃ xs y, Iter body x xs y
  · obtain ⟨xs, y, i⟩ := c
    rw [i.tr, pubs_flatMap]; simp [h]
  · push Not at c
    rw [loop_nil c]; rfl
theorem tryN (r : core.result.Result α ε) (h : pubs t = v ++ either r (fun _ => []) fun _ => []) : pubs t = v := by
  cases r <;> simpa [either] using h
theorem last {w} (h : pubs t = w ++ []) : pubs t = w := h.trans (List.append_nil w)
end Mark
end Sylvanite.Leak
