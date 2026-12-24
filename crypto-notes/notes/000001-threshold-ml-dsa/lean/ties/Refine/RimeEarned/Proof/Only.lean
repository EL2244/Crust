import Refine.RimeEarned.Statement.Values
import Rust.Std.Spec
/-! # Where a call returns -/
namespace Refine.RimeEarned
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust
/-- Where the call returns, its result has the property. -/
def Only {α : Type} (m : Result α) (P : α → Prop) : Prop := ∀ a, m = ok a → P a
theorem Only.ok {α : Type} {P : α → Prop} {a : α} (h : P a) : Only (ok a) P := fun _ e => Result.ok_injective e ▸ h
theorem Only.of {α β : Type} {m : Result α} {f : α → Result β} {Q : α → Prop} {P : β → Prop} (hm : Only m Q)
    (h : ∀ a, Q a → Only (f a) P) : Only (m >>= f) P := fun b e => by
  induction m using Result.cases with
  | ret a => exact h a (hm a rfl) b (by rwa [bind_tc_ok] at e)
  | vis i k => rw [bind_tc_vis] at e; exact absurd e (by simp)
  | div => rw [bind_tc_div] at e; exact absurd e (by simp)
theorem Only.bind {α β : Type} {m : Result α} {f : α → Result β} {P : β → Prop} (h : ∀ a, Only (f a) P) : Only (m >>= f) P :=
  Only.of (Q := fun _ => True) (fun _ _ => trivial) fun a _ => h a
theorem Only.spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) : Only m P := fun a e => by rw [e] at h; exact (spec_ok _).1 h
theorem Only.mono {α : Type} {m : Result α} {P Q : α → Prop} (h : Only m P) (g : ∀ a, P a → Q a) : Only m Q := fun a e => g a (h a e)
theorem Only.both {α : Type} {m : Result α} {P Q : α → Prop} (h : m ⦃ P ⦄) (g : Only m Q) : m ⦃ a => P a ∧ Q a ⦄ := by
  obtain ⟨a, e, p⟩ := spec_imp_exists h
  rw [e]; exact (spec_ok _).2 ⟨p, g a e⟩
theorem loop_turn {σ β : Type} (body : σ → Result (ControlFlow σ β)) (s : σ) :
    loop body s = body s >>= fun r => match r with | .cont s' => loop body s' | .done y => ok y := by
  refine (loop.eq_def body s).trans ?_
  show Std.bind _ _ = Std.bind _ _
  congr 1
theorem Only.index_loop {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : ℕ → σ → Prop) (R : β → Prop)
    (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < b.val → nextOf it = Result.ok (some i, it') → I i.val s →
      Only (body (it, s)) fun r => ∃ s', r = .cont (it', s') ∧ I (i.val + 1) s')
    (hd : ∀ it it' s, nextOf it = Result.ok (none, it') → I b.val s → Only (body (it, s)) fun r => ∃ y, r = .done y ∧ R y) :
    Only (loop body (⟨a, b⟩, s)) R := by
  suffices h : ∀ n (it : Span) s, b.val - it.start.val = n → it.end = b → it.start.val ≤ b.val → I it.start.val s →
      Only (loop body (it, s)) R from h _ _ _ rfl rfl hab h0
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro it s en h1 h3 h4
    rw [loop_turn]
    obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
    rw [h1] at e1 e2
    split at e1 <;> obtain ⟨rfl, e1⟩ := e1
    · refine .of (hs _ it it' s ‹_› e h4) ?_
      rintro _ ⟨s', rfl, g⟩
      exact ih _ (by omega) it' s' rfl e2 (by omega) (by rw [e1]; exact g)
    · refine .of (hd it it' s e (by rwa [show b.val = it.start.val by omega])) ?_
      rintro _ ⟨y, rfl, g⟩
      exact .ok g
end Refine.RimeEarned
