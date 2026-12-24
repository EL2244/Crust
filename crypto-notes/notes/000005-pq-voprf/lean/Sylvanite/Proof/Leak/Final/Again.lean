import Sylvanite.Proof.Leak.Final.Matches
import Sylvanite.Proof.Leak.TwinLogic
/-! Calls that return what other calls return, with the same traces, match the same specification. -/
open Aeneas Aeneas.Std

namespace Sylvanite.Impl.Code
open Final Bridge Leak

/-- Other code for the calls that hash. -/
structure Calls.Again (c : Calls) where
  derive : Str → Str → Result (core.result.Result Bytes c.Err)
  generate : Str → Result (core.result.Result (c.SK × Bytes) c.Err)
  (blindEval evaluate : c.SK → Str → Str → Result (core.result.Result Bytes c.Err))
  verify : c.SK → Str → Str → Str → Result Bool
  upkeep : c.SK → Result (core.result.Result Bytes c.Err)
  validate : Str → Option Str → Result (core.result.Result c.CK c.Err)
  shorten : Str → Result (core.result.Result Bytes c.Err)
  stored : Str → Str → Result (core.result.Result c.CK c.Err)
  blind : c.CK → Str → Strs → Str → Result (core.result.Result (Bytes × c.St) c.Err)
  finalize : c.St → Str → Result (core.result.Result (List Bytes) c.Err × c.St)

@[reducible] def Calls.again (c : Calls) (a : c.Again) : Calls := { a, c with }

abbrev Same {α : Type} (m : Result α) (t : Trace) (m' : Result α) (t' : Trace) :=
  Tw (fun _ => true) (fun _ => True) Eq m t m' t'

theorem Same.of {α} {m m' : Result α} {t t' a} (h : Same m t m' t') (e : m' = .ok a) : m = .ok a ∧ t = t' := by
  obtain ⟨_, e₁, rfl, e'⟩ := h a e fun _ _ => trivial
  exact ⟨e₁, by simpa using e'⟩

theorem Same.gives {α β ε} {rel : α → β → Prop} {m m' : Result (core.result.Result α ε)} {t t' o}
    (h : Same m t m' t') (g : Gives rel m' o) : m = m' ∧ t = t' := by
  rcases g with ⟨_, e, -⟩ | ⟨_, _, e, -⟩ <;> exact (h.of e).imp_left (·.trans e.symm)

theorem Same.keeps {α β ε} {rel : α → β → Prop} {m m' : Result (core.result.Result α ε)} {t t' o}
    (h : Same m t m' t') (g : Gives rel m' o) : Gives rel m o := (h.gives g).1 ▸ g

structure Follows {c : Calls} (a : c.Again) (t : Traces (c.again a)) (t' : Traces c) : Prop where
  derive : a.derive = c.derive
  shorten : ∀ x, Same (a.shorten x) [] (c.shorten x) []
  generate : ∀ s, Same (a.generate s) (t.generate s) (c.generate s) (t'.generate s)
  blindEval : ∀ k x y, Same (a.blindEval k x y) (t.blindEval k x y) (c.blindEval k x y) (t'.blindEval k x y)
  evaluate : ∀ k x y, Same (a.evaluate k x y) (t.evaluate k x y) (c.evaluate k x y) (t'.evaluate k x y)
  verify : ∀ k x y z, Same (a.verify k x y z) (t.verify k x y z) (c.verify k x y z) (t'.verify k x y z)
  upkeep : ∀ k, Same (a.upkeep k) (t.upkeep k) (c.upkeep k) (t'.upkeep k)
  validate : ∀ x r, Same (a.validate x r) (t.validate x r) (c.validate x r) (t'.validate x r)
  stored : ∀ x r, Same (a.stored x r) (t.stored x r) (c.stored x r) (t'.stored x r)
  blind : ∀ k x y r, Same (a.blind k x y r) (t.blind k x y r) (c.blind k x y r) (t'.blind k x y r)
  finalize : ∀ s r, Same (a.finalize s r) (t.finalize s r) (c.finalize s r) (t'.finalize s r)

variable {L : Type} {c : Calls} {a : c.Again} {t t'} {S : Scheme Bytes (RB Bytes Block) L} {E H body}

def Calls.Matches.again (m : c.Matches t' S E H body) (f : Follows a t t') : (c.again a).Matches t S E H body :=
  { m with
    derive := by have := m.derive; simp only [Calls.scheme, ← f.derive] at this; exact this
    shorten pk r k e := by
      obtain ⟨_, _, -, g, -⟩ := m.validate pk r
      obtain ⟨o, v, g⟩ := m.shorten pk r k (((f.validate pk r).gives g).1 ▸ e)
      exact ⟨o, v, (f.shorten pk).keeps g⟩
    generate s h := by
      obtain ⟨l, o, v, g, e⟩ := m.generate s h
      exact ⟨l, o, v, (f.generate s).keeps g, ((f.generate s).gives g).2.symm ▸ e⟩
    blindEval k b x r h := by
      obtain ⟨l, o, v, g, e⟩ := m.blindEval k b x r h
      exact ⟨l, o, v, (f.blindEval k x r).keeps g, ((f.blindEval k x r).gives g).2.symm ▸ e⟩
    evaluate k b x r h := by
      obtain ⟨l, o, v, g, e⟩ := m.evaluate k b x r h
      exact ⟨l, o, v, (f.evaluate k x r).keeps g, ((f.evaluate k x r).gives g).2.symm ▸ e⟩
    verify k b x y z h := by
      obtain ⟨l, o, v, g, e⟩ := m.verify k b x y z h
      have := (f.verify k x y z).of g
      exact ⟨l, o, v, this.1, this.2.symm ▸ e⟩
    upkeep k b h := by
      obtain ⟨l, o, v, g, e⟩ := m.upkeep k b h
      have := (f.upkeep k).of g
      exact ⟨l, o, v, this.1, this.2.symm ▸ e⟩
    validate x r := by
      obtain ⟨l, o, v, g, e⟩ := m.validate x r
      exact ⟨l, o, v, (f.validate x r).keeps g, ((f.validate x r).gives g).2.symm ▸ e⟩
    stored x r := by
      obtain ⟨l, o, v, g, e⟩ := m.stored x r
      exact ⟨l, o, v, (f.stored x r).keeps g, ((f.stored x r).gives g).2.symm ▸ e⟩
    blind k b x xs r h h' := by
      obtain ⟨g, e⟩ := m.blind k b x xs r h h'
      have := (f.blind k x xs r).gives g
      dsimp only; rw [this.1, this.2]; exact ⟨g, e⟩
    finalize k b r h := by
      obtain ⟨l, o, x, a', b', v, g, g', s, e⟩ := m.finalize k b r h
      have := (f.finalize k r).of g
      exact ⟨l, o, x, a', b', v, this.1, g', s, this.2.symm ▸ e⟩ }

end Sylvanite.Impl.Code
