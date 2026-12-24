import Gyre.Async.Proof.Model.BasicGroup
import Gyre.Async.Witness.Chance.OnceCalc
import Gyre.Async.Witness.Chance.OnceDeal
set_option linter.unusedSectionVars false
namespace Gyre.Async.Digests.Witness
open Gyre.Async.Basic
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {c : Ctx K A P} {σ : State P A} {x : Proc P A}

theorem fresh_act (I : Once.Inv x) {au b r} (h : c.act .none au x b = some r) : Fresh x r.facts := by
  have hk := act_kinds h
  cases b
  case deal => exact fresh_dealing I h
  case arith => exact fresh_calc (au := au) h
  case echo => exact fresh_echo h
  case out a =>
    refine fresh_none fun s l y hy => ?_
    have := hk _ hy
    cases a <;> simp [factKind, actKinds, outKinds] at this <;> omega
  all_goals
    refine fresh_none fun s l y hy => ?_
    have := hk _ hy
    simp only [factKind, actKinds, List.mem_singleton] at this
    omega
theorem fresh_take {au q m} : Fresh x (c.take .none au x q m) := fresh_none fun s l y hy => by
  cases m with
  | frame fr => rcases Dealing.takeFrame_mem hy with e | ⟨_, _, e, -⟩ <;> cases e
  | give s j v => cases (Output.takeGive_mem hy).1
  | obj => cases hy

structure Marked (x : Proc P A) : Prop where
  mark : ∀ s l y, .made s l y ∈ x.mem → ∃ z ∈ x.mem, Mark s l y.name z
  once : ∀ s l y y', .made s l y ∈ x.mem → .made s l y' ∈ x.mem → y'.name = y.name → y' = y
theorem Marked.add {fs} (I : Marked x) (h : Fresh x fs) : Marked { x with mem := fs ++ x.mem } where
  mark s l y hy := (List.mem_append.1 hy).elim
    (fun e => let ⟨z, hz, m⟩ := (h s l y e).1; ⟨z, List.mem_append_left _ hz, m⟩)
    fun e => let ⟨z, hz, m⟩ := I.mark s l y e; ⟨z, List.mem_append_right _ hz, m⟩
  once s l y y' hy hy' e := by
    rcases List.mem_append.1 hy with a | a <;> rcases List.mem_append.1 hy' with b | b
    · exact (h s l y a).2.2 y' b e
    · obtain ⟨z, hz, m⟩ := I.mark s l y' b
      exact ((h s l y a).2.1 z hz (e ▸ m)).elim
    · obtain ⟨z, hz, m⟩ := I.mark s l y a
      exact ((h s l y' b).2.1 z hz (e ▸ m)).elim
    · exact I.once s l y y' a b e

theorem marked_reach : ∀ σ, c.Reachable .none σ → ∀ x ∈ σ.procs, Marked x := by
  refine reach_induct c .none (fun x hx => nomatch hx) fun σ σ' act hr ih hs x' hx' => ?_
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx'
  cases hn : σ.procs[i]? with
  | none => constructor <;> simp [(step_new hs hn hi).2.2.1]
  | some x =>
    have hx := List.mem_of_getElem? hn
    have old := ih x hx
    rcases step_row hs hn hi with rfl | ⟨_, _, rfl⟩ | ⟨hup, fs, rfl, hA⟩ | ⟨w, e, _, _, _, rfl⟩
    · exact old
    · exact ⟨old.1, old.2⟩
    · refine old.add ?_
      cases act <;> simp only [Adds] at hA
      · rw [hA.2.2]; exact fresh_none (by simp)
      · obtain ⟨-, r, h, rfl⟩ := hA; exact fresh_act (Once.inv_reach σ hr x hx) h
      · obtain ⟨-, m, -, -, rfl⟩ := hA; exact fresh_take
      · rw [hA.2.2]; exact fresh_take
    · exact ⟨old.1, old.2⟩

theorem made_once {s l y y'} (hr : c.Reachable .none σ) (hx : x ∈ σ.procs) (h : Fact.made s l y ∈ x.mem)
    (h' : Fact.made s l y' ∈ x.mem) (e : y'.name = y.name) : y' = y :=
  (marked_reach σ hr x hx).once s l y y' h h' e
end Gyre.Async.Digests.Witness
