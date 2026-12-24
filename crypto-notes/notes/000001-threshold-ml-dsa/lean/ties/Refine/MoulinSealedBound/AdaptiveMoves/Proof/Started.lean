import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Plan
import Refine.MoulinSealedBound.Moves.Proof.Wishes
import Refine.MoulinSealedBound.Moves.Proof.Committee
/-! # The task of a process that starts -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves.Local
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting)
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open MoulinMajority.Sessions (types holding)
open Refine.Moulin (Tables slice part)
open Refine.MoulinSealedBound.Moves (Machine Wallet)
variable {G : Setup} {M : Machine G} {b : Wallet G} {d : Desk G} {p : ℕ}

theorem idle_none (h : d.procs p = none) : (M.runs b (d.step M.i (wire G) (.inr (.copy p p)))).1.2.procs p = none := by
  rw [Desk.step, update_eq_self, ite_self]; exact h
theorem fed_none (h : d.procs p = none) (y) : (M.runs b (d.step M.i (wire G) (.inr (.feed p y)))).1.2.procs p = none := by
  have e : M.runs b (d.step M.i (wire G) (.inr (.feed p y))) = (({}, d), b) := by simp only [Desk.step, Desk.give, h]; rfl
  rw [e]; exact h
theorem started (hS : Moves.Suits M.T G M.X.K) (h : d.procs p = none) (t s parts) : ∀ a ∈ (M.runs b (d.step M.i (wire G) (.inr (.start p t s parts)))).1.2.procs p,
    a.proc.parts = parts ∧ ∀ ρ, a.proc.t = .keygen ρ → a.proc.parts.getD 3 [] = M.cx ρ := by
  have no {P : Moves.Held G → Prop} {w} : ∀ a ∈ (M.runs w (pure (({} : Said G), d))).1.2.procs p, P a := fun a m => by
    have m : a ∈ d.procs p := m
    rw [h] at m; cases m
  rw [Desk.step]
  generalize d.holds M.i (wire G) t parts = o
  rcases o with _ | y
  · exact no
  dsimp only
  by_cases c : d.procs p = none ∧ t.Ok ∧ M.i ∈ everyone t
  swap; · rw [if_neg c]; exact no
  rw [if_pos c, M.runs_bind, M.runs_plain b _ (Machine.admits_plain t y.2 parts).2 (Machine.admits_plain t y.2 parts).1]
  dsimp only
  by_cases ok : Hop.eval (M.asks b) (admits t y.2 parts) = true
  swap; · rw [if_pos ok]; exact no
  rw [if_neg (not_not.2 ok), M.runs_bind, M.runs_bind]
  intro a m
  have m := (update_self ..).symm.trans m
  cases m
  refine ⟨rfl, fun ρ e => ?_⟩
  obtain rfl : t = .keygen ρ := e
  have n : (G.members ρ).Nonempty := ⟨M.i, (mem_union.1 c.2.2).elim id fun u => by cases u⟩
  rw [Machine.eval_admits Moves.further hS b (.keygen ρ) _ _ n n] at ok
  exact (of_decide_eq_true ok).1
theorem order_open (task period u joins) : M.order d (.open p task period u joins) = .copy p p ∨
    ∃ t s, M.order d (.open p task period u joins) = .start p t s ((decodeParts task).getD []) := by
  rw [Machine.order, order]; unfold startOn
  repeat' first | exact .inl rfl | exact .inr ⟨_, _, rfl⟩ | rw [Hop.eval_map] | split
end Refine.MoulinSealedBound.AdaptiveMoves.Local
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Common MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open Local in
theorem startPart : StartPart := fun G M b d x p hS hx h => by
  have no {o : Option (Moves.Held (G.static ∅))} {P : _ → Prop} (e : o = none) : ∀ a ∈ o, P a := fun a m => by rw [e] at m; cases m
  rcases x with c | ⟨q, task, period, u, joins⟩ | _ | ⟨q, y⟩ | ⟨q, k, report, y⟩
  · cases c <;> exact no h
  all_goals cases hx
  all_goals rw [Sum.map_inr]
  · rcases order_open (M := M) (d := d) (p := p) task period u joins with e | ⟨t, s, e⟩ <;> rw [e]
    exacts [no (idle_none h), started hS h t s _]
  · have e : M.order d (.feed p y) = .copy p p ∨ M.order d (.feed p y) = .feed p y := by
      cases y with
      | sign k z => rw [Moves.Machine.order, order, Hop.eval_pure]; split_ifs; exacts [.inl rfl, .inr rfl]
      | _ => exact .inr rfl
    rcases e with e | e <;> rw [e]
    exacts [no (idle_none h), no (fed_none h _)]
  · have e : M.order d (.file p k report y) = .copy p p ∨ ∃ z, M.order d (.file p k report y) = .feed p z := by
      rw [Moves.Machine.order, order]; erw [Hop.eval_map]; split_ifs; exacts [.inr ⟨_, rfl⟩, .inl rfl]
    rcases e with e | ⟨z, e⟩ <;> rw [e]
    exacts [no (idle_none h), no (fed_none h _)]
end Refine.MoulinSealedBound.AdaptiveMoves
