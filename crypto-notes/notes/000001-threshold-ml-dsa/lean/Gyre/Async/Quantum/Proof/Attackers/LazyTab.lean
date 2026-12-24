import Gyre.Async.Quantum.Proof.Attackers.LazyPlan
open Common
noncomputable section
namespace Gyre.Async.Quantum.Lazy
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (u : Public)
theorem own_circ (τ τ' υ π z) : (p.own u τ τ' υ π z).circ = z := rfl
theorem tab_auth (c d : C L) : (tab c d).auth = c.auth := rfl
theorem tab_circ (m : Rec L) (c d : C L) : m.circ u (tab c d) = m.circ u c := rfl
theorem tab_before (c d : C L) : (tab c d).shapeOn = c.shapeOn ∧ (tab c d).newChunk = c.newChunk ∧ (tab c d).newVal = c.newVal := ⟨rfl, rfl, rfl⟩
theorem tab_other (c d : C L) {a : Act ℕ (V L)} (h : ∀ pid b, a ≠ .loc pid b) (σ) : (tab c d).step .none a σ = c.step .none a σ := by
  cases a with
  | loc pid b => exact (h pid b rfl).elim
  | _ => rfl
theorem calc_dead (c : C L) (F au x) (a : Calc ℕ (V L)) (h : x.joinedAt a.sid = none) : c.actCalc F au x a = none := by
  have e : c.live x a.sid = none := by unfold Ctx.live; rw [h]; split <;> rfl
  cases a <;> exact (congrArg (Option.bind · _) e).trans rfl
theorem deal_dead (c : C L) (F au x s b k N) (h : x.joinedAt s = none) : c.actDealing F au x (.deal s b k N) = none := by
  have e : c.live x s = none := by unfold Ctx.live; rw [h]; split <;> rfl
  exact (congrArg (Option.bind · _) e).trans rfl
end Gyre.Async.Quantum.Lazy
