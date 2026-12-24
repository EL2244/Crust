import Refine.MoulinSealedBound.Chosen.Witness
import Refine.MoulinSealedBound.Chosen.Proof.Whole
/-! # A bad key or equal keys end the first call -/
noncomputable section
namespace Refine.MoulinSealedBound.Chosen
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Chosen MoulinMajority.Sealed.OnBytes.Chosen.Making
open MoulinMajority.Sealed.OnBytes.Chosen.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α : Type}
theorem refuses_holds : Refuses := fun G T X seeds i hedge p task period u y h hi hl hy n1 bad => by
  let M : Machine G := ⟨T, X, fun x => x.law.support_nonempty.some, fun x => x.law.support_nonempty.some, seeds, i, 0, hedge⟩
  obtain ⟨At, -, hO, -⟩ := making_holds G M h
  obtain ⟨⟨w, d⟩, e₁, e₂, e₃, e₄, -⟩ := hO ⟨seeds i, M.pk, []⟩ {} {} p task period u y hl hy (decide_eq_true n1) ⟨rfl, rfl, hi⟩ ⟨rfl, .nil, rfl, fun _ => .none⟩
  have no (cx) (v : M.Orders task y cx) : False := by
    obtain ⟨-, -, ⟨-, -, -, a, -, c⟩, -⟩ := v
    exact bad.elim (fun ⟨j, m, n⟩ => n (c j m)) (· a)
  rw [Machine.order_none n1 no, Machine.runs_self] at e₂ e₃
  obtain ⟨a, s, q⟩ := d
  obtain rfl : a = [] := e₃.armed
  obtain rfl : s = [] := e₄
  obtain rfl : q = fun _ => none := funext fun k => by
    have : Option.Rel _ (q k) none := e₃.procs k
    generalize q k = o at this; cases this; rfl
  obtain rfl : w = {} := e₂
  exact e₁
end Refine.MoulinSealedBound.Chosen
