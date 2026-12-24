import Gyre.Async.Proof.Keys.CircGood
import Gyre.Async.Proof.Signing.MapStepRead
open Common
noncomputable section
set_option linter.unusedSectionVars false
namespace Gyre.Async.Game.Sg
open Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Whole.Chain Classical
variable {L : Type} [Field L] [Algebra Fq L]

theorem prods_lift {p : Setup L} {H k s η vals j} {y} (h : y ∈ (p.circ H k).prods s η vals j) :
    ∃ op ∈ p.step H k s η vals j, ∃ n, ∃ x z l : Fin n → Sv, ∃ i, op = .multiply n x z l ∧
      y = (p.lift (x i), p.lift (z i), p.lift (l i)) := by
  obtain ⟨op, hop, h⟩ := List.mem_flatMap.1 h
  cases op with
  | multiply n x z l =>
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 h
    exact ⟨_, hop, n, x, z, l, i, rfl, rfl⟩
  | _ => simp at h
end Gyre.Async.Game.Sg

set_option linter.unusedSectionVars false
namespace Gyre.Async.Game.Sg
open Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Classical
variable {L : Type} [Field L] [Algebra Fq L]
variable {s : Sid ℕ (V L)} {η : Shape} {vals : List (Step × List (V L))} {k : ℕ}

theorem prods_hash (p : Setup L) (H H' : Bytes → Common.Out) (κ : Key) :
    (p.circ H κ).prods s η vals k = (p.circ H' κ).prods s η vals k := by
  have hc : calls H κ = calls H' κ := by
    funext η τ j a
    simp only [calls, opens_hash (follows_prepare κ.A) prepare_no_hash H H']
  have hs : ∀ j, p.said H κ s η vals j = p.said H' κ s η vals j := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Setup.said, hc, ih]
  show (p.step H κ s η vals k).flatMap _ = (p.step H' κ s η vals k).flatMap _
  simp only [Setup.step, hc, hs]
end Gyre.Async.Game.Sg
