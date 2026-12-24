import Refine.MoulinMajorityFull.Proof.PackedProgLandLater
open MoulinMajority
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

structure LInv (t : MoulinMajority.Task G) (seat : Bool) (toS toW clr : List field.Fp)
    (flying : alloc.vec.Vec (Usize × packed.reveal.Reveal × packed.program.Ends)) (L : List LEntry) (first : ℕ)
    (cc : packed.program.Packed) (mw ms : Prog) (j : ℕ) (r : packed.program.Packed) : Prop where
  rest : r = { cc with wide := r.wide, summed := r.summed, delta := r.delta, outs := r.outs, outputs := r.outputs }
  wide : Prog.Is r.wide (laterModels t seat toS toW clr (covOf flying) L mw ms j).1
  summed : Prog.Is r.summed (laterModels t seat toS toW clr (covOf flying) L mw ms j).2
  ext : Ext cc.wide r.wide ∧ Ext cc.summed r.summed
  delta : ((∀ j' < j, (L.getD j' (.Receives, 0, 0, 0)).1 ≠ .Roots) → r.delta = cc.delta) ∧
    ∀ j' < j, (L.getD j' (.Receives, 0, 0, 0)).1 = .Roots →
      IsW r.wide r.delta (rootsStep seat (laterModels t seat toS toW clr (covOf flying) L mw ms j').1
        (L.getD j' (.Receives, 0, 0, 0)).2.1 (L.getD j' (.Receives, 0, 0, 0)).2.2.1 toS).1
  outs : r.outs.val.length = cc.outs.val.length ∧
    (∀ q, (∀ j' < j, qOf (L.getD j' (.Receives, 0, 0, 0)).1 ≠ some q) → outW r q = outW cc q) ∧
    ∀ j' < j, ∀ q, (L.getD j' (.Receives, 0, 0, 0)).1 = .Kept q →
      IsW r.summed (outW r q.val) (keptStep t (laterModels t seat toS toW clr (covOf flying) L mw ms j').2
        (L.getD j' (.Receives, 0, 0, 0)).2.1 (L.getD j' (.Receives, 0, 0, 0)).2.2.1 (covOf flying (L.getD j' (.Receives, 0, 0, 0)).2.2.2) toW).1
  outsClear : ∀ j' < j, ∀ q, (L.getD j' (.Receives, 0, 0, 0)).1 = .Clear q →
      IsW r.summed (outW r q.val) (clearStep t (laterModels t seat toS toW clr (covOf flying) L mw ms j').2
        (L.getD j' (.Receives, 0, 0, 0)).2.1 (L.getD j' (.Receives, 0, 0, 0)).2.2.1 (covOf flying (L.getD j' (.Receives, 0, 0, 0)).2.2.2) clr).1
  outputs : r.outputs.val.length = cc.outputs.val.length ∧
    (∀ idx, (∀ j' < j, first + (L.getD j' (.Receives, 0, 0, 0)).2.2.2 ≠ idx) →
      r.outputs.val.getD idx default = cc.outputs.val.getD idx default) ∧
    ∀ j' < j, OutAt t seat toS toW clr flying L mw ms cc r first j'
  ok : (∀ o ∈ cc.outputs.val, OkP o) → ∀ o ∈ r.outputs.val, OkP o
  claims : r.wide.claims = cc.wide.claims ∧ r.wide.received = cc.wide.received

theorem LInv.zero (seat : Bool) (toS toW clr : List field.Fp) flying L first (cc : packed.program.Packed) (mw ms : Prog)
    (hw : Prog.Is cc.wide mw) (hs : Prog.Is cc.summed ms) :
    LInv t seat toS toW clr flying L first cc mw ms 0 cc :=
  ⟨rfl, hw, hs, ⟨Ext.refl _, Ext.refl _⟩, ⟨fun _ => rfl, fun j' h => absurd h (Nat.not_lt_zero _)⟩,
    ⟨rfl, fun _ _ => rfl, fun j' h => absurd h (Nat.not_lt_zero _)⟩, fun j' h => absurd h (Nat.not_lt_zero _),
    ⟨rfl, fun _ _ => rfl, fun j' h => absurd h (Nat.not_lt_zero _)⟩, fun h => h, rfl, rfl⟩

theorem LInv.post {seat : Bool} {toS toW clr : List field.Fp} {flying L first cc mw ms r}
    (h : LInv t seat toS toW clr flying L first cc mw ms L.length r) : LaterPost t seat toS toW clr flying L first cc mw ms r :=
  ⟨h.rest, h.wide, h.summed, h.ext, h.delta, h.outs, h.outsClear, h.outputs, h.ok, h.claims⟩
end Refine.MoulinMajorityFull.Packed
