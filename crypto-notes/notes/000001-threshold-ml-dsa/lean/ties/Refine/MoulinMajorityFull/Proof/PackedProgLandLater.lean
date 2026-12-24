import Refine.MoulinMajorityFull.Proof.PackedProgIs
import Refine.MoulinMajorityFull.Proof.PackedProgLandLaterBase
open MoulinMajority MoulinMajority.Packed
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

def keptCount (L : List LEntry) : ℕ :=
  (L.map fun e => match e.1 with | .Kept _ => e.2.2.1 | .Clear _ => e.2.2.1 | _ => 0).sum
def rootsCount (L : List LEntry) : ℕ := (L.map fun e => match e.1 with | .Roots => e.2.2.1 | _ => 0).sum
def qOf : packed.program.Ends → Option ℕ
  | .Kept q => some q.val
  | .Clear q => some q.val
  | _ => none

structure LaterOk (t : MoulinMajority.Task G) (seat : Bool) (toS toW clr : List field.Fp)
    (flying : alloc.vec.Vec (Usize × Reveal × packed.program.Ends)) (L : List LEntry) (first : ℕ)
    (cc : packed.program.Packed) (mw ms : Prog) : Prop where
  idx : ∀ j < L.length, (L.getD j (.Receives, 0, 0, 0)).2.2.2 < flying.val.length ∧
    (flying.val.getD (L.getD j (.Receives, 0, 0, 0)).2.2.2 (0#usize, ⟨.Good, alloc.vec.Vec.new U32⟩, .Receives)).2.2 =
      (L.getD j (.Receives, 0, 0, 0)).1
  distinct : (L.map (·.2.2.2)).Nodup
  outputsLen : first + flying.val.length ≤ cc.outputs.val.length
  roots : ∀ j < L.length, (L.getD j (.Receives, 0, 0, 0)).1 = .Roots →
    (seat = true → (L.getD j (.Receives, 0, 0, 0)).2.2.1 ≤ (L.getD j (.Receives, 0, 0, 0)).2.1 ∧
      (L.getD j (.Receives, 0, 0, 0)).2.1 + (L.getD j (.Receives, 0, 0, 0)).2.2.1 ≤ toS.length)
  onceRoots : ∀ j < L.length, ∀ j' < L.length, (L.getD j (.Receives, 0, 0, 0)).1 = .Roots →
    (L.getD j' (.Receives, 0, 0, 0)).1 = .Roots → j = j'
  lands : ∀ j < L.length, ((L.getD j (.Receives, 0, 0, 0)).1 = .Receives → seat = true →
      (L.getD j (.Receives, 0, 0, 0)).2.1 + (L.getD j (.Receives, 0, 0, 0)).2.2.1 ≤ toS.length) ∧
    ((L.getD j (.Receives, 0, 0, 0)).1 = .Bits → seat = true →
      (L.getD j (.Receives, 0, 0, 0)).2.1 + (L.getD j (.Receives, 0, 0, 0)).2.2.1 ≤ clr.length)
  mixed : ∀ j < L.length, ∀ m, (L.getD j (.Receives, 0, 0, 0)).1 = .Mixed m →
    IsW cc.wide m (wv m) ∧ mw.Made (wv m) ∧ (seat = true → (L.getD j (.Receives, 0, 0, 0)).2.1 + (wv m).len ≤ toS.length)
  kept : ∀ j < L.length, ∀ q, qOf (L.getD j (.Receives, 0, 0, 0)).1 = some q →
    q < cc.outs.val.length ∧
    (L.getD j (.Receives, 0, 0, 0)).2.2.1 = t.slots * (covOf flying (L.getD j (.Receives, 0, 0, 0)).2.2.2).length ∧
    (∀ x ∈ covOf flying (L.getD j (.Receives, 0, 0, 0)).2.2.2, Packed.width t * mixing t ≤ x ∧
      x < Packed.width t * (mixing t + tied t)) ∧
    (∀ m, (L.getD j (.Receives, 0, 0, 0)).1 = .Kept m → toW ≠ [] →
      (L.getD j (.Receives, 0, 0, 0)).2.1 + (L.getD j (.Receives, 0, 0, 0)).2.2.1 ≤ toW.length) ∧
    (∀ m, (L.getD j (.Receives, 0, 0, 0)).1 = .Clear m →
      (L.getD j (.Receives, 0, 0, 0)).2.1 + (L.getD j (.Receives, 0, 0, 0)).2.2.1 ≤ clr.length)
  onceQ : ∀ j < L.length, ∀ j' < L.length, ∀ q, qOf (L.getD j (.Receives, 0, 0, 0)).1 = some q →
    qOf (L.getD j' (.Receives, 0, 0, 0)).1 = some q → j = j'
  room : ms.Fits (2 * keptCount L) ∧ ms.kept.length + keptCount L < 2 ^ 31 ∧ mw.Fits (rootsCount L)
  keptW : ∀ j < L.length, ∀ m, (L.getD j (.Receives, 0, 0, 0)).1 = .Kept m → ms.follows = false → toW ≠ []
  countPos : ∀ j < L.length, ∀ q, qOf (L.getD j (.Receives, 0, 0, 0)).1 = some q → 0 < (L.getD j (.Receives, 0, 0, 0)).2.2.1

def OutAt (t : MoulinMajority.Task G) (seat : Bool) (toS toW clr : List field.Fp)
    (flying : alloc.vec.Vec (Usize × Reveal × packed.program.Ends)) (L : List LEntry)
    (mw ms : Prog) (cc r : packed.program.Packed) (first j : ℕ) : Prop :=
  let e := L.getD j (.Receives, 0, 0, 0)
  let o := r.outputs.val.getD (first + e.2.2.2) default
  let st := laterModels t seat toS toW clr (covOf flying) L mw ms j
  let st' := laterModels t seat toS toW clr (covOf flying) L mw ms (j + 1)
  match e.1 with
  | .Roots => if seat then (o : alloc.vec.Vec field.Fp).val.map fpOf = (partW toS (e.2.1 - e.2.2.1) (2 * e.2.2.1)).map fpOf
      else o = cc.outputs.val.getD (first + e.2.2.2) default
  | .Receives => if seat then (o : alloc.vec.Vec field.Fp).val.map fpOf = (partW toS e.2.1 e.2.2.1).map fpOf
      else o = cc.outputs.val.getD (first + e.2.2.2) default
  | .Bits => if seat then (o : alloc.vec.Vec field.Fp).val.map fpOf = clearPts clr e.2.1 e.2.2.1
      else o = cc.outputs.val.getD (first + e.2.2.2) default
  | .Mixed m => ∀ ys, (o : alloc.vec.Vec field.Fp).val.map fpOf =
      List.zipWith (· + ·) (st.1.pointsAt ys (wv m)) ((toS.drop e.2.1).map fpOf)
  | .Kept _ => ∀ ys, (o : alloc.vec.Vec field.Fp).val.map fpOf =
      st'.2.pointsAt ys (keptStep t st.2 e.2.1 e.2.2.1 (covOf flying e.2.2.2) toW).1
  | .Clear _ => ∀ ys, (o : alloc.vec.Vec field.Fp).val.map fpOf =
      st'.2.pointsAt ys (clearStep t st.2 e.2.1 e.2.2.1 (covOf flying e.2.2.2) clr).1

structure LaterPost (t : MoulinMajority.Task G) (seat : Bool) (toS toW clr : List field.Fp)
    (flying : alloc.vec.Vec (Usize × Reveal × packed.program.Ends)) (L : List LEntry) (first : ℕ)
    (cc : packed.program.Packed) (mw ms : Prog) (r : packed.program.Packed) : Prop where
  rest : r = { cc with wide := r.wide, summed := r.summed, delta := r.delta, outs := r.outs, outputs := r.outputs }
  wide : Prog.Is r.wide (laterModels t seat toS toW clr (covOf flying) L mw ms L.length).1
  summed : Prog.Is r.summed (laterModels t seat toS toW clr (covOf flying) L mw ms L.length).2
  ext : Ext cc.wide r.wide ∧ Ext cc.summed r.summed
  delta : ((∀ j < L.length, (L.getD j (.Receives, 0, 0, 0)).1 ≠ .Roots) → r.delta = cc.delta) ∧
    ∀ j < L.length, (L.getD j (.Receives, 0, 0, 0)).1 = .Roots →
      IsW r.wide r.delta (rootsStep seat (laterModels t seat toS toW clr (covOf flying) L mw ms j).1
        (L.getD j (.Receives, 0, 0, 0)).2.1 (L.getD j (.Receives, 0, 0, 0)).2.2.1 toS).1
  outs : r.outs.val.length = cc.outs.val.length ∧
    (∀ q, (∀ j < L.length, qOf (L.getD j (.Receives, 0, 0, 0)).1 ≠ some q) → outW r q = outW cc q) ∧
    ∀ j < L.length, ∀ q, (L.getD j (.Receives, 0, 0, 0)).1 = .Kept q →
      IsW r.summed (outW r q.val) (keptStep t (laterModels t seat toS toW clr (covOf flying) L mw ms j).2
        (L.getD j (.Receives, 0, 0, 0)).2.1 (L.getD j (.Receives, 0, 0, 0)).2.2.1 (covOf flying (L.getD j (.Receives, 0, 0, 0)).2.2.2) toW).1
  outsClear : ∀ j < L.length, ∀ q, (L.getD j (.Receives, 0, 0, 0)).1 = .Clear q →
      IsW r.summed (outW r q.val) (clearStep t (laterModels t seat toS toW clr (covOf flying) L mw ms j).2
        (L.getD j (.Receives, 0, 0, 0)).2.1 (L.getD j (.Receives, 0, 0, 0)).2.2.1 (covOf flying (L.getD j (.Receives, 0, 0, 0)).2.2.2) clr).1
  outputs : r.outputs.val.length = cc.outputs.val.length ∧
    (∀ idx, (∀ j < L.length, first + (L.getD j (.Receives, 0, 0, 0)).2.2.2 ≠ idx) →
      r.outputs.val.getD idx default = cc.outputs.val.getD idx default) ∧
    ∀ j < L.length, OutAt t seat toS toW clr flying L mw ms cc r first j
  ok : (∀ o ∈ cc.outputs.val, OkP o) → ∀ o ∈ r.outputs.val, OkP o
  claims : r.wide.claims = cc.wide.claims ∧ r.wide.received = cc.wide.received

end Refine.MoulinMajorityFull.Packed
