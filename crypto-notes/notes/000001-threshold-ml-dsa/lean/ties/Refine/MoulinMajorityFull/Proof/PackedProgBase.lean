import Refine.MoulinMajorityFull.Proof.FieldRead
import Refine.MoulinMajorityFull.Proof.PackedShapeIs
import MoulinMajority.Model.CheckTerms
open Common Moulin MoulinMajority MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority

variable {G : Setup}

structure LayoutIs (L : packed.program.Layout) (t : MoulinMajority.Task G) : Prop where
  k : L.k.val = t.slots
  attempts : L.attempts.val = t.attempts
  width : L.width.val = Packed.width t
  mixing : L.mixing.val = Packed.mixing t
  tied : L.tied.val = Packed.tied t
  cx : L.cx.val = 11 * polysPerUnit t * t.candidates
  covers : L.covers.val = Packed.width t * (Packed.mixing t + Packed.tied t) + start t 12
  plain : L.plain.val = (count t false).1
  kept : L.kept.val = (count t true).1
  signs : L.signs.val = roots t

def wordsP (x : alloc.vec.Vec field.Fp) : List Fp := x.val.map fpOf
def wordsQ (x : alloc.vec.Vec field.Fq) : List Fq := x.val.map fqOf
def OkP (x : alloc.vec.Vec field.Fp) : Prop := ∀ w ∈ x.val, FpOk w
def OkQ (x : alloc.vec.Vec field.Fq) : Prop := ∀ w ∈ x.val, FqOk w

structure Holds (t : MoulinMajority.Task G) (seat keeps : Bool) (v : Dealt) (vq : ℕ → Fq) (cov : ℕ → Fp)
    (plain kept : alloc.vec.Vec field.Fp) (kq : alloc.vec.Vec field.Fq) (covers : alloc.vec.Vec field.Fp) : Prop where
  indexed : keeps = true → seat = true
  plainIs : wordsP plain = if seat then (List.range (count t false).1).map (v false) else []
  keptIs : wordsP kept = if keeps then (List.range (count t true).1).map (v true) else []
  kqIs : wordsQ kq = if keeps then (List.range (count t true).2).map vq else []
  coversIs : wordsP covers = if seat then (List.range (coverCount t)).map cov else []
  ok : OkP plain ∧ OkP kept ∧ OkQ kq ∧ OkP covers
end Refine.MoulinMajorityFull.Packed
