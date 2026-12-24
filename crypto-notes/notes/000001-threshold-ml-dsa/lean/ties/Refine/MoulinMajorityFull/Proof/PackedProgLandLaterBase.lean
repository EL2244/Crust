import Refine.MoulinMajorityFull.Proof.PackedDeal
import Refine.MoulinMajorityFull.Proof.PackedProgNamedBase
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandM
import Refine.MoulinMajorityFull.Proof.ProgramPackedModel
open Moulin MoulinMajority
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

def keptPts (toW : List field.Fp) (at' cnt : ℕ) : List Fp :=
  if toW = [] then [] else ((toW.drop at').take cnt).map fpOf
def clearPts (clr : List field.Fp) (at' cnt : ℕ) : List Fp := ((clr.drop at').take cnt).map fpOf
def keptStep (t : MoulinMajority.Task G) (m : Prog) (at' cnt : ℕ) (covers : List ℕ) (toW : List field.Fp) : Wv × Prog :=
  let g := m.given cnt (keptPts toW at' cnt)
  let l := g.2.list (hiddenWires t covers)
  l.2.combine l.1 1 g.1 1
def clearStep (t : MoulinMajority.Task G) (m : Prog) (at' cnt : ℕ) (covers : List ℕ) (clr : List field.Fp) : Wv × Prog :=
  let kp := m.keep (clearPts clr at' cnt)
  let l := kp.2.list (hiddenWires t covers)
  l.2.lanes [(l.1, By.one), (Wv.rep l.2.one cnt, By.kept 1 kp.1)]
def rootsStep (seat : Bool) (m : Prog) (at' cnt : ℕ) (toS : List field.Fp) : Wv × Prog :=
  m.given cnt (if seat then (partW toS at' cnt).map fpOf else [])
abbrev LEntry := packed.program.Ends × ℕ × ℕ × ℕ
def laterModels (t : MoulinMajority.Task G) (seat : Bool) (toS toW clr : List field.Fp) (covOf : ℕ → List ℕ) (L : List LEntry)
    (mw ms : Prog) : ℕ → Prog × Prog
  | 0 => (mw, ms)
  | j + 1 =>
    let st := laterModels t seat toS toW clr covOf L mw ms j
    let e := L.getD j (.Receives, 0, 0, 0)
    match e.1 with
    | .Roots => ((rootsStep seat st.1 e.2.1 e.2.2.1 toS).2, st.2)
    | .Kept _ => (st.1, (keptStep t st.2 e.2.1 e.2.2.1 (covOf e.2.2.2) toW).2)
    | .Clear _ => (st.1, (clearStep t st.2 e.2.1 e.2.2.1 (covOf e.2.2.2) clr).2)
    | _ => st

def laterOf (later : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)) : List LEntry :=
  later.val.map fun e => (e.1, e.2.1.val, e.2.2.1.val, e.2.2.2.val)
def covOf (flying : alloc.vec.Vec (Usize × Reveal × packed.program.Ends)) (i : ℕ) : List ℕ :=
  ((flying.val.getD i (0#usize, ⟨.Good, alloc.vec.Vec.new U32⟩, .Receives)).2.1.covers.val.map (·.val))

abbrev LTup := program.Program × program.Program × packed.program.Layout ×
  secret.Secret (alloc.vec.Vec field.Fp) × secret.Secret (alloc.vec.Vec field.Fq) ×
  secret.Secret (alloc.vec.Vec field.Fp) × Usize × Usize × alloc.vec.Vec U64 ×
  alloc.vec.Vec (Usize × Reveal × packed.program.Ends) × Usize ×
  alloc.vec.Vec (Usize × Reveal × packed.program.Ends) × Usize × alloc.vec.Vec Reveal ×
  secret.Secret (alloc.vec.Vec field.Fp) × secret.Secret (alloc.vec.Vec field.Fp) × program.Wires ×
  alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp) × alloc.vec.Vec program.Wires ×
  alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp) × alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp)) × Bool
def pkOf (r : LTup) : packed.program.Packed :=
  { wide := r.1, summed := r.2.1, layout := r.2.2.1, covers := r.2.2.2.1, kept_q := r.2.2.2.2.1, kept := r.2.2.2.2.2.1,
    zeros := r.2.2.2.2.2.2.1, ties := r.2.2.2.2.2.2.2.1, served := r.2.2.2.2.2.2.2.2.1, named := r.2.2.2.2.2.2.2.2.2.1,
    next := r.2.2.2.2.2.2.2.2.2.2.1, in_transit := r.2.2.2.2.2.2.2.2.2.2.2.1, places := r.2.2.2.2.2.2.2.2.2.2.2.2.1,
    reveals := r.2.2.2.2.2.2.2.2.2.2.2.2.2.1, given := r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    given_kept := r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, delta := r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    clear := r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, outs := r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    reads := r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, outputs := r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    closed := r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }

end Refine.MoulinMajorityFull.Packed
