import Faest.Proof.IdealCore
import Faest.Proof.IdealFat
import Faest.Proof.TreeMu
/-! The tree call as a program that encrypts under hidden keys, level by level. -/
namespace Faest.Ideal.Tree
open Prog hiding pure bind
open Ctx SimBad
variable (C : Ctx)

/-- The hidden keys, as pairs of level and position. -/
def items (δ : C.Chal) : List (Nat × Nat) := (List.range C.nh).flatMap fun h => (C.level h δ).map fun a => (h, a)

def keyAt (δ : C.Chal) (it : Nat × Nat) (f : Fresh C) : C.Key :=
  if it.1 < C.D then f.keys.getD it.2 0
  else if it.1 > C.D then f.sds.getD it.2 0
  else f.keys.getD (C.P.pos it.2 (C.idx δ it.2)) 0

def pts (iv : Block) (s : List (Nat × Nat)) : List Block := s.map fun tj => ivAdd iv tj.1 tj.2

def grow (δ : C.Chal) (iv : Block) (uh : BitVec (3 * C.P.lam)) :
    List (Nat × Nat) → Fresh C → Prog (ChalSig C.P.lam) (Fresh C)
  | [], f => .pure f
  | it :: l, f => .query (keyAt C δ it f, pts iv (C.levelSet it.1 it.2)) fun b =>
      grow δ iv uh l (C.patch it.1 uh f (it.2, b))

def outOf (δ : C.Chal) (ivpre : Block) (f : Fresh C) : TreeOut C :=
  ⟨ivpre, (C.revealed δ).map fun α => f.keys.toArray.getD α 0, f.uhi, f.coms, f.hid⟩

abbrev HFun := D4 C → C.Ans

/-- Run an oracle program with `H₄` fixed. -/
noncomputable def eager {α : Type} (H : HFun C) (p : Prog C.O α) (c : Cache C.P.M) : Prog Sig.empty (α × Cache C.P.M) :=
  p.simulate (S := C.O) (eagerRO (enc4 C) H) c

noncomputable def treeH (H : HFun C) : Handler C.TreeSig (ChalSig C.P.lam) (Cache C.P.M)
  | .ro q, c => (eagerRO (enc4 C) H q c).embed
  | .tree mu δ, c => (bits 128).bind fun ivpre =>
      (eager C H (C.hash .H4 (C.zH4 ivpre mu) 128) c).embed.bind fun r =>
      (eager C H (C.uhash r.1) r.2).embed.bind fun u => C.fresh.bind fun f =>
      (grow C δ r.1 u.1 (items C δ) f).bind fun f => .pure (outOf C δ ivpre f, u.2)

abbrev Inv (H : HFun C) (c : Cache C.P.M) : Prop := Consistent (enc4 C) c H

/-- All pairs of tweak and counter on which hidden keys are used. -/
def allSets (δ : C.Chal) : List (Nat × Nat) := (items C δ).flatMap fun it => C.levelSet it.1 it.2

end Faest.Ideal.Tree
