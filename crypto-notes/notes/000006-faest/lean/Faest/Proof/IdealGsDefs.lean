import Faest.Spec.IdealGuessing
import Faest.Proof.IdealGsBase
import Faest.Proof.TreeLeaves
/-! The four events in the proof of `IdealUnguessable`. -/
namespace Faest.Ideal.Gs
variable (C : Ctx) (iv : BitVec 128)

/-- The inputs with tweak `t`. -/
def pts (t : Nat) : List Block := (List.range 32).map (Ctx.ivAdd iv t)
/-- The tweaks on which `c₁` depends. -/
def tweaks : List Nat := List.range (C.P.L + 1) ++ [2 ^ 31, 2 ^ 31 + 1]
def allPts : List Block := (tweaks C).flatMap (pts iv)

def seedOf (k : C.Key) : C.Key := (C.leafCommit 0 iv 1 k).1
def seeds (r : C.Key) : List C.Key := (List.range (C.P.N 1)).map fun j => seedOf C iv ((C.fullKeys iv r).getD (C.P.pos 1 j) 0)
/-- The leaves of vector `i` outside the subtree of `α`. -/
def out (α i : Nat) : List Nat := (List.range (C.P.N i)).filter fun j => !Ctx.isAnc α (C.P.pos i j)
def seedsOut (α : Nat) (r : C.Key) : List C.Key := (out C α 1).map fun j => seedOf C iv ((C.fullKeys iv r).getD (C.P.pos 1 j) 0)
noncomputable def pre (sd : C.Key) : Nat := (Enum.elems : List C.Key).countP fun k => seedOf C iv k = sd
def mult : Nat := if C.P.em then 1 else 128
def most (s : ParamSet) : Nat := if !s.params.em then 2 ^ 20 - 1 else if s = .em128f then 2 ^ 12 - 1 else 2 ^ 14 - 1

def Equal (α : Nat) (r r' : C.Key) : Prop :=
  C.corrOutside α r iv = C.corrOutside α r' iv ∧ ∃ sd, (seedsOut C iv α r).count sd % 2 ≠ (seedsOut C iv α r').count sd % 2
def Heavy (sd : C.Key) : Prop := mult C < pre C iv sd
def Even (α : Nat) (r : C.Key) : Prop := (∀ sd, ¬Heavy C iv sd) ∧ ∀ sd, (seedsOut C iv α r).count sd % 2 = 0
def Many (K : Nat) (sd : C.Key) : Prop :=
  ¬Heavy C iv sd ∧ K < (Enum.elems : List C.Key).countP fun r => sd ∈ seeds C iv r

end Faest.Ideal.Gs
