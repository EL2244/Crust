import RecursiveVerifier.CappedNodeText
/-! The check of a text state against a table. Terms vanish, and each logged call is laid on a block. -/
namespace GenericNodeText
open CompiledCircuits TowerField Leaf RecursiveVerifier.NodeText
def isC : Opc → Bool | .call .. | .node _ => true | _ => false
/-- a term that vanishes and holds the call -/
def hold (c : Cq) : Tm := let u := Tm.out 0 (ap c.o c.a); FrameRows.xr u u
def stmS (s : S) (pub port : List Tm) : Stm := ⟨s.z ++ s.c.map (hold ·.2), pub, port⟩
/-- T = rows, pc = columns of the ports; find, p, L are advice -/
def chkS (T : Array RowChecker.Row) (find : RowChecker.Row → Nat) (cap : Nat) (s : S) (pub port : List Tm) (pc : List Nat) (p : Prog) (L : Lay) : Bool :=
  s.c.all (isC ·.2.o) && p.port.map (·.2) == pc && CompiledCircuits.check T cap (stmS s pub port) find p L
end GenericNodeText
