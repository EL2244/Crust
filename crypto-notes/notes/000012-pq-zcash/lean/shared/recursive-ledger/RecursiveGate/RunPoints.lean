import RecursiveGate.NarrowVerifierText
/-! Reading the points of a run off the history of the layer. -/
namespace RecursiveGate
open CompiledCircuits TowerField Leaf List RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren
variable {P : Hp} (t : Tw P)
/-- the coins of the segments a .. a + n - 1; the words of segment i -/
def Tw.cs (a n : Nat) : M (List E) := do need (a + n ≤ t.hs.length); pure (R n fun i => el ((t.hs.map (·.2.1.l)).getD (a + i) []) 0)
def Tw.ms (i : Nat) : List Tm := (t.hs.map (·.1)).getD i []
/-- the fold coins from segment a on; l = row bits of the further list levels -/
def Tw.rp (s : Sp) : List Nat → Nat → M (List E)
  | [], a => do let u ← t.cs (a + 2) (s.kk + s.mm); let v ← t.cs (a + 4 + s.kk + s.mm + s.li) s.mh; pure (u ++ v)
  | n :: l, a => do let u ← t.cs (a + 2) n; let v ← rp s l (a + 2 + n); pure (u ++ v)
def tie (a b : List E) : M Unit := do need (a.length = b.length); eqs (a.flatMap E.l) (b.flatMap E.l)
end RecursiveGate
