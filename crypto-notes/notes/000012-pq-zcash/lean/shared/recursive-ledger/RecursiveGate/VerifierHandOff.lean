import RecursiveVerifier.CappedNodeText
/-! What the text of a child's verifier hands to the fold. -/
namespace RecursiveGate
open CompiledCircuits RecursiveVerifier.NodeText
/-- last state; claims; gp = [z] (narrow), nb + 4 coins (wide); s6 unused if wide -/
structure Vo where
  st : Leaf.D Tm
  (v1 v2 al a2 s6 : E)
  (gp xz rl rw s cf : List E)
end RecursiveGate
