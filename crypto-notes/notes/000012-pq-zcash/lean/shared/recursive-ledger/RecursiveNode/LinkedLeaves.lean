import RecursiveNode.GateRelations
import RecursiveNode.SpreadQuorum
/-! The linked-leaf variant: rl with the link L of profile E on each leaf. -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits CompiledCircuits List
section
variable {W N B : Type} (A : Alg W N B) (P : Par) (v : Vars W N B) (r d : Nat)
/-- leaf i at o: word u, bit e; join bit i at o + 1; L's variables from o + 2 on -/
def lfE (i : Nat) : Nat := P.lgE + 26 + (2 * P.C + 14 + r * (3 + d)) * i
/-- from L's blocks (A, m | k, Ap | al, tk ..): g, and the blinded keys -/
def gE : List W → W
  | a :: _ :: k :: p :: _ => A.H 205 [a, A.z, k, p] | _ => A.z
def uE : List W → List W
  | a :: e :: l => A.H 202 [a, e] :: uE l | _ => []
def blE (i : Nat) : List W := (xR P r d).port A (sh v (lfE P r d i + 2))
def outE (i : Nat) : W := let o := lfE P r d i; let b := blE A P v r d i; let y := A.H 1050 [gE A b, A.H 1071 (uE A (b.drop 4))]; let h := A.H tsn [v.w o, y]
  A.sel (v.b o) (if i = 0 then A.sel (v.b 0) y h else h) (v.w o)
def jnE (n : Nat) : List B := (range (n - 1)).map fun i => v.b (lfE P r d i + 1)
def rlE (n : Nat) : Cks W N B := let s := P.lgE + 9
  (.slot 14, .eqW A.tt (treeA A n ((range n).map fun i => v.w (lfE P r d i)) (jnE P v r d n)) (v.w s)) :: kidK A P v 5 ++ slotK A v s ++
    (range n).flatMap fun i => ((xR P r d).cks A (sh v (lfE P r d i + 2))).map fun c => (c.1, c.2.gate A (v.b (lfE P r d i)))
end
/-- ports: own root, the child's -/
def heR (P : Par) (r d n : Nat) : Rel Ck := ⟨fun A v => rlE A P v r d n, fun _ v => v.w 0,
  fun A v => [A.H DomainTagNumber.it [treeA A n ((range n).map (outE A P v r d)) (jnE P v r d n), v.w 1], A.H DomainTagNumber.it [v.w 5, v.w 6]]⟩
end LedgerRules.RecursiveRows.RecursiveSoundness
