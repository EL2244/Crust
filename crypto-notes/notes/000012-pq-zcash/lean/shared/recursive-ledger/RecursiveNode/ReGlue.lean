import RecursiveNode.GateRelations
/-! The glue of re. Cell at o: f (and the bit), rw, u_1, u_2, and the labels of the two rows. Ports: the root, then (label, u) of each row. -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits CompiledCircuits List
section
variable {W N B : Type} (A : Alg W N B) (v : Vars W N B)
def ccA (o : Nat) : W := A.H 1071 [v.w (o + 2), v.w (o + 3)]
def lbA (o : Nat) (n : U) : W := A.H 1070 [v.w o, ccA A v o, v.w (o + 1), A.n (A.cN n)]
def chE : W → List Nat → W
  | x, [] => x
  | x, o :: l => chE (A.sel (v.b o) (A.H tls [x, A.H 1051 [v.w o, ccA A v o]]) x) l
end
def osE (n : Nat) : List Nat := (range n).map (1 + 6 * ·)
def reR (n : Nat) : Rel Ck := ⟨fun A v => (osE n).flatMap fun o => [(.slot 1, .eqW A.tt (v.w (o + 4)) (lbA A v o 1)), (.slot 2, .eqW A.tt (v.w (o + 5)) (lbA A v o 2))], fun _ v => v.w 0,
  fun A v => A.H DomainTagNumber.it [chE A v A.z (osE n), A.z] :: (osE n).flatMap fun o => [v.w (o + 4), v.w (o + 2), v.w (o + 5), v.w (o + 3)]⟩
end LedgerRules.RecursiveRows.RecursiveSoundness
