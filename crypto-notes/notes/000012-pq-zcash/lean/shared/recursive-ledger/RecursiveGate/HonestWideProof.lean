import RecursiveGate.HonestProofTest
import RecursiveGate.HonestWideProver
/-! The honest log, the test of one wide proof: its steps, all trees, g. -/
namespace RecursiveGate
open CompiledCircuits TowerField Leaf LedgerRules.ChainCircuits HonestCodewords
open RecursiveVerifier.NodeText.WideChildren (Lq)
/-- shape with its list levels, steps, table (212 words a block), tree keys -/
structure Pw where
  s : RecursiveVerifier.NodeText.Sp
  As : Nat
  u : Lq
  r : List Lq
  en : Nat → Bool
  st : List Km
  w : ByteArray
  km : Nat → W4
namespace Pw
variable (p : Pw)
def g (i : Nat) : List K × Km := (viewX p.en p.st).1.getD i ([], dg [] 0, [])
def R (l : Nat) : Nat := ((p.u :: p.r).map (·.R)).getD l 0
/-- the segment that holds the root of tree l > 0 -/
def c : Nat → Nat | 0 => 2 * p.s.nb + 21 | l + 1 => c l + 2 + p.R l
def e : Nat := p.c (p.r.length + 1)
def rr (l : Nat) : Us := us ((List.range (3 * p.R l)).map fun j => (cwX (p.g (p.c l + 2 + j / 3)).2 3).getD (j % 3) 0)
def rt (l : Nat) : Dg := dg (p.g (if l = 0 then 1 else p.c l)).1 0
def t (a i : Nat) : UInt64 := let l := 2 ^ (8 - p.u.R); wt 212 p.w (i % l + l * a + 256 * (i / l))
def Y : List Tr × Bool := trW p.s p.km p.rr (us (cwX (p.g p.e).2 (2 * (p.s.r + 1)))) (us ((p.g (p.e + 1)).1.take (p.s.k1 + 1))) p.As p.u p.r p.t
end Pw
def noT : Tr := ⟨0, 0, 0, fun _ => .z, fun _ => #[]⟩
/-- The test of a proof whose trees have the numbers τ, τ + 1, .. -/
def honW (E : Array Cx) (find : UInt64 → Nat) (key : Dg) (τ : Nat) (p : Pw) : Bool := let y := p.Y
  (walkX E find key p.st).2 && p.e + 1 < (viewX p.en p.st).1.length && p.s.r < 1000 && y.2 && (List.range (p.r.length + 2)).all fun l => treeOk E find (τ + l) (y.1.getD l noT) (p.rt l)
end RecursiveGate
