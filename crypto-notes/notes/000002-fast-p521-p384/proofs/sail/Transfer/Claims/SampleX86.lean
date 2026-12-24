import Transfer.SmallX86
import NistP.Small.X86.Program.Code
/-! # The calls whose premises are shown to hold -/
namespace Compose.X86
open NistP Isa Isa.Core Isa.X86 NistP.Small NistP.Small.X86

/-! ## Statements (trusted) -/

def sample (D : Dump) : List NistP.Small.Run := (List.range 19).map D.run ++ [digestRun D 0, digestRun D D.form.size, wipeRun D] ++ ((D.pieces 0).take 1).map (writerRun D ·.1)
def owned (D : Dump) : List NistP.Small.Run := D.own.map D.run
def methods (D : Dump) : List NistP.Small.Run := [D.run 1, D.run 17]
def further (D : Dump) : List NistP.Small.Run := ([extraSecrets, extraPublics, extraOutputs].flatMap (·.take 2)).map D.run ++ [0, 65].map fun l => (D.strided l).run 98

/-! ## Proofs -/

def tried (spots : List ℕ) (F : Field) (r : NistP.Small.Run) : Bool := callOk machine sysV spots (2 ^ 20) ((Loc.mxcsr, 2 ^ 16) :: [Loc.cf, Loc.zf, Loc.sf, Loc.of].map (·, 2)) (call machine F r)
theorem each {α} {l : List α} {q : α → Bool} (n : ℕ) (h : l.length ≤ n) (a : ∀ i < n, l[i]?.all q = true) : ∀ x ∈ l, q x = true := fun x m =>
  let ⟨i, e⟩ := List.getElem?_of_mem m; by simpa [e] using a i (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 e).1 h)

end Compose.X86
