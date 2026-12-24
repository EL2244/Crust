import Aggregate.Statement.QuantumBuilt
/-! # The database in a short register

The register of `Statement.QuantumBuilt` has a cell for each input of the hash. Here it holds databases of at most `s`
entries alone, so it has the size of a list of `s` pairs of an input and a value. Each operation is cut to that register,
after a test that it does not leave it. On the named program at `s = q + n` the distribution stays.

Limits. The claims bound the size of the register and no cost. The test is written over all long databases and serves
to keep each operation an instrument. A layer is cut as one matrix, since its factors leave the short register. -/
noncomputable section
namespace Aggregate.Quantum
open Classical Common Function Matrix _root_.Quantum
open _root_.Quantum.Extract (DB db empty)
variable {C Y Q α β : Type} [Fintype C] [LinearOrder C] [Fintype Y] {S : Regs} {A : Q → Type} (s : ℕ)

variable (C Y) in
/-- Databases of at most `s` entries. -/
abbrev Short := {D : DB C Y // (Finset.univ.filter fun c => D c ≠ none).card ≤ s}
variable (C Y S) in
/-- The registers `S` with a short database beside them, and their place among the long ones. -/
abbrev shortRegs : Regs := { X := S.X, V := S.V, W := S.W × Short C Y s, K := S.K }
@[inherit_doc shortRegs]
def widen (z : (shortRegs C Y S s).Basis) : (Extract.regs S C Y).Basis := (z.1, z.2.1, z.2.2.1, z.2.2.2.1)
/-- The tree on the short register. An operation first tests that it keeps the basis state within `s` entries. If the test
fails, it changes nothing and goes on as after its first outcome. -/
def shorten : Tree (Extract.regs S C Y) Q A α → Tree (shortRegs C Y S s) Q A α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => shorten (k b)
  | .ask x k => .ask x fun r => shorten (k r)
  | .act m op k =>
    let stays z := ∀ i z', op i z' (widen s z) ≠ 0 → z' ∈ Set.range (widen s)
    .act (m + 1) (Fin.cons (diagonal fun z => if stays z then 0 else 1) fun i =>
      (op i).submatrix (widen s) (widen s) * diagonal fun z => if stays z then 1 else 0)
      (Fin.cons (shorten (k 0)) fun i => shorten (k i))
  | .layer l f k => .layer l f (shorten k)

/-- **Short.** The register has no more states than a list of `s` pairs, the counts stay, and the named program keeps its
distribution. -/
def Shortens (C V W : Type) [Fintype C] [LinearOrder C] [Fintype V] [Inhabited V] [AddCommGroup V] [Fintype W] (K : ℕ)
    (α β : Type) (A : Q → Type) : Prop :=
  (∀ s, Fintype.card (Short C V s) ≤ (Fintype.card C * Fintype.card V + 1) ^ s) ∧
  (∀ s (B : Tree (dbRegs C V W K) Q A β) o (ok : Prog Q A V → Prop) t e h, B.Caps o ok t e h →
    Tree.Caps (S := shortRegs C V (regs C V W K) s) o ok (shorten s B) t e h) ∧
  ∀ (out : α → (C → Option V) → DB C V → β) (p : Program C V W K Q A α) ψ ok (q d n t e : ℕ), mass ψ = 1 →
    Spends ok p q d n t e → let B := named out p (fun _ => none) ∅
    Same (B.shadow (empty ψ)) ((shorten (q + n) B).shadow (empty ψ ∘ widen (q + n)))
end Aggregate.Quantum
