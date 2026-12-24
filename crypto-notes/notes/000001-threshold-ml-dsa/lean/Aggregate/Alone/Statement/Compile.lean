import Aggregate.Outer.Statement.Compile

/-!
# Compilation of the inner proof

The claim takes a system of cells that meets the counting rules (`Meets`), a verifier with at most `c` calls, and an
extractor that fails only on the system's bad event (`Fails`). An input of the hash holds at most `β` digests, a value
hits a given digest with chance `r2`, and a round errs with `κ`. Then extraction fails with chance at most
`h κ + (β + 1) h^2 r2 / 2` after `h` classical calls of prover and verifier, and at most `yBound^2` after calls in
superposition.
-/

noncomputable section
namespace Aggregate.Alone
open Classical Aggregate.Iop.Oracle Aggregate.Outer

/-- Both bounds, where `n` counts the prover's classical calls, and `q` its calls in superposition in `d` layers. -/
def Bounds {C V Stmt : Type} [Fintype C] [Fintype V] [Nonempty V] (X : Compiled C V Stmt) (N : Nums) (c : ℕ) : Prop :=
  (X.system.Extracts fun n => (n + c) * N.κ + (N.β + 1) * (n + c) ^ 2 * N.r2 / 2) ∧
    ∀ [AddCommGroup V] (a e : ℝ), 0 < a → 0 < e →
      Quantum.QExtracts X.system X.extract fun q d n => yBound N q d (n + c) ((n + c) * N.κ) a e ^ 2

/-- **Compilation.** For any family of chains over a database that meets the counts of `Meets`, let a failure of the
extractor show a collision or a chain whose last value ends doom. Then both bounds hold. -/
def Compile : Prop :=
  ∀ (C V : Type) [Fintype C] [Fintype V] [Nonempty V] (S : System C V) (N : Nums) (Stmt : Type)
    (X : Compiled C V Stmt) (c : ℕ), Meets S N → N.Ok → X.Fails c (fun _ D => S.PP D) → Bounds X N c

end Aggregate.Alone
