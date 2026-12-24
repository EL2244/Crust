import Aggregate.Statement
/-! # Relations that hold the digest relation itself

If the outer relation implies that each digest opens to a valid signature, the inner game is won only under a wide trapdoor. This is the
case of one proof with a digest, where the proof system's error is then paid once. The reductions draw the table whole, and
`Statement.LazyShown` has the form on demand. -/
namespace Aggregate
open Common Form
variable (Γ : Scheme) [Inhabited Γ.Sig] (Place : Type) [Fintype Place] (D : DigestScheme Place) (F : Form Γ D) (U : ℕ)
  (M : F.Machine U)
/-- A player wins the inner game of a faithful relation only where the trapdoor's noise is too wide. -/
def InnerEmpty : Prop :=
  ∀ narrow, D.Binds narrow → F.Faithful → ∀ Z : F.Player (Option F.Candidate), inner Z ≤ D.wide narrow
/-- **One proof with a digest, by extraction.** The extraction error stands once, and no inner game is left. -/
def PaidOnce : Prop := ∀ addr : Γ.PK → Place, (∀ o e, F.place o e = addr e.1) → ∀ narrow, D.Binds narrow → F.Faithful →
  let aim (u : Fin U) (pk : Fin U → Γ.PK) := addr (pk u)
  advantage M ≤ unextracted M + ∑ u, (D.gap (tester M (aim u) (· = u) F.proof.rel) +
    Γ.euf .closed (forger M (aim u) (· = u) u) + D.wide narrow)
end Aggregate
