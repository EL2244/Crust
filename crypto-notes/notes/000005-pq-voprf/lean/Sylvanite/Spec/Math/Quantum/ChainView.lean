import Sylvanite.Spec.Lemmas.Math.Quantum.ChainView
/-!
Virtual links. Every challenge class gets a second, hidden output, and the next chain value is keyed by it; the
challenges of a proof are read from partial tables.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Privacy Quantum
variable {St Msg Part Leaf X D Lk : Type}
/-- The linked oracle: absorbed messages carry a link, and streams return one. -/
abbrev QL (St Msg Leaf D Lk : Type) := Q St (Lk × Msg) Leaf D
abbrev AL (St Msg Leaf D X Lk : Type) : QL St Msg Leaf D Lk → Type :=
  Ans St (Lk × Msg) Leaf D (X × Lk)
abbrev PL (St Msg Leaf D X Lk : Type) := Quantum.Part (AL St Msg Leaf D X Lk)

/-- The proof system's oracle, read from a linked oracle. -/
def Oracle.link {m : Type → Type*} [Monad m] (O : Oracle m St (Lk × Msg) Leaf D (X × Lk)) :
    Oracle m St Msg Leaf D X where
  hash
    | .init st => O.hash (.init st)
    | .root a b => O.hash (.root a b)
    | .absorb i h mi => O.xof (.chal i h) >>= fun o => O.hash (.absorb i h (o.2, mi))
    | .leaf i v => O.hash (.leaf i v)
    | .node i a b => O.hash (.node i a b)
  xof q := Prod.fst <$> O.xof q

abbrev PL.H (p : PL St Msg Leaf D X Lk) : HTab St (Lk × Msg) Leaf D := fun q => p (.inl q)
variable [Fintype X] [Nonempty X]
/-! ### Challenges of a proof from partial tables -/

/-- The challenges of a proof, read from partial tables. -/
def chals (O : Oracle Option St Msg Leaf D X) (st : St) (π : Proof Msg Part D) : List X :=
  ((do
    let h₀ ← O.hash (.init st)
    let h₁ ← O.hash (.root h₀ π.rt)
    Iop.replay O h₁ [] π.msgs).map Prod.snd).getD []

end Sylvanite.Nizk
