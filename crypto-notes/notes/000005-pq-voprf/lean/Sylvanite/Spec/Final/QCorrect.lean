import Sylvanite.Spec.Final.Correct
/-! The games of Correct.lean for a chooser that runs in a model `M`, for example with superposition
queries. The honest parties stay classical. -/
namespace Sylvanite.Final
open Model
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R}

/-- At most `n` hash queries on every path. -/
def Model.Asks {α} (A : M.Prog α) (n : ℕ) : Prop := A.Cost (Sum.elim M.cost fun _ => 1) n

namespace Scheme
variable (S : Scheme Q R Leak) (ok : Bytes → List Bytes → Prop)

open Classical in
/-- As `honest`. -/
noncomputable def honestIn (A : (seed pk : Bytes) → M.Prog (Bytes × List Bytes)) : M.Prog Bool := do
  let seed ← Comp.coin S.seed
  let some (sk, pk) := (← hon (S.keyGen seed)).2 | pure false
  let (tag, xs) ← A seed pk
  hon (if ok tag xs then S.checked sk pk tag xs else pure true)

/-- As `blinds`. -/
noncomputable def blindsIn (A : M.Prog (Load × Bytes × List Bytes)) : M.Prog Bool := do
  let c ← A
  hon (S.blinds ok (pure c))

end Scheme
end Sylvanite.Final
