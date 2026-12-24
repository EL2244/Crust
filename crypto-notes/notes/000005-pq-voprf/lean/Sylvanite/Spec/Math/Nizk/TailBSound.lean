import Sylvanite.Spec.Lemmas.Math.Nizk.TailBSound
/-! The rows and the table of tail B extracted from the committed leaves. -/
open Polynomial ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk

namespace TailB
variable {F St X Con Grp : Type} [Field F] [DecidableEq F] [Fintype F] [Inhabited X] [Fintype X] [Fintype Con]
  [DecidableEq Con] [Fintype Grp] {m k l η nz ρ nb dq : ℕ} (T : TailB F St X Con Grp m k l η nz ρ nb dq)
/-- The rows extracted from the committed leaves, `Γ` and `C`. -/
noncomputable def extP (f : ℕ → Option (Leaf F (Row m ρ nb) η))
    (ms : List (Msg F (k + l) η nz ρ dq)) (xs : List X) : Row m ρ nb → F[X] :=
  extRows (2 ^ T.logN) T.pt f (T.chalΓ xs) (getC ms)

/-- The extracted table: the values of the `W` rows on `Ω`. -/
noncomputable def extW (f : ℕ → Option (Leaf F (Row m ρ nb) η))
    (ms : List (Msg F (k + l) η nz ρ dq)) (xs : List X) : Fin m → Fin k → F :=
  fun i c => (T.extP f ms xs (.inl (.inl i))).eval (T.ω c)

end TailB
end Sylvanite.Nizk
