import NistP.Small.Across.Fine
import NistP.Small.Across.Like
import NistP.Small.Text.Forget
/-! # The functions of fastp.h while something stands for the machine (statement of a step) -/
namespace NistP.Small.Across
variable [Routines] [Paces]
open NistP.Edge Text

/-- The runs are as the proofs on the stand-in ask; P neither defines nor names what the stand-in calls, and does not define symbol. -/
def ready (D : Dump) (symbol : String) (P : Program) (a n : ℕ) : Bool :=
  let runs := runsFor D a (min n D.form.size)
  fine runs && unnamed P symbol runs && P.funcs.all (avoids own ·.2.body) && !own (entry D a n).name &&
    P.data.all (·.2.all fun | .val _ (.fn f) => !own f | _ => true)

/-- P answers with the stand-in for symbol. -/
def Stands (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (symbol : String) (free : List ℕ) (rest : Option ℕ) (P : Program) (a n : ℕ) : Prop :=
  ready D symbol P a n ∧ AnswersOver C D R X (P.with symbol (stand (runsFor D a (min n D.form.size)) free rest)) a n
/-- And forgets d, k and the digest, but for the words of but. -/
def Drops (C : Curve) (D : Dump) (symbol : String) (free : List ℕ) (rest : Option ℕ) (P : Program) (a n : ℕ) (but : ℕ → Bool) : Prop :=
  ready D symbol P a n ∧ ∀ R (X : Format C.p) Y f J control, Obeys Y C D R X f → Leaves Y D J control →
    Forgets (P.with symbol (stand (runsFor D a (min n D.form.size)) free rest)) Y (entry D a n true) 27 (cellsOf (outBytes D.form.size a)) but

end NistP.Small.Across
