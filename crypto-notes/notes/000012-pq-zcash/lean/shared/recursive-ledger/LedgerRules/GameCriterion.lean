import LedgerRules.GameMeaning
import LedgerRules.Leak
/-! The criterion: games and privacy clauses at the allowed leakage. -/
namespace LedgerRules
/-- lax: the reasons of refusal that the core declares lax. -/
def Criterion (D : Design) (mde : Mode) (lax : Nat) (lo hi : Int) (z : Nat) (calls : Game → Finder D) : Prop :=
  let d : AllowedLeakage.Decl := { wait := (D Term symOps).wait, lag := (D Term symOps).lag, lax }
  Passes D mde (admBase d) admPlus (leakBaseD d) (leakBasePlus d) lo hi z calls
/-- The criterion for any claim 'leaks no more than the allowed leakage': equal laws, not only equal supports. -/
def EqualLaws (D : Design) (mde : Mode) (lax : Nat) (lo hi : Int) (z : Nat) (calls : Game → Finder D) : Prop :=
  let d : AllowedLeakage.Decl := { wait := (D Term symOps).wait, lag := (D Term symOps).lag, lax }
  Criterion D mde lax lo hi z calls ∧ Rerun D mde admPlus ∧ Count D mde (admBase d) (leakBaseD d) ∧ Count D mde admPlus (leakBasePlus d)
/-- The four privacy notions, on the plain runs in which the tally refuses nothing. -/
def Notions (D : Design) (lax : Nat) : Prop :=
  let d : AllowedLeakage.Decl := { wait := (D Term symOps).wait, lag := (D Term symOps).lag, lax }
  LInd D (taken d) ∧ NotePriv D (taken d) ∧ NotePrivOOB D (taken d) ∧ SpendUnlink D (taken d)
end LedgerRules
