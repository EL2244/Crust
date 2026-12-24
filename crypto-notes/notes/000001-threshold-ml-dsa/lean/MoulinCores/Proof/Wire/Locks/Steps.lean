import MoulinCores.Proof.Wire.Locks.Forms

/-! # The steps from pads to locks -/
noncomputable section
namespace MoulinCores.Wire.Locks
open Common Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party)

/-- Equal until a call in the log holds the true keys. -/
def Until : Prop := ∀ D : Env R, winOn (padBoard C C') D ≤ win C C' [.secrets, .inner] .early D + lose C C' [.secrets, .inner] .early D
/-- The last values of the last sender are uniform. -/
def Inner : Prop := ∀ D : Env R, win C C' [.secrets] .early D ≤ win C C' [.secrets] .mid D ∧ lose C C' [.secrets] .early D ≤ lose C C' [.secrets] .mid D
/-- The board with locks, with the secrets of the keeper apart in cells. -/
def Joined : Prop := ∀ D : Env R, win C C' [.secrets] .mid D ≤ winOn (lockBoard C C') D
/-- The sums of the keeper apart are drawn first. -/
def SumsFirst : Prop := ∀ D : Env R, lose C C' [] .mid D ≤ lose C C' [.blinds] .last D
/-- The calls of `Hash` and the messages. -/
def counted : Post R → Bool | .fix .. => false | _ => true
/-- Each call of `Hash` and each message adds at most `ε`. -/
def Rare (ε : ℝ) : Prop := ∀ (D : Env R) (n : ℕ), Law.Calls counted D n → lose C C' [] .last D ≤ n * .ofReal ε

end MoulinCores.Wire.Locks
