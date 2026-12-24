import Graupel.Proof.Strong.Release.Mus
import Graupel.Proof.Strong.Release.Outer
import Graupel.Proof.Tamper.Release.Outer
import Graupel.Proof.Tamper.Strong.Plan
/-! # Graupel after a steered key generation: the last steps of the outer games, on a record with no hashes -/
noncomputable section
namespace Graupel.Tamper.Strong.Top
open Common Common.Threshold Graupel.Out
open Graupel.Release (Entry)
variable {Z σ : Type} {V : Z → Type} {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- The game's verdict. -/
def judge (ora : (z : Oracle) → Prog Z V z.Ans) (f : Forgery types) (s : (Conf F T N × σ) × List Entry) : Prog Z V Bool :=
  Graupel.Release.Marks.Up.judge F T N ora f (s.1, blank s.2)
/-- The verdict with the test on the hashed inputs. -/
def checked (f : Forgery types) (s : (Conf F T N × Seen E) × List Entry) : Prog Cell Cell.Ans Bool :=
  Graupel.Release.Marks.Up.checked F T N f (s.1, blank s.2)
/-- The last step of the game with fresh coins. -/
def last1 (strict : Bool) (f : Forgery types) (s : (Conf F T N × Seen E) × List Entry) : Prog Cell Cell.Ans Bool :=
  Graupel.Release.Marks.Up.last1 F T N strict f (s.1, blank s.2)
end Graupel.Tamper.Strong.Top
