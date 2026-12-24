import Quantum.Extract.Statement
/-! # Small players with exact chances, and controls

The oracle has one cell with values in a finite group Y of order N, and the mark of a value is the value itself. -/
noncomputable section
namespace Quantum.Extract.Wit
open Classical Common Matrix
variable (Y : Type) [Fintype Y] [AddCommGroup Y] [Inhabited Y] {T α : Type}
/-- One slot, whose answer lies in Y. -/
def one : Regs := { X := Unit, V := Y, W := Unit, K := 1 }
abbrev Quiet : Empty → Type := fun _ => Unit
abbrev Small (T α : Type) := Player (one Y) Unit T Y Quiet α
variable {Y}
def holding (y : Y) : (one Y).Basis := (fun _ => (), fun _ => y, ())
def start (z : (one Y).Basis) : ℂ := if z = holding 0 then 1 else 0
/-- One quantum query, and a measurement of the answer. The simulator does not record such a query. -/
def reading (k : Y → Small Y T α) : Small Y T α := .layer Finset.univ (fun _ => .ask (.hash ()) .ret) <|
  measuring (fun y => diagonal fun z => if z = holding y then 1 else 0) k
variable (Y)
/-- A classical query, a commitment to its value, and the extracted point as the output. -/
def opened : Small Y Y (Option Unit) := .ask (.hash ()) fun y => .ask (.extract y) .ret
/-- The same with a quantum query. -/
def found : Small Y Y (Option Unit) := reading fun y => .ask (.extract y) .ret
/-- A blind player: it reads the cell again after the extraction, and says whether the value has changed. -/
def checked : Small Y Y Bool := reading fun y => .ask (.extract y) fun _ => .ask (.hash ()) fun y' => .ret (y' ≠ y)
/-- A commitment before any query, under a mark that each value has. -/
def early : Small Y Unit Unit := .ask (.extract ()) fun _ => .ask (.hash ()) fun _ => .ret ()
def pr (E : α → Prop) (p : Prog Empty Quiet α) : ℝ := chance (fun x (_ : Unit) => x.elim) () (fun r => E r.1) p
def value : Unit → Y → Y := fun _ y => y
abbrev none' : Empty → Bool := fun _ => false

/-- On classical queries extraction is exact. After a quantum query it succeeds with chance (1 - 1/N)². It changes what a
blind player sees with chance 4 (N - 1)³/N⁴, so the order sqrt γ of the distance of roots in Gentle is reached. -/
def Lives : Prop := ∀ (Y : Type) [Fintype Y] [AddCommGroup Y] [Inhabited Y], let N : ℝ := Fintype.card Y
  mass (start (Y := Y)) = 1 ∧ Rare (value Y) (1 / N) ∧
  (Fits none' 0 0 0 1 1 (opened Y) ∧ pr (· = some ()) (simulated (value Y) (opened Y) start) = 1) ∧
  (Fits none' 0 1 1 0 1 (found Y) ∧ pr (· = some ()) (simulated (value Y) (found Y) start) = (1 - 1 / N) ^ 2) ∧
  Fits none' 0 1 1 1 1 (checked Y) ∧ Blind (checked Y) ∧ pr (· = true) (real (checked Y) start) = 0 ∧
    pr (· = true) (simulated (value Y) (checked Y) start) = 4 * (N - 1) ^ 3 / N ^ 4
/-- A player that reads the extracted point breaks the bound of Gentle. -/
def NeedsBlind : Prop := ¬ Textbook.Close (pr (· = some ()) (real (opened (ZMod 128)) start))
  (pr (· = some ()) (simulated (value _) (opened (ZMod 128)) start)) (8 * (0 + 1) * √(1 * (1 / 128))) 0
/-- At a γ that is too small for the marks, both bounds fail. -/
def NeedsRare : Prop :=
  ¬ Textbook.Close (pr (· = true) (real (checked (ZMod 2)) start)) (pr (· = true) (simulated (value _) (checked (ZMod 2)) start))
    (8 * (1 + 1) * √(1 * (1 / 4096))) 0 ∧
  Fits none' 0 0 0 1 1 (early (ZMod 2)) ∧ 8 * (0 + 1) ^ 2 * ((0 + 1) * (1 / 64) + 1 * (1 / 64)) <
    pr (fun r => Missed (fun _ _ => ()) r.2.1 r.2.2) (simulated (fun _ _ => ()) (logged (early (ZMod 2)) [] []) start)
end Quantum.Extract.Wit
