import Glaze.Game.Quantum.Databases.Statement
import Quantum.Extract.Proof.CellsEnter
/-! # Sets that are graded and not monotone -/
noncomputable section
namespace Glaze.Game.Quantum.Databases.Witness
open Classical Common Function _root_.Quantum _root_.Quantum.Extract
variable {Y W : Type} [Inhabited Y] [Inhabited W]

/-- Bad: the first cell holds the default value, and the second does not. -/
def lone (_ : List (Unit × Option Bool)) (D : DB Bool Y) : Prop := D true = some default ∧ D false ≠ some default
/-- Unlucky: the value `w₁` if the second cell holds the default value, and else the default value. -/
def named (w₁ : W) (_ : ℕ) (w : W) (D : DB Bool Y) : Prop := w = if D false = some default then w₁ else default
/-- For digests of any size and challenges with at least two values, `Graded` holds with positive shares at all counts. A new entry can make a database bad, can
make it good again, and can make an unlucky value lucky. -/
def Changing : Prop := ∀ (Y W : Type) [Fintype Y] [Inhabited Y] [Fintype W] [Inhabited W] (w₁ : W) n k l, w₁ ≠ default →
  let ρ : ℝ := 1 / Fintype.card Y; let ε : ℝ := 1 / Fintype.card W; let D₀ : DB Bool Y := fun _ => none
  let D₁ := update D₀ true (some default)
  0 < ρ ∧ 0 < ε ∧ Graded (fun _ (_ : Y) => ()) lone (named w₁) n k l ρ ε ∧ (¬ lone [] D₀ ∧ lone [] D₁) ∧
    (D₁ false = none ∧ ¬ lone [] (update D₁ false (some default))) ∧
    named w₁ 0 default D₀ ∧ ¬ named w₁ 0 default (update D₀ false (some default))
theorem share_one [Fintype Y] (v : Y) : Textbook.pr (unif Y) (· = v) = 1 / Fintype.card Y := (share_eq _).trans (by simp)
theorem changing : Changing := by
  intro Y W _ _ _ _ w₁ n k l hw ρ ε D₀ D₁
  have hρ : 0 < ρ := one_div_pos.2 card_pos'
  have hε : 0 < ε := one_div_pos.2 card_pos'
  refine ⟨hρ, hε, ⟨⟨hρ.le, hε.le⟩, by simp [lone], fun _ _ _ => id, fun _ _ => (share_one _).le,
    fun E c D N _ hc _ _ => ⟨(· = default), (share_one _).le, fun y hy => ?_⟩⟩, ?_⟩
  · cases c <;> simp [lone, named, hc, hy]
  · simp [lone, named, D₀, D₁, hw.symm]
end Glaze.Game.Quantum.Databases.Witness
