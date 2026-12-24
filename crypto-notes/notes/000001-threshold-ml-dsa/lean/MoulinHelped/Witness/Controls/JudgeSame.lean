import MoulinHelped.Witness.Controls.JudgeSpec
noncomputable section
namespace MoulinHelped.Ablation.Judge
open Classical Finset
variable {G : Setup}

theorem judgeC_true (ρ : ℕ) (p : Selector G) (S : List (Party G)) (x : Party G → MoulinMajority.Vals) :
    ∀ n named, judgeC true true ρ p S x n named = blameByDecoding ρ p S x n named := by
  intro n
  induction n with
  | zero => intro named; rfl
  | succ n ih =>
    intro named
    simp only [judgeC, blameByDecoding, if_true, true_and, ih]
    rfl

theorem noteC_true (ρ : ℕ) (p : Selector G) (S : List (Party G)) (y : Finding G) :
    noteC true true true ρ p S y = Selector.note ρ p S y := by
  simp only [noteC, Selector.note, judgeC_true, if_true]
  rfl

theorem noteC_fun (ρ : ℕ) : (noteC true true true ρ : Selector G → List (Party G) → Finding G → Selector G) = Selector.note ρ :=
  funext fun p => funext fun S => funext fun y => noteC_true ρ p S y

theorem lifeC_iff (ρ : ℕ) (L K : Finset (Party G)) (n : ℕ) (p : Selector G) :
    LifeC (Selector.note ρ) ρ L K n p ↔ History ρ L K n p := by
  constructor
  · intro h
    induction h with
    | start => exact .start
    | @picks n p z _ ih => exact .picks z ih
    | @signs n p _ ih => exact .signs ih
    | @chance n p S z _ hS ih => exact .chance z ih hS
    | @fails n p W S y z b _ hW hWS hSA hy ih => exact .fails z b ih hW hWS hSA hy
  · intro h
    induction h with
    | start => exact .start
    | @picks n p z _ ih => exact .picks z ih
    | @signs n p _ ih => exact .signs ih
    | @chance n p S z _ hS ih => exact .chance z ih hS
    | @fails n p W S y z b _ hW hWS hSA hy ih => exact .fails z b ih hW hWS hSA hy

theorem sureC_iff : SureC true true true 0 ↔ SelectionSound := by
  unfold SureC SelectionSound
  simp only [noteC_fun, lifeC_iff, add_zero]
theorem boundedC_iff : BoundedC 0 ↔ SelectionBound := by
  unfold BoundedC SelectionBound
  simp only [add_zero]

theorem same : Same := ⟨fun _ ρ p S x n named => judgeC_true ρ p S x n named, fun _ ρ p S y => noteC_true ρ p S y,
  fun _ ρ L K n p => lifeC_iff ρ L K n p, sureC_iff, boundedC_iff⟩
end MoulinHelped.Ablation.Judge
