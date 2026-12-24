import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Plan
import JointTest.Quantum.Proof.Pass
import Common.Hops.Proof.ExpandA.Exact
import Common.KeyOnly.Proof.Fixed
import Common.OracleGames.Proof.WholeTop
import Glaze.Game.Quantum.Proof.Argument.Tables
/-! # Chances as means over fixed tables -/
namespace Glaze.Game.At228.Quantum.Argument.Tables
export Glaze.Game.Quantum.Argument.Tables (Has val_congr)
end Glaze.Game.At228.Quantum.Argument.Tables
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Tables
open Common hiding Vec box
open Common.Hop Function Classical
open _root_.Quantum.Extract (Call)
open scoped ENNReal

/-! ## The worlds at fixed tables -/
variable {Γ : Setting} {α β : Type}
abbrev Both (Γ : Setting) := Apart Γ ⊕ Cell Γ
abbrev Both.Ans : Both Γ → Type := Two Apart.Ans fun _ => Dig
def Both.law : (z : Both Γ) → PMF (Both.Ans z) := laws Apart.law fun _ => Common.unif Dig
instance (z : Both Γ) : Countable (Both.Ans z) := by
  rcases z with (z | z) | z
  · cases z <;> infer_instance
  all_goals infer_instance
/-- The answers to all calls of a front, where an extraction gives nothing. -/
def answers (g : (z : Both Γ) → Both.Ans z) : (x : Call (Cell Γ) (Tag Γ) (Apart Γ)) → x.Reply Dig Apart.Ans
  | .hash c => g (.inr c) | .extract _ => none | .other z => g (.inl z)
theorem has_truly (F : _root_.Quantum.Extract.Front (Uses Γ) Prop (Cell Γ) (Tag Γ) Dig (Apart.Ans (Γ := Γ)) β) (D : Plays Γ) (E : β → Prop) :
    Has Both.law (truly F D E) fun g => val (fun x s => fixed (answers g) (F.host x s))
      (fun a s => mean (fixed (answers g) (F.last a s)) fun b => ind (E b)) D F.start := by
  refine ⟨(fun b => decide (E b)) <$> (F.run D).via fun | .hash c => call (Sum.inr c) | .extract _ => pure none | .other x => call (Sum.inl x),
    ?_, fun g => ?_⟩
  · rw [truly, Env.Pr, Env.law_random, lazy_map, lazy_map, ExpandA.Swap.lazy_aside, ← mean_ind_true, map_true, mean_map]
    refine congrArg (fun f => (mean _ f).toReal) (funext fun b => ?_)
    by_cases h : E b <;> simp [indB, h]
  · rw [Hop.fixed_map, KeyOnly.fixed_via g _ (answers g) (fun x => by cases x <;> rfl), map_true, _root_.Quantum.Extract.Front.run, Hop.fixed_bind,
      fixed_serve, avg_bind]
    refine congrArg (mean _) (funext fun r => congrArg (mean _) (funext fun b => ?_))
    by_cases h : E b <;> simp [indB, h]
/-- The same for a world of the argument, whose verdict is the result. -/
theorem has_world {σ : Type} (C : Finset (Party Γ.ρ)) (cap : ℕ) (run : Uses' Γ σ) (s : σ) (D : Plays Γ) :
    Has Both.law (truly (world₄ C cap run s fun a _ => a) D id) fun g =>
      val (fun x s => fixed (answers g) (serving C cap (fun z s => (·, s) <$> s.1.read z) run x s)) (fun a _ => indB (decide a)) D ({}, {}, s) :=
  (has_truly (world₄ C cap run s fun a _ => a) D id).congr fun _ => val_congr (fun _ _ => rfl)
    (fun a _ => (mean_pure a _).trans (by by_cases h : a <;> simp [indB, h])) _ _

end Glaze.Game.At228.Quantum.Argument.Tables
