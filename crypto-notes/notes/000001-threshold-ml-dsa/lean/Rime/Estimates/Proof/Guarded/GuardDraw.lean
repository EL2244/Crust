import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVal
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Estimates.Model.Functions
import Rime.Estimates.Proof.Rest
import Shared.Circuit.Base1
open Common.Hop
noncomputable section
namespace Rime.Estimates.Strict
open Classical Function Shared.Games Common
open scoped ENNReal
theorem use_countable (u : Use) : Countable u.Ans := by cases u <;> infer_instance
theorem fixed_play {I Q α Z σ : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) (f : Prog Z V (I × σ))
    (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (A : I → Prog Q R α) : fixed g (play f h l A) true =
      avg (fixed g f) fun y => val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) (A y.1) y.2 := by
  rw [play, fixed_bind, bind_true]; exact congrArg _ (funext fun y => fixed_run ..)
theorem fixed_ind {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (b : Bool) : fixed g (pure b) true = indB b := by
  rw [fixed_pure, ← avg_true, avg_pure]
end Rime.Estimates.Strict
