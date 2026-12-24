-- Counterpart under static corruption: `MoulinMajority.Proof.TopClash`.
import Common.Hops.Proof.ToolsHold
import Moulin.Proof.Gauss.Core.Dom
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Adaptive.Static.Model.Steps
open Common.Hop Shared.Gauss
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

def clash : Win → State G → Box.X Bool
  | .forged no m σ, s => s.stored[no]?.elim (pure false) fun (_, key, _) => do
    let pk := key.pk (← call (Box.Ora.a key.rho)); let ok ← verify hash pk m σ; let mu ← digest hash pk m
    pure (decide (ok ∧ (∀ y ∈ s.sessions, y.1 = key.keyNo → s.Signed y.2.1 → y.2.2.1 ≠ m) ∧
      ¬ ∀ y ∈ s.sessions, y.1 = key.keyNo → s.Signed y.2.1 → y.2.2.2 ≠ mu))
  | _, _ => pure false
theorem fixed_digest' (O : Oracles) (pk : PK) (m : Bytes) : fixed O (digest hash pk m) = PMF.pure (Up.Table.mu O pk m) :=
  rfl
theorem pure_and_le (ok A B : Prop) [Decidable (ok ∧ A)] [Decidable (ok ∧ B)] [Decidable (ok ∧ A ∧ ¬ B)] :
    PMF.pure (decide (ok ∧ A)) true ≤ PMF.pure (decide (ok ∧ B)) true + PMF.pure (decide (ok ∧ A ∧ ¬ B)) true := by
  by_cases ok <;> by_cases A <;> by_cases B <;> simp [*]
theorem verdict_le (O : Oracles) (o : Win) (s : State G) :
    fixed O (adversaryWins false o s) true ≤ fixed O (adversaryWins true o s) true + fixed O (clash o s) true := by
  cases o with
  | forged no m σ =>
    simp only [clash, adversaryWins]
    cases s.stored[no]? with
    | none => exact le_self_add
    | some x =>
      obtain ⟨j, key, sh⟩ := x
      simp only [Option.elim, Up.fixed_bind, Up.fixed_call, PMF.pure_bind, fixed_digest', Up.fixed_pure, bind_true]
      rw [← Core.avg_add]
      refine Core.avg_mono fun ok => ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact pure_and_le _ _ _
  | key no k => exact le_self_add
  | shareModP no x => exact le_self_add
  | shareModQ no x => exact le_self_add
abbrev hostReal (G : Setup) := host (G := G) (mode realHooks fun _ _ _ => pure 0)
theorem split (A : Adversary G Win) :
    (game (adversaryWins false)).chance A ≤ (game (adversaryWins true)).chance A + (game clash).chance A := by
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have F (last : Win → State G → Box.X Bool) := tools.fixes _ _ _ _ _ _ _ Box.Ora.law (pure ((), GameState.init)) (hostReal G)
    (fun a z => last a z.2) A
  have e (last : Win → State G → Box.X Bool) : (game last).chance A =
      (lazy Box.Ora.law (play (pure ((), GameState.init)) (hostReal G) (fun a z => last a z.2) A) (fun _ => none) true).toReal :=
    (F last).2.1
  have := (F (adversaryWins false)).2.2
    (play (pure ((), GameState.init)) (hostReal G) (fun a z => adversaryWins false a z.2) A)
    (play (pure ((), GameState.init)) (hostReal G) (fun a z => adversaryWins true a z.2) A)
    (play (pure ((), GameState.init)) (hostReal G) (fun a z => clash a z.2) A) 1 0 ENNReal.one_ne_top ENNReal.zero_ne_top
    fun O => by
      simp only [play, pure_bind, one_mul, add_zero, Up.fixed_bind, bind_true]
      rw [← Core.avg_add]
      exact Core.avg_mono fun r => verdict_le O r.1 r.2.2
  rw [e, e, e]
  simpa only [ENNReal.toReal_one, one_mul, ENNReal.toReal_zero, add_zero] using this
end MoulinMajority.Adaptive
