-- Counterpart under static corruption: `MoulinMajority.Proof.TopClashWorld`.
import MoulinMajority.Adaptive.Static.Proof.TopClashLog
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

def GoodT (q : StateT (State G) X β) : Prop := ∀ s, Good s (q.run s)
theorem goodT_pure (b : β) : GoodT (G := G) (pure b) := fun _ => good_pure b rfl
theorem goodT_bind {q : StateT (State G) X α} {f : α → StateT (State G) X β} (hq : GoodT q) (hf : ∀ a, GoodT (f a)) :
    GoodT (q >>= f) := fun s => by
  rw [StateT.run_bind]
  exact good_bind (hq s) fun r => hf r.1 r.2
theorem goodT_map {q : StateT (State G) X α} (f : α → β) (hq : GoodT q) : GoodT (f <$> q) := by
  rw [map_eq_pure_bind]
  exact goodT_bind hq fun a => goodT_pure _
structure ModeGood (μ : Mode G (StateT (State G) X)) : Prop where
  table : ∀ w, GoodT (μ.table w)
  dith : ∀ w a, GoodT (μ.dither w a)
  takes : ∀ t j, GoodT (μ.takes t j)
  first : ∀ w a κ, GoodT (μ.firstCommit w a κ)
  enter : ∀ e, GoodT (μ.enter e)
  after : ∀ x, GoodT (μ.online x)
theorem modeGood_real : ModeGood (G := G) (mode realHooks fun _ _ _ => pure 0) where
  table _ _ := good_map fun _ => rfl
  dith _ _ _ := good_map fun _ => rfl
  takes _ _ _ := good_pure _ rfl
  first _ _ _ _ := good_map fun _ => rfl
  enter e s := good_enter e s
  after x s := good_stateAnswer x s
variable {μ : Mode G (StateT (State G) X)} (hμ : ModeGood μ)
include hμ
theorem goodT_pass (w : World G) (a : PrepRun G) (κ : PrepResult G) : GoodT (w.commit μ a κ) := by
  unfold World.commit
  cases a.transcript.sid with
  | none => exact goodT_pure _
  | some I =>
    dsimp only [Option.elim]
    split_ifs
    · exact goodT_bind (goodT_pure _) fun _ => goodT_map _ (hμ.enter _)
    · exact goodT_bind (goodT_map _ (hμ.first _ _ _)) fun _ => goodT_map _ (hμ.enter _)
theorem goodT_settleW (w : World G) (c : ℕ) (a : PrepRun G) (p : PreCommit G (PrepResult G)) : GoodT (w.settle μ c a p) := by
  cases p with
  | done κ => exact goodT_pass hμ _ _ _
  | send s k => exact goodT_pure _
  | fail => exact goodT_pure _
  | ask x k => exact goodT_pure _
theorem goodT_answer (ρ : Task G → Plan) (x : Move G) (w : World G) : GoodT (answer ρ μ x w) := by
  cases x with
  | online y => exact goodT_map _ (hμ.after y)
  | look => exact goodT_pure _
  | abort c =>
    dsimp only [answer]
    split <;> exact goodT_pure _
  | start j t =>
    dsimp only [answer]
    refine goodT_bind (hμ.takes t j) fun b => ?_
    split_ifs
    · exact goodT_settleW hμ _ _ _ _
    · exact goodT_pure _
  | reply c r p =>
    dsimp only [answer]
    repeat' (first | exact goodT_pure _ | exact goodT_settleW hμ _ _ _ _ | exact goodT_map _ (hμ.table _) | exact hμ.dith _ _ | refine goodT_bind ?_ fun _ => ?_ | split)
end MoulinMajority.Adaptive
