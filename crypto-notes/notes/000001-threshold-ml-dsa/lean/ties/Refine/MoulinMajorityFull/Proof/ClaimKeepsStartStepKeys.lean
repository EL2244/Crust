import Refine.MoulinMajorityFull.Proof.StartOpen
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Shared.Games
variable {G : Setup} {β : Type}

theorem setup_keys (K : Kem) (d : Duty G) (H : Here G) (k' : Party G → Bytes) :
    (setup K d).run { H with keys := k' } = (setup K d).run H := by
  unfold setup
  simp only [lift, StateT.run_bind, StateT.run_get, StateT.run_lift, LawfulMonad.bind_assoc, pure_bind]
  congr 1; funext a
  cases a with
  | none => rfl
  | some u =>
    simp only [lift, StateT.run_bind, StateT.run_lift, LawfulMonad.bind_assoc, pure_bind]
    congr 1; funext x
    split_ifs
    all_goals first
      | rfl
      | (simp only [lift, StateT.run_bind, StateT.run_lift, LawfulMonad.bind_assoc, pure_bind]
         congr 1; funext o
         cases o <;> rfl)

theorem startRun_keys (K : Kem) (d : Duty G) (rest : Last (PrepResult G) → Run G β) (H : Here G) (k' : Party G → Bytes) :
    (startRun K d rest).run { H with keys := k' } = (startRun K d rest).run H := by
  unfold startRun
  rw [StateT.run_bind, StateT.run_bind, setup_keys]
end Refine.MoulinMajorityFull
