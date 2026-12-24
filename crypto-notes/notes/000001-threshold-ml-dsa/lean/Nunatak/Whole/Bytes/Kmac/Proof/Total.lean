import Nunatak.Whole.Bytes.Kmac.Proof.Join
import Nunatak.Whole.Kmac.Proof.Total
/-! # The queries of the solvers that the forgery bounds over bytes name -/
noncomputable section
namespace Nunatak.Whole.Bytes.Kmac
open Classical Function Common Common.Channels Nunatak.Protocol Nunatak.Engine
open Nunatak.Whole.Kmac (fewer outer_reads)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

theorem gap : Gap := fun G κ L L' ι D nm Mac K c expandA A d q hA => by
  obtain ⟨-, a, b⟩ := keys G κ L L' ι D nm Mac K (joint L K (design L' ι K)) c expandA A 1 hA
  have m := manyKeys _ _ _ _ _ _ Env.closed Mac _ 28 (handles_of_calls (T := ∅) (toPrfMac_few D nm Mac (joint L K (design L' ι K)) c
    expandA (n := 1) (hA.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))) (by simp))
  unfold oneKeyLoss kmacLoss
  dsimp only
  rw [a, b, m]
  ring
theorem runReads : RunReads := fun H expandA G κ F M e e' L L' C D nm Mac Fw prf c strong B j N h => by
  have := outer_reads c e e' Fw H expandA C (X := wired G κ L L') (o := (· matches .inl (.inr (.batch ..))))
    ⟨fun shut x => ?_, fun _ _ => .call_zero rfl _, fun _ _ _ _ => .call_one _, fun _ _ => Prog.Calls.map (.call_zero rfl _)⟩
    strong {j} B h
  · rw [← one_mul (138 * N + 2)]
    refine (this.serve (fun x s => others_calls c D nm Mac prf expandA j x s (own_zero (fun _ => rfl) _) ?_ ?_ ?_ ?_ ?_) _).map
    all_goals intros; subst_vars; first | exact Nat.zero_le _ | exact le_rfl
  · rcases x with (x | roles | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) | k
    case inr => exact .ite trivial (.call_zero rfl _)
    all_goals first | trivial | exact .call_zero rfl _
theorem total : Total := fun H expandA G κ F M e e' L L' C D nm Mac K ι c strong B j b sign m h => by
  intro prf A run
  have s : A.Calls (fun x => x matches .inr (.start _)) 1 :=
    (((others_starts c D nm Mac prf expandA j _ []).mono (by simp)).map (f := Prod.fst)).of_le
      (by rintro (_ | _ | _ | _ | _ | _) g <;> exact g)
  have := queries G κ L L' ι D nm Mac prf c expandA A 1 _ sign s
    (runReads H expandA G κ F M e e' L L' C D nm Mac _ prf c strong B j _ h.2.2.2.2.1)
  exact ⟨fewer _ _ _ _ K _ m _ this.1, fewer _ _ _ _ K _ m _ this.2, fewer _ _ _ _ Mac _ m _
    (toPrfMac_few D nm Mac prf c expandA (n := 1) (s.of_le (by rintro (_ | _ | _ | _ | _ | _) g <;> exact g)))⟩
end Nunatak.Whole.Bytes.Kmac
