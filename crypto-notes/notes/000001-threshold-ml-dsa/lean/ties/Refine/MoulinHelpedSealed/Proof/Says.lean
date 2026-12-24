import Refine.MoulinHelpedSealed.Proof.Transfer
/-! # The code gives the words of the game on bytes -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
theorem agrees {N : Setting G V} {X e store B R} (hO : ∀ i, (at' X e store N i).Opens (B i) (R i)) (hB : ∀ i, (at' X e store N i).Batches (B i) (R i))
    (hS : ∀ i, (at' X e store N i).Signs (B i) (R i)) (p : Prog (Call G V) Call.Reply α) : ∀ (w : World N) c, Rel store B R w c →
    (lawWith (fun x w => .pure (World.move X x w)) p w).map (fun r => (r.1, r.2.log, r.2.broke)) =
      (fixed (tab X e) ((p.via (passed N)).serve (Model.static fun c => c.T - 1 : Model (onBytes N)).answer c)).map fun r => (r.1, (asRead r.2).log, false) := by
  induction p with
  | ret a => exact fun w c h => (PMF.pure_map ..).trans ((by rw [h.log, h.sound] : _ = PMF.pure _).trans (PMF.pure_map ..).symm)
  | draw q k ih => exact fun w c h => (PMF.map_bind ..).trans ((congrArg q.bind (funext fun b => ih b w c h)).trans (PMF.map_bind ..).symm)
  | ask x k ih =>
    intro w c h
    obtain ⟨c', e₁, h'⟩ := moved hO hB hS x h
    have e₂ : fixed (tab X e) (((Prog.ask x k).via (passed N)).serve (Model.static fun c => c.T - 1 : Model (onBytes N)).answer c) = _ :=
      (congrArg _ (Prog.serve_bind ..)).trans (Hop.fixed_bind ..)
    rw [e₂, e₁, PMF.pure_bind]
    exact (congrArg (PMF.map _) (PMF.pure_bind ..)).trans (ih _ _ _ h')
theorem says_of (online : OnlinePart) (batch : BatchPart) : Says := fun G V _ N X e A hN hK y m => by
  rw [fixed_setup] at m
  have good := setup_good (N := N) _ y m
  let store (i : Party G) := (y.2.1 i).1
  have F (i) : (at' X e store N i).Good := ⟨hN, hK, (good i).2.1, (good i).2.2⟩
  choose R hR hS using fun i => online G V _ (F i)
  choose B hO hB using fun i => batch G V _ (F i) (R i) (hR i)
  rw [lifted_eq, show spared X e = tab X e from funext fun z => by rcases z with _ | _ | _ <;> rfl]
  refine (congrArg (fun u => PMF.map _ (lawWith _ (A (y.1, u)) _)) (funext fun i => ?_)).trans
    (agrees (store := store) hO hB (fun i => hS i (B i)) _ _ _ ⟨?_, rfl, rfl, fun _ => rfl, fun i => ?_⟩)
  · dsimp only; split_ifs <;> rfl
  · simp [asRead, List.map_map, Function.comp_def]
  · show Fixed.Mirrors _ _ {} (y.2.1 i).2
    rw [(good i).1]; exact ⟨rfl, fun _ => .none⟩
end Refine.MoulinHelpedSealed
