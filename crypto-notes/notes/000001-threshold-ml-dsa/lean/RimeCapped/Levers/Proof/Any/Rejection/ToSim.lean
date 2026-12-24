import RimeCapped.Levers.Proof.Any.Rejection.ToSimSteps
import RimeCapped.Levers.Proof.Any.Rejection.ToSimFlag
import RimeCapped.Levers.Proof.Any.Rejection.ToSimReveal
import RimeCapped.Levers.Proof.Any.Rejection.ToSimDraw
import RimeCapped.Levers.Proof.Any.Rejection.ToSimRespond
/-! # The early game lies below the simulator on the late box -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams
open Classical Finset Function Common Levers.Row
open Any.Core (Record)
open Reject (seeking)
open scoped ENNReal
namespace Follow
variable {G : Sharing} {κ : Choice} {ℓ : ℕ} {A : Mat} {g : Seed → Out} {key : Key G}

theorem follows (F : Fit G κ ℓ) (R : Rests) : ∀ c : Core.Call G, Follows A g key κ (tries (seeking G.ρ g) (2 ^ 19)) c
  | .hash y => follows_hash y | .deal r => follows_deal r | .books i => follows_books i | .slot i => follows_slot i
  | .close i l => follows_close i l | .draw i l j => follows_draw F i l j | .refine n h => follows_refine n h
  | .reveal n x => follows_reveal F n x | .flag n => follows_flag n | .respond n => follows_respond F R n
/-- The last step of the simulator's game. -/
def ending (w : Win) (a : Rho × Mat) (r : Forgery × Sim.State G) : Box.Player G Prop :=
  r.2.key.elim (pure False) fun k => (¬ r.2.lost ∧ ·) <$> forged (Sim.read r.2) (.of a k.2) r.1 (RimeCapped.Core.New w r.2.log.aimed r.2.log.flagged)
theorem win_le {a : Rho × Mat} {u : Known G} {τ rs W T} (L : Tables g u.1 W T) (w : Win) (o : Forgery) :
    u.1.win w a o ≤ worthAt a.2 key (ending w a (o, simOf a.2 key u τ W)) T u τ rs := by
  have e (s : Sim.State G) (k new) : forged (Sim.read s) k o new = (forged (call : Bytes → P Out) k o new).via (Sim.read s) := by
    simp only [forged, via_bind, via_recompute', via_verify', via_call, via_pure]
  simp only [Shared.win, ending, worthAt, e]
  rw [show (simOf a.2 key u τ W).key = u.1.key.map (img a.2 key, ·) from rfl, show (simOf a.2 key u τ W).lost = false from rfl]
  rcases u.1.key with _ | k
  · exact zero_le
  · simp only [Option.map_some, Option.elim_some, Bool.false_eq_true, not_false_eq_true, true_and, id_map', worth_via, L.table]
    exact le_rfl
end Follow
open Follow

attribute [local irreducible] tries in
theorem toSim_of (K : Keeps) (R : Rests) : ToSim := by
  intro G κ ℓ fit a g key w B
  suffices H : ∀ (u : Whole G) τ rs W T, Wf key u.1.1 → Tables g u.1.1 W T → Link g key u.1.1.log u.1.2 u.2 τ rs →
      mean (lawWith ((early G g (tries (seeking G.ρ g) (2 ^ 19))).host κ a.2 g key) B u) (fun r => final 0 w a r.1 r.2.1.1) ≤
        worthAt a.2 key (B.serve (Sim.answer key.shown fun _ => img a.2 key) (simOf a.2 key u.1 τ W) >>= ending w a) T u.1 τ rs from
    H _ (fun _ => ⟨none, fun _ => false, 0⟩) (fun _ => none) (fun _ => none) (preload g) .start
      ⟨rfl, fun _ _ => rfl, fun y _ hy => ⟨if_neg hy, rfl⟩⟩ (by constructor <;> simp [Shared.start, Record.empty])
  have dead (p : Core.Player G) (u : Whole G) (h : u.1.1.lost) :
      mean (lawWith ((early G g (tries (seeking G.ρ g) (2 ^ 19))).host κ a.2 g key) p u) (fun r => final 0 w a r.1 r.2.1.1) = 0 := by
    refine le_antisymm (mean_le _ fun r hr => (if_pos ?_).le) zero_le
    refine lawWith_inv (Inv := fun u => u.1.1.lost) (fun c u h r hr => ?_) p h r hr
    exact h.imp ((early G g (tries (seeking G.ρ g) (2 ^ 19))).leads _ _ _ r hr).lost.1 ((early G g (tries (seeking G.ρ g) (2 ^ 19))).leads _ _ _ r hr).lost.2
  induction B with
  | ret o =>
    intro u τ rs W T _ L _
    refine (mean_pure ..).le.trans (le_trans ?_ (win_le L w o))
    unfold final
    split_ifs
    exacts [zero_le, le_rfl]
  | draw l k ih => exact fun u τ rs W T w L L' => (mean_bind ..).le.trans ((mean_mono _ fun v _ => ih v u τ rs W T w L L').trans (worth_draw ..).ge)
  | ask c k ih =>
    intro u τ rs W T wf L L'
    let V (r : c.Reply × Whole G) := mean (lawWith ((early G g (tries (seeking G.ρ g) (2 ^ 19))).host κ a.2 g key) (k r.1) r.2) fun r => final 0 w a r.1 r.2.1.1
    refine (mean_bind ..).le.trans ((mean_mono (g' := fun r => if Wf key r.2.1.1 then V r else 0) _ fun r hr =>
      (if_pos ((early G g (tries (seeking G.ρ g) (2 ^ 19))).host_wf K c u wf r hr)).ge).trans ((follows fit R c u τ rs W T _
        (fun r => (k r.1).serve (Sim.answer key.shown fun _ => img a.2 key) r.2 >>= ending w a) wf L L' (fun r u' h => ?_)
        fun r u' τ' rs' W' T' M M' => ?_).trans_eq ?_))
    · split_ifs; exacts [dead _ u' h, rfl]
    · split_ifs with h; exacts [ih r u' τ' rs' W' T' h M M', zero_le]
    · exact congrArg (worthAt a.2 key · T u.1 τ rs) (bind_assoc ..).symm
end RimeCapped.Levers.Any.Teams
