import Common.Hops.Proof.ToolsHold
import Refine.MoulinMajorityFull.Proof.LevelStopGame
open Common.Hop MoulinMajority MoulinMajority.Approvals
open Shared.Gauss
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Game Layer Nothing onBelow onSide)
open Common.Hop (Seen tools)
open Common.Hop.Rule (leaves_reads raise_read lazy_le leaves_bind leaves_true chance_logged logged_same)
variable {G : Setup} (k : Kit G)

def F1 : Bool → Seen (gameE k).V → Prop := fun _ l => ∃ a ∈ l, a.2 ∈ rareE k a.1
def F2 : Bool → Seen (gameE k).V → Prop := fun _ l => ¬ Apart (markE k) l

theorem endGame_split (K : ℕ) (P : (Party G → Bytes) → Prog (Approvals.Call G) Approvals.Reply (EndE G)) :
    (endGame k K).chance P ≤ (Game.ending (gameE k) (fun _ => true) (ptsE k K) (F1 k)).chance P +
      (Game.ending (gameE k) (fun _ => true) (ptsE k K) (F2 k)).chance P := by
  have cut := tools.splits _ _ _ _ (gameE k) P _
    (fun a s => (gameE k).last a s >>= fun b => (b, ·) <$> lower (reads ((ptsE k K a s).filter fun _ => true)))
    (fun r => decide (finE k r.1 r.2)) (fun r => decide (F1 k r.1 r.2)) (fun r => decide (F2 k r.1 r.2)) fun r h => by
      have h' : finE k r.1 r.2 := @of_decide_eq_true _ (propDecidable _) h
      rcases h' with h' | h'
      · exact .inl (@decide_eq_true _ (propDecidable _) h')
      · exact .inr (@decide_eq_true _ (propDecidable _) h')
  have hAs (E : Bool → Seen (gameE k).V → Prop) : ({ gameE k with last := fun a s => (fun r => decide (E r.1 r.2)) <$>
      ((gameE k).last a s >>= fun b => (b, ·) <$> lower (reads ((ptsE k K a s).filter fun _ => true))) } :
        Game (Party G → Bytes) (Approvals.Reply (G := G)) (EndE G)) = Game.ending (gameE k) (fun _ => true) (ptsE k K) E := by
    unfold Game.ending; dsimp only; congr 1; funext a s
    refine (Law.bind_assoc ..).trans (congrArg _ (funext fun b => (Law.bind_assoc ..).trans ?_))
    exact congrArg _ (funext fun l => congrArg Prog.ret (decide_eq_decide.2 Iff.rfl))
  rw [← hAs (F1 k), ← hAs (F2 k)]
  refine le_of_eq_of_le ?_ cut
  show (Game.ending (gameE k) (fun _ => true) (ptsE k K) (finE k)).chance P = _
  rw [← hAs (finE k)]

theorem ending_le_rare (K : ℕ) (P : (Party G → Bytes) → Prog (Approvals.Call G) Approvals.Reply (EndE G)) :
    (Game.ending (gameE k) (fun _ => true) (ptsE k K) (F1 k)).chance P ≤
      ((Game.ending (gameE k) (fun _ => true) (ptsE k K) (F1 k)).logged isOra (fun _ => true)
        fun _ _ l => ∃ a ∈ l, a.2 ∈ rareE k a.1).chance P := by
  set Γ := Game.ending (gameE k) (fun _ => true) (ptsE k K) (F1 k)
  refine le_of_eq_of_le ((logged_same Γ isOra (fun _ => true) P tools.plays tools.fixes).symm.trans
    (chance_logged Γ isOra (fun _ => true) P tools.fixes fun b _ => b)) (le_of_le_of_eq ?_
    (chance_logged Γ isOra (fun _ => true) P tools.fixes fun _ l => ∃ a ∈ l, a.2 ∈ rareE k a.1).symm)
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Rule.lazy_le _ ?_ _)
  refine Rule.leaves_bind (Rule.leaves_true _) fun y _ => Rule.leaves_bind (Rule.leaves_true _) fun r _ => ?_
  refine (congrArg (fun t => Leaves (fun b : Bool × Seen (gameE k).V => @decide (b.1 = true) (propDecidable _) = true →
    @decide (∃ a ∈ b.2, a.2 ∈ rareE k a.1) (propDecidable _) = true)
    (Prog.serve (logger fun _ => true) t r.2.2)) (raise_read tools.plays ((gameE k).last r.1 r.2.1)
      ((ptsE k K r.1 r.2.1).filter fun _ => true) fun b l => @decide (F1 k b l) (propDecidable _))).mpr ?_
  erw [Law.serve_bind]
  refine Rule.leaves_bind (Rule.leaves_true _) fun b _ => ?_
  erw [Law.serve_bind]
  refine Rule.leaves_bind (leaves_reads (fun _ => true) _ (fun z _ => rfl) _) fun s hs h => ?_
  have h1 : ∃ a ∈ s.1, a.2 ∈ rareE k a.1 := by
    have h0 := (@decide_eq_true_iff _ (propDecidable _)).1 h
    exact (@decide_eq_true_iff _ (propDecidable _)).1 h0
  obtain ⟨a, ha, hr⟩ := h1
  exact (@decide_eq_true_iff _ (propDecidable _)).2 ⟨a, hs.1 a ha, hr⟩
end Refine.MoulinMajorityFull.Level
