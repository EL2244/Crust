-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagJoin`.
import Common.Hops.Proof.LawSim
import MoulinHelped.Adaptive.Static.Proof.Fast.TagMove
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}

theorem aims_ideal : Aims (World.ideal (G := G)) := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem aims_unguarded : Aims (Aim.unguarded (World.ideal (G := G))) := ⟨fun w a κ h => by
  have : a.transcript.task.unguarded = id := by revert h; cases a.transcript.task <;> first | exact fun _ => rfl | exact fun h => absurd rfl h
  rw [Aim.unguarded, this, PMF.map_id], fun _ _ _ _ => rfl⟩
theorem tags_of (hop : Retags) (lasts : Lasts) : Tags := fun G α g pay A hG fair =>
  hop G α g _ _ pay pay A hG (locals G g).2 aims_unguarded fair.most (fun a s => fair.void a _ (.inl rfl)) fun a s Γ w ds n good _ =>
    (fair.seen a _ _ false (lasts G g s Γ w ds n hG good).1).le
theorem handsSplit_of (hop : Retags) (lasts : Lasts) : HandsSplit := fun G g A hG => by
  have := hop G Unit g _ _ (payOn g State.Split) (fun _ _ => 0) (A ()) hG (locals G g).1 aims_ideal
    (fun _ _ => by unfold payOn; split_ifs; exacts [zero_le, le_rfl, zero_le]) (fun _ _ => if_pos rfl) fun _ s Γ w ds n good un =>
      (if_neg nofun).trans_le (if_neg ((lasts G g s Γ w ds n hG good).2 un)).le
  refine this.trans ((add_le_add (Hop.val_le_falls (fun _ => 0) (fun _ _ => le_rfl) (fun _ _ => (Up.mean_const ..).le) _ _) le_rfl).trans ?_)
  rw [zero_add]
  exact ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two (by decide)) _
end MoulinHelped.Adaptive.Tags
