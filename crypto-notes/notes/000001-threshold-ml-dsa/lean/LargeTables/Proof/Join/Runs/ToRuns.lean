import LargeTables.Proof.Join.Runs.Counts
import LargeTables.Proof.Join.Runs.Env

/-! # From messages to the functionality -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Common.Prog Finset Function Classical LargeTables.Setting Frame Bridging
open MoulinCores (Costs costs_iff)

namespace Bridging
variable {p : Profile} {F : Frame p} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : MoulinTables.Shares → PMF Pair) (dealer : Bool)
theorem bound_play {P : F.Forger} {K : Setting.Counts} (h : P.Counts K) : K.Bound (closed (play C C' N F.mailPorts dealer ν (prune P))) := by
  refine ⟨calls_play C C' N ν dealer _ ?_ ?_ ?_ ?_ ?_ (prune_calls h.1), calls_play C C' N ν dealer _ ?_ ?_ ?_ ?_ ?_ (prune_calls h.2.1),
    calls_play C C' N ν dealer _ ?_ ?_ ?_ ?_ ?_ (prune_calls h.2.2.1), few_play C C' N ν dealer (fun _ _ _ => rfl) (few_prune h.2.2.2)⟩
  all_goals first
    | exact fun _ _ _ => Calls.call_zero rfl _ | exact fun _ _ => Calls.call_zero rfl _ | exact fun _ => Calls.call_zero rfl _
    | exact fun _ _ _ => Calls.call_one _ | exact fun _ => Calls.call_one _
    | (rintro (_ | _ | _) <;> first | exact Calls.call_zero rfl _ | exact Calls.call_one _)
theorem toRuns_same {P P' : F.Forger} (e : P.Same P') : (toRuns C C' X P).Same (toRuns C C' X P') := by
  rw [toRuns_eq, toRuns_eq]; exact Prog.Same.right _ fun _ => (e.serve _ _).map _
theorem load_nonneg : 0 ≤ F.load := by unfold Frame.load; positivity
end Bridging

theorem toRuns_of (good : ProgramsGood) (engine : Realizes) : ToRuns := by
  intro p F X C C' Q dealer ν P N h h' n m J hN hP
  have ok := good p F X C' J.frame J.rules
  have top (x y) (e : X.profile x = some y) : y.prog.height ≤ F.top := Finset.sup_le fun ρ hρ => ((ok x y e).1.checks ρ hρ).2.1
  have same := Prog.Same.of_alike (prune_alike P)
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have e := engine F.setting C C' X.profile F.load J.frame.engine J.sets.1 J.sets.2 ok load_nonneg Prop _ N (bound_play C C' Q ν dealer hN)
    rw [ideal_eq, (play_same C C' Q ν dealer _ same).env_law, (play_same C C' Q ν dealer _ (toRuns_same C C' X same)).env_law] at e
    rw [onMessages, onRuns, Env.Pr, Env.Pr, ← sub_le_iff_le_add']
    exact ((le_abs_self _).trans (abs_apply_sub_le _ _ True)).trans e
  · refine costs_iff.1 (costs_relay C C' X top (a := 0) (b := 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨rfl, rfl, fun _ _ => rfl⟩ ?_ ?_ (costs_iff.2 hP.1))
    all_goals first | (rintro (_ | _ | _ | _ | _) <;> exact le_rfl) | exact fun _ => ⟨le_rfl, Nat.zero_le _⟩ | (intros; exact le_rfl)
  · refine costs_iff.1 (costs_relay C C' X top (a := 0) (b := 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨rfl, rfl, fun _ _ => rfl⟩ ?_ ?_ (costs_iff.2 hP.2.1))
    all_goals first | (rintro (_ | _ | _ | _ | _) <;> exact le_rfl) | exact fun _ => ⟨le_rfl, Nat.zero_le _⟩ | (intros; exact le_rfl)
  · refine costs_iff.1 (costs_relay C C' X top (a := 0) (b := 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨rfl, rfl, fun _ _ => rfl⟩ ?_ ?_ (costs_iff.2 hP.2.2.1))
    all_goals first | (rintro (_ | _ | _ | _ | _) <;> exact le_rfl) | exact fun _ => ⟨le_rfl, Nat.zero_le _⟩ | (intros; exact le_rfl)
  · refine costs_iff.1 (costs_relay C C' X top (a := 0) (b := 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨rfl, rfl, fun _ _ => rfl⟩ ?_ ?_ (costs_iff.2 hP.2.2.2))
    all_goals first | (rintro (_ | _ | _ | _ | _) <;> exact le_rfl) | exact fun _ => ⟨le_rfl, Nat.zero_le _⟩ | (intros; exact le_rfl)
  · refine costs_iff.1 (costs_relay C C' X top (a := 1) (b := 1) (fun _ => Nat.zero_le _) (Nat.zero_le _) (fun _ _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
      (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) (fun _ _ _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (Nat.zero_le _) (fun _ => Nat.zero_le _)
      (fun _ => ⟨le_rfl, le_rfl⟩) ⟨rfl, rfl, fun _ _ => rfl⟩ (fun _ _ _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
      ((costs_iff.2 hN.1).add ((costs_iff.2 hN.2.1).times 2)))
  · exact costs_iff.1 (costs_relay C C' X top (a := 0) (b := 0) (c := fun _ => 0) (fun _ => le_rfl) le_rfl (fun _ _ => le_rfl) (fun _ => le_rfl) (fun _ _ => le_rfl)
      (fun _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl) le_rfl (fun _ => le_rfl) (fun _ => ⟨le_rfl, le_rfl⟩) ⟨rfl, rfl, fun _ _ => rfl⟩
      (fun _ _ r _ _ l => by simp only [decide_eq_false (not_lt.2 l), Bool.toNat_false, le_refl]) (fun _ _ _ => le_rfl) (Costs.zero _ 0))

end LargeTables.Run
