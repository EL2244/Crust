import Rime.Estimates.Proof.ShownJoin
import Rime.Estimates.Proof.ShownJoinMix
import Rime.Estimates.Repair.Proof.ShownJoinName
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Shown
open Rime.Estimates.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Tool
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Gs ρ W)} {Tie : Ties ρ W} {g : Table ρ W}
instance countable_ora (z : Ora ρ W) : Countable (Ans ρ W z) := by
  rcases z with _ | x | _ | ⟨_, u⟩ | ⟨_, _, u⟩
  · infer_instance
  · cases x <;> infer_instance
  · infer_instance
  all_goals cases u <;> infer_instance
theorem lost_stays (τ) (x : Dealt.Call (Up ρ W)) (s : Upper ρ W) (h : s.lost = true) :
    ∀ r ∈ (fixed τ (Dealt.answer C' x s)).support, r.2.lost = true := by
  intro r hr
  cases x <;> simp only [Dealt.answer] at hr <;> (repeat' split at hr) <;> first
    | (obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((fixed_map ..) ▸ hr); simp [h])
    | (cases (PMF.mem_support_pure_iff ..).1 hr; first | exact h | rfl)
theorem drawn_stays (x : Dealt.Call (Up ρ W)) (s : Upper ρ W × Draw ρ) (h : s.1.lost = true) :
    ∀ r ∈ (fixed g (drawing C' x s)).support, r.2.1.lost = true := by
  have e (X : Draw ρ) : ∀ r ∈ (fixed g ((fun r => (r.1, r.2, X)) <$> (Dealt.answer C' x s.1).via (route X))).support,
      r.2.1.lost = true := fun r hr => by
    rw [fixed_map, fixed_route, PMF.mem_support_map_iff] at hr
    obtain ⟨a, ha, rfl⟩ := hr; exact lost_stays _ x _ h a ha
  unfold drawing
  dsimp only
  split_ifs
  · exact fun r hr => let ⟨X, _, k⟩ := (PMF.mem_support_bind_iff ..).1 hr; e X r k
  · exact e _
export Rime.Estimates.Shown (start' finish' fixed_false)
theorem joins : Joins := fun hN hK ρ W C' c B h0 ht hC => by
  obtain ⟨Tie, M⟩ := hK ρ W
  refine le_of_le_of_eq ?_ (comp_on (toShown C') Rest.Dealt.Ora.law start' (Rest.Dealt.answer C') (finish' c) B).symm
  refine on_mix _ (fun s => s.1.lost = true) (Mixed C' Tie) (fun g F F' h => ?_) (fun g => drawn_stays) (fun g a s h => ?_)
    (fun g a s m h => ?_) (fun g x s m F F' h d r => ?_) B
  · refine (Hyb.avg_bind' ..).trans_le (le_of_le_of_eq (Hyb.avg_mono _ fun rho => ?_) (Hyb.avg_bind' ..).symm)
    refine (Hyb.avg_bind' ..).trans_le (le_of_le_of_eq (Hyb.avg_mono _ fun A => ?_) (Hyb.avg_bind' ..).symm)
    refine (Hyb.avg_bind' ..).trans_le (le_of_le_of_eq (Hyb.avg_mono _ fun ks => ?_) (Hyb.avg_bind' ..).symm)
    refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
    exact (h _ _ _ (.inl ⟨fun _ => none, ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩, rfl⟩)).trans_eq ((Hyb.avg_map ..).trans (avg_pure ..))
  · rw [fixed_route, finish, if_pos h, fixed_false]
  · rw [fixed_route, finish]
    split_ifs
    · exact (fixed_false _).trans_le zero_le
    rcases h with ⟨_, h, -⟩ | ⟨u, t, gr, h, rfl⟩
    · rw [h.group]; exact (fixed_false _).trans_le zero_le
    · rw [avg_pure]
      refine le_of_le_of_eq ?_ (congrArg (· true) (fixed_second g (finish' c a t))).symm
      rw [finish', h.group.1, h.group.2.1, h.same.2.1, h.same.2.2, if_neg nofun]
      exact (congrArg (· true) (verdict_eq ..)).le
  · have N : Next C' Tie g F F' := ⟨fun r s X => d r (s, X), r⟩
    rcases h with ⟨kept, h, rfl⟩ | ⟨u, t, gr, h, rfl⟩
    · cases x with
      | s x => exact pre_still N h _ (fun _ => rfl) rfl fun _ => (run_map ..).trans ((congrArg _ (run_ans (X := 0) x)).trans (PMF.pure_map ..))
      | f y => exact pre_still N h _ (fun _ => rfl) rfl fun _ => run_one (x := .f y) rfl
      | tries => exact pre_tries ht N h
      | deal img => exact pre_deal img N h
      | load i E k => exact pre_load i E k N h
      | name gid sid vs => exact pre_name hN M h0 ht hC gid sid vs N h
      | request i l free x => exact pre_request i l free x N h
    · rw [avg_pure]; exact post_step M x N h
end Rime.Estimates.Repair.Shown
