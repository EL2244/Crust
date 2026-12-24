import MoulinMajority.Adaptive.Proof.LinkLate
/-! # The first commit of a resharing -/
open Moulin.Proof.Box MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Adaptive.Up
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {a : PrepRun G} {κ : PrepResult G} {l : List KeyState}
  {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}

theorem opening_hand (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .reshare S key ρ) (k) (c : Coins G) :
    Sim.opening w a κ k c = pure ⟨k, a.transcript.task.parties, 0, 0, 0⟩ := by
  obtain ⟨h, hh⟩ := leads_exists hG ok
  unfold Task.IsLeader at hh
  unfold Sim.opening
  simp only [hh]
  simp only [ht]
theorem handed_eq (p) : World.handed { w with committed := p } a κ =
    (unif Three).map fun u => handAim u (if w.Doomed a.transcript then w.secrets a κ .keyMask else maskOf u) := by
  show w.handed a κ = _
  rw [World.handed]
  congr 1
theorem drawn_hand (ok : a.transcript.task.Ok) (ht : a.transcript.task = .reshare S key ρ) {v x : Party G → OutputShares} (y : Moved G) (ω : Coins G)
    (h : Drew g w s a κ l l v x) : Drawn g w s l a κ l v x y ω := by
  have new : a.transcript.task.afterCommit.receivers ≠ ∅ := by rw [Task.after_new]; exact new_of_hand ok ht
  refine ⟨?_, fun hb => ?_⟩
  · have : (fun j => x j + y.added ω a.transcript.task.afterCommit j) = x := funext fun j => by rw [Moved.added, if_pos new, add_zero]
    rwa [this]
  · rw [ht] at hb; cases hb

theorem firstHand : FirstHand := by
  intro G g hG w₀ w s ds p q γ n l a κ I W _ _ ps hn sd kind _ _ F F' h
  obtain ⟨ok, rid, ix, -⟩ := first_facts firsts_holds hG W ps hn
  obtain ⟨S, key, ρ, ht⟩ : ∃ S key ρ, a.transcript.task = .reshare S key ρ := by
    rcases e : a.transcript.task with _ | _ | _ <;> rw [e] at kind
    · cases kind
    · cases kind
    · exact ⟨_, _, _, rfl⟩
  unfold midMean freeMean
  simp only [if_pos (new_of_hand ok ht)]
  rw [mean_firstLate]
  simp only [opening_hand hG ok ht, onBox_pure, Up.mean_pure]
  refine (Up.mean_const _ _).symm.trans_le (Up.mean_mono _ fun π₀ _ => ?_)
  refine (Up.mean_const _ _).symm.trans_le (Up.mean_mono _ fun u₀ _ => ?_)
  refine (Up.mean_const _ _).symm.trans_le (Up.mean_mono _ fun R _ => ?_)
  rw [ideal_hand ht, handed_eq, Up.mean_map, Up.mean_map, Up.mean_comm (unif Three) (unif (Table G)) fun u π => F' _ _ _]
  rw [added_with, mean_pair fun π u => F' _ _ _]
  by_cases dm : w.Doomed a.transcript
  · obtain ⟨i, hi, j, hj, b, hb, ap⟩ := id dm
    obtain ⟨c, hc⟩ := pads_shift a.transcript.task hi fun j =>
      -(weightIn a.transcript.task.parties j • vanishing a.transcript.task.committee j • cat (2944, 1280) (boxKey l key.keyNo) 0)
    rw [mean_lift (fun _ => 0) (fun _ => c) (fun _ _ => rfl) fun _ _ => rfl]
    refine Up.mean_mono _ fun x _ => Up.mean_le _ fun m _ => h _ _ _ _ _ rfl (drawn_hand ok ht _ _ ?_)
    rw [add_zero, if_pos dm]
    refine drew_hand hG ok ht m rfl (.inl ⟨i, hi, ⟨j, hj, b, (mate_congr (rid.trans ps.run.2.2.symm)).trans hb, ap⟩,
      fun j hj e => ?_⟩)
    dsimp only
    rw [hc x.1 j hj, if_neg e, sub_self, sub_self, ite_self, sub_zero, add_sub_cancel_left, ← cutL_apply, map_add, cutL_apply, cutL_apply,
      cut_big (by decide) (by decide), ← cutL_apply, ← cutL_apply, ← map_add, add_neg_cancel, map_zero]
  · let M (u : Three) := veiled (ResharingField.wide (cut (16, 32) (nth (u 0)))) (boxKey l key.keyNo)
    let δ (u : Three) : Three := ![0, toFin 2960 (skip (2944, 1280) (M u)), toFin 2960 (M u)]
    have fix (u u' : Three) : M (u + δ u') = M u := by simp only [M, δ, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    choose c hc using fun x : Vals => pads_shift_zero hG ok _ (sum_split hG ok subset_rfl (by have := (f_bounds hG ok).2; omega) 1 x)
    rw [mean_lift δ (fun u => c (M u)) (fun u u' => by simp only [δ, fix]) fun u u' => by rw [fix]]
    refine Up.mean_mono _ fun x _ => Up.mean_le _ fun m _ => h _ _ _ _ _ rfl (drawn_hand ok ht _ _ ?_)
    rw [if_neg dm, if_neg dm]
    have e0 : (x.2 + δ x.2) 0 = x.2 0 := add_zero _
    have e1 : cat (2944, 1280) (boxKey l key.keyNo) (cut (16, 32) (nth ((x.2 + δ x.2) 1)) - cut (16, 32) (nth (x.2 1))) = M x.2 := by
      rw [show (x.2 + δ x.2) 1 = x.2 1 + toFin 2960 (skip (2944, 1280) (M x.2)) from rfl, cut_nth_add (by decide) (by decide)]
      simp only [M, veiled]
      rw [skip_cat, ← cutL_apply, map_neg, cutL_apply, ResharingField.cut_fitSum le_rfl le_rfl]
    have e2 : maskOf (x.2 + δ x.2) - maskOf x.2 = cut (2960, 1312) (M x.2) := cut_nth_add (by decide) (by decide) _ _
    refine drew_hand hG ok ht m e0 (.inr ⟨fun j hj => ?_, by rw [e0]; exact e1, by rw [e0]; exact e2⟩)
    dsimp only
    rw [hc (M x.2) x.1 j hj, e1, e2, add_sub_cancel_left, one_smul, ← cutL_apply, map_add, map_sub, cutL_apply, cutL_apply,
      cut_big (by decide) (by decide), cutL_apply, show cut (2960, 1312) (if a.transcript.task.IsLeader j then cut (2960, 1312) (M x.2) else 0) =
        cut (2960, 1312) (if a.transcript.task.IsLeader j then M x.2 else 0) by split_ifs; exacts [cut_cut .., rfl],
      ← cutL_apply, ← cutL_apply, ← cutL_apply, ← map_sub, ← map_add]
    exact (congrArg _ (by abel)).trans (map_zero _)
end MoulinMajority.Adaptive.Link
