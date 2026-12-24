import MoulinHelped.Witness.Controls.GameReachDefs
open MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common

theorem take_reps (es : ℕ → Vals) {n : ℕ} (hn : n ≤ 10) : (reps es).take n = (List.range n).map fun k => rep k (es k) := by
  rw [reps, ← List.map_take, List.take_range, min_eq_left hn]

theorem stage_next (es : ℕ → Vals) (e : Vals) (n : ℕ) (hn : n < 10) :
    feed (stage n es) (rep n e).1 (rep n e).2 = stage (n + 1) (update es n e) := by
  simp only [stage, take_reps _ hn.le, take_reps _ (show n + 1 ≤ 10 by omega), List.range_succ, List.map_append,
    List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, update_self]
  congr 2
  refine List.map_congr_left fun k hk => ?_
  rw [update_of_ne (by simp at hk; omega)]

theorem reach_stage (m : ℕ) (hm : m ≤ 10) : ∀ es, Reach (10 - m) (stage (10 - m) es) := by
  induction m with
  | zero =>
    intro es
    rw [Reach, if_neg (by omega)]
    exact stage_done es
  | succ m ih =>
    intro es
    have hlt : 10 - (m + 1) < 10 := by omega
    rw [Reach, if_pos hlt]
    obtain ⟨mm, k, hk, hsp⟩ := stage_fly es _ hlt
    refine ⟨mm, k, hk, hsp, fun e => ?_⟩
    have h := stage_next es e _ hlt
    rw [hk] at h
    simp only [feed] at h
    rw [h, show 10 - (m + 1) + 1 = 10 - m by omega]
    exact ih (by omega) _

theorem reaches : Reaches := by
  unfold Reaches
  have h := reach_stage 10 le_rfl 0
  simpa [stage] using h
end MoulinHelped.Ablation.Game
