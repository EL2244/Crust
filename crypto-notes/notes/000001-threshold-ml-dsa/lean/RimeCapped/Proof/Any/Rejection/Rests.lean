import RimeCapped.Proof.Any.Rejection.Claims
/-! # Rests and answering shares sum to the hidden piece and known vectors -/
noncomputable section
namespace RimeCapped.Any.Teams
open Classical Finset Function Common Row
variable {G : Sharing}

theorem real_zero : real 0 = 0 := Prod.ext (funext fun _ => by simp [real]) (funext fun _ => by simp [real])
theorem nearest_zero : nearest 0 = 0 := Prod.ext (funext fun _ => by simp [nearest, whole]) (funext fun _ => by simp [nearest, whole])
/-- A sum over the pieces, where the hidden piece is replaced by 0. -/
theorem sum_shown {M : Type} [AddCommMonoid M] (key : Key G) (f : PieceSet G → Pair → M) (h0 : f G.C 0 = 0) (s : Finset (PieceSet G)) :
    ∑ U ∈ s, f U (key.piece U) = (if G.C ∈ s then f G.C (key.piece G.C) else 0) + ∑ U ∈ s, f U (key.shown.piece U) := by
  have e (U) (hU : U ≠ G.C) : key.shown.piece U = key.piece U := update_of_ne hU ..
  split_ifs with h
  · rw [← add_sum_erase _ _ h, ← add_sum_erase _ _ h, show key.shown.piece G.C = 0 from update_self .., h0, zero_add]
    exact congrArg _ (sum_congr rfl fun U hU => by rw [e U (ne_of_mem_erase hU)])
  · rw [zero_add]
    exact sum_congr rfl fun U hU => by rw [e U fun c => h (c ▸ hU)]
theorem rests : Rests := by
  intro G key S hS
  constructor
  · have one (l) (hl : l ∈ S.honest) : key.rest l S = (1 / #S.honest : ℝ) • real (key.piece G.C) + key.shown.rest l S := by
      unfold Key.rest
      rw [sum_shown key (fun U x => (1 / #(S.1 \ U.1) : ℝ) • real x) (by rw [real_zero, smul_zero]),
        if_pos (by simpa using (mem_sdiff.1 hl).2), add_sub_assoc]
      rfl
    rw [sum_congr rfl one, sum_add_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_one_div_cancel (Nat.cast_ne_zero.2 hS.card_pos.ne'), one_smul]
  · have one (l) (hl : l ∈ S.honest) : key.answering l S =
        (if l = S.honest.min' hS then (nearest (key.piece G.C)).1 else 0) + key.shown.answering l S := by
      unfold Key.answering
      rw [sum_shown key (fun _ x => (nearest x).1) (by rw [nearest_zero]; rfl)]
      refine congrArg (· + _) (if_congr ?_ rfl rfl)
      rw [mem_filter]
      exact ⟨fun h => le_antisymm (h.2.2 _ (min'_mem _ hS)) (min'_le _ _ hl), fun h => ⟨mem_univ _, hl, fun i hi => h ▸ min'_le _ _ hi⟩⟩
    rw [sum_congr rfl one, sum_add_distrib, sum_ite_eq', if_pos (min'_mem _ hS)]
end RimeCapped.Any.Teams
