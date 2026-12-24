import MoulinHelped.Proof.Packed.LifeOn
import MoulinHelped.Witness.Controls.JudgeJoin
noncomputable section
namespace MoulinHelped.Ablation.Judge
open Classical Finset

theorem rost33 : (rost 3 3).Ok ∧ (rost 3 3).members 0 = univ := rosters 3 3 le_rfl le_rfl (by norm_num) (by norm_num)

theorem pick33 (hP : PickPlain) (z : Search (rost 3 3)) :
    ({} : Selector (rost 3 3)).pick 0 z = ({ allowed := [0, 1, 2] }, some [0, 1, 2]) := by
  rw [pick_start hP z 0 (by rw [rost33.2, rost_least 0 (by norm_num)]; simp), rost_least 0 (by norm_num), first_seats, rost33.2,
    Fin.sort_univ]; rfl

theorem atF (hP : PickPlain) (hPref : Prefer) : AtF := by
  obtain ⟨z, -⟩ := hPref (rost 3 3) ∅
  refine ⟨rost 3 3, 0, {0}, 1, _, rost33.1, by rw [rost33.2, inter_univ, card_singleton],
    LifeC.fails (W := [0, 1, 2]) (S := [0, 1, 2]) (y := { disputes := [{0, 1}] }) z false LifeC.start (by rw [pick33 hP])
      (List.prefix_refl _) (by rw [pick33 hP]) (Finding.Fair.on ?_ fun _ => rfl), 1, ?_, by decide⟩
  · refine ⟨⟨by simp, ?_, by simp, by simp⟩, by simp [Finding.Nonempty]⟩
    intro e he; simp only [List.mem_singleton] at he; subst he; decide
  · dsimp only; rw [noteC_plain true true false 0 _ _ { disputes := [{0, 1}] } rfl, pick33 hP]; simp [merge]; decide

theorem moreLiars (hP : PickPlain) (hPref : Prefer) : MoreCheaters := by
  obtain ⟨z, -⟩ := hPref (rost 3 3) ∅
  refine ⟨rost 3 3, 0, {0, 1}, 1, _, rost33.1, by rw [rost33.2, inter_univ]; decide,
    LifeC.fails (W := [0, 1, 2]) (S := [0, 1, 2]) (y := { disputes := [{0, 2}, {1, 2}] }) z false LifeC.start (by rw [pick33 hP])
      (List.prefix_refl _) (by rw [pick33 hP]) (Finding.Fair.on ?_ fun _ => rfl), 2, ?_,
    by decide⟩
  · refine ⟨⟨by simp, ?_, by simp, by simp⟩, by simp [Finding.Nonempty]⟩
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide
  · dsimp only; rw [note_plain 0 _ _ { disputes := [{0, 2}, {1, 2}] } rfl, pick33 hP]; simp [merge]; decide

theorem moreSilent (hP : PickPlain) (hN : PickNone) (hPref : Prefer) : MoreSilent := by
  obtain ⟨z, -⟩ := hPref (rost 3 3) ∅
  refine ⟨rost 3 3, 0, {0}, {0}, 1, _, z, rost33.1, by rw [rost33.2]; exact univ_nonempty, le_rfl,
    by rw [rost33.2]; exact subset_univ _, by decide, by rw [rost33.2]; decide,
    History.fails (W := [0, 1, 2]) (S := [0, 1, 2]) (y := { blamed := [0] }) z false History.start (by rw [pick33 hP])
      (List.prefix_refl _) (by rw [pick33 hP]) (Finding.Fair.on ?_ fun _ => rfl), ?_⟩
  · exact ⟨⟨by simp, by simp, by simp, by simp⟩, by simp [Finding.Nonempty]⟩
  · refine hN _ _ _ z ?_ ?_ ?_ ?_ <;> rw [note_plain 0 _ _ { blamed := [0] } rfl, pick33 hP]
    all_goals simp [merge, rost33.2, rost_least]
end MoulinHelped.Ablation.Judge
