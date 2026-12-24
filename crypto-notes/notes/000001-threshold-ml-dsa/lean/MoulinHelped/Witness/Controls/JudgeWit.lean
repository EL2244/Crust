import MoulinHelped.Witness.Controls.JudgeJoin
noncomputable section
namespace MoulinHelped.Ablation.Judge
open Classical Finset

theorem pick_rost (hP : PickPlain) {n t : ℕ} (h3 : 3 ≤ t) (htn : t ≤ n) (ht5 : t ≤ 5) (hn : n ≤ 128)
    (z : Search (rost n t)) :
    ({} : Selector (rost n t)).pick 0 z = ({ allowed := List.finRange n }, some ((List.finRange n).take t)) := by
  rw [pick_start hP z 0 (by rw [(rosters n t h3 htn ht5 hn).2, card_univ, Fintype.card_fin, rost_least 0 (by omega)]; exact htn),
    rost_least 0 (by omega), first_seats,
    (rosters n t h3 htn ht5 hn).2, Fin.sort_univ]

theorem named (hP : PickPlain) (hPref : Prefer) (hD : DataNamed) : Named := by
  obtain ⟨z, -⟩ := hPref (rost 5 4) ∅
  have hok := rosters 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp : ({} : Selector (rost 5 4)).pick 0 z = ({ allowed := [0, 1, 2, 3, 4] }, some [0, 1, 2, 3]) := by
    rw [pick_rost hP (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; rfl
  obtain ⟨hf, hq⟩ := hD
  obtain ⟨hj, hn⟩ := hq _ (bare_allowed [0, 1, 2, 3, 4])
  refine ⟨rost 5 4, 0, {0}, {0}, {}, z, [0, 1, 2, 3], pts _ [1], 0,
    ⟨⟨hok.1, by rw [hok.2]; exact univ_nonempty, le_rfl, by rw [hok.2]; exact subset_univ _, (card_singleton _).le.trans (Nat.le_of_ble_eq_true rfl),
      by rw [hok.2, card_singleton, card_univ, Fintype.card_fin]; decide⟩, ⟨0, .start⟩, by rw [hp], fair_misfit hf⟩,
    mem_singleton_self _, ?_, ?_⟩
  · rw [hp]; simpa using hj
  · rw [hp]; simpa using hn

theorem suspects (hP : PickPlain) (hPref : Prefer) (hD : DataSuspects) : Suspects := by
  obtain ⟨z, -⟩ := hPref (rost 6 5) ∅
  have hok := rosters 6 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp : ({} : Selector (rost 6 5)).pick 0 z = ({ allowed := [0, 1, 2, 3, 4, 5] }, some [0, 1, 2, 3, 4]) := by
    rw [pick_rost hP (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; rfl
  obtain ⟨hf, hq⟩ := hD
  obtain ⟨hj, hs, hw⟩ := hq _ (bare_allowed [0, 1, 2, 3, 4, 5])
  refine ⟨rost 6 5, 0, {0}, {0}, {}, z, [0, 1, 2, 3, 4], pts _ [1],
    ⟨⟨hok.1, by rw [hok.2]; exact univ_nonempty, le_rfl, by rw [hok.2]; exact subset_univ _, (card_singleton _).le.trans (Nat.le_of_ble_eq_true rfl),
      by rw [hok.2, card_singleton, card_univ, Fintype.card_fin]; decide⟩, ⟨0, .start⟩, by rw [hp], fair_misfit hf⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [hp]; simpa using hj
  · rw [hp, hs]; simp
  · rw [hp, hs]; simp
  · rw [hp]; exact hw

theorem wide (hP : PickPlain) (hPref : Prefer) (hD : DataWide) : Wide := by
  obtain ⟨z, -⟩ := hPref (rost 4 3) ∅
  have hok := rosters 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp : ({} : Selector (rost 4 3)).pick 0 z = ({ allowed := [0, 1, 2, 3] }, some [0, 1, 2]) := by
    rw [pick_rost hP (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; rfl
  obtain ⟨hf, hq⟩ := hD
  obtain ⟨-, hr⟩ := hq _ (bare_allowed [0, 1, 2, 3])
  refine ⟨rost 4 3, 0, {0}, {0}, {}, z, [0, 1, 2], pts _ [1],
    ⟨⟨hok.1, by rw [hok.2]; exact univ_nonempty, le_rfl, by rw [hok.2]; exact subset_univ _, (card_singleton _).le.trans (Nat.le_of_ble_eq_true rfl),
      by rw [hok.2, card_singleton, card_univ, Fintype.card_fin]; decide⟩, ⟨0, .start⟩, by rw [hp], fair_misfit hf⟩,
    rfl, by rw [hp], ?_⟩
  rw [hp]; exact hr.2.2.2.2.1
end MoulinHelped.Ablation.Judge
