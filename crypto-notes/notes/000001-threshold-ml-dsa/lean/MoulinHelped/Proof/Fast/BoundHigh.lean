import MoulinHelped.Witness.Controls.JudgeJoin
import MoulinHelped.Witness.Controls.JudgeSingle
noncomputable section
namespace MoulinHelped.Fast.Bound
open Classical Finset
open MoulinHelped.Ablation.Judge

theorem rost732 : (rostF 7 3 2).Ok ∧ (rostF 7 3 2).members 0 = univ := rostF_ok (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pick732 (hP : PickPlain) (z : Search (rostF 7 3 2)) :
    ({} : Selector (rostF 7 3 2)).pick 0 z = ({ allowed := [0, 1, 2, 3, 4, 5, 6] }, some [0, 1, 2, 3, 4]) := by
  rw [pick_start hP z 0 (by rw [rost732.2, card_univ, Fintype.card_fin]; decide), rost732.2, Fin.sort_univ]; rfl

theorem dataHigh : DataHigh := by
  have hG := rost732.1
  have hon : ∀ j : Party (rostF 7 3 2), j ∈ (rostF 7 3 2).members 0 := fun j => by rw [rost732.2]; exact mem_univ j
  have hf : (rostF 7 3 2).f 0 = 2 := rfl
  have hmis : MoulinMajority.fit (rostF 7 3 2).point ([0, 1, 2, 3, 4] : List (Party (rostF 7 3 2))).toFinset ((rostF 7 3 2).f 0)
      (fun j => pts _ [1] j 0) = none :=
    nofit_one hG (T' := {1, 2, 3}) (fun j _ => hon j) (i := 0) (by simp) rfl (by decide) (by decide) (by rw [hf]; decide)
  obtain ⟨c, hdec, hc⟩ := decode_one (ρ := 0) hG (S := ([0, 1, 2, 3, 4] : List (Party (rostF 7 3 2)))) (by decide)
    (fun j _ => hon j) (by rw [hf]; rfl)
  have hoff : off 0 (fun j => pts (rostF 7 3 2) [1] j 0) c [0, 1, 2, 3, 4] = [0] := by rw [off_one hc]; decide
  have hs : ([0, 1, 2, 3, 4] : List (Party (rostF 7 3 2))).filter (· ∉ []) = [0, 1, 2, 3, 4] := by simp
  have hj : ∀ q : Selector (rostF 7 3 2), q.matched = [] →
      blameByDecoding 0 q [0, 1, 2, 3, 4] (pts _ [1]) 6 [] = ([], some fun j => pts _ [1] j 0) := by
    intro q hm
    rw [judge_go q _ _ 5 [] hm (by rw [hs]; exact misfit_zero hmis), hs, hdec]
    dsimp only
    rw [hoff, if_pos (by simp [hf])]
  refine ⟨fairFit_one hG (fun j _ => hon j) (i := 0) (by simp) rfl (by rw [hf]; decide), fun q hb => ?_⟩
  have hn := note_suspects hb (hj q hb.2.2.2.2.1) hdec
  exact ⟨by rw [hj q hb.2.2.2.2.1], by rw [hn.1, hoff], hn.2⟩

theorem high (hP : PickPlain) (hPref : Prefer) (hD : DataHigh) : High := by
  obtain ⟨z, -⟩ := hPref (rostF 7 3 2) ∅
  have hp := pick732 hP z
  obtain ⟨hf, hq⟩ := hD
  obtain ⟨hj, hs, hw⟩ := hq _ (bare_allowed [0, 1, 2, 3, 4, 5, 6])
  refine ⟨rostF 7 3 2, 0, {0}, {0}, {}, z, [0, 1, 2, 3, 4], pts _ [1],
    ⟨⟨rost732.1, by rw [rost732.2]; exact univ_nonempty, le_rfl, by rw [rost732.2]; exact subset_univ _,
      (card_singleton _).le.trans (Nat.le_of_ble_eq_true rfl),
      by rw [rost732.2, card_singleton, card_univ, Fintype.card_fin]; decide⟩, ⟨0, .start⟩, by rw [hp], fair_misfit hf⟩,
    by rw [rost732.2, card_univ, Fintype.card_fin], rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hp]; simpa using hj
  · rw [hp, hs]; simp
  · rw [hp, hs]; simp
  · rw [hp]; exact hw

end MoulinHelped.Fast.Bound
