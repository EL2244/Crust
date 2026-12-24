import MoulinHelped.Proof.Packed.LifeOn
import MoulinHelped.Witness.Controls.JudgeWit
noncomputable section
namespace MoulinHelped.Ablation.Judge
open Classical Finset

def WideAfter (r : Selector (rost 4 3)) : Prop :=
  r.blamed = [] ∧ r.disputes = [] ∧ r.queue = [] ∧ r.suspects = [] ∧ r.wide = true ∧ r.stuck = false
def PairAfter (r : Selector (rost 4 3)) : Prop :=
  r.disputes = [{0, 1}] ∧ r.queue = [] ∧ r.suspects = [] ∧ r.blamed = [] ∧ r.stuck = false ∧ r.wide = true

theorem exactWit (hP : PickPlain) (hPref : Prefer) (hPair : PickPair) (hD : DataWide) : Exact := by
  obtain ⟨z, hz⟩ := hPref (rost 4 3) {1}
  have hok := rosters 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp : ({} : Selector (rost 4 3)).pick 0 z = ({ allowed := [0, 1, 2, 3] }, some [0, 1, 2]) := by
    rw [pick_rost hP (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; rfl
  obtain ⟨hf, hq⟩ := hD
  have e1 : WideAfter (Selector.note 0 { (({} : Selector (rost 4 3)).pick 0 z).1 with failed := false } [0, 1, 2]
      (misfitOnly (pts _ [1]))) := by
    rw [hp]; exact (hq _ (bare_failed (bare_allowed [0, 1, 2, 3]) false)).2
  obtain ⟨r, hr, l1⟩ : ∃ r, WideAfter r ∧ History 0 {0} {0} 1 r :=
    ⟨_, e1, History.fails (W := [0, 1, 2]) (S := [0, 1, 2]) z false History.start (by rw [hp]) (List.prefix_refl _)
      (own_prefix (by rw [hp])) (Finding.Fair.on (fair_misfit hf) fun _ => rfl)⟩
  have hp2 : (r.pick 0 z).2 = some [0, 1, 2, 3] := by
    rw [hP _ 0 r z hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.2 (by rw [hr.1, hok.2, rost_least 0 (by norm_num)]; simp)]
    simp only [hr.1, hr.2.2.2.2.1, hok.2, List.toFinset_nil, sdiff_empty, List.length_nil, mul_zero]
    rw [if_pos (by decide), Fin.sort_univ]; rfl
  have fair2 : Finding.Fair 0 {0} {0} [0, 1, 2, 3] ({ disputes := [{0, 1}] } : Finding (rost 4 3)) := by
    refine ⟨⟨by simp, ?_, by simp, by simp⟩, by simp [Finding.Nonempty]⟩
    intro e he; simp only [List.mem_singleton] at he; subst he; decide
  have e2 : PairAfter (Selector.note 0 { (r.pick 0 z).1 with failed := false } [0, 1, 2, 3] { disputes := [{0, 1}] }) := by
    rw [note_plain 0 _ _ { disputes := [{0, 1}] } rfl,
      hP _ 0 r z hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.2 (by rw [hr.1, hok.2, rost_least 0 (by norm_num)]; simp)]
    simp [PairAfter, merge, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2]
    rw [Finset.filter_false_of_mem (fun x _ => by split_ifs <;> omega), Finset.sort_empty]
  obtain ⟨r2, hr2, l2⟩ : ∃ r2, PairAfter r2 ∧ History 0 {0} {0} 2 r2 := ⟨_, e2, History.fails z false l1 hp2 (List.prefix_refl _) (own_prefix hp2) (Finding.Fair.on fair2 fun _ => rfl)⟩
  have hp3 := hPair r2 z hr2.1 hr2.2.1 hr2.2.2.1 hr2.2.2.2.1 hr2.2.2.2.2.1 hr2.2.2.2.2.2
    (fun l n hl hn => hz l n hl (by simpa using hn))
  have fair3 : Finding.Fair 0 {0} {0} [0, 2, 3] ({ blamed := [0] } : Finding (rost 4 3)) :=
    ⟨⟨by simp, by simp, by simp, by simp⟩, by simp [Finding.Nonempty]⟩
  have l3 := History.fails z false l2 hp3 (List.prefix_refl _) (own_prefix hp3) (Finding.Fair.on fair3 fun _ => rfl)
  have hm : maxFailures ((rost 4 3).f 0) (#((rost 4 3).members 0) - (rost 4 3).minBatch 0) #({0} : Finset (Party (rost 4 3))) = 3 := by
    rw [hok.2, card_univ, Fintype.card_fin, card_singleton, rost_least 0 (by norm_num)]; decide
  exact ⟨rost 4 3, 0, {0}, {0}, _, ⟨hok.1, by rw [hok.2]; exact univ_nonempty, le_rfl, by rw [hok.2]; exact subset_univ _,
    (card_singleton _).le.trans (Nat.le_of_ble_eq_true rfl),
    by rw [hok.2, card_singleton, card_univ, Fintype.card_fin, rost_least 0 (by norm_num)]⟩,
    by rw [hok.2, card_univ, Fintype.card_fin], rfl, card_singleton _, card_singleton _, hm, by rw [hm]; exact l3⟩

theorem countNamed (hP : PickPlain) (hPref : Prefer) (hD : DataCollude) : CountNamed := by
  obtain ⟨z, -⟩ := hPref (rost 5 5) ∅
  have hok := rosters 5 5 (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hp : ({} : Selector (rost 5 5)).pick 0 z = ({ allowed := [0, 1, 2, 3, 4] }, some [0, 1, 2, 3, 4]) := by
    rw [pick_rost hP (by norm_num) le_rfl (by norm_num) (by norm_num)]; rfl
  obtain ⟨hf, hq⟩ := hD
  have e : (noteC false true true 0 { (({} : Selector (rost 5 5)).pick 0 z).1 with failed := false } [0, 1, 2, 3, 4]
      { blamed := [0], misfit := some (pts _ [6, 2]) }).blamed = [0, 4] := by
    rw [hp]; exact (hq _ (bare_failed (bare_allowed [0, 1, 2, 3, 4]) false)).1
  have fair : Finding.Fair 0 {0, 1} univ [0, 1, 2, 3, 4]
      ({ blamed := [0], misfit := some (pts _ [6, 2]) } : Finding (rost 5 5)) := by
    refine ⟨⟨by simp, by simp, by simp, fun x' hx' => ?_⟩, by simp [Finding.Nonempty]⟩
    rw [Option.mem_def, Option.some.injEq] at hx'; subst hx'; exact hf
  obtain ⟨r, hr, l⟩ : ∃ r, r.blamed = [0, 4] ∧ LifeC (noteC false true true 0) 0 {0, 1} univ 1 r :=
    ⟨_, e, LifeC.fails (W := [0, 1, 2, 3, 4]) (S := [0, 1, 2, 3, 4]) z false LifeC.start (by rw [hp])
      (List.prefix_refl _) (own_prefix (by rw [hp])) (Finding.Fair.on fair fun _ => rfl)⟩
  exact ⟨rost 5 5, 0, {0, 1}, 1, r, hok.1, by rw [hok.2, inter_univ]; decide, l, 4, by rw [hr]; simp, by decide⟩

theorem noTest (hP : PickPlain) (hPref : Prefer) (hD : DataCollude) : NoTest := by
  obtain ⟨z, -⟩ := hPref (rost 5 5) ∅
  have hok := rosters 5 5 (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hp : ({} : Selector (rost 5 5)).pick 0 z = ({ allowed := [0, 1, 2, 3, 4] }, some [0, 1, 2, 3, 4]) := by
    rw [pick_rost hP (by norm_num) le_rfl (by norm_num) (by norm_num)]; rfl
  obtain ⟨hf, hq⟩ := hD
  have e : (noteC true false true 0 { (({} : Selector (rost 5 5)).pick 0 z).1 with failed := false } [0, 1, 2, 3, 4]
      (misfitOnly (pts _ [6, 2]))).blamed = [4] := by
    rw [hp]; exact (hq _ (bare_failed (bare_allowed [0, 1, 2, 3, 4]) false)).2
  obtain ⟨r, hr, l⟩ : ∃ r, r.blamed = [4] ∧ LifeC (noteC true false true 0) 0 {0, 1} univ 1 r :=
    ⟨_, e, LifeC.fails (W := [0, 1, 2, 3, 4]) (S := [0, 1, 2, 3, 4]) z false LifeC.start (by rw [hp])
      (List.prefix_refl _) (own_prefix (by rw [hp])) (Finding.Fair.on (fair_misfit hf) fun _ => rfl)⟩
  exact ⟨rost 5 5, 0, {0, 1}, 1, r, hok.1, by rw [hok.2, inter_univ]; decide, l, 4, by rw [hr]; simp, by decide⟩
end MoulinHelped.Ablation.Judge
