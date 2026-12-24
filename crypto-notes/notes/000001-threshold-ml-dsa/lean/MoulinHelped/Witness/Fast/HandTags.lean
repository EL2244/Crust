import MoulinHelped.Witness.Fast.HandEarly
import MoulinHelped.Witness.Runs.HandNfM
import MoulinHelped.Witness.Runs.MoreKeyAll
import MoulinHelped.Witness.Specs.WitSpec
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness MoulinHelped.Witness.More

theorem make0C_ok : (Task.keygen 0 : Task duoH).Ok :=
  ⟨subset_rfl, ⟨sC 0, by decide⟩, by show duoH.minBatch 0 ≤ #(duoH.members 0); decide, trivial⟩

def ownH (v : Vals) (h : Party duoH → OutputShares) : Party duoH → OutputShares := fun j => if j = sC 0 then Pi.single Output.key v else h j

theorem ownH_zero (v : Vals) (h : Party duoH → OutputShares) : ownH v h (sC 0) = Pi.single Output.key v := if_pos rfl
theorem ownH_ne (v : Vals) (h : Party duoH → OutputShares) {j : Party duoH} (hj : j ≠ sC 0) : ownH v h j = h j := if_neg hj

theorem thC_ok {key : KeyInfo} (h : key.committee = 0) : (thC key).Ok := by
  refine ⟨by show oldC ⊆ duoH.members key.committee; rw [h]; decide, ⟨sC 0, by show sC 0 ∈ oldC; decide⟩, ?_, ?_⟩
  · show duoH.threshold key.committee ≤ #oldC; rfl
  · exact ⟨by simp [h], rfl, ⟨sC 3, by decide⟩⟩

theorem on1_apart : ∀ j ∈ duoH.members 1, j ∉ oldC ∧ j ≠ sC 0 := by decide
theorem oldC_cases : ∀ j ∈ oldC, j = sC 0 ∨ j = sC 1 := by decide

theorem hand_tags : HandTags := by
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hT⟩ := key_table duoH_ok (.keygen 0) make0C_ok rfl δ
  obtain ⟨n, key, w, s, hz, hk⟩ := key_reached duoH_ok (.keygen 0) rfl make0C_ok (by rw [honC_make]; exact ⟨sC 1, by decide⟩)
    (by rw [honC_make]; decide) (by decide) hδ hT
  have hhome : key.committee = 0 := hk.home
  obtain ⟨c, ⟨hc0, htt⟩, hcr, hrecs⟩ := hk.line
  obtain ⟨κ, ys, w', hκ, hp, -⟩ := hand_enteredC hk hz δ hδ
  set noF := handNo T₀C δ rC oldC key 1 w.committed 2 κ with hno_def
  obtain ⟨no, hno⟩ : ∃ no, noF = fun _ => no := ⟨_, rfl⟩
  set s₀ : State duoH := { s with runs := s.runs ++ ((honC.sort (· ≤ ·)).map
    (handRun0 T₀C δ rC oldC key 1 w.committed 2 κ s)) } with hs₀
  have hv : ((passedAfter w.committed (rid₀ (thC key) T₀C δ rC)).lookup (rid₀ (thC key) T₀C δ rC)).getD 0 = 0 :=
    passed_zero (fun y hy => by rw [hk.passed, List.mem_singleton] at hy; rw [hy]) _
  have hown : ∀ j x, handOwn T₀C δ rC oldC key 1 w.committed 2 κ s j x =
      if j ∈ oldC ∧ x = Output.key then (s.share (thC key) j).getD 0 else 0 := handOwn_zeroC oldC key 1 δ rC w.committed κ hκ hv s
  set own : Party duoH → OutputShares := ownH (curve 1 c (duoH.point (sC 0))) (handOwn T₀C δ rC oldC key 1 w.committed 2 κ s) with hown_def
  have hnew0 : ∀ j ∈ duoH.members 1, own j = 0 := fun j hj => by
    funext x
    rw [hown_def, ownH_ne _ _ (on1_apart j hj).2, hown]
    simp [(on1_apart j hj).1]
  set q₀ := handQ₀ T₀C δ rC oldC key 1 w.committed 2 κ with hq₀_def
  have hz6 := zero_rounds_gen Chain.table oldC key 1 own noF q₀ (fun _ => rfl) (by decide) (duoH_inj 1) (duoH_le 1)
    (by decide) hnew0
  have hcalm : LCalmS Chain.table (thC key) (duoH.members 1) own q₀ 6 :=
    lcalm_hand Chain.table oldC key 1 own noF (by decide) fun n hn j hj => (hz6 j hj).1 n hn
  obtain ⟨zs, s₆, hp₆, hs₆, -⟩ := late_roundsS Chain.table δ (thC key) (duoH.members 1) own noF
    (D (thC key) T₀C δ rC (2 + 1)) q₀ T₀C pins hδ (numberedS honC s.runs.length)
    ((numberedS_inj honC _).mono (coe_subset.2 (by decide))) hcalm w' false 6 0 s₀ le_rfl
    (lhalf_zero_hand Chain.table T₀C δ rC oldC key 1 honC (duoH.members 1) (by decide) w.committed 2 κ s s₀ s.runs.length rfl rfl
      fun j hj => by rw [hown_def, ownH_ne _ _ (on1_apart j hj).2])
  have h0 : ∀ j, ∃ k, lqS Chain.table (thC key) (duoH.members 1) own q₀ 0 j = .send (sent0 (thC key) 1 j) k := fun j => by
    rw [show lqS Chain.table (thC key) (duoH.members 1) own q₀ 0 j = (servedLog Chain.table (q₀ j)).2 from rfl]
    simp only [hq₀_def, handQ₀, handQ, resharing, exchange, Functor.map]
    exact ⟨_, rfl⟩
  choose k0 hk0 using h0
  have hshare : ∀ j ∈ oldC, own j .key = curve 1 c (duoH.point j) ∧ own j .pad = 0 := by
    intro j hj
    rcases oldC_cases j hj with rfl | rfl
    · rw [hown_def, ownH_zero]; simp
    · have hne : sC 1 ≠ sC 0 := by decide
      rw [hown_def, ownH_ne _ _ hne, hown, hown]
      simp only [hj, true_and, if_true, and_true]
      have hi' : sC 1 ∈ (thC key).parties := hj
      obtain ⟨v, hv⟩ : ∃ v, (sC 1, key, v) ∈ s.stored := ⟨_, hcr (sC 1) (by rw [honC_make]; decide)⟩
      simp only [State.share, if_pos hi']
      cases hf : s.stored.find? fun y => y.1 = sC 1 ∧ y.2.1 = key with
      | none => simpa using List.find?_eq_none.1 hf _ hv
      | some y =>
        have hy := List.find?_some hf
        simp only [decide_eq_true_eq] at hy
        have := (hrecs y (List.mem_of_find?_eq_some hf)).2
        simp only [Option.map_some, Option.getD_some]; rw [this, hy.1]; exact ⟨rfl, if_neg (by simp)⟩
  have hsum : (lateViewS (thC key) (duoH.members 1) own (lqS Chain.table (thC key) (duoH.members 1) own q₀ 0)).broadcast.sum =
      cut (5912, 2608) (c 0) := by
    have e : (lateViewS (thC key) (duoH.members 1) own (lqS Chain.table (thC key) (duoH.members 1) own q₀ 0)).broadcast.sum =
        ∑ j ∈ (thC key).dealers.toFinset, ((sent0 (thC key) 1 j).body (own j)).sum := by
      simp only [lateViewS, honest, formReply, hk0]; rfl
    have hD : (thC key).dealers.toFinset = oldC := sort_toFinset _ _
    have hinj : Set.InjOn duoH.point (oldC : Set (Party duoH)) := (duoH_inj 0).mono (coe_subset.2 (by decide))
    have h1 : ∑ j ∈ oldC, MoulinMajority.weight duoH.point oldC j 0 • curve 1 c (duoH.point j) = c 0 :=
      (through_curve hinj (fun a ha => duoH_le 0 a (by revert a; decide)) (by decide) c 0).trans
        (by simp [curve, sum_range_succ'])
    have e2 : ∀ j ∈ oldC, ((sent0 (thC key) 1 j).body (own j)).sum =
        cut (5912, 2608) (MoulinMajority.weight duoH.point oldC j 0 • curve 1 c (duoH.point j)) := fun j hj => by
      have hj' : j ∈ (thC key).parties := hj
      simp only [sent0, weightIn, if_pos hj', (hshare j hj).1, (hshare j hj).2, add_zero]
      rfl
    rw [e, hD, sum_congr rfl e2, ← h1]
    exact (map_sum (cutL (5912, 2608)) _ _).symm
  have hnew : ∀ j ∈ duoH.members 1, (j, { key with runNo := no, committee := 1 }, cut (5912, 2608) (c 0)) ∈ s₆.stored ∧
      (j, { key with runNo := no, committee := 1 }) ∈ s₆.reports := by
    intro j hj
    obtain ⟨-, hst, hrep⟩ := hz6 j hj
    have hm : own j .keyMask = 0 := by rw [hnew0 j hj]; rfl
    refine ⟨?_, ?_⟩
    · have := hs₆.recs j hj 5 (by simp) _ _ (by rw [hst]; exact List.mem_singleton_self _)
      simpa [hno, heldH, hm, hsum, cut_cut] using this
    · have := hs₆.reports j hj 6 (by simp) _ (by rw [hrep]; exact List.mem_singleton_self _)
      simpa [hno] using this
  obtain ⟨xs, hxs⟩ := hz
  refine ⟨duoH, Chain.table, (w', (s₆, false)), key, oldC, 1, no, duoH_ok,
    ⟨xs ++ (ys ++ zs), Path.append _ hxs (Path.append _ hp hp₆)⟩, fun j hj => ?_, thC_ok hhome,
    by rw [hhome]; rfl, by decide, by decide,
    ⟨⟨sC 3, by show sC 3 ∈ duoH.members 1 \ duoH.corrupt; decide⟩, fun j hj => (hnew j (mem_sdiff.1 hj).1).2,
      whole_tag _ hk.zero (c := fun k => if k = 0 then cut (5912, 2608) (c 0) else 0)
        (by simp only [if_true]; rw [cut_cut]; exact hc0)
        (by simp only [if_true]; rw [htt.eq]; exact (withTags_parts _ _ _).2.2.2.2.2) fun j hj => by
          rw [show curve (duoH.f 1) (fun k => if k = 0 then cut (5912, 2608) (c 0) else 0) (duoH.point j) =
            cut (5912, 2608) (c 0) by simp [curve]]
          exact (hnew j (mem_sdiff.1 hj).1).1⟩, fun j hj => ?_⟩
  · rw [hhome] at hj
    exact ⟨_, recs_path' (Path.append _ hp hp₆) _ (hcr j (by rw [honC_make] at *; revert j; decide))⟩
  · have hj1 := (mem_sdiff.1 hj).1
    have hr := hs₆.runs j hj1
    obtain ⟨h1, h2⟩ := lrun_seatS Chain.table (thC key) (duoH.members 1) own noF (D (thC key) T₀C δ rC (2 + 1)) q₀
      (if j ∈ (∅ : Finset (Party duoH)) then 0 + 6 + 1 else 0 + 6) j
    refine ⟨_, List.mem_of_getElem? hr, h1, by rw [h2, Dl_tS]; rfl, ?_⟩
    rw [lrun_noS, hno]
end MoulinHelped.Fast.Witness
