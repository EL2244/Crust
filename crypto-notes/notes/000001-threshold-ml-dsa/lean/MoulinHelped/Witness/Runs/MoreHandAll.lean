import MoulinHelped.Witness.Runs.HandNfM
import MoulinHelped.Witness.Runs.MoreKeyAll
import MoulinHelped.Witness.Runs.SignsReports
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common

variable {g : Oracles} {key : KeyInfo} {xs : List (Move (trio 2))} {w : World (trio 2)} {s : State (trio 2)}

theorem th_ok (h : key.committee = 0) : (th key).Ok := by
  refine ⟨by show (trio 2).members 0 ⊆ (trio 2).members key.committee; rw [h],
    make_ok_trio2.2.1, ?_, ?_⟩
  · show (trio 2).threshold key.committee ≤ #((trio 2).members 0); rw [trio2_card]; rfl
  · exact ⟨by simp [h], rfl, ⟨⟨3, by decide⟩, by decide⟩⟩

theorem hand_entered (hk : KeysAt2 g key xs w s) {T : Table (trio 2)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 2)}
    {κ : Party (trio 2) → PrepResult (trio 2)} (he : HandEarly key T δ r 3 κ) :
    ∃ ys w', Path Task.plan g (w, (s, false)) ys (w', ({ s with runs := s.runs ++ ((univ.sort (· ≤ ·)).map
      (handRun0 T δ r ((trio 2).members 0) key 1 w.committed 2 κ s)) }, false)) := by
  have hSt : (univ : Finset (Party (trio 2))) ⊆ (th key).parties ∪ (th key).receivers := trio2_union.ge
  have hs : ∀ j ∈ (th key).parties ∪ (th key).receivers, (later (trio 2) g).takes (th key) j (s, false) = true := by
    intro j _
    show (s.share (th key) j).isSome = true
    simp only [State.share]
    split_ifs with hj
    · obtain ⟨v, hv⟩ := hk.stored j (mem_sdiff.2 ⟨hj, notMem_empty _⟩)
      rw [Option.isSome_map]
      exact List.find?_isSome.2 ⟨_, hv, by simp⟩
    · rfl
  have hun : w.tables.lookup (rid₀ (th key) T δ r) = none := by
    refine lookup_none_of (α := SessionId (trio 2)) (β := Table (trio 2)) fun p hp hpe => ?_
    obtain ⟨a, ha, hrid⟩ := hk.tables p.1 (List.mem_map_of_mem hp)
    rw [hpe] at hrid
    obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.1 hrid
    have := congrArg Prod.fst hx
    simp only [rid₀, (hk.runs a ha).1] at this
    cases this
  have hlen : w.runs.length = 3 := hk.len
  obtain ⟨ys, w', hp, -⟩ := early_pathS g (th key) T δ r univ pins he.dith (fun j _ => notMem_empty j) (th_ok hk.home) hSt
    ⟨⟨0, by decide⟩, mem_univ _⟩ he.long he.calm κ (fun j _ => he.done j) w s false _ (fun j hj => hs j (mem_sdiff.1 hj).1) (by rw [hlen]; decide)
    (fun j _ _ => by
      rw [List.countP_eq_zero.2 (fun a ha => by simp [(hk.runs a ha).1, Task.cap])]
      simp [Task.cap, trio])
    (fun b hb i _ => by rw [(hk.runs b hb).2]) hun
    (fun j _ => by
      refine ⟨?_, fun j' i hi => ?_⟩
      · rw [(he.nonce j).1, hlen]; congr 1
        simp only [numberedS]
        rw [Fin.sort_univ]; exact congrArg (3 + ·) (List.idxOf_finRange j).symm
      · have := (he.nonce j).2 j' i hi
        rw [hlen, show #(univ : Finset (Party (trio 2))) = 6 from Finset.card_fin 6]; omega)
    (enters_hand g T δ r ((trio 2).members 0) key 1 w.committed 2 κ s (univ.sort (· ≤ ·)) s rfl)
  exact ⟨ys, w', hp⟩

theorem sum_four {c : ℕ → Vals} {own : Party (trio 2) → OutputShares}
    (ho : ∀ j ∈ (trio 2).members 0, own j .key = curve 1 c ((trio 2).point j) ∧ own j .pad = 0) :
    ∑ j ∈ (th key).dealers.toFinset, ((sent0 (th key) 1 j).body (own j)).sum = cut (5912, 2608) (c 0) := by
  have hD : (th key).dealers.toFinset = (trio 2).members 0 := sort_toFinset _ _
  have h0 : ∑ j ∈ (trio 2).members 0, MoulinMajority.weight (trio 2).point ((trio 2).members 0) j 0 • curve 1 c ((trio 2).point j) = c 0 :=
    (through_curve (trio2_inj 0) (trio2_le 0) (by rw [trio2_card]; norm_num) c 0).trans (by simp [curve, sum_range_succ'])
  have e : ∀ j ∈ (trio 2).members 0, ((sent0 (th key) 1 j).body (own j)).sum =
      cut (5912, 2608) (MoulinMajority.weight (trio 2).point ((trio 2).members 0) j 0 • curve 1 c ((trio 2).point j)) := fun j hj => by
    have hj' : j ∈ (th key).parties := hj
    simp only [sent0, weightIn, if_pos hj', (ho j hj).1, (ho j hj).2, add_zero]
    rfl
  rw [hD, sum_congr rfl e, ← h0]
  exact (map_sum (cutL (5912, 2608)) _ _).symm

theorem Holds.path {G : Setup} {g : Oracles} {key : KeyInfo} {xs : List (Move G)} {z z' : Play G} (h : Holds g z.2.1 key)
    (hp : Path Task.plan g z xs z') : Holds g z'.2.1 key := by
  obtain ⟨h0, hr, h1, h2, h3, c, hc, ht, hw⟩ := h
  exact ⟨h0, fun j hj => reports_path hp _ (hr j hj), h1, h2, h3, c, hc, ht, fun j hj => recs_path' hp _ (hw j hj)⟩

theorem hand_path (hk : KeysAt2 g key xs w s) (hT : key.t = 0) {c : ℕ → Vals} (hc : cut (2944, 1280) (c 0) = 0 ∧ TrueTags (c 0))
    (hrecs : ∀ x ∈ s.stored, x.2.2 = curve 1 c ((trio 2).point x.1)) :
    ∃ ys z no, Path Task.plan g (w, (s, false)) ys z ∧ Holds g z.2.1 { key with runNo := no, committee := 1 } ∧
      ∀ j, ∃ a ∈ z.2.1.runs, a.party = j ∧ a.transcript.task = th key ∧ a.own.1 = no := by
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨κ, he⟩ := hand_early key T₀ δ handReplies hδ handReplies_nonce
  obtain ⟨ys, w', hp⟩ := hand_entered hk he
  have hv := passed_zero hk.passed (rid₀ (th key) T₀ δ handReplies)
  have hnf := nofail_zero' (g := g) (s := s) δ κ he.done hv
  have hz := zero_rounds (g := g) (s := s) δ κ he.done hv
  have hne : (th key).receivers ≠ ∅ := (show ((trio 2).members 1).Nonempty from ⟨⟨3, by decide⟩, by decide⟩).ne_empty
  have hκ : ∀ j, κ j = handKept (th key) := fun j =>
    (PartySteps.done.inj ((after_three_hand (th key) hne T₀ δ handReplies j).symm.trans (he.done j))).symm
  have hown := handOwn_zero (G := trio 2) rfl ((trio 2).members 0) key 1 δ handReplies w.committed κ hκ hv s
  set own := handOwn T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ s with hown_def
  set q₀ := handQ₀ T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ with hq₀_def
  have hown' : ∀ j x, own j x = if j ∈ (trio 2).members 0 ∧ x = Output.key then (s.share (th key) j).getD 0 else 0 := hown
  set s₀ : State (trio 2) := { s with runs := s.runs ++ ((univ.sort (· ≤ ·)).map
    (handRun0 T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ s)) } with hs₀
  set d := numberedS univ s.runs.length with hd_def
  obtain ⟨zs, s₆, hp₆, hs₆, hkeep⟩ := late_roundsS g δ (th key) ((trio 2).members 1) own
    (handNo T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ) (D (th key) T₀ δ handReplies (2 + 1)) q₀ T₀ pins hδ d
    ((numberedS_inj univ _).mono (coe_subset.2 (subset_univ _))) (hand_late_of hnf).calm w' false 6 0 s₀ le_rfl
    (lhalf_zero_hand g T₀ δ handReplies ((trio 2).members 0) key 1 univ ((trio 2).members 1) (subset_univ _) w.committed 2 κ s s₀
      s.runs.length rfl rfl fun _ _ => rfl)
  obtain ⟨no, hno⟩ : ∃ no, handNo T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ = fun _ => no := ⟨_, rfl⟩
  have h0 : ∀ j, ∃ k, lqS g (th key) ((trio 2).members 1) own q₀ 0 j = .send (sent0 (th key) 1 j) k := fun j => by
    rw [show lqS g (th key) ((trio 2).members 1) own q₀ 0 j = (servedLog g (q₀ j)).2 from rfl]
    simp only [hq₀_def, handQ₀, handQ, resharing, exchange, Functor.map]
    exact ⟨_, rfl⟩
  choose k0 hk0 using h0
  have hsum : (lateViewS (th key) ((trio 2).members 1) own (lqS g (th key) ((trio 2).members 1) own q₀ 0)).broadcast.sum = cut (5912, 2608) (c 0) := by
    have e : (lateViewS (th key) ((trio 2).members 1) own (lqS g (th key) ((trio 2).members 1) own q₀ 0)).broadcast.sum =
        ∑ j ∈ (th key).dealers.toFinset, ((sent0 (th key) 1 j).body (own j)).sum := by
      simp only [lateViewS, honest, formReply, hk0]; rfl
    rw [e]
    refine sum_four (key := key) fun i hi => ⟨?_, by simp [hown']⟩
    obtain ⟨v, hv⟩ := hk.stored i (mem_sdiff.2 ⟨hi, notMem_empty _⟩)
    have hi' : i ∈ (th key).parties := hi
    rw [hown', if_pos ⟨hi, rfl⟩, State.share, if_pos hi']
    cases hf : s.stored.find? fun y => y.1 = i ∧ y.2.1 = key with
    | none => simpa using List.find?_eq_none.1 hf _ hv
    | some y =>
      have hy := List.find?_some hf
      simp only [decide_eq_true_eq] at hy
      rw [← hy.1]; exact hrecs y (List.mem_of_find?_eq_some hf)
  have hnew : ∀ j ∈ (trio 2).members 1, (j, { key with runNo := no, committee := 1 }, cut (5912, 2608) (c 0)) ∈ s₆.stored ∧
      (j, { key with runNo := no, committee := 1 }) ∈ s₆.reports := by
    intro j hj
    obtain ⟨-, hst, hrep⟩ := hz j hj
    have hm : own j .keyMask = 0 := by simp [hown']
    refine ⟨?_, ?_⟩
    · have := hs₆.recs j hj 5 (by simp) _ _ (by rw [hst]; exact List.mem_singleton_self _)
      simpa [hno, heldH, hm, hsum, cut_cut] using this
    · have := hs₆.reports j hj 6 (by simp) _ (by rw [hrep]; exact List.mem_singleton_self _)
      simpa [hno] using this
  refine ⟨ys ++ zs, (w', (s₆, false)), no, Path.append g hp hp₆,
    ⟨(nonempty_iff_ne_empty.2 hne).mono sdiff_empty.ge, fun j hj => (hnew j (mem_sdiff.1 hj).1).2,
      whole_tag _ hT (c := fun k => if k = 0 then cut (5912, 2608) (c 0) else 0) (by simp only [if_true]; rw [cut_cut]; exact hc.1)
        (by simp only [if_true]; rw [hc.2.eq]; exact (withTags_parts _ _ _).2.2.2.2.2) fun j hj => by
          rw [show curve ((trio 2).f 1) (fun k => if k = 0 then cut (5912, 2608) (c 0) else 0) ((trio 2).point j) =
            cut (5912, 2608) (c 0) by simp [curve]]
          exact (hnew j (mem_sdiff.1 hj).1).1⟩,
    fun j => ?_⟩
  by_cases hj : j ∈ (trio 2).members 1
  · have hr := hs₆.runs j hj
    obtain ⟨h1, h2⟩ := lrun_seatS g (th key) ((trio 2).members 1) own (handNo T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ)
      (D (th key) T₀ δ handReplies (2 + 1)) q₀ (if j ∈ (∅ : Finset (Party (trio 2))) then 0 + 6 + 1 else 0 + 6) j
    refine ⟨_, List.mem_of_getElem? hr, h1, by rw [h2, Dl_tS]; rfl, ?_⟩
    rw [lrun_noS, hno]
  · have hne' : ∀ i ∈ (trio 2).members 1, d j ≠ d i := fun i hi h =>
      hj ((numberedS_inj univ _ (mem_univ j) (mem_univ i) h) ▸ hi)
    have hr : s₆.runs[d j]? = some (handRun0 T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ s j) := by
      rw [hkeep (d j) hne', hs₀]
      have hmem : j ∈ (univ : Finset (Party (trio 2))).sort (· ≤ ·) := (mem_sort _).2 (mem_univ j)
      simp only [hd_def, numberedS]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_idxOf hmem]; rfl
    have hf : (handRun0 T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ s j).party = j ∧
        (handRun0 T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ s j).transcript.task = th key ∧
        (handRun0 T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ s j).own.1 =
          handNo T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ j := by
      unfold handRun0
      exact ⟨(settleRun_fields _ _).1, by rw [(settleRun_fields _ _).2.2]; rfl, by rw [(settleRun_fields _ _).2.1]; rfl⟩
    exact ⟨_, List.mem_of_getElem? hr, hf.1, hf.2.1, by rw [hf.2.2, hno]⟩

theorem whole_hand : WholeHand := by
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hT⟩ := key_table (trio_ok 2) (.keygen 0) make_ok_trio2 rfl δ
  have hhon : hon (Task.keygen 0 : Task (trio 2)) = (trio 2).members 0 := sdiff_empty
  obtain ⟨n, key, w, s, ⟨xs, hz⟩, hk⟩ := key_reached (trio_ok 2) (.keygen 0) rfl make_ok_trio2
    (by rw [hhon]; exact make_ok_trio2.2.1) (by rw [hhon, trio2_card]; decide) (by decide) hδ hT
  obtain ⟨c, hc0, hc, hrecs⟩ := hk.line
  have hks : KeysAt2 Chain.table key xs w s := ⟨hz, by rw [hk.count, hhon, trio2_card], fun a ha => ⟨by
      obtain ⟨j, -, rfl⟩ := run_of_mem hk.half hk.count ha
      rw [runAt_dg]; rfl, funext fun i => hk.half.named a ha i (notMem_empty i)⟩,
    tables_path hz (by intro I hI; simp [Play.init, World.empty] at hI), hk.home, fun j hj => ⟨_, hc j hj⟩,
    fun y hy => by rw [hk.passed, List.mem_singleton] at hy; rw [hy]⟩
  obtain ⟨ys, z, no, hp, hnew, hruns⟩ := hand_path hks hk.zero hc0 fun x hx => (hrecs x hx).2
  exact ⟨trio 2, _, z, key, (trio 2).members 0, 1, no, trio_ok 2, ⟨_, Path.append _ hz hp⟩, th_ok hk.home,
    Holds.path (z := (w, (s, false))) hk.holds hp, hnew, fun j _ => hruns j⟩
end MoulinHelped.Witness.More
