import MoulinMajority.Witness.Runs.BatchNfRun
import MoulinMajority.Witness.Runs.HandNfM
import MoulinMajority.Witness.Runs.MoreHandEcho
import MoulinMajority.Witness.Runs.MoreKeyAll
noncomputable section
namespace MoulinMajority.Witness.More
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common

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
  obtain ⟨ys, w', hp, -⟩ := early_pathS g (th key) T δ r univ pins he.dith (by rfl) (th_ok hk.home) hSt
    ⟨⟨0, by decide⟩, mem_univ _⟩ he.long he.calm κ (fun j _ => he.done j) w s false _ hs (by rw [hlen]; decide)
    (fun j _ _ => by
      rw [List.countP_eq_zero.2 (fun a ha => by simp [(hk.runs a ha).1, Task.cap])]
      simp [Task.cap, trio])
    (fun b hb => (hk.runs b hb).2) hun
    (fun j _ => by
      refine ⟨?_, fun j' i hi => ?_⟩
      · rw [(he.nonce j).1, hlen]; congr 1
        simp only [numberedS]
        rw [Fin.sort_univ]; exact congrArg (3 + ·) (List.idxOf_finRange j).symm
      · have := (he.nonce j).2 j' i hi
        rw [hlen, show #(univ : Finset (Party (trio 2))) = 6 from Finset.card_fin 6]; omega)
    (enters_hand g T δ r ((trio 2).members 0) key 1 w.committed 2 κ s (univ.sort (· ≤ ·)) s rfl)
  exact ⟨ys, w', hp⟩

theorem sum_four {c : ℕ → Vals} (hc : c 0 = 0) {own : Party (trio 2) → OutputShares}
    (ho : ∀ j ∈ (trio 2).members 0, own j .key = curve 1 c ((trio 2).point j) ∧ own j .blind = 0 ∧ own j .pad = 0) :
    cut (2944, 1280) (∑ j ∈ (th key).dealers.toFinset, ((sent0 (th key) j).body (own j)).sum) = 0 := by
  have hD : (th key).dealers.toFinset = (trio 2).members 0 := sort_toFinset _ _
  have h0 : ∑ j ∈ (trio 2).members 0, weight (trio 2).point ((trio 2).members 0) j 0 • curve 1 c ((trio 2).point j) = 0 :=
    (through_curve (trio2_inj 0) (trio2_le 0) (by rw [trio2_card]; norm_num) c 0).trans (by simp [curve, sum_range_succ', hc])
  have e : ∀ j ∈ (trio 2).members 0, ((sent0 (th key) j).body (own j)).sum = cut (2960, 1312)
      (weight (trio 2).point ((trio 2).members 0) j 0 • cat (2944, 1280) (curve 1 c ((trio 2).point j)) 0) := fun j hj => by
    have hj' : j ∈ (th key).parties := hj
    simp only [sent0, heldH, weightIn, if_pos hj', (ho j hj).1, (ho j hj).2.1, (ho j hj).2.2, add_zero]
    rfl
  rw [hD, sum_congr rfl e]
  generalize (fun j => curve 1 c ((trio 2).point j)) = v at h0
  funext k
  have h1 := congrArg (fun x => (x k).1) h0
  have h2 := congrArg (fun x => (x k).2) h0
  simp only [Finset.sum_apply, Prod.fst_sum, Prod.snd_sum, Pi.smul_apply, smul_eq_mul, Prod.fst_mul, Prod.snd_mul] at h1 h2
  apply Prod.ext
  · by_cases hk : k < 2944
    · simpa [cut, cat, hk, show k < 2960 by omega, Prod.fst_sum] using h1
    · simp [cut, hk]
  · by_cases hk : k < 1280
    · simpa [cut, cat, hk, show k < 1312 by omega, Prod.snd_sum] using h2
    · simp [cut, hk]

theorem Holds.path {G : Setup} {g : Oracles} {key : KeyInfo} {xs : List (Move G)} {z z' : Play G} (h : Holds g z.2.1 key)
    (hp : Path Task.plan g z xs z') : Holds g z'.2.1 key := by
  obtain ⟨h0, hr, h1, h2, h3, c, hc, hw⟩ := h
  exact ⟨h0, fun j hj => reports_path hp _ (hr j hj), h1, h2, h3, c, hc, fun j hj => recs_path' hp _ (hw j hj)⟩

theorem hand_path (hk : KeysAt2 g key xs w s) (hT : key.t = 0) {c : ℕ → Vals} (hc : c 0 = 0)
    (hrecs : ∀ x ∈ s.stored, x.2.2 = curve 1 c ((trio 2).point x.1)) :
    ∃ ys z no, Path Task.plan g (w, (s, false)) ys z ∧ Holds g z.2.1 { key with runNo := no, committee := 1 } ∧
      ∀ j, ∃ a ∈ z.2.1.runs, a.party = j ∧ a.transcript.task = th key ∧ a.own.1 = no := by
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨κ, he⟩ := hand_early key T₀ δ handReplies hδ handReplies_nonce
  obtain ⟨ys, w', hp⟩ := hand_entered hk he
  have hv := passed_zero hk.passed (rid₀ (th key) T₀ δ handReplies)
  have hnf := nofail_zero' (g := g) (s := s) δ κ he.done hv
  have hne : (th key).receivers ≠ ∅ := (show ((trio 2).members 1).Nonempty from ⟨⟨3, by decide⟩, by decide⟩).ne_empty
  have hκ : ∀ j, κ j = handKept (th key) := fun j =>
    (PartySteps.done.inj ((after_three_hand (th key) hne T₀ δ handReplies j).symm.trans (he.done j))).symm
  have hown := handOwn_zero (G := trio 2) rfl ((trio 2).members 0) key 1 δ handReplies w.committed κ hκ hv s
  obtain ⟨zs, s₃, hp₃, hs₃⟩ := late_roundsS g δ (th key) univ _ (handNo T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ)
    (D (th key) T₀ δ handReplies (2 + 1)) _ T₀ pins hδ rfl (numberedS univ s.runs.length) (numberedS_inj univ _)
    (hand_late_of hnf.1 hnf.2).calm w' false 3 0 _ le_rfl
    (lhalf_zero_hand g T₀ δ handReplies ((trio 2).members 0) key 1 univ w.committed 2 κ s { s with runs := s.runs ++
      ((univ.sort (· ≤ ·)).map (handRun0 T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ s)) } s.runs.length rfl rfl)
  replace hnf := hnf.2
  obtain ⟨no, hno⟩ : ∃ no, handNo T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ = fun _ => no := ⟨_, rfl⟩
  have hq : handQ₀ T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ =
      fun j => (fun _ => none) <$> resharing (th key) j key 1 no := funext fun j => by rw [handQ₀, hno]; rfl
  have hown' : ∀ j x, handOwn T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ s j x =
      if j ∈ (trio 2).members 0 ∧ x = Output.key then (s.share (th key) j).getD 0 else 0 := hown
  rw [hno, hq] at hs₃; rw [hq] at hnf
  generalize handOwn T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ s = own at hs₃ hnf hown'
  generalize hD : D (th key) T₀ δ handReplies (2 + 1) = D₀ at hs₃
  have hDt : D₀.task = th key := by rw [← hD]; rfl
  set q₀ : Party (trio 2) → PostCommit (trio 2) (Option ReadyBatch) := fun j => (fun _ => none) <$> resharing (th key) j key 1 no with hq₀
  have hsum : ∀ j, cut (2944, 1280) (heardAtS g (th key) univ own q₀ 0 j).1.sum = 0 := fun j =>
    sum_four (key := key) hc fun i hi => ⟨by
      obtain ⟨v, hv⟩ := hk.stored i (mem_sdiff.2 ⟨hi, notMem_empty _⟩)
      have hi' : i ∈ (th key).parties := hi
      rw [hown', if_pos ⟨hi, rfl⟩, State.share, if_pos hi']
      cases hf : s.stored.find? fun y => y.1 = i ∧ y.2.1 = key with
      | none => simpa using List.find?_eq_none.1 hf _ hv
      | some y =>
        have hy := List.find?_some hf
        simp only [decide_eq_true_eq] at hy
        rw [← hy.1]; exact hrecs y (List.mem_of_find?_eq_some hf), by simp [hown'], by simp [hown']⟩
  have hst : ∀ j ∈ (trio 2).members 1, lateAtS g (th key) univ own q₀ 3 j =
      ([.store { key with runNo := no, committee := 1 } fun o => cut (2944, 1280) (o .keyMask + (heardAtS g (th key) univ own q₀ 0 j).1.sum)],
        .send { echo := (th key).receivers } (reporting { key with runNo := no, committee := 1 })) := fun j hj => by
    have := hnf j hj
    rw [lqS, lateAtS_walk] at this
    rw [lateAtS_walk]; exact walk_store g (th key) key 1 no j _ _ _ this
  have hrun : ∀ j, s₃.runs[numberedS univ s.runs.length j]? = some (lrunS g (th key) univ own (fun _ => no) D₀ q₀ 3 j) :=
    fun j => by simpa using hs₃.runs j (mem_univ _)
  have hseat := lrun_seatS g (th key) univ own (fun _ => no) D₀ q₀ 3
  obtain ⟨us, s₄, hp₄, hrep, hsame⟩ := echo_round g (E := (th key).receivers) (D := DlS g (th key) univ own D₀ q₀ 3)
    (key := { key with runNo := no, committee := 1 }) w' false (numberedS univ s.runs.length) (((trio 2).members 1).sort (· ≤ ·)) s₃
    ((sort_nodup _ _).map_on fun a _ b _ h => numberedS_inj univ _ (mem_univ a) (mem_univ b) h)
    (fun i hi => hs₃.tags i (mem_univ _) 3 (by simp) _ _ (congrArg Prod.snd (hst i hi)) hi)
    fun j hj => ⟨_, hrun j, (hseat j).1, (hseat j).2.2,
      lrun_flyS g (th key) univ own _ D₀ q₀ (congrArg Prod.snd (hst j ((mem_sort _).1 hj)))⟩
  refine ⟨ys ++ (zs ++ us), (w', (s₄, false)), no, Path.append g hp (Path.append g hp₃ hp₄),
    ⟨(nonempty_iff_ne_empty.2 hne).mono sdiff_empty.ge, fun j hj => hrep j ((mem_sort _).2 (mem_sdiff.1 hj).1),
      whole_zero _ hT (c := fun _ => 0) rfl fun j hj => recs_path' hp₄ _ ?_⟩, fun j => ?_⟩
  · have := hs₃.recs j (mem_univ _) 3 (by simp) _ _ (by rw [hst j (mem_sdiff.1 hj).1]; exact List.mem_singleton_self _)
    rwa [show own j .keyMask = 0 by simp [hown'], zero_add, hsum, ← curve_zero_vals] at this
  · obtain ⟨b, hb, h1, h2, h3⟩ := hsame _ (List.mem_of_getElem? (hrun j))
    exact ⟨b, hb, h1.trans (hseat j).1, by rw [h2, (hseat j).2.2, Dl_tS, hDt], by rw [h3, (hseat j).2.1]⟩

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
end MoulinMajority.Witness.More
