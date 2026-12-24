import MoulinMajority.Witness.NonzeroKey.KeyGeneration
import MoulinMajority.Witness.Runs.MoreHandAll
import MoulinMajority.Witness.Runs.RestFitsLate
/-! # A resharing in the static game, with no name in its last state -/
noncomputable section
namespace MoulinMajority.Witness.Handover
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common MoulinMajority.Witness.More
open Moulin.Proof.Box (Ora)
variable {g : Oracles} {key : KeyInfo} {xs : List (Move (trio 2))} {w : World (trio 2)} {s : State (trio 2)}

theorem entered (hk : KeysAt2 g key xs w s) {T : Table (trio 2)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 2)}
    {κ : Party (trio 2) → PrepResult (trio 2)} (he : HandEarly key T δ r 3 κ) {n : ℕ} (hn : n ≤ 2) :
    ∃ ys w₁ zs w', Path Task.plan g (w, (s, false)) ys (w₁, (s, false)) ∧ HalfS (th key) T δ r univ (numberedS univ 3) n ∅ w₁ ∧
      w₁.runs.length = 9 ∧ w₁.committed = w.committed ∧ Path Task.plan g (w₁, (s, false)) zs (w', ({ s with runs := s.runs ++ ((univ.sort (· ≤ ·)).map
      (handRun0 T δ r ((trio 2).members 0) key 1 w.committed 2 κ s)) }, false)) ∧
      HalfS (th key) T δ r univ (numberedS univ 3) 2 univ w' ∧ w'.runs.length = 9 ∧ w'.committed = passedAfter w.committed (rid₀ (th key) T δ r) := by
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
  have six : #(univ : Finset (Party (trio 2))) = 6 := Finset.card_fin 6
  have hS : (univ : Finset (Party (trio 2))).Nonempty := ⟨⟨0, by decide⟩, mem_univ _⟩
  obtain ⟨w₀, hp₀, hr₀, -, htb₀, hpa₀⟩ := startsS g (th key) T δ r pins he.dith (by rfl) (th_ok hk.home) (s, false) hs (univ.sort (· ≤ ·)) w (sort_nodup _ _)
    (fun j _ => hSt (mem_univ j)) (by rw [length_sort, hlen, six]; decide) fun j _ _ => by
      rw [List.countP_eq_zero.2 (fun a ha => by simp [(hk.runs a ha).1, Task.cap])]
      simp [Task.cap, trio]
  have l₀ : w₀.runs.length = 9 := by rw [hr₀, List.length_append, List.length_map, length_sort, hlen, six]
  have hw₀ := first_halfS (th key) T δ r univ w w₀ hr₀ (fun b hb => (hk.runs b hb).2) (by rw [htb₀]; exact hun)
  rw [hlen] at hw₀
  have fly (m) (hm : m < 2) (j) (hj : j ∈ (univ : Finset (Party (trio 2)))) : ∃ m' k', after (th key) j (L (th key) T δ r (m + 1)) = .send m' k' := by
    obtain ⟨m', k', h, -⟩ := he.calm.fly (m + 1) (by omega) j hj; exact ⟨m', k', h⟩
  have first (v : World (trio 2)) (l : v.runs.length = 9) (j) (_ : j ∈ (univ : Finset (Party (trio 2)))) :
      (r 0).nonces j = .inl (numberedS univ 3 j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < v.runs.length := by
    refine ⟨?_, fun j' i hi => l ▸ (he.nonce j).2 j' i hi⟩
    rw [(he.nonce j).1]; congr 1
    simp only [numberedS]
    rw [Fin.sort_univ]; exact congrArg (3 + ·) (List.idxOf_finRange j).symm
  obtain ⟨y₁, w₁, hp₁, hw₁, l₁, q₁⟩ := roundsS g (th key) T δ r univ pins he.dith (by rfl) _ (numberedS_inj univ 3) hS he.calm (s, false) n 0 w₀
    (by omega) hw₀ (fun m _ h => fly m (by omega)) fun _ _ => first w₀ l₀
  rw [zero_add] at hw₁
  obtain ⟨y₂, w₂, hp₂, hw₂, l₂, q₂⟩ := roundsS g (th key) T δ r univ pins he.dith (by rfl) _ (numberedS_inj univ 3) hS he.calm (s, false) (2 - n) n w₁
    (by omega) hw₁ (fun m _ h => fly m (by omega)) fun _ _ => first w₁ (l₁.trans l₀)
  rw [show n + (2 - n) = 2 by omega] at hw₂
  obtain ⟨y₃, w₃, hp₃, hw₃, l₃, q₃, -⟩ := round_passS g (th key) T δ r univ pins he.dith (by rfl) _ (numberedS_inj univ 3) (N := 3) (n := 2) (by omega) he.calm κ false
    (univ.sort (· ≤ ·)) ∅ w₂ s _ (sort_nodup _ _) (fun j _ => ⟨mem_univ _, notMem_empty _⟩) hw₂ (fun h => absurd h (by omega)) (fun j _ => he.done j)
    (by rw [q₂, q₁, hpa₀]; exact enters_hand g T δ r ((trio 2).members 0) key 1 w.committed 2 κ s (univ.sort (· ≤ ·)) s rfl)
  exact ⟨_, w₁, _, w₃, Path.append g hp₀ hp₁, hw₁, l₁.trans l₀, q₁.trans hpa₀, Path.append g hp₂ hp₃, by simpa using hw₃, l₃.trans (l₂.trans (l₁.trans l₀)),
    by rw [q₃ (List.ne_nil_of_mem ((mem_sort _).2 (mem_univ ⟨0, by decide⟩))), q₂, q₁, hpa₀]⟩
theorem runAt_open {G : Setup} (t : Task G) (T δ r) (j : Party G) : ∀ n, (∀ m ≤ n, ∃ o k, after t j (L t T δ r m) = .send o k) → (runAt t T δ r n j).result = none
  | 0, _ => by simp only [runAt]; split <;> rfl
  | n + 1, h => by
    obtain ⟨o, k, e⟩ := h _ le_rfl
    simp only [runAt, e]; exact runAt_open t T δ r j n fun m hm => h m (by omega)

theorem sum_old {c : ℕ → Vals} {own : Party (trio 2) → OutputShares}
    (ho : ∀ j ∈ (trio 2).members 0, own j .key = curve 1 c ((trio 2).point j) ∧ own j .blind = 0 ∧ own j .pad = 0) :
    cut (2944, 1280) (∑ j ∈ (th key).dealers.toFinset, ((sent0 (th key) j).body (own j)).sum) = cut (2944, 1280) (c 0) := by
  have hD : (th key).dealers.toFinset = (trio 2).members 0 := sort_toFinset _ _
  have h0 : ∑ j ∈ (trio 2).members 0, weight (trio 2).point ((trio 2).members 0) j 0 • curve 1 c ((trio 2).point j) = c 0 :=
    (through_curve (trio2_inj 0) (trio2_le 0) (by rw [trio2_card]; norm_num) c 0).trans (by simp [curve, sum_range_succ'])
  have e : ∀ j ∈ (trio 2).members 0, ((sent0 (th key) j).body (own j)).sum = cut (2960, 1312)
      (weight (trio 2).point ((trio 2).members 0) j 0 • cat (2944, 1280) (curve 1 c ((trio 2).point j)) 0) := fun j hj => by
    have hj' : j ∈ (th key).parties := hj
    simp only [sent0, heldH, weightIn, if_pos hj', (ho j hj).1, (ho j hj).2.1, (ho j hj).2.2, add_zero]
    rfl
  rw [hD, sum_congr rfl e, ← h0]
  generalize (fun j => curve 1 c ((trio 2).point j)) = v
  funext k
  apply Prod.ext
  · by_cases hk : k < 2944
    · simp [cut, cat, hk, show k < 2960 by omega, Prod.fst_sum]
    · simp [cut, hk]
  · by_cases hk : k < 1280
    · simp [cut, cat, hk, show k < 1312 by omega, Prod.snd_sum]
    · simp [cut, hk]

/-- The resharing, cut after round n: what holds at the cut (w₁) and at the end (z). -/
structure Cut (g : Oracles) (key : KeyInfo) (v : Vals) (n : ℕ) (s : State (trio 2)) (w w₁ : World (trio 2)) (z : Play (trio 2)) (no : ℕ)
    (I : SessionId (trio 2)) (T : Table (trio 2)) : Prop where
  before : ∃ ys, Path Task.plan g (w, (s, false)) ys (w₁, (s, false))
  after : ∃ zs, Path Task.plan g (w₁, (s, false)) zs z
  len : w₁.runs.length = 9 ∧ z.1.runs.length = 9
  same : w₁.committed = w.committed
  table : w₁.tables.lookup I = some T ∧ I.1 = th key
  named : (∀ b ∈ w₁.runs, b.own.1.named = fun _ => none) ∧ ∀ b ∈ z.1.runs, b.own.1.named = fun _ => none
  waits : ∀ j : Party (trio 2), ∃ a, w₁.runs[3 + j.val]? = some a ∧ a.party = j ∧ a.transcript.task = th key ∧ a.transcript.sid = some I ∧
    a.transcript.past.length = n ∧ a.wait.isSome ∧ a.result = none
  number : (z.1.committed.map (·.1))[no]? = some I
  passed : ∀ j : Party (trio 2), ∃ a, z.1.runs[3 + j.val]? = some a ∧ a.party = j ∧ a.transcript.sid = some I ∧ a.result.isSome
  stored : ∀ j ∈ (trio 2).members 1, (j, { key with runNo := no, committee := 1 }) ∈ z.2.1.reports ∧
    (j, { key with runNo := no, committee := 1 }, v) ∈ z.2.1.stored
  online : ∀ j, ∃ a ∈ z.2.1.runs, a.party = j ∧ a.transcript.task = th key ∧ a.own.1 = no
theorem handed (hk : KeysAt2 g key xs w s) {c : ℕ → Vals}
    (hrecs : ∀ x ∈ s.stored, x.1 ∈ (trio 2).members 0 → x.2.2 = curve 1 c ((trio 2).point x.1)) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 2) :
    ∃ w₁ z no I T, Cut g key (cut (2944, 1280) (c 0)) n s w w₁ z no I T := by
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨κ, he⟩ := hand_early key T₀ δ handReplies hδ handReplies_nonce
  obtain ⟨ys₁, w₁, ys, w', hp₁, hw₁, l₁, q₁, hp, hw', l', q'⟩ := entered hk he h2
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
  have num' : (w'.committed.map (·.1))[no]? = some (rid₀ (th key) T₀ δ handReplies) := by
    rw [q', ← congrFun hno ⟨0, by decide⟩]
    refine List.getElem?_idxOf ?_
    unfold passedAfter
    split
    · rename_i u
      obtain ⟨v, u⟩ := Option.isSome_iff_exists.1 u
      exact List.mem_map.2 ⟨_, lookup_mem u, rfl⟩
    · simp
  have hq : handQ₀ T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ =
      fun j => (fun _ => none) <$> resharing (th key) j key 1 no := funext fun j => by rw [handQ₀, hno]; rfl
  have hown' : ∀ j x, handOwn T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ s j x =
      if j ∈ (trio 2).members 0 ∧ x = Output.key then (s.share (th key) j).getD 0 else 0 := hown
  rw [hno, hq] at hs₃; rw [hq] at hnf
  generalize handOwn T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ s = own at hs₃ hnf hown'
  generalize hD : D (th key) T₀ δ handReplies (2 + 1) = D₀ at hs₃
  have hDt : D₀.task = th key := by rw [← hD]; rfl
  set q₀ : Party (trio 2) → PostCommit (trio 2) (Option ReadyBatch) := fun j => (fun _ => none) <$> resharing (th key) j key 1 no with hq₀
  have hsum : ∀ j, cut (2944, 1280) (heardAtS g (th key) univ own q₀ 0 j).1.sum = cut (2944, 1280) (c 0) := fun j =>
    sum_old (key := key) fun i hi => ⟨by
      obtain ⟨v, hv⟩ := hk.stored i (mem_sdiff.2 ⟨hi, notMem_empty _⟩)
      have hi' : i ∈ (th key).parties := hi
      rw [hown', if_pos ⟨hi, rfl⟩, State.share, if_pos hi']
      cases hf : s.stored.find? fun y => y.1 = i ∧ y.2.1 = key with
      | none => simpa using List.find?_eq_none.1 hf _ hv
      | some y =>
        have hy := List.find?_some hf
        simp only [decide_eq_true_eq] at hy
        rw [← hy.1]; exact hrecs y (List.mem_of_find?_eq_some hf) (hy.1 ▸ hi), by simp [hown'], by simp [hown']⟩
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
  have num (j : Party (trio 2)) : numberedS univ 3 j = 3 + j.val := by
    simp only [numberedS]
    rw [Fin.sort_univ]; exact congrArg (3 + ·) (List.idxOf_finRange j)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨w₁, (w', (s₄, false)), no, _, _, ⟨_, hp₁⟩, ⟨_, Path.append g hp (Path.append g hp₃ hp₄)⟩, ⟨l₁, l'⟩, q₁, ⟨hw₁.table (.inl h1), rfl⟩,
    ⟨hw₁.named, hw'.named⟩, fun j => ?_, num', fun j => ?_, fun j hj => ⟨hrep j ((mem_sort _).2 hj), recs_path' hp₄ _ ?_⟩, fun j => ?_⟩
  · obtain ⟨o, k, e, -⟩ := he.calm.fly (m + 1) (by omega) j (mem_univ _)
    refine ⟨_, num j ▸ hw₁.runs j (mem_univ _), ?_⟩
    rw [if_neg (notMem_empty _)]
    exact ⟨runAt_seat .., runAt_t .., by rw [runAt_dg, D_rid], runAt_len .., by rw [(runAt_wait _ _ _ _ e nofun).1]; rfl,
      runAt_open _ _ _ _ _ _ fun i hi => let ⟨o, k, u, _⟩ := he.calm.fly i (by omega) j (mem_univ _); ⟨o, k, u⟩⟩
  · refine ⟨_, num j ▸ hw'.runs j (mem_univ _), ?_⟩
    rw [if_pos (mem_univ _)]
    exact ⟨runAt_seat .., by rw [runAt_dg, D_rid], by rw [runAt_kept (he.done j)]; rfl⟩
  · have := hs₃.recs j (mem_univ _) 3 (by simp) _ _ (by rw [hst j hj]; exact List.mem_singleton_self _)
    rwa [show own j .keyMask = 0 by simp [hown'], zero_add, hsum] at this
  · obtain ⟨b, hb, h1, h2, h3⟩ := hsame _ (List.mem_of_getElem? (hrun j))
    exact ⟨b, hb, h1.trans (hseat j).1, by rw [h2, (hseat j).2.2, Dl_tS, hDt], by rw [h3, (hseat j).2.1]⟩

def Home {G : Setup} (t : Task G) (x : Ask) : Prop := ∀ key sh, x = .store key sh → key.committee = t.committee
theorem keyQ_home {G : Setup} (t : Task G) (D₀ : Transcript G) (j : Party G) : ∃ f k, keyQ t D₀ j = .send f k ∧ ∀ r l, EveryL (Calm1L t) (Home t) (k r l) := by
  refine ⟨_, _, rfl, fun r l => ?_⟩
  refine EveryL.map (P := Calm1L t) (A := Home t) (fun _ => (none : Option ReadyBatch)) (p := openChecked t j (· .seedCoin) >>= _) ?_
  refine EveryL.bind (everyL_opened t j _ _) fun ω => ?_
  refine EveryL.bind (EveryL.ask fun _ _ h => by cases h) fun Am => ?_
  refine EveryL.bind (EveryL.ask fun _ _ h => by cases h) fun gw => ?_
  refine EveryL.bind (everyL_spread t j _ _ _ _) fun z => ?_
  obtain ⟨Tz, y⟩ := z
  refine EveryL.bind (EveryL.require _) fun _ => ?_
  refine EveryL.bind (EveryL.require _) fun _ => ?_
  unfold storing
  exact EveryL.bind (EveryL.ask fun _ _ h => by cases h; rfl) fun _ =>
    EveryL.bind (EveryL.flight ⟨subset_rfl, fun h => absurd h (by simp), fun _ _ _ _ => rfl⟩) fun _ =>
      EveryL.ask fun _ _ h => by cases h
theorem lateAt_home {G : Setup} (g : Oracles) (t : Task G) (S own D₀) (j : Party G) : ∀ n,
    EveryL (Calm1L t) (Home t) (lateAt g t S own (keyQ t D₀) (n + 1) j).2 ∧ ∀ x ∈ (lateAt g t S own (keyQ t D₀) (n + 1) j).1, Home t x
  | 0 => by
    obtain ⟨f, k, hfk, hk⟩ := keyQ_home t D₀ j
    have h0 : (lateAt g t S own (keyQ t D₀) 0 j).2 = .send f k := by simp only [lateAt, hfk]; rfl
    rw [lateAt, h0]; exact servedLog_keeps g _ (hk _ _)
  | n + 1 => by
    have ih := (lateAt_home g t S own D₀ j n).1
    rw [lateAt]
    generalize (lateAt g t S own (keyQ t D₀) (n + 1) j).2 = q at ih
    cases q with
    | send m k => exact servedLog_keeps g _ (ih.2 _ _)
    | done b => exact ⟨ih, fun _ h => by cases h⟩
    | fail => exact ⟨ih, fun _ h => by cases h⟩
    | ask x k => exact ⟨ih, fun _ h => by cases h⟩
theorem store_home {G : Setup} {g : Oracles} {t : Task G} {S own D₀ m} {j : Party G} {key sh}
    (h : Ask.store key sh ∈ (lateAt g t S own (keyQ t D₀) m j).1) : key.committee = t.committee := by
  cases m with
  | zero =>
    obtain ⟨f, k, hfk, -⟩ := keyQ_home t D₀ j
    simp only [lateAt, hfk, servedLog] at h; cases h
  | succ n => exact (lateAt_home g t S own D₀ j n).2 _ h key sh rfl
/-- The first committee makes the key k. -/
theorem keyed (g : Oracles) (k : Pair) (rng : InRange k) (hb : bits Class.c32.row k = (true, true)) :
    ∃ xs w s key c, KeysAt2 g key xs w s ∧ (∀ a ∈ w.runs, a.wait = none) ∧ Common.image (g (Ora.a key.rho)) k = key.t ∧
      c 0 = keyAndGram Class.c32.row k ∧ (∀ j ∈ (trio 2).members 0, (j, key) ∈ s.reports) ∧ w.committed.length = 1 ∧ (∀ x ∈ s.stored, x.2.1.committee = 0) ∧
      ∀ x ∈ s.stored, x.1 ∈ (trio 2).members 0 → x.2.2 = curve 1 c ((trio 2).point x.1) := by
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨t, htm⟩ : ∃ t : Task (trio 2), t = .keygen 0 := ⟨_, rfl⟩
  have ht : t.Ok := htm ▸ make_ok_trio2
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    subst htm; show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T, hbad, hT⟩ := make_values_key shifts (trio_ok 2) rfl t htm ht (planned _ (trio_ok 2) t ht (by rw [htm]; rfl))
    (make_core_nonempty rfl t htm ht.2.1) (make_core_sub t htm) hlen δ (Keyed.sgKey k) Keyed.sgKey_ne
  obtain ⟨N, κ, he⟩ := key_early_on planned (trio_ok 2) rfl t htm ht T δ keyReplies2 hδ keyReplies2_nonce rfl hbad (Keyed.program_sure_key t 0 htm _ hT)
  obtain ⟨i, hi⟩ := ht.2.1
  have hk : t.slots = 0 := by rw [htm]; rfl
  have hz : Keyed.KeyKeep t (keepOn 0 T δ keyReplies2 N (fun _ => κ) fun _ => 0) k := Keyed.key_out (i := i) (trio_ok 2) htm ht
    (agree_ownOf t T (dithOf t δ)) (replies_true t (own' t T δ) keyReplies2 fun _ => by subst htm; exact ⟨rfl, empty_subset _⟩)
    (by subst htm; exact he.done i hi) rng hb hT
    (pad_cancel_all t T δ (dealers_all t htm (by subst htm; show #((trio 2).members 0) ≤ _; rw [trio2_card]; rfl)))
    fun j _ => by subst htm; exact keepOn_eq rfl 0 T δ keyReplies2 he.long κ j
  obtain ⟨hnf, key, hhome, hT0, hst, hrep⟩ := Keyed.key_stored g t t.parties _ (D t T δ keyReplies2 N) (trio_ok 2) ht hk ⟨i, hi⟩ rng hz
  obtain ⟨c, hc0, hc⟩ := Keyed.key_shared g t t.parties _ (D t T δ keyReplies2 N) (trio_ok 2) ht hk rng hz
  subst htm
  have hl : KeyLateOn g 0 T δ keyReplies2 N (fun _ => κ) (fun _ => 0) 5 key := .of (fun _ => wide_zero g) (fun n hn j _ => hnf n hn j)
    (fun j _ => ⟨4, by omega, hst j⟩) (fun j _ => ⟨5, le_rfl, hrep j⟩) hhome
  have long := he.long
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hen := enters_on g 0 T δ keyReplies2 n (fun _ => κ) (fun _ => 0) hl.wide (((trio 2).members 0).sort (· ≤ ·)) GameState.init.2
  obtain ⟨xs, w, hp, hw, len, hpass⟩ := early_path g (.keygen 0) T δ keyReplies2 pins he.dith rfl ht he.long he.calm (fun _ => κ)
    (fun j hj => he.done j hj) World.empty GameState.init.2 false _ (fun j _ => rfl) (by decide) (fun j _ _ => by simp [World.empty, Task.cap, trio])
    (by simp [World.empty]) (by simp [World.empty]) (fun j hj => ⟨(he.nonce j hj).1, fun j' i h => ((he.nonce j hj).2 j' i h).trans_le (Nat.le_add_left ..)⟩) hen
  obtain ⟨ys, s, hp', hs, hf⟩ := late_roundsF g (.keygen 0) ((trio 2).members 0) _ (fun _ => 0) _ _ rfl (numbered (Task.keygen 0 : Task (trio 2)) 0)
    (numbered_inj _ 0) hl.calm w false 5 0 _ le_rfl (lhalf_zero_on g 0 T δ keyReplies2 (n + 1) (fun _ => κ) (fun _ => 0)
      { GameState.init.2 with runs := GameState.init.2.runs ++ ((((trio 2).members 0).sort (· ≤ ·)).map fun j =>
        keyRun0 (.keygen 0) (D (.keygen 0) T δ keyReplies2 (n + 1)) ((entryAt (.keygen 0) T δ keyReplies2 [] n j κ).out + Pi.single .wideMask 0) j) }
      (List.nil_append _)) nofun
  have l3 : w.runs.length = 3 := len.trans (by decide)
  have each (a) (ha : a ∈ w.runs) : ∃ j ∈ (trio 2).members 0, a = runAt (.keygen 0) T δ keyReplies2 (n + 1) j := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hi' : i < (((trio 2).members 0).sort (· ≤ ·)).length := by rw [length_sort, trio2_card]; omega
    have m := (mem_sort _).1 (List.getElem_mem hi')
    have hr := hw.runs _ m
    have e : numbered (Task.keygen 0 : Task (trio 2)) (World.empty : World (trio 2)).runs.length (((trio 2).members 0).sort (· ≤ ·))[i] = i :=
      (zero_add _).trans ((sort_nodup _ _).idxOf_getElem i hi')
    rw [e, List.getElem?_eq_getElem hi, if_pos (show _ ∈ (Task.keygen 0 : Task (trio 2)).parties from m)] at hr
    exact ⟨_, m, Option.some.inj hr⟩
  refine ⟨xs ++ ys, w, s, key, c, ⟨Path.append g hp hp'.1, l3, fun a ha => ⟨?_, hw.named a ha⟩,
    tables_path hp (by intro I hI; simp [World.empty] at hI), hhome, fun j hj => ⟨_, hs.recs j (mem_sdiff.1 hj).1 4 (by simp) key _ (hst j).choose_spec⟩,
    fun y hy => ?_⟩, fun a ha => ?_, hT0, hc0, fun j hj => hs.reports j hj 5 (by simp) key (hrep j), by rw [hpass]; rfl,
    fun x hx => let ⟨_, _, e, _⟩ := hf x hx; store_home e, fun x hx hj => ?_⟩
  · obtain ⟨j, -, rfl⟩ := each a ha; exact runAt_t ..
  · rw [hpass] at hy; rw [List.mem_singleton.1 hy]
  · obtain ⟨j, hj, rfl⟩ := each a ha
    simp only [runAt, he.done j hj]; rfl
  · obtain ⟨m, sh, e, v⟩ := hf x hx
    rw [v, store_share g _ _ _ _ e]; exact hc _ hj
end MoulinMajority.Witness.Handover
