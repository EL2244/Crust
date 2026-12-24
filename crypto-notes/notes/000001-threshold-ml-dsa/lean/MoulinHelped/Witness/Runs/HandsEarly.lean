import MoulinHelped.Witness.Runs.Move
open Moulin.Engine MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup} (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G) (S : Finset (Party G))

structure HalfS (c : Party G → ℕ) (n : ℕ) (D' : Finset (Party G)) (w : World G) : Prop where
  runs : ∀ j ∈ S, w.runs[c j]? = some (runAt t T δ r (if j ∈ D' then n + 1 else n) j)
  named : ∀ b ∈ w.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none
  table : (1 ≤ n ∨ D'.Nonempty) → w.tables.lookup (rid₀ t T δ r) = some T
  unseen : ¬ (1 ≤ n ∨ D'.Nonempty) → w.tables.lookup (rid₀ t T δ r) = none
  tags : ∀ i ∈ S, ∀ m ≤ (if i ∈ D' then n + 1 else n), ∀ s k, after t i (L t T δ r m) = .send s k → i ∈ s.echo →
    (i, D t T δ r m, (s.body (ownT T (runAt t T δ r m i))).entry) ∈ w.tags

structure CalmS (N : ℕ) : Prop where
  fly : ∀ n < N, ∀ j ∈ S, ∃ m k, after t j (L t T δ r n) = .send m k ∧ m.spread = false ∧ ∀ i ∈ m.echo, i ∉ G.corrupt → i ∈ S
  echo : ∀ n < N, ∀ i ∈ S, ∀ j ∈ S, ∀ mi ki mj kj, after t i (L t T δ r n) = .send mi ki →
    after t j (L t T δ r n) = .send mj kj → mi.echo = mj.echo
  entry : ∀ n < N, ∀ i ∈ S, ∀ m k, after t i (L t T δ r n) = .send m k → ∀ j,
    (m.body (ownT T (runAt t T δ r n i))).entry j = (V t T δ r n).broadcast.list i

theorem take_halfS (hSC : ∀ j ∈ S, j ∉ G.corrupt) (c : Party G → ℕ) {N n : ℕ} (hn : n < N) (hcalm : CalmS t T δ r S N)
    {D' : Finset (Party G)} {w : World G} (hw : HalfS t T δ r S c n D' w) {j : Party G} (hj : j ∈ S) (hjD : j ∉ D')
    {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} (hm : after t j (L t T δ r n) = .send m k) :
    (runAt t T δ r n j).take w.tags (fun i => (runAt t T δ r n j).transcript.past.length = 2 ∧ w.KeysDiffer (runAt t T δ r n j) i)
      (V t T δ r n).broadcast ((V t T δ r n).priv j) = some (.inr (k (V t T δ r n).broadcast (V t T δ r n).broadcast.list)) := by
  obtain ⟨m', k', hm', hs, hsub⟩ := hcalm.fly n hn j hj
  rw [hm] at hm'; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hm'
  obtain ⟨hwait, hhead⟩ := runAt_wait t T δ r hm fun h0 => first_flight t T δ r (h0 ▸ hm)
  have ha : runAt t T δ r n j ∈ w.runs := by
    have := hw.runs j hj; rw [if_neg hjD] at this; exact List.mem_of_getElem? this
  refine take_ok _ _ _ _ _ hwait hhead hs (fun _ => ?_) (by simp [V, honest, formReply]) fun i hi hiC => ⟨?_, ?_⟩
  · rw [runAt_seat]; exact (hcalm.entry n hn j hj m k hm j).symm
  · rintro ⟨-, hA | ⟨b, hb, hbn⟩⟩
    · exact hA (hw.named _ ha i hiC)
    · have hbw : b ∈ w.runs := List.mem_of_find?_eq_some hb
      rw [runAt_seat] at hbn
      exact hbn (hw.named b hbw j (hSC j hj))
  · have hio : i ∈ S := hsub i (mem_of_mem_erase hi) hiC
    obtain ⟨mi, ki, hmi, -, -⟩ := hcalm.fly n hn i hio
    have hie : i ∈ mi.echo := by rw [hcalm.echo n hn i hio j hj mi ki m k hmi hm]; exact mem_of_mem_erase hi
    refine ⟨_, hw.tags i hio n (by split_ifs <;> omega) mi ki hmi hie, rfl, (runAt_dg t T δ r n j).symm, ?_⟩
    dsimp only
    rw [runAt_seat, hcalm.entry n hn i hio mi ki hmi j]

theorem step_halfS {ρ : Task G → Plan} {U : Above G} (stop : Bool) (aim : Aim G) (n₀ : ℕ) (s : U.σ)
    (hSC : ∀ j ∈ S, j ∉ G.corrupt) (c : Party G → ℕ) (hci : Set.InjOn c S) {N n : ℕ} (hn : n < N) (hcalm : CalmS t T δ r S N)
    {D' : Finset (Party G)} {w : World G} (hw : HalfS t T δ r S c n D' w) {j : Party G} (hj : j ∈ S) (hjD : j ∉ D')
    (h0 : n = 0 → (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length)
    {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} (hf : after t j (L t T δ r (n + 1)) = .send m k) :
    ∃ b w', step ρ ((mode' ρ U stop aim n₀).pinned T δ) (.reply (c j) (V t T δ r n).broadcast ((V t T δ r n).priv j)) (w, s) =
      PMF.pure (.sent b, w', s) ∧ HalfS t T δ r S c n (insert j D') w' ∧ w'.runs.length = w.runs.length ∧ w'.committed = w.committed := by
  have ha := hw.runs j hj; rw [if_neg hjD] at ha
  obtain ⟨m₀, k₀, hm₀, -, -⟩ := hcalm.fly n hn j hj
  have htake := take_halfS t T δ r S hSC c hn hcalm hw hj hjD hm₀
  have hnon : (runAt t T δ r n j).transcript.past.length = 0 → (V t T δ r n).broadcast.nonces (runAt t T δ r n j).party = .inl (c j) ∧
      ∀ j' i, (V t T δ r n).broadcast.nonces j' = .inl i → i < w.runs.length := by
    intro h; rw [runAt_dg] at h; simp only [D, List.length_reverse, L_length] at h; subst h
    rw [runAt_seat]; simpa [V, honest, formReply] using h0 rfl
  rw [reply_eq T δ stop aim n₀ w s (c j) _ _ _ ha htake hnon]
  have hk : k₀ (V t T δ r n).broadcast (V t T δ r n).broadcast.list = .send m k := by
    rw [after_succ, hm₀] at hf; simpa [PartySteps.after_nil] using hf
  rw [hk, settle_fly, PMF.pure_map]
  refine ⟨_, _, rfl, ?_, by simp [(noted_runs T _ _).1], (noted_runs T _ _).2.2⟩
  have hdg : (⟨(runAt t T δ r n j).transcript.task, (V t T δ r n).broadcast :: (runAt t T δ r n j).transcript.past⟩ : Transcript G) = D t T δ r (n + 1) := by
    rw [runAt_dg]; simp [D, L_succ]
  have hlook : (w.noted ⟨(runAt t T δ r n j).transcript.task, (V t T δ r n).broadcast :: (runAt t T δ r n j).transcript.past⟩ T).tables.lookup
      (rid₀ t T δ r) = some T := by
    rw [hdg]; refine noted_lookup T (D_rid t T δ r n) ?_
    by_cases h : 1 ≤ n ∨ D'.Nonempty
    · exact .inr (hw.table h)
    · exact .inl (hw.unseen h)
  have hhd : (heard (runAt t T δ r n j) (V t T δ r n).broadcast ((V t T δ r n).priv j) (dithAfter δ (runAt t T δ r n j))).transcript =
      D t T δ r (n + 1) := by rw [← hdg]; rfl
  have hbody : ∀ (w₂ : World G), w₂.tables = (w.noted ⟨(runAt t T δ r n j).transcript.task, (V t T δ r n).broadcast ::
      (runAt t T δ r n j).transcript.past⟩ T).tables → bodyIn w₂ (c j) (heard (runAt t T δ r n j) (V t T δ r n).broadcast ((V t T δ r n).priv j)
        (dithAfter δ (runAt t T δ r n j))) m = m.body (ownT T (heard (runAt t T δ r n j) (V t T δ r n).broadcast ((V t T δ r n).priv j)
        (dithAfter δ (runAt t T δ r n j)))) := by
    intro w₂ hw₂
    simp only [bodyIn]
    rw [own_eq_ownT T]
    simp only [hhd, D_rid, Option.bind_some, hw₂, hlook]
  have hrun : runAt t T δ r (n + 1) j = { heard (runAt t T δ r n j) (V t T δ r n).broadcast ((V t T δ r n).priv j)
      (dithAfter δ (runAt t T δ r n j)) with wait := some k, log := (m, m.body (ownT T (heard (runAt t T δ r n j)
      (V t T δ r n).broadcast ((V t T δ r n).priv j) (dithAfter δ (runAt t T δ r n j))))) :: (heard (runAt t T δ r n j) (V t T δ r n).broadcast
      ((V t T δ r n).priv j) (dithAfter δ (runAt t T δ r n j))).log } := by
    simp only [runAt, hf]
  have hjlt : c j < w.runs.length := by
    rcases List.getElem?_eq_some_iff.1 ha with ⟨h, -⟩; exact h
  have hseat : (heard (runAt t T δ r n j) (V t T δ r n).broadcast ((V t T δ r n).priv j) (dithAfter δ (runAt t T δ r n j))).party = j := by
    simp [heard, runAt_seat]
  refine ⟨fun i hi => ?_, fun b hb => ?_, fun _ => ?_, fun h => absurd (.inr (insert_nonempty _ _)) h, ?_⟩
  · by_cases hij : i = j
    · subst hij
      simp only [mem_insert_self, if_true, (noted_runs T _ _).1, Run.send]
      rw [List.getElem?_set_self hjlt, hbody _ rfl, hrun]
    · have hne : c j ≠ c i := fun h => hij (hci hi hj h.symm)
      simp only [(noted_runs T _ _).1, List.getElem?_set_ne hne, mem_insert, hij, false_or]
      exact hw.runs i hi
  · simp only [(noted_runs T _ _).1] at hb
    rcases List.mem_or_eq_of_mem_set hb with hb | rfl
    · exact hw.named b hb
    · intro i hiC
      simp only [Run.send, heard]
      have hnamed := hw.named _ (List.mem_of_getElem? ha) i hiC
      split_ifs
      · simp [V, honest, formReply, hiC]
      · exact hnamed
  · exact hlook
  · intro i hi m₂ hm₂ s₂ k₂ hs₂ hie
    simp only [(noted_runs T _ _).2.1, Run.send, hseat]
    by_cases hcase : i = j ∧ m₂ = n + 1
    · obtain ⟨rfl, rfl⟩ := hcase
      rw [hf] at hs₂; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hs₂
      rw [if_pos hie, hbody _ rfl, hhd, hrun]
      exact List.mem_cons_self
    · have hold : m₂ ≤ if i ∈ D' then n + 1 else n := by
        by_cases hij : i = j
        · subst hij
          have h2 : m₂ ≠ n + 1 := fun h => hcase ⟨rfl, h⟩
          simp only [mem_insert_self, if_true, if_neg hjD] at hm₂ ⊢; omega
        · simp only [mem_insert, hij, false_or] at hm₂; exact hm₂
      have := hw.tags i hi m₂ hold s₂ k₂ hs₂ hie
      split_ifs
      · exact List.mem_cons_of_mem _ this
      · exact this

theorem round_listS (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hSC : ∀ j ∈ S, j ∉ G.corrupt) (c : Party G → ℕ) (hci : Set.InjOn c S) {N n : ℕ} (hn : n < N) (hcalm : CalmS t T δ r S N)
    (s : State G × Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (w : World G), l.Nodup →
    (∀ j ∈ l, j ∈ S ∧ j ∉ D') → HalfS t T δ r S c n D' w →
    (n = 0 → ∀ j ∈ l, (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length) →
    (∀ j ∈ l, ∃ m k, after t j (L t T δ r (n + 1)) = .send m k) →
    ∃ w', Path Task.plan g (w, s) (l.map fun j => .reply (c j) (V t T δ r n).broadcast ((V t T δ r n).priv j)) (w', s) ∧
      HalfS t T δ r S c n (D' ∪ l.toFinset) w' ∧ w'.runs.length = w.runs.length ∧ w'.committed = w.committed
  | [], D', w, _, _, hw, _, _ => ⟨w, .nil _, by simpa using hw, rfl, rfl⟩
  | j :: l, D', w, hnd, hl, hw, h0, hf => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨m, k, hmk⟩ := hf j List.mem_cons_self
    obtain ⟨b, w₁, hst, hw₁, hlen, hpass⟩ := step_halfS t T δ r S (ρ := Task.plan) (U := later G g) false World.ideal 0 s hSC c hci
      hn hcalm hw hj hjD (fun h => h0 h j List.mem_cons_self) hmk
    have hp₁ := Path.pinned g T δ hδ hP hst
    obtain ⟨w', hp, hw', hlen', hpass'⟩ := round_listS hP hδ hSC c hci hn hcalm s l (insert j D') w₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hw₁
      (fun h i hi => by rw [hlen]; exact h0 h i (List.mem_cons_of_mem _ hi)) (fun i hi => hf i (List.mem_cons_of_mem _ hi))
    refine ⟨w', ?_, ?_, hlen'.trans hlen, hpass'.trans hpass⟩
    · exact Path.append g hp₁ hp
    · have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
      rw [e]; exact hw'

theorem HalfS.next {c : Party G → ℕ} {n : ℕ} {w : World G} (hne : S.Nonempty) (h : HalfS t T δ r S c n S w) :
    HalfS t T δ r S c (n + 1) ∅ w :=
  ⟨fun j hj => by simpa [hj] using h.runs j hj, h.named, fun _ => h.table (.inr hne), fun hn => absurd (.inl (by omega)) hn,
    fun i hi m hm => h.tags i hi m (by simpa [hi] using hm)⟩

theorem roundsS (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hSC : ∀ j ∈ S, j ∉ G.corrupt) (c : Party G → ℕ) (hci : Set.InjOn c S) (hne : S.Nonempty) {N : ℕ} (hcalm : CalmS t T δ r S N)
    (s : State G × Bool) : ∀ (k n : ℕ) (w : World G), n + k ≤ N → HalfS t T δ r S c n ∅ w →
    (∀ m, n ≤ m → m < n + k → ∀ j ∈ S, ∃ m' k', after t j (L t T δ r (m + 1)) = .send m' k') →
    (n = 0 → 0 < k → ∀ j ∈ S, (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length) →
    ∃ xs w', Path Task.plan g (w, s) xs (w', s) ∧ HalfS t T δ r S c (n + k) ∅ w' ∧ w'.runs.length = w.runs.length ∧
      w'.committed = w.committed
  | 0, n, w, _, hw, _, _ => ⟨[], w, .nil _, hw, rfl, rfl⟩
  | k + 1, n, w, hk, hw, hf, h0 => by
    obtain ⟨w₁, hp₁, hw₁, hl₁, hq₁⟩ := round_listS g t T δ r S hP hδ hSC c hci (N := N) (n := n) (by omega) hcalm s
      (S.sort (· ≤ ·)) ∅ w (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hw
      (fun h j hj => h0 h (by omega) j ((mem_sort _).1 hj)) (fun j hj => hf n le_rfl (by omega) j ((mem_sort _).1 hj))
    have hw₁' : HalfS t T δ r S c (n + 1) ∅ w₁ := HalfS.next t T δ r S hne (by simpa using hw₁)
    obtain ⟨xs, w', hp, hw', hl', hq'⟩ := roundsS hP hδ hSC c hci hne hcalm s k (n + 1) w₁ (by omega) hw₁'
      (fun m h1 h2 => hf m (by omega) (by omega)) (fun h => absurd h (by omega))
    exact ⟨_ ++ xs, w', Path.append g hp₁ hp, by rwa [show n + (k + 1) = n + 1 + k by omega], hl'.trans hl₁, hq'.trans hq₁⟩
end MoulinHelped.Witness
