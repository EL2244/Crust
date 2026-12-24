import MoulinMajority.Witness.Runs.CorruptLock
import MoulinMajority.Witness.Runs.PassRound
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

theorem settle_doneC {m : Type → Type} [Monad m] (μ : Mode G m) (w : World G) (c : ℕ) (a : PrepRun G) (κ : PrepResult G) :
    w.settle μ c a (.done κ) = World.commit { w with runs := w.runs.set c { a with result := κ } } μ { a with result := κ } κ := rfl

theorem step_passC (s : (later G g).σ) (c : Party G → ℕ) (hci : Set.InjOn c (hon t)) {N n : ℕ} (hn : n < N)
    (hcalm : CalmC t T δ r N) {D' : Finset (Party G)} {w : World G} (hw : HalfC t T δ r c n D' w) {j : Party G} (hj : j ∈ hon t)
    (hjD : j ∉ D') (h0 : n = 0 → (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length)
    {κ : PrepResult G} (hf : after t j (L t T δ r (n + 1)) = .done κ) :
    ∀ y ∈ (fixed g (State.enter realHooks (entryAt t T δ r w.committed n j κ) s.1)).support, ∃ w',
      ((y.1, w', (y.2, s.2)) : (Move.reply (c j) (V t T δ r n).broadcast ((V t T δ r n).priv j) : Move G).Reply × World G ×
        (later G g).σ) ∈ (step Task.plan ((at' Task.plan g).pinned T δ)
        (.reply (c j) (V t T δ r n).broadcast ((V t T δ r n).priv j)) (w, s)).support ∧
      HalfC t T δ r c n (insert j D') w' ∧ w'.runs.length = w.runs.length ∧ w'.committed = passedAfter w.committed (rid₀ t T δ r) ∧
      w'.tags = w.tags := by
  intro y hy
  have ha := hw.runs j hj; rw [if_neg hjD] at ha
  obtain ⟨m₀, k₀, hm₀, -, -⟩ := hcalm.fly n hn j hj
  have htake := take_halfC t T δ r c hn hcalm hw hj hjD hm₀
  have hnon : (runAt t T δ r n j).transcript.past.length = 0 → (V t T δ r n).broadcast.nonces (runAt t T δ r n j).party = .inl (c j) ∧
      ∀ j' i, (V t T δ r n).broadcast.nonces j' = .inl i → i < w.runs.length := by
    intro h; rw [runAt_dg] at h; simp only [D, List.length_reverse, L_length] at h; subst h
    rw [runAt_seat]; simpa [V, honest, formReply] using h0 rfl
  have hk : k₀ (V t T δ r n).broadcast (V t T δ r n).broadcast.list = .done κ := by
    rw [after_succ, hm₀] at hf; simpa [PartySteps.after_nil] using hf
  have hst := reply_eq T δ (ρ := Task.plan) (U := later G g) false World.ideal 0 w s (c j) _ _ _ ha htake hnon
  rw [hk] at hst
  have hdd : (heard (runAt t T δ r n j) (V t T δ r n).broadcast ((V t T δ r n).priv j) (dithAfter δ (runAt t T δ r n j))).transcript =
      D t T δ r (n + 1) := by
    show (⟨(runAt t T δ r n j).transcript.task, (V t T δ r n).broadcast :: (runAt t T δ r n j).transcript.past⟩ : Transcript G) = _
    rw [runAt_dg]; simp [D, L_succ]
  have hrid : ({ heard (runAt t T δ r n j) (V t T δ r n).broadcast ((V t T δ r n).priv j) (dithAfter δ (runAt t T δ r n j)) with
      result := some κ } : PrepRun G).transcript.sid = some (rid₀ t T δ r) := by
    exact (congrArg Transcript.sid hdd).trans (D_rid t T δ r n)
  rw [settle_doneC] at hst
  rw [pass_eq World.ideal T δ _ _ κ hrid s] at hst
  have hra : runAt t T δ r (n + 1) j = { heard (runAt t T δ r n j) (V t T δ r n).broadcast ((V t T δ r n).priv j)
      (dithAfter δ (runAt t T δ r n j)) with result := some κ } := by simp only [runAt, hf]
  have hlook : (w.noted ⟨(runAt t T δ r n j).transcript.task, (V t T δ r n).broadcast :: (runAt t T δ r n j).transcript.past⟩ T).tables.lookup
      (rid₀ t T δ r) = some T := by
    have hdg : (⟨(runAt t T δ r n j).transcript.task, (V t T δ r n).broadcast :: (runAt t T δ r n j).transcript.past⟩ : Transcript G) = D t T δ r (n + 1) :=
      hdd
    rw [hdg]; refine noted_lookup T (D_rid t T δ r n) ?_
    by_cases h : 1 ≤ n ∨ D'.Nonempty
    · exact .inr (hw.table h)
    · exact .inl (hw.unseen h)
  have he : ∀ W₀ : World G, W₀.committed = w.committed → W₀.tables.lookup (rid₀ t T δ r) = some T →
      passEntry (passWorld W₀ (rid₀ t T δ r)) (runAt t T δ r (n + 1) j) κ (rid₀ t T δ r) = entryAt t T δ r w.committed n j κ := by
    intro W₀ hp ht
    have hP : (passWorld W₀ (rid₀ t T δ r)).committed = passedAfter w.committed (rid₀ t T δ r) := by
      unfold passWorld passedAfter; rw [← hp]; split <;> rfl
    have hO : (passWorld W₀ (rid₀ t T δ r)).own (runAt t T δ r (n + 1) j) = ownT T (runAt t T δ r (n + 1) j) := by
      apply own_eq_ownT
      have : (passWorld W₀ (rid₀ t T δ r)).tables = W₀.tables := by unfold passWorld; split <;> rfl
      rw [this, runAt_dg, D_rid]; simpa using ht
    simp only [passEntry, entryAt, hP, hO, runAt_seat, runAt_dg]
    rfl
  refine ⟨passWorld { (w.noted ⟨(runAt t T δ r n j).transcript.task, (V t T δ r n).broadcast :: (runAt t T δ r n j).transcript.past⟩ T) with
    runs := (w.noted ⟨(runAt t T δ r n j).transcript.task, (V t T δ r n).broadcast :: (runAt t T δ r n j).transcript.past⟩ T).runs.set (c j)
      (runAt t T δ r (n + 1) j) } (rid₀ t T δ r), ?h1, ?h2⟩
  case h1 =>
    rw [at', hst, ← hra, he]
    · exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨_,
        (PMF.mem_support_map_iff _ _ _).2 ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    · exact (noted_runs T _ _).2.2
    · exact hlook
  case h2 =>
    have hpw : ∀ W : World G, (passWorld W (rid₀ t T δ r)).runs = W.runs ∧ (passWorld W (rid₀ t T δ r)).tags = W.tags ∧
        (passWorld W (rid₀ t T δ r)).tables = W.tables := by
      intro W; unfold passWorld; split <;> exact ⟨rfl, rfl, rfl⟩
    have hjlt : c j < w.runs.length := by
      rcases List.getElem?_eq_some_iff.1 ha with ⟨h, -⟩; exact h
    refine ⟨⟨fun i hi => ?_, fun b hb i' hi'C => ?_, fun _ => ?_, fun h => absurd (.inr (insert_nonempty _ _)) h, ?_⟩, ?_, ?_, ?_⟩
    · rw [(hpw _).1]
      by_cases hij : i = j
      · subst hij
        simp only [mem_insert_self, if_true, (noted_runs T _ _).1]
        rw [List.getElem?_set_self hjlt]
      · have hne : c j ≠ c i := fun h => hij (hci hi hj h.symm)
        simp only [(noted_runs T _ _).1, List.getElem?_set_ne hne, mem_insert, hij, false_or]
        exact hw.runs i hi
    · rw [(hpw _).1] at hb
      simp only [(noted_runs T _ _).1] at hb
      rcases List.mem_or_eq_of_mem_set hb with hb | rfl
      · exact hw.named b hb i' hi'C
      · rw [hra]; simp only [heard]
        have hnamed := hw.named _ (List.mem_of_getElem? ha) i' hi'C
        split_ifs
        · simp [V, honest, formReply, hi'C]
        · exact hnamed
    · rw [(hpw _).2.2]; exact hlook
    · intro i hi m₂ hm₂ s₂ k₂ hs₂ hie
      rw [(hpw _).2.1]; simp only [(noted_runs T _ _).2.1]
      by_cases hcase : i = j ∧ m₂ = n + 1
      · obtain ⟨rfl, rfl⟩ := hcase
        rw [hf] at hs₂; exact absurd hs₂ (by simp)
      · have hold : m₂ ≤ if i ∈ D' then n + 1 else n := by
          by_cases hij : i = j
          · subst hij
            have h2 : m₂ ≠ n + 1 := fun h => hcase ⟨rfl, h⟩
            simp only [mem_insert_self, if_true, if_neg hjD] at hm₂ ⊢; omega
          · simp only [mem_insert, hij, false_or] at hm₂; exact hm₂
        exact hw.tags i hi m₂ hold s₂ k₂ hs₂ hie
    · rw [(hpw _).1]; simp [(noted_runs T _ _).1]
    · unfold passWorld passedAfter; simp only [(noted_runs T _ _).2.2]; split <;> rfl
    · rw [(hpw _).2.1]; exact (noted_runs T _ _).2.1

theorem round_passC (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support)
    (c : Party G → ℕ) (hci : Set.InjOn c (hon t)) {N n : ℕ} (hn : n < N) (hcalm : CalmC t T δ r N)
    (κ : Party G → PrepResult G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (w : World G) (s s' : State G),
    l.Nodup → (∀ j ∈ l, j ∈ hon t ∧ j ∉ D') → HalfC t T δ r c n D' w →
    (n = 0 → ∀ j ∈ l, (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length) →
    (∀ j ∈ l, after t j (L t T δ r (n + 1)) = .done (κ j)) → Enters g t T δ r w.committed n κ l s s' →
    ∃ xs w', Path Task.plan g (w, (s, b)) xs (w', (s', b)) ∧ HalfC t T δ r c n (D' ∪ l.toFinset) w' ∧
      w'.runs.length = w.runs.length ∧ (l ≠ [] → w'.committed = passedAfter w.committed (rid₀ t T δ r)) ∧
      (l = [] → w'.committed = w.committed) ∧ w'.tags = w.tags
  | [], D', w, s, s', _, _, hw, _, _, he => by
    simp only [Enters] at he; subst he
    exact ⟨[], w, .nil _, by simpa using hw, rfl, fun h => absurd rfl h, fun _ => rfl, rfl⟩
  | j :: l, D', w, s, s', hnd, hl, hw, h0, hf, he => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨y, hy, he'⟩ := he
    obtain ⟨w₁, hst, hw₁, hlen, hpass, htags⟩ := step_passC g t T δ r (s, b) c hci hn hcalm hw hj hjD
      (fun h => h0 h j List.mem_cons_self) (hf j List.mem_cons_self) y hy
    have hp₁ : Path Task.plan g (w, (s, b)) [.reply (c j) (V t T δ r n).broadcast ((V t T δ r n).priv j)] (w₁, (y.2, b)) :=
      Path.single g (hP G Task.plan (later G g) false World.ideal 0 T δ _ _ hδ hst)
    have he₁ : Enters g t T δ r w₁.committed n κ l y.2 s' := by
      rw [hpass]; exact enters_congr g t T δ r (fun j κ => (entryAt_idem t T δ r _ n j κ).symm) l _ _ he'
    obtain ⟨xs, w', hp, hw', hlen', hpass', hnil', htags'⟩ := round_passC hP hδ c hci hn hcalm κ b l (insert j D') w₁ y.2 s'
      (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hw₁
      (fun h i hi => by rw [hlen]; exact h0 h i (List.mem_cons_of_mem _ hi)) (fun i hi => hf i (List.mem_cons_of_mem _ hi)) he₁
    refine ⟨_ ++ xs, w', Path.append g hp₁ hp, ?_, hlen'.trans hlen, fun _ => ?_, fun h => absurd h (by simp), htags'.trans htags⟩
    · have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
      rw [e]; exact hw'
    · by_cases hl' : l = []
      · rw [hnil' hl', hpass]
      · rw [hpass' hl', hpass, passedAfter_idem]
end MoulinMajority.Witness
