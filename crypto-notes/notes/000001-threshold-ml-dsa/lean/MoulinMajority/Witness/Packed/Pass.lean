import MoulinMajority.Witness.Packed.Run
import MoulinMajority.Witness.Runs.CorruptPass
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (Vw : ℕ → View G)

def entryAtK (P : List (SessionId G × (Party G → OutputShares))) (n : ℕ) (j : Party G) (κ : PrepResult G) : Entry G :=
  let I := ridK t Vw; let Q := passedAfter P I; let no := (Q.map (·.1)).idxOf I; let o := ownT T (runK t T δ Vw (n + 1) j)
  ⟨j, (DK t Vw (n + 1)).afterCommit, no, (Q.take no).countP (·.1.1 matches .keygen _), κ.revealed,
    κ.out j o + Pi.single .pad (padOver j t.parties o.streams .online) + (Q.lookup I).getD 0 j⟩

def EntersK (P : List (SessionId G × (Party G → OutputShares))) (n : ℕ) (κ : Party G → PrepResult G) : List (Party G) → State G → State G → Prop
  | [], s, s' => s' = s
  | j :: l, s, s' => ∃ y ∈ (fixed g (State.enter realHooks (entryAtK t T δ Vw P n j (κ j)) s)).support, EntersK P n κ l y.2 s'

theorem entryAtK_idem (P : List (SessionId G × (Party G → OutputShares))) (n : ℕ) (j : Party G) (κ : PrepResult G) :
    entryAtK t T δ Vw (passedAfter P (ridK t Vw)) n j κ = entryAtK t T δ Vw P n j κ := by
  simp only [entryAtK, passedAfter_idem]

theorem entersK_congr {P P' : List (SessionId G × (Party G → OutputShares))} {n : ℕ} {κ : Party G → PrepResult G}
    (h : ∀ j κ, entryAtK t T δ Vw P n j κ = entryAtK t T δ Vw P' n j κ) :
    ∀ (l : List (Party G)) (s s' : State G), EntersK g t T δ Vw P n κ l s s' → EntersK g t T δ Vw P' n κ l s s'
  | [], _, _, he => he
  | j :: l, s, s', ⟨y, hy, he⟩ => ⟨y, by rw [← h]; exact hy, entersK_congr h l _ _ he⟩

theorem step_passK (s : (later G g).σ) (hv : HonestViews Vw) (c : Party G → ℕ) (hci : Set.InjOn c (hon t)) {N n : ℕ}
    (hn : n < N) (hcalm : CalmK t T δ Vw N) {D' : Finset (Party G)} {w : World G} (hw : HalfK t T δ Vw c n D' w) {j : Party G}
    (hj : j ∈ hon t) (hjD : j ∉ D')
    (h0 : n = 0 → (Vw 0).broadcast.nonces j = .inl (c j) ∧ ∀ j' i, (Vw 0).broadcast.nonces j' = .inl i → i < w.runs.length)
    {κ : PrepResult G} (hf : Witness.after t j (LK Vw (n + 1)) = .done κ) :
    ∀ y ∈ (fixed g (State.enter realHooks (entryAtK t T δ Vw w.committed n j κ) s.1)).support, ∃ w',
      ((y.1, w', (y.2, s.2)) : (Move.reply (c j) (Vw n).broadcast ((Vw n).priv j) : Move G).Reply × World G ×
        (later G g).σ) ∈ (step Task.plan ((at' Task.plan g).pinned T δ)
        (.reply (c j) (Vw n).broadcast ((Vw n).priv j)) (w, s)).support ∧
      HalfK t T δ Vw c n (insert j D') w' ∧ w'.runs.length = w.runs.length ∧
      w'.committed = passedAfter w.committed (ridK t Vw) ∧ w'.tags = w.tags ∧ ∀ i, i ≠ c j → w'.runs[i]? = w.runs[i]? := by
  intro y hy
  have ha := hw.runs j hj; rw [if_neg hjD] at ha
  obtain ⟨m₀, k₀, hm₀, -, -⟩ := hcalm.fly n hn j hj
  have htake := take_halfK t T δ Vw hv c hn hcalm hw hj hjD hm₀
  have hnon : (runK t T δ Vw n j).transcript.past.length = 0 → (Vw n).broadcast.nonces (runK t T δ Vw n j).party = .inl (c j) ∧
      ∀ j' i, (Vw n).broadcast.nonces j' = .inl i → i < w.runs.length := by
    intro h; rw [runK_dg] at h; simp only [DK, List.length_reverse, LK_length] at h; subst h
    rw [runK_seat]; exact h0 rfl
  have hk : k₀ (Vw n).broadcast (Vw n).broadcast.list = .done κ := by
    rw [afterK_succ, hm₀] at hf; simpa [PartySteps.after_nil] using hf
  have hst := reply_eq T δ (ρ := Task.plan) (U := later G g) false World.ideal 0 w s (c j) _ _ _ ha htake hnon
  rw [hk] at hst
  have hdd : (heard (runK t T δ Vw n j) (Vw n).broadcast ((Vw n).priv j) (dithAfter δ (runK t T δ Vw n j))).transcript =
      DK t Vw (n + 1) := by
    show (⟨(runK t T δ Vw n j).transcript.task, (Vw n).broadcast :: (runK t T δ Vw n j).transcript.past⟩ : Transcript G) = _
    rw [runK_dg]; simp [DK, LK_succ]
  have hrid : ({ heard (runK t T δ Vw n j) (Vw n).broadcast ((Vw n).priv j) (dithAfter δ (runK t T δ Vw n j)) with
      result := some κ } : PrepRun G).transcript.sid = some (ridK t Vw) :=
    (congrArg Transcript.sid hdd).trans (DK_rid t Vw n)
  rw [settle_doneC] at hst
  rw [pass_eq World.ideal T δ _ _ κ hrid s] at hst
  have hra : runK t T δ Vw (n + 1) j = { heard (runK t T δ Vw n j) (Vw n).broadcast ((Vw n).priv j)
      (dithAfter δ (runK t T δ Vw n j)) with result := some κ } := by simp only [runK, hf]
  have hlook : (w.noted ⟨(runK t T δ Vw n j).transcript.task, (Vw n).broadcast :: (runK t T δ Vw n j).transcript.past⟩ T).tables.lookup
      (ridK t Vw) = some T := by
    have hdg : (⟨(runK t T δ Vw n j).transcript.task, (Vw n).broadcast :: (runK t T δ Vw n j).transcript.past⟩ : Transcript G) = DK t Vw (n + 1) := hdd
    rw [hdg]; refine noted_lookup T (DK_rid t Vw n) ?_
    by_cases h : 1 ≤ n ∨ D'.Nonempty
    · exact .inr (hw.table h)
    · exact .inl (hw.unseen h)
  have he : ∀ W₀ : World G, W₀.committed = w.committed → W₀.tables.lookup (ridK t Vw) = some T →
      passEntry (passWorld W₀ (ridK t Vw)) (runK t T δ Vw (n + 1) j) κ (ridK t Vw) =
        entryAtK t T δ Vw w.committed n j κ := by
    intro W₀ hp ht
    have hP : (passWorld W₀ (ridK t Vw)).committed = passedAfter w.committed (ridK t Vw) := by
      unfold passWorld passedAfter; rw [← hp]; split <;> rfl
    have hO : (passWorld W₀ (ridK t Vw)).own (runK t T δ Vw (n + 1) j) = ownT T (runK t T δ Vw (n + 1) j) := by
      apply own_eq_ownT
      have : (passWorld W₀ (ridK t Vw)).tables = W₀.tables := by unfold passWorld; split <;> rfl
      rw [this, runK_dg, DK_rid]; simpa using ht
    simp only [passEntry, entryAtK, hP, hO, runK_seat, runK_dg]
    rfl
  refine ⟨passWorld { (w.noted ⟨(runK t T δ Vw n j).transcript.task, (Vw n).broadcast :: (runK t T δ Vw n j).transcript.past⟩ T) with
    runs := (w.noted ⟨(runK t T δ Vw n j).transcript.task, (Vw n).broadcast :: (runK t T δ Vw n j).transcript.past⟩ T).runs.set (c j)
      (runK t T δ Vw (n + 1) j) } (ridK t Vw), ?h1, ?h2⟩
  case h1 =>
    rw [at', hst, ← hra, he]
    · exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨_,
        (PMF.mem_support_map_iff _ _ _).2 ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    · exact (noted_runs T _ _).2.2
    · exact hlook
  case h2 =>
    have hpw : ∀ W : World G, (passWorld W (ridK t Vw)).runs = W.runs ∧ (passWorld W (ridK t Vw)).tags = W.tags ∧
        (passWorld W (ridK t Vw)).tables = W.tables := by
      intro W; unfold passWorld; split <;> exact ⟨rfl, rfl, rfl⟩
    have hjlt : c j < w.runs.length := by
      rcases List.getElem?_eq_some_iff.1 ha with ⟨h, -⟩; exact h
    refine ⟨⟨fun i hi => ?_, fun b hb i' hi'C => ?_, fun _ => ?_, fun h => absurd (.inr (insert_nonempty _ _)) h, ?_⟩, ?_, ?_, ?_,
      fun i hi => ?_⟩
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
        · dsimp only; split_ifs
          · exact hv.named n j i' hi'C
          · rfl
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
    · rw [(hpw _).1]; simp only [(noted_runs T _ _).1]; exact List.getElem?_set_ne (Ne.symm hi)

theorem round_passK (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support)
    (hv : HonestViews Vw) (c : Party G → ℕ) (hci : Set.InjOn c (hon t)) {N n : ℕ} (hn : n < N) (hcalm : CalmK t T δ Vw N)
    (κ : Party G → PrepResult G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (w : World G) (s s' : State G),
    l.Nodup → (∀ j ∈ l, j ∈ hon t ∧ j ∉ D') → HalfK t T δ Vw c n D' w →
    (n = 0 → ∀ j ∈ l, (Vw 0).broadcast.nonces j = .inl (c j) ∧ ∀ j' i, (Vw 0).broadcast.nonces j' = .inl i → i < w.runs.length) →
    (∀ j ∈ l, Witness.after t j (LK Vw (n + 1)) = .done (κ j)) → EntersK g t T δ Vw w.committed n κ l s s' →
    ∃ xs w', Witness.Path Task.plan g (w, (s, b)) xs (w', (s', b)) ∧ HalfK t T δ Vw c n (D' ∪ l.toFinset) w' ∧
      w'.runs.length = w.runs.length ∧ (l ≠ [] → w'.committed = passedAfter w.committed (ridK t Vw)) ∧
      (l = [] → w'.committed = w.committed) ∧ w'.tags = w.tags ∧ ∀ i, (∀ j ∈ l, i ≠ c j) → w'.runs[i]? = w.runs[i]?
  | [], D', w, s, s', _, _, hw, _, _, he => by
    simp only [EntersK] at he; subst he
    exact ⟨[], w, .nil _, by simpa using hw, rfl, fun h => absurd rfl h, fun _ => rfl, rfl, fun _ _ => rfl⟩
  | j :: l, D', w, s, s', hnd, hl, hw, h0, hf, he => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨y, hy, he'⟩ := he
    obtain ⟨w₁, hst, hw₁, hlen, hpass, htags, hkeep⟩ := step_passK g t T δ Vw (s, b) hv c hci hn hcalm hw hj hjD
      (fun h => h0 h j List.mem_cons_self) (hf j List.mem_cons_self) y hy
    have hp₁ : Witness.Path Task.plan g (w, (s, b)) [.reply (c j) (Vw n).broadcast ((Vw n).priv j)] (w₁, (y.2, b)) :=
      Path.single g (hP G Task.plan (later G g) false World.ideal 0 T δ _ _ hδ hst)
    have he₁ : EntersK g t T δ Vw w₁.committed n κ l y.2 s' := by
      rw [hpass]; exact entersK_congr g t T δ Vw (fun j κ => (entryAtK_idem t T δ Vw _ n j κ).symm) l _ _ he'
    obtain ⟨xs, w', hp, hw', hlen', hpass', hnil', htags', hkeep'⟩ := round_passK hP hδ hv c hci hn hcalm κ b l (insert j D') w₁ y.2 s'
      (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hw₁
      (fun h i hi => by rw [hlen]; exact h0 h i (List.mem_cons_of_mem _ hi)) (fun i hi => hf i (List.mem_cons_of_mem _ hi)) he₁
    refine ⟨_ ++ xs, w', Path.append g hp₁ hp, ?_, hlen'.trans hlen, fun _ => ?_, fun h => absurd h (by simp), htags'.trans htags,
      fun i hi => (hkeep' i fun j' hj' => hi j' (List.mem_cons_of_mem _ hj')).trans (hkeep i (hi j List.mem_cons_self))⟩
    · have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
      rw [e]; exact hw'
    · by_cases hl' : l = []
      · rw [hnil' hl', hpass]
      · rw [hpass' hl', hpass, passedAfter_idem]
end MoulinMajority.Packed.Wit
