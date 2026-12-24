import MoulinHelped.Proof.EarlyDith
import MoulinHelped.Witness.Controls.RunShowCopyHalfTake
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
variable (t : Task G3) (T : Table G3) (δ : Party G3 → ℕ → Pair) (r : ℕ → Broadcast G3) {U : Above G3}

theorem step_halfC (mem : Member) (lock : Bool) (ρ : Task G3 → Plan) (μ : Mode G3 (Laws U)) (s : U.σ)
    (c : Party G3 → ℕ) (hci : Set.InjOn c t.parties) {N n : ℕ} (hn : n < N) (hcalm : CalmC t T δ r N)
    {D' : Finset (Party G3)} {w : World G3} (hw : HalfC t T δ r c n D' w) {j : Party G3} (hj : j ∈ t.parties) (hjD : j ∉ D')
    (h0 : n = 0 → (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length)
    {m : Outgoing G3 (PartyState G3)} {k : Broadcast G3 → (Party G3 → MoulinMajority.Vals) → PreCommit G3 (PrepResult G3)}
    (hf : Witness.after t j (LC t T δ r (n + 1)) = .send m k) :
    ∃ w', stepC mem lock ρ (fixedMode μ T δ) (.reply (c j) (VC t T δ r n).broadcast ((VC t T δ r n).priv j)) (w, s) =
      PMF.pure (.sent (m.body (ownT T (runAtC t T δ r (n + 1) j))), w', s) ∧ HalfC t T δ r c n (insert j D') w' ∧
        w'.runs.length = w.runs.length ∧ w'.committed = w.committed := by
  have ha := hw.runs j hj; rw [if_neg hjD] at ha
  obtain ⟨m₀, k₀, hm₀, -, -⟩ := hcalm.fly n hn j hj
  have htake := take_halfC t T δ r c hn hcalm hw hj hjD hm₀
  have hlen : (runAtC t T δ r n j).transcript.past.length = n := by
    rw [runAtC_dg]; simp only [DC, List.length_reverse, LC_length]
  have hnon : (runAtC t T δ r n j).transcript.past.length = 0 → (VC t T δ r n).broadcast.nonces (runAtC t T δ r n j).party = .inl (c j) ∧
      ∀ j' i, (VC t T δ r n).broadcast.nonces j' = .inl i → i < w.runs.length := by
    intro h; rw [hlen] at h; subst h
    rw [runAtC_seat]; simpa [VC, honest, formReply] using h0 rfl
  have hdg : (⟨(runAtC t T δ r n j).transcript.task, (VC t T δ r n).broadcast :: (runAtC t T δ r n j).transcript.past⟩ : Transcript G3) =
      DC t T δ r (n + 1) := by
    rw [runAtC_dg]; simp [DC, LC_succ]
  have hT : ∀ I, (⟨(runAtC t T δ r n j).transcript.task, (VC t T δ r n).broadcast :: (runAtC t T δ r n j).transcript.past⟩ : Transcript G3).sid = some I →
      (w.tables.lookup I).isSome = false → w.tables.length = 0 := by
    intro I hI hl
    rw [hdg, DC_rid] at hI; cases hI
    by_cases h : 1 ≤ n ∨ D'.Nonempty
    · rw [hw.table h] at hl; cases hl
    · rw [hw.unseen h]; rfl
  have hD : (runAtC t T δ r n j).transcript.past.length = 1 ∧ (runAtC t T δ r n j).party ∈ (runAtC t T δ r n j).transcript.task.rounders ∧
      (runAtC t T δ r n j).transcript.task.attempts ≠ 0 → ¬ DrewSeat (runAtC t T δ r n j).party w := by
    rintro ⟨h1, -, -⟩ ⟨b, hb, hbs, hb2, -, -⟩
    rw [hlen] at h1; subst h1
    obtain ⟨c', hc'⟩ := List.getElem?_of_mem hb
    obtain ⟨i, hi, rfl⟩ := hw.only c' b hc'
    have hbi := hw.runs i hi
    rw [hc'] at hbi; cases hbi
    rw [runAtC_seat, runAtC_seat] at hbs; subst hbs
    rw [if_neg hjD, runAtC_dg] at hb2
    simp only [DC, List.length_reverse, LC_length] at hb2
    omega
  rw [walk_reply_eq mem lock ρ μ T δ w s (c j) _ _ _ ha htake hnon hT hD]
  have hk : k₀ (VC t T δ r n).broadcast (VC t T δ r n).broadcast.list = .send m k := by
    rw [afterC_succ, hm₀] at hf; simpa [PartySteps.after_nil] using hf
  rw [hk, settle_fly, StateT.run_pure, early_pmf_pure, PMF.pure_map]
  have hlook : (w.noted ⟨(runAtC t T δ r n j).transcript.task, (VC t T δ r n).broadcast :: (runAtC t T δ r n j).transcript.past⟩ T).tables.lookup
      (rid₀C t T δ r) = some T := by
    rw [hdg]; refine noted_lookup T (DC_rid t T δ r n) ?_
    by_cases h : 1 ≤ n ∨ D'.Nonempty
    · exact .inr (hw.table h)
    · exact .inl (by rw [hw.unseen h]; rfl)
  have hhd : (Witness.heard (runAtC t T δ r n j) (VC t T δ r n).broadcast ((VC t T δ r n).priv j) (walkDith δ (runAtC t T δ r n j))).transcript =
      DC t T δ r (n + 1) := by rw [← hdg]; rfl
  have hown : ∀ (w₂ : World G3), w₂.tables = (w.noted ⟨(runAtC t T δ r n j).transcript.task, (VC t T δ r n).broadcast ::
      (runAtC t T δ r n j).transcript.past⟩ T).tables → w₂.own (Witness.heard (runAtC t T δ r n j) (VC t T δ r n).broadcast
        ((VC t T δ r n).priv j) (walkDith δ (runAtC t T δ r n j))) = ownT T (Witness.heard (runAtC t T δ r n j)
        (VC t T δ r n).broadcast ((VC t T δ r n).priv j) (walkDith δ (runAtC t T δ r n j))) := by
    intro w₂ hw₂
    rw [own_eq_ownT T]
    simp only [hhd, DC_rid, Option.bind_some, hw₂, hlook]
  have hrun : runAtC t T δ r (n + 1) j = { Witness.heard (runAtC t T δ r n j) (VC t T δ r n).broadcast ((VC t T δ r n).priv j)
      (walkDith δ (runAtC t T δ r n j)) with wait := some k, log := (m, m.body (ownT T (Witness.heard (runAtC t T δ r n j)
      (VC t T δ r n).broadcast ((VC t T δ r n).priv j) (walkDith δ (runAtC t T δ r n j))))) :: (Witness.heard (runAtC t T δ r n j)
      (VC t T δ r n).broadcast ((VC t T δ r n).priv j) (walkDith δ (runAtC t T δ r n j))).log } := by
    simp only [runAtC, hf]
  have hjlt : c j < w.runs.length := by
    rcases List.getElem?_eq_some_iff.1 ha with ⟨h, -⟩; exact h
  have hseat : (Witness.heard (runAtC t T δ r n j) (VC t T δ r n).broadcast ((VC t T δ r n).priv j)
      (walkDith δ (runAtC t T δ r n j))).party = j := by
    simp [Witness.heard, runAtC_seat]
  refine ⟨(w.noted ⟨(runAtC t T δ r n j).transcript.task, (VC t T δ r n).broadcast :: (runAtC t T δ r n j).transcript.past⟩ T).flown (c j)
    (Witness.heard (runAtC t T δ r n j) (VC t T δ r n).broadcast ((VC t T δ r n).priv j) (walkDith δ (runAtC t T δ r n j))) m k, ?_, ?_,
    by simp [World.flown, (noted_runs T _ _).1], by simp [World.flown, (noted_runs T _ _).2.2]⟩
  · rw [hown _ rfl, hrun]; rfl
  refine ⟨fun i hi => ?_, fun c' b hb => ?_, fun b hb => ?_, fun _ => ?_, fun h => absurd (.inr (insert_nonempty _ _)) h, ?_⟩
  · by_cases hij : i = j
    · subst hij
      simp only [World.flown, mem_insert_self, if_true, (noted_runs T _ _).1]
      rw [List.getElem?_set_self hjlt, hown _ rfl, hrun]
    · have hne : c j ≠ c i := fun h => hij (hci hi hj h.symm)
      simp only [World.flown, (noted_runs T _ _).1, List.getElem?_set_ne hne, mem_insert, hij, false_or]
      exact hw.runs i hi
  · simp only [World.flown, (noted_runs T _ _).1] at hb
    have hlt : c' < w.runs.length := by
      have := (List.getElem?_eq_some_iff.1 hb).1; simpa using this
    exact hw.only c' _ (List.getElem?_eq_getElem hlt)
  · simp only [World.flown, (noted_runs T _ _).1] at hb
    rcases List.mem_or_eq_of_mem_set hb with hb | rfl
    · exact hw.named b hb
    · simp only [Witness.heard]
      have hnamed := hw.named _ (List.mem_of_getElem? ha)
      split_ifs
      · funext i; simp [VC, honest, formReply, show G3.corrupt = ∅ from rfl]
      · exact hnamed
  · exact hlook
  · intro i hi m₂ hm₂ s₂ k₂ hs₂ hie
    simp only [World.flown, (noted_runs T _ _).2.1, hseat]
    by_cases hcase : i = j ∧ m₂ = n + 1
    · obtain ⟨rfl, rfl⟩ := hcase
      rw [hf] at hs₂; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hs₂
      rw [if_pos hie, hown _ rfl, hhd, hrun]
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
end MoulinHelped.Ablation.Game
