import MoulinHelped.Witness.Packed.Run
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinHelped MoulinHelped.Packed MoulinHelped.Packed.Wit Shared.Games Moulin.Proof Common
variable {G : Setup} (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (Vw : ℕ → View G)

theorem stepA {ρ : Task G → Plan} {U : Above G} (stop : Bool) (aim : Aim G) (n₀ : ℕ) (s : U.σ) (hv : HonestViews Vw)
    (c : Party G → ℕ) (hci : Set.InjOn c (hon t)) {N n : ℕ} (hn : n < N) (hcalm : CalmK t T δ Vw N)
    {D' : Finset (Party G)} {w : World G} (hw : HalfK t T δ Vw c n D' w) {j : Party G} (hj : j ∈ hon t) (hjD : j ∉ D')
    (h0 : n = 0 → (Vw 0).broadcast.nonces j = .inl (c j) ∧ ∀ j' i, (Vw 0).broadcast.nonces j' = .inl i → i < w.runs.length)
    {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → MoulinMajority.Vals) → PreCommit G (PrepResult G)} (hf : Witness.after t j (LK Vw (n + 1)) = .send m k) :
    ∃ b w', step ρ ((mode' ρ U stop aim n₀).pinned T δ) (.reply (c j) (Vw n).broadcast ((Vw n).priv j)) (w, s) =
      PMF.pure (.sent b, w', s) ∧ (HalfK t T δ Vw c n (insert j D') w' ∧ b = m.body (ownT T (runK t T δ Vw (n + 1) j))) ∧
      w'.runs.length = w.runs.length ∧ w'.committed = w.committed ∧
      ∀ i, i ≠ c j → w'.runs[i]? = w.runs[i]? := by
  have ha := hw.runs j hj; rw [if_neg hjD] at ha
  obtain ⟨m₀, k₀, hm₀, -, -⟩ := hcalm.fly n hn j hj
  have htake := take_halfK t T δ Vw hv c hn hcalm hw hj hjD hm₀
  have hnon : (runK t T δ Vw n j).transcript.past.length = 0 → (Vw n).broadcast.nonces (runK t T δ Vw n j).party = .inl (c j) ∧
      ∀ j' i, (Vw n).broadcast.nonces j' = .inl i → i < w.runs.length := by
    intro h; rw [runK_dg] at h; simp only [DK, List.length_reverse, LK_length] at h; subst h
    rw [runK_seat]; exact h0 rfl
  rw [reply_eq T δ stop aim n₀ w s (c j) _ _ _ ha htake hnon]
  have hk : k₀ (Vw n).broadcast (Vw n).broadcast.list = .send m k := by
    rw [afterK_succ, hm₀] at hf; simpa [PartySteps.after_nil] using hf
  rw [hk, settle_fly, PMF.pure_map]
  refine ⟨_, _, rfl, ?_, by simp [(noted_runs T _ _).1], (noted_runs T _ _).2.2,
    fun i hi => by simp only [(noted_runs T _ _).1]; exact List.getElem?_set_ne (Ne.symm hi)⟩
  have hdg : (⟨(runK t T δ Vw n j).transcript.task, (Vw n).broadcast :: (runK t T δ Vw n j).transcript.past⟩ : Transcript G) = DK t Vw (n + 1) := by
    rw [runK_dg]; simp [DK, LK_succ]
  have hlook : (w.noted ⟨(runK t T δ Vw n j).transcript.task, (Vw n).broadcast :: (runK t T δ Vw n j).transcript.past⟩ T).tables.lookup
      (ridK t Vw) = some T := by
    rw [hdg]; refine noted_lookup T (DK_rid t Vw n) ?_
    by_cases h : 1 ≤ n ∨ D'.Nonempty
    · exact .inr (hw.table h)
    · exact .inl (hw.unseen h)
  have hhd : (heard (runK t T δ Vw n j) (Vw n).broadcast ((Vw n).priv j) (dithAfter δ (runK t T δ Vw n j))).transcript =
      DK t Vw (n + 1) := by rw [← hdg]; rfl
  have hbody : ∀ (w₂ : World G), w₂.tables = (w.noted ⟨(runK t T δ Vw n j).transcript.task, (Vw n).broadcast ::
      (runK t T δ Vw n j).transcript.past⟩ T).tables → bodyIn w₂ (c j) (heard (runK t T δ Vw n j) (Vw n).broadcast ((Vw n).priv j)
        (dithAfter δ (runK t T δ Vw n j))) m = m.body (ownT T (heard (runK t T δ Vw n j) (Vw n).broadcast ((Vw n).priv j)
        (dithAfter δ (runK t T δ Vw n j)))) := by
    intro w₂ hw₂
    simp only [bodyIn]
    rw [own_eq_ownT T]
    simp only [hhd, DK_rid, Option.bind_some, hw₂, hlook]
  have hrun : runK t T δ Vw (n + 1) j = { heard (runK t T δ Vw n j) (Vw n).broadcast ((Vw n).priv j)
      (dithAfter δ (runK t T δ Vw n j)) with wait := some k, log := (m, m.body (ownT T (heard (runK t T δ Vw n j)
      (Vw n).broadcast ((Vw n).priv j) (dithAfter δ (runK t T δ Vw n j))))) :: (heard (runK t T δ Vw n j) (Vw n).broadcast
      ((Vw n).priv j) (dithAfter δ (runK t T δ Vw n j))).log } := by
    simp only [runK, hf]
  have hjlt : c j < w.runs.length := by
    rcases List.getElem?_eq_some_iff.1 ha with ⟨h, -⟩; exact h
  have hseat : (heard (runK t T δ Vw n j) (Vw n).broadcast ((Vw n).priv j) (dithAfter δ (runK t T δ Vw n j))).party = j := by
    simp [heard, runK_seat]
  refine ⟨⟨fun i hi => ?_, fun b hb i' hi'C => ?_, fun _ => ?_, fun h => absurd (.inr (insert_nonempty _ _)) h, ?_⟩, ?_⟩
  · by_cases hij : i = j
    · subst hij
      simp only [mem_insert_self, if_true, (noted_runs T _ _).1, Run.send]
      rw [List.getElem?_set_self hjlt, hbody _ rfl, hrun]
    · have hne : c j ≠ c i := fun h => hij (hci hi hj h.symm)
      simp only [(noted_runs T _ _).1, List.getElem?_set_ne hne, mem_insert, hij, false_or]
      exact hw.runs i hi
  · simp only [(noted_runs T _ _).1] at hb
    rcases List.mem_or_eq_of_mem_set hb with hb | rfl
    · exact hw.named b hb i' hi'C
    · simp only [Run.send, heard]
      have hnamed := hw.named _ (List.mem_of_getElem? ha) i' hi'C
      split_ifs
      · dsimp only; split_ifs
        · exact hv.named n j i' hi'C
        · rfl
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
  · rw [hbody _ rfl, hrun]; rfl
end MoulinHelped.Packed.CoordinatorWitness.Run
