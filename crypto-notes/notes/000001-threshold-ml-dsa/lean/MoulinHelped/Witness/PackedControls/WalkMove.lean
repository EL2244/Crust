import MoulinHelped.Witness.PackedControls.WalkRun
import MoulinHelped.Witness.PackedControls.WalkStep
import MoulinHelped.Witness.Runs.Move
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.Ablation.Walk
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Ablation.Game (Member answerC stepC DrewSeat)
variable {G : Setup} {C : Copy} {ρ : Task G → Plan} {t : Task G} {T : Table G} {γ : ℕ → Broadcast G}
  {p : ℕ → Party G → Private G} {v : Party G → ℕ → Pair}

theorem rid_LW (n : ℕ) : (⟨t, (LW γ (n + 1)).reverse⟩ : Transcript G).sid = some (ridC t γ) := by
  have hh : (LW γ (n + 1)).head? = some (γ 1) := by
    simp only [LW, List.range'_succ, List.map_cons, List.head?_cons]
  simp only [Transcript.sid, List.getLast?_reverse, hh, Option.map_some, ridC]

theorem num_inj : Set.InjOn (num t) {j | j ∈ hon t} := fun i hi j hj h => by
  have hn : (hon t).Nodup := sort_nodup _ _
  exact (List.idxOf_inj (l := hon t) hi).1 h |>.symm ▸ rfl

theorem step_half {U : Above G} (μ : Mode G (Laws U)) (s : U.σ) (hv : HonestP p) {N n : ℕ} (hn : n < N)
    (hcalm : Calm C ρ t T γ p v N) {D' : Finset (Party G)} {w : World G} (hw : Half C ρ t T γ p v n D' w) {j : Party G}
    (hj : j ∈ hon t) (hjD : j ∉ D')
    (h0 : n = 0 → (γ 1).nonces j = .inl (num t j) ∧ ∀ j' i, (γ 1).nonces j' = .inl i → i < w.runs.length)
    (hT : ∀ w', w'.tables = [] → μ.table w' = pure T)
    (hD : ∀ w' (b : PrepRun G), b.party = j → ¬ DrewSeat j w' → j ∈ t.rounders → μ.dither w' b = pure (v j))
    {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → MoulinMajority.Vals) → PreCommit G (PrepResult G)} (hf : afterW C ρ t j (LW γ (n + 1)) = .send m k) :
    ∃ b w', stepC C.mem true ρ μ (.reply (num t j) (γ (n + 1)) (p (n + 1) j)) (w, s) = PMF.pure (.sent b, w', s) ∧
      b = m.body (ownT T (runC C ρ t T γ p v (n + 1) j)) ∧ Half C ρ t T γ p v n (insert j D') w' ∧ w'.runs.length = w.runs.length ∧ w'.committed = w.committed ∧
      ∀ i, i ≠ num t j → w'.runs[i]? = w.runs[i]? := by
  have ha := hw.runs j hj; rw [if_neg hjD] at ha
  obtain ⟨m₀, k₀, hm₀, -, -⟩ := hcalm.fly n hn j hj
  have htake := take_half hv hn hcalm hw hj hjD hm₀
  have hnon : (runC C ρ t T γ p v n j).transcript.past.length = 0 → (γ (n + 1)).nonces (runC C ρ t T γ p v n j).party = .inl (num t j) ∧
      ∀ j' i, (γ (n + 1)).nonces j' = .inl i → i < w.runs.length := by
    intro h; rw [runC_dg] at h; simp only [List.length_reverse, LW_length] at h; subst h
    rw [runC_seat]; exact h0 rfl
  have hdg : (⟨(runC C ρ t T γ p v n j).transcript.task, γ (n + 1) :: (runC C ρ t T γ p v n j).transcript.past⟩ : Transcript G) =
      ⟨t, (LW γ (n + 1)).reverse⟩ := by
    rw [runC_dg]; simp [LW_succ]
  have hn1 : (runC C ρ t T γ p v n j).transcript.past.length = n := by rw [runC_dg]; simp [LW_length]
  have hdrew : n = 1 → ¬ DrewSeat j (w.noted ⟨(runC C ρ t T γ p v n j).transcript.task, γ (n + 1) :: (runC C ρ t T γ p v n j).transcript.past⟩ T) := by
    rintro rfl ⟨b, hb, hbs, hb2, -⟩
    rw [(noted_runs T _ _).1] at hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hi' : i < (hon t).length := hw.len ▸ hi
    have hmem : (hon t)[i] ∈ hon t := List.getElem_mem hi'
    have hnum : num t (hon t)[i] = i := (sort_nodup _ _).idxOf_getElem i hi'
    have hr := hw.runs _ hmem
    rw [hnum, List.getElem?_eq_getElem hi, Option.some.injEq] at hr
    rw [hr, runC_seat] at hbs
    rw [hbs, if_neg hjD] at hr
    rw [hr, runC_dg] at hb2; simp [LW_length] at hb2
  rw [reply_eqC C.mem true ρ μ T (v j) w s (num t j) _ _ _ ha htake hnon (fun I hI hl => hT w ?_) fun hc => hD _ _ (by simp [runC_seat])
    (hdrew (by rw [hn1] at hc; exact hc.1)) (by rw [runC_seat, runC_dg] at hc; exact hc.2.1)]
  · have hk : k₀ (γ (n + 1)) (γ (n + 1)).list = .send m k := by
      rw [afterW_succ, hm₀] at hf; simpa [PartySteps.after_nil] using hf
    rw [hk, Witness.settle_fly, PMF.pure_map]
    have hdith : (if (runC C ρ t T γ p v n j).transcript.past.length = 1 ∧ (runC C ρ t T γ p v n j).party ∈ (runC C ρ t T γ p v n j).transcript.task.rounders ∧ (runC C ρ t T γ p v n j).transcript.task.attempts ≠ 0 then v j else (runC C ρ t T γ p v n j).own.2) =
        dithC t v n j (runC C ρ t T γ p v n j) := by simp only [dithC, runC_seat, runC_dg, List.length_reverse, LW_length]
    rw [hdith]
    have hlook : (w.noted ⟨(runC C ρ t T γ p v n j).transcript.task, γ (n + 1) :: (runC C ρ t T γ p v n j).transcript.past⟩ T).tables.lookup (ridC t γ) = some T := by
      rw [hdg]; refine noted_lookup T (rid_LW n) ?_
      by_cases h : 1 ≤ n ∨ D'.Nonempty
      · exact .inr (hw.table h)
      · exact .inl (by rw [hw.unseen h]; rfl)
    have htab : (w.noted ⟨(runC C ρ t T γ p v n j).transcript.task, γ (n + 1) :: (runC C ρ t T γ p v n j).transcript.past⟩ T).tables =
        [(ridC t γ, T)] := by
      rw [hdg]
      unfold World.noted
      rw [rid_LW n]
      dsimp only
      by_cases h : 1 ≤ n ∨ D'.Nonempty
      · rw [if_pos (by rw [hw.tables1 h]; simp)]; exact hw.tables1 h
      · rw [hw.unseen h]; simp
    have hhd : (Witness.heard (runC C ρ t T γ p v n j) (γ (n + 1)) (p (n + 1) j) (dithC t v n j (runC C ρ t T γ p v n j))).transcript = ⟨t, (LW γ (n + 1)).reverse⟩ := by rw [← hdg]; rfl
    have hbody : ∀ (w₂ : World G), w₂.tables = (w.noted ⟨(runC C ρ t T γ p v n j).transcript.task, γ (n + 1) :: (runC C ρ t T γ p v n j).transcript.past⟩ T).tables →
        bodyIn w₂ (num t j) (Witness.heard (runC C ρ t T γ p v n j) (γ (n + 1)) (p (n + 1) j) (dithC t v n j (runC C ρ t T γ p v n j))) m = m.body (ownT T (Witness.heard (runC C ρ t T γ p v n j) (γ (n + 1)) (p (n + 1) j) (dithC t v n j (runC C ρ t T γ p v n j)))) := by
      intro w₂ hw₂
      simp only [bodyIn]
      rw [own_eq_ownT T]
      simp only [hhd, rid_LW, Option.bind_some, hw₂, hlook]
    have hrun : runC C ρ t T γ p v (n + 1) j = { (Witness.heard (runC C ρ t T γ p v n j) (γ (n + 1)) (p (n + 1) j) (dithC t v n j (runC C ρ t T γ p v n j))) with wait := some k, log := (m, m.body (ownT T (Witness.heard (runC C ρ t T γ p v n j) (γ (n + 1)) (p (n + 1) j) (dithC t v n j (runC C ρ t T γ p v n j))))) :: (Witness.heard (runC C ρ t T γ p v n j) (γ (n + 1)) (p (n + 1) j) (dithC t v n j (runC C ρ t T γ p v n j))).log } := by
      have hf' : (C.mem (ρ t) t j).after (gotsTo γ (n + 1)) = .send m k := by rw [gotsTo_eq]; exact hf
      simp only [runC, hf']
    have hjlt : num t j < w.runs.length := by
      rcases List.getElem?_eq_some_iff.1 ha with ⟨h, -⟩; exact h
    have hseat : (Witness.heard (runC C ρ t T γ p v n j) (γ (n + 1)) (p (n + 1) j) (dithC t v n j (runC C ρ t T γ p v n j))).party = j := by simp [Witness.heard, runC_seat]
    refine ⟨_, _, rfl, ?_, ?_, by simp [(noted_runs T _ _).1], (noted_runs T _ _).2.2,
      fun i hi => by simp only [(noted_runs T _ _).1]; exact List.getElem?_set_ne (Ne.symm hi)⟩
    · rw [hbody _ rfl, hrun]; rfl
    refine ⟨fun i hi => ?_, ?_, fun b hb i' hi'C => ?_, fun _ => hlook, fun h => absurd (.inr (insert_nonempty _ _)) h, ?_,
      fun _ => htab⟩
    · by_cases hij : i = j
      · subst hij
        simp only [mem_insert_self, if_true, (noted_runs T _ _).1, Run.send]
        rw [List.getElem?_set_self hjlt, hbody _ rfl, hrun]
      · have hne : num t j ≠ num t i := fun h => hij (num_inj hi hj h.symm)
        simp only [(noted_runs T _ _).1, List.getElem?_set_ne hne, mem_insert, hij, false_or]
        exact hw.runs i hi
    · simp [(noted_runs T _ _).1, hw.len]
    · simp only [(noted_runs T _ _).1] at hb
      rcases List.mem_or_eq_of_mem_set hb with hb | rfl
      · exact hw.named b hb i' hi'C
      · simp only [Run.send, Witness.heard]
        have hnamed := hw.named _ (List.mem_of_getElem? ha) i' hi'C
        split_ifs
        · dsimp only; split_ifs
          · exact hv.named (n + 1) j i' hi'C
          · rfl
        · exact hnamed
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
  · by_contra hne
    have hcase : 1 ≤ n ∨ D'.Nonempty := by
      by_contra h
      exact hne (hw.unseen h)
    have := hw.table hcase
    rw [hdg, rid_LW] at hI; cases hI
    rw [this] at hl; simp at hl
end MoulinHelped.Packed.Ablation.Walk
