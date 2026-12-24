import MoulinHelped.Witness.Runs.Half
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup} (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

theorem noted_lookup {w : World G} {d : Transcript G} {I : SessionId G} (hd : d.sid = some I)
    (h : w.tables.lookup I = none ∨ w.tables.lookup I = some T) : (w.noted d T).tables.lookup I = some T := by
  rcases h with h | h
  · simp [World.noted, hd, h]
  · simp [World.noted, hd, h]

theorem noted_runs (w : World G) (d : Transcript G) : (w.noted d T).runs = w.runs ∧ (w.noted d T).tags = w.tags ∧
    (w.noted d T).committed = w.committed := by
  unfold World.noted; split
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem own_eq_ownT {w : World G} {a : PrepRun G} (h : (a.transcript.sid.bind (w.tables.lookup ·)) = some T) : w.own a = ownT T a := by
  simp [World.own, ownT, h]

theorem step_half {ρ : Task G → Plan} {U : Above G} (stop : Bool) (aim : Aim G) (n₀ : ℕ) (s : U.σ)
    (hC : G.corrupt = ∅) (c : Party G → ℕ) (hci : Set.InjOn c t.parties) {N n : ℕ} (hn : n < N) (hcalm : Calm t T δ r N)
    {D' : Finset (Party G)} {w : World G} (hw : Half t T δ r c n D' w) {j : Party G} (hj : j ∈ t.parties) (hjD : j ∉ D')
    (h0 : n = 0 → (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length)
    {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → MoulinMajority.Vals) → PreCommit G (PrepResult G)} (hf : after t j (L t T δ r (n + 1)) = .send m k) :
    ∃ b w', step ρ ((mode' ρ U stop aim n₀).pinned T δ) (.reply (c j) (V t T δ r n).broadcast ((V t T δ r n).priv j)) (w, s) =
      PMF.pure (.sent b, w', s) ∧ Half t T δ r c n (insert j D') w' ∧ w'.runs.length = w.runs.length ∧ w'.committed = w.committed := by
  have ha := hw.runs j hj; rw [if_neg hjD] at ha
  obtain ⟨m₀, k₀, hm₀, -, -⟩ := hcalm.fly n hn j hj
  have htake := take_half t T δ r hC c hn hcalm hw hj hjD hm₀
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
    · simp only [Run.send, heard]
      have hnamed := hw.named _ (List.mem_of_getElem? ha)
      split_ifs
      · funext i; simp [V, honest, formReply, hC]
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
end MoulinHelped.Witness
