import MoulinMajority.Witness.Packed.Calm2
import MoulinMajority.Witness.Packed.Move
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Pair
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof Common
variable {G : Setup} (t : Task G) (T : Table G) (δ : Row → ℕ → Pair)

theorem after_low (ht : Ok t) (Vw : ℕ → View G) {n : ℕ} (hn : n ≤ 2) (j : Party G) :
    ∃ k, Witness.after t j (LK Vw n) = .send (sentAt t (DK t Vw n).reply j (n + 1)) k := by
  have hs := stages G t ht t.plan j (DK t Vw n) rfl
  have hlen : (DK t Vw n).past.length = n := by simp [DK, LK_length]
  simp only [hlen] at hs
  obtain ⟨k, hk⟩ := (hs.1 (by omega) (goes_low _ hn)).1
  exact ⟨k, by rw [Witness.after, ← gots_DK, hk]⟩

theorem sentAt_low_echo (γ : ℕ → Broadcast G) (i : Party G) {n : ℕ} (hn : n < 2) : (sentAt t γ i (n + 1)).echo = ∅ := by
  rw [sentAt_echo, if_neg (by omega)]

theorem sentAt_low_lists (γ : ℕ → Broadcast G) (i : Party G) {n : ℕ} (hn : n < 2) : (sentAt t γ i (n + 1)).lists = false := by
  interval_cases n
  · rw [sentAt_one le_rfl]
  · simp [sentAt]

theorem calm_low (ht : Ok t) (Vw : ℕ → View G) : CalmK t T δ Vw 2 := by
  have hm : ∀ n < 2, ∀ j m k, Witness.after t j (LK Vw n) = .send m k → m = sentAt t (DK t Vw n).reply j (n + 1) :=
    fun n hn j m k hm => by
      obtain ⟨k', hk'⟩ := after_low t ht Vw (n := n) (by omega) j
      rw [hm] at hk'; exact (PartySteps.send.inj hk').1
  refine ⟨fun n hn j hj => ?_, fun n hn i hi j hj mi ki mj kj hmi hmj hie => ?_, fun n hn i hi m k hmk hc j' => ?_⟩
  · obtain ⟨k, hk⟩ := after_low t ht Vw (n := n) (by omega) j
    exact ⟨_, k, hk, Wit.sentAt_spread _ _ _, by rw [sentAt_low_echo t _ _ hn]; exact empty_subset _⟩
  · rw [hm n hn j mj kj hmj, sentAt_low_echo t _ _ hn] at hie; exact absurd hie (notMem_empty _)
  · rw [hm n hn i m k hmk, sentAt_low_lists t _ _ hn, sentAt_low_echo t _ _ hn] at hc; simp at hc

theorem step_body {ρ : Task G → Plan} {U : Above G} (stop : Bool) (aim : Aim G) (n₀ : ℕ) (s : U.σ) {Vw : ℕ → View G}
    (hv : HonestViews Vw) (c : Party G → ℕ) (hci : Set.InjOn c (hon t)) {N n : ℕ} (hn : n < N)
    (hcalm : CalmK t T δ Vw N) {D' : Finset (Party G)} {w : World G} (hw : HalfK t T δ Vw c n D' w) {j : Party G}
    (hj : j ∈ hon t) (hjD : j ∉ D')
    (h0 : n = 0 → (Vw 0).broadcast.nonces j = .inl (c j) ∧ ∀ j' i, (Vw 0).broadcast.nonces j' = .inl i → i < w.runs.length)
    {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} (hf : Witness.after t j (LK Vw (n + 1)) = .send m k) :
    ∃ b w', step ρ ((mode' ρ U stop aim n₀).pinned T δ) (.reply (c j) (Vw n).broadcast ((Vw n).priv j)) (w, s) =
      PMF.pure (.sent b, w', s) ∧ HalfK t T δ Vw c n (insert j D') w' ∧ w'.runs.length = w.runs.length ∧
      w'.committed = w.committed ∧ (∀ i, i ≠ c j → w'.runs[i]? = w.runs[i]?) ∧ ∃ o, b = m.body o := by
  obtain ⟨b, w', hst, h1, h2, h3, h4⟩ := step_halfK t T δ Vw stop aim n₀ s hv c hci hn hcalm hw hj hjD h0 hf
  refine ⟨b, w', hst, h1, h2, h3, h4, ?_⟩
  have ha := hw.runs j hj; rw [if_neg hjD] at ha
  obtain ⟨m₀, k₀, hm₀, -, -⟩ := hcalm.fly n hn j hj
  have htake := take_halfK t T δ Vw hv c hn hcalm hw hj hjD hm₀
  have hnon : (runK t T δ Vw n j).transcript.past.length = 0 → (Vw n).broadcast.nonces (runK t T δ Vw n j).party = .inl (c j) ∧
      ∀ j' i, (Vw n).broadcast.nonces j' = .inl i → i < w.runs.length := by
    intro h; rw [runK_dg] at h; simp only [DK, List.length_reverse, LK_length] at h; subst h
    rw [runK_seat]; exact h0 rfl
  have e := reply_eq (ρ := ρ) T δ stop aim n₀ w s (c j) _ _ _ ha htake hnon
  have hk : k₀ (Vw n).broadcast (Vw n).broadcast.list = .send m k := by
    rw [afterK_succ, hm₀] at hf; simpa [PartySteps.after_nil] using hf
  rw [hk, settle_fly, PMF.pure_map, hst] at e
  have e' := (PMF.mem_support_pure_iff _ _).1 (e ▸ (PMF.mem_support_pure_iff _ _).2 rfl)
  simp only [Prod.mk.injEq, Response.sent.injEq] at e'
  exact ⟨_, e'.1⟩

theorem LK_congr {Vw Vw' : ℕ → View G} {n : ℕ} (h : ∀ m < n, Vw m = Vw' m) : LK Vw n = LK Vw' n := by
  simp only [LK]; exact List.map_congr_left fun m hm => by rw [h m (List.mem_range.1 hm)]

theorem runK_congr {Vw Vw' : ℕ → View G} : ∀ {n : ℕ}, (∀ m < n, Vw m = Vw' m) → ∀ j, runK t T δ Vw n j = runK t T δ Vw' n j
  | 0, _, j => rfl
  | n + 1, h, j => by
    have e1 := runK_congr (n := n) (fun m hm => h m (by omega)) j
    have e2 := LK_congr (n := n + 1) h
    have e3 := h n (by omega)
    simp only [runK]; rw [e1, e2, e3]

theorem halfK_congr {Vw Vw' : ℕ → View G} {c : Party G → ℕ} {n : ℕ} {w : World G} (h : ∀ m < max n 1, Vw m = Vw' m)
    (hw : HalfK t T δ Vw c n ∅ w) : HalfK t T δ Vw' c n ∅ w := by
  have hr : ∀ m ≤ n, ∀ j, runK t T δ Vw m j = runK t T δ Vw' m j :=
    fun m hm j => runK_congr t T δ (fun e he => h e (by omega)) j
  have hL : ∀ m ≤ n, LK Vw m = LK Vw' m := fun m hm => LK_congr fun e he => h e (by omega)
  have hD : ∀ m ≤ n, DK t Vw m = DK t Vw' m := fun m hm => by simp only [DK, hL m hm]
  have hrid : ridK t Vw = ridK t Vw' := by simp only [ridK, h 0 (by omega)]
  refine ⟨fun j hj => ?_, hw.named, fun h1 => hrid ▸ hw.table h1, fun h1 => hrid ▸ hw.unseen h1,
    fun i hi m hm s k hs hie => ?_⟩
  · have := hw.runs j hj; simp only [notMem_empty, if_false] at this ⊢; rw [← hr n le_rfl j]; exact this
  · simp only [notMem_empty, if_false] at hm
    rw [← hL m hm] at hs
    rw [← hD m hm, ← hr m hm i]
    exact hw.tags i hi m (by simpa using hm) s k hs hie
end MoulinMajority.Packed.CoordinatorWitness.Pair
