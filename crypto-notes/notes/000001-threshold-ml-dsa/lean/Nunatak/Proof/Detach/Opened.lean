import Nunatak.Proof.Detach.Games
/-! # Runs in which attempt τ is opened

Let two kernels agree except at attempts whose previous attempt on the nonce is τ, and let each stop the run at attempt τ
alone. Then they give one mean to a test that is zero on runs that have not stopped, that is on runs in which τ is never
opened. An attempt after τ on its nonce closes τ for good, so from then on the run cannot stop (`opened_eq`). -/
noncomputable section
namespace Nunatak.Detach
open Classical Finset Function Common Cut
open scoped BigOperators ENNReal

theorem get_append {α : Type} {l : List α} {i : ℕ} {a b : α} (h : l[i]? = some a) : (l ++ [b])[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
theorem lt_of_get {α : Type} {l : List α} {i : ℕ} {a : α} (h : l[i]? = some a) : i < l.length :=
  (List.getElem?_eq_some_iff.1 h).1

/-- Two kernels that agree on the arguments of the step give one step. -/
theorem host_kern {quiet : Bool} {mu : Bytes → Bytes} {k k' : Kern} {x : Empty ⊕ Ask} {s : St}
    (h : ∀ n P msg nr, x = .inr (.attempt n P msg) → s.nonces[n]? = some nr → nr.spent = false →
      k s.attempts.length nr.J nr.X nr.last P msg (mu msg) = k' s.attempts.length nr.J nr.X nr.last P msg (mu msg)) :
    Cut.host quiet mu k x s = Cut.host quiet mu k' x s := by
  rcases x with y | x; · exact y.elim
  rcases x with ⟨J, X⟩ | ⟨n, P, msg⟩ | a
  · rfl
  · simp only [Cut.host]
    rcases h2 : s.nonces[n]? with _ | nr
    · rfl
    · dsimp only
      by_cases hs : nr.spent = true
      · simp only [hs, if_true]
      · simp only [hs, Bool.false_eq_true, if_false]
        rw [h n P msg nr rfl h2 (by simpa using hs)]
  · rfl

/-- Each answer of the kernel stops the run exactly at attempt τ. -/
def KStops (τ : ℕ) (k : Kern) : Prop :=
  ∀ j J X prev P msg mu, ∀ g ∈ (k j J X prev P msg mu).support, g.stops = decide (j = τ)

/-- Only attempt τ stops the run, and a stopped run has opened τ: the nonce of τ is spent. -/
def stopsAt (τ : ℕ) (s : St) : Prop :=
  (∀ i t, s.attempts[i]? = some t → t.stops = true → i = τ) ∧
  (s.stopped = true → ∃ t nr, s.attempts[τ]? = some t ∧ s.nonces[t.nonce]? = some nr ∧ nr.spent = true)

/-- Attempt τ exists and can no longer be opened, only τ stops the run, and the run has not stopped. -/
def shut (τ : ℕ) (s : St) : Prop :=
  s.stopped = false ∧ (∀ i t, s.attempts[i]? = some t → t.stops = true → i = τ) ∧
  ∃ t nr, s.attempts[τ]? = some t ∧ s.nonces[t.nonce]? = some nr ∧ nr.last ≠ some τ

theorem stopsAt_empty (τ : ℕ) : stopsAt τ St.empty :=
  ⟨fun i t h => by simp [St.empty] at h, fun h => by simp [St.empty] at h⟩

theorem host_stopsAt {τ : ℕ} {mu : Bytes → Bytes} {k : Kern} (hk : KStops τ k) {x : Empty ⊕ Ask} {s : St}
    (hs : stopsAt τ s) : ∀ r ∈ (Cut.host false mu k x s).support, stopsAt τ r.2 := by
  intro r hr
  rcases host_step hr with e | ⟨J, X', e⟩ | ⟨n, nr, P, msg, g, hg, h, hsp, e⟩ |
    ⟨a, t, nr, h, h2, hsp, hl, ⟨hq, e⟩ | e⟩ <;> rw [e]
  · exact hs
  · refine ⟨fun i t ht => hs.1 i t ht, fun hst => ?_⟩
    obtain ⟨t0, nr0, h0, h1, h2⟩ := hs.2 hst
    exact ⟨t0, nr0, h0, get_append h1, h2⟩
  · refine ⟨fun i t ht hts => ?_, fun hst => ?_⟩
    · simp only [St.addAttempt, List.getElem?_append] at ht
      split_ifs at ht with hi
      · exact hs.1 i t ht hts
      · obtain ⟨hk0, rfl⟩ := List.getElem?_eq_some_iff.1 ht
        have := hk _ _ _ _ _ _ _ g hg
        simp only [List.length_singleton, Nat.lt_one_iff] at hk0
        simp only [List.getElem_singleton] at hts
        rw [hts] at this
        have h' := (decide_eq_true_iff.1 this.symm)
        omega
    · obtain ⟨t0, nr0, h0, h1, h3⟩ := hs.2 hst
      refine ⟨t0, nr0, get_append h0, ?_, h3⟩
      simp only [St.addAttempt, List.getElem?_set]
      split_ifs with hn hlt
      · subst hn; rw [h] at h1; obtain rfl := Option.some.inj h1; simp [hsp] at h3
      · exact absurd (lt_of_get h) hlt
      · exact h1
  · simp at hq
  · refine ⟨fun i t ht => hs.1 i t ht, fun hst => ?_⟩
    simp only [St.reveal, Bool.or_eq_true] at hst
    rcases hst with hst | hts
    · obtain ⟨t0, nr0, h0, h1, h3⟩ := hs.2 hst
      by_cases hn : t.nonce = t0.nonce
      · refine ⟨t0, { nr with spent := true }, h0, ?_, rfl⟩
        simp only [St.reveal, ← hn, List.getElem?_set_self (lt_of_get h2)]
      · refine ⟨t0, nr0, h0, ?_, h3⟩
        simp only [St.reveal, List.getElem?_set_ne hn, h1]
    · obtain rfl := hs.1 a t h hts
      exact ⟨t, { nr with spent := true }, h, by simp only [St.reveal, List.getElem?_set_self (lt_of_get h2)], rfl⟩

theorem host_shut {τ : ℕ} {mu : Bytes → Bytes} {k : Kern} (hk : KStops τ k) {x : Empty ⊕ Ask} {s : St}
    (hs : shut τ s) : ∀ r ∈ (Cut.host false mu k x s).support, shut τ r.2 := by
  obtain ⟨hstop, hst1, t0, nr0, h0, h1, hl0⟩ := hs
  intro r hr
  rcases host_step hr with e | ⟨J, X', e⟩ | ⟨n, nr, P, msg, g, hg, h, hsp, e⟩ |
    ⟨a, t, nr, h, h2, hsp, hl, ⟨hq, e⟩ | e⟩ <;> rw [e]
  · exact ⟨hstop, hst1, t0, nr0, h0, h1, hl0⟩
  · exact ⟨hstop, hst1, t0, nr0, h0, get_append h1, hl0⟩
  · have hτ := lt_of_get h0
    refine ⟨hstop, fun i t ht hts => ?_, t0, ?_⟩
    · simp only [St.addAttempt, List.getElem?_append] at ht
      split_ifs at ht with hi
      · exact hst1 i t ht hts
      · obtain ⟨hk0, rfl⟩ := List.getElem?_eq_some_iff.1 ht
        have := hk _ _ _ _ _ _ _ g hg
        simp only [List.getElem_singleton] at hts
        rw [hts] at this
        have h' := decide_eq_true_iff.1 this.symm
        omega
    · by_cases hn : n = t0.nonce
      · refine ⟨{ nr with X := g.X, last := some s.attempts.length }, get_append h0, ?_, ?_⟩
        · simp only [St.addAttempt, ← hn, List.getElem?_set_self (lt_of_get h)]
        · simp only [ne_eq, Option.some.injEq]; omega
      · exact ⟨nr0, get_append h0, by simp only [St.addAttempt, List.getElem?_set_ne hn, h1], hl0⟩
  · simp at hq
  · have hts : t.stops = false := by
      by_contra hc
      obtain rfl := hst1 a t h (by simpa using hc)
      rw [h] at h0; obtain rfl := Option.some.inj h0
      rw [h2] at h1; obtain rfl := Option.some.inj h1
      exact hl0 hl
    refine ⟨by simp [St.reveal, hstop, hts], hst1, t0, ?_⟩
    by_cases hn : t.nonce = t0.nonce
    · refine ⟨{ nr with spent := true }, h0, ?_, ?_⟩
      · simp only [St.reveal, ← hn, List.getElem?_set_self (lt_of_get h2)]
      · have e2 : nr0 = nr := by rw [hn, h1] at h2; exact Option.some.inj h2
        show nr.last ≠ some τ
        rw [← e2]; exact hl0
    · exact ⟨nr0, h0, by simp only [St.reveal, List.getElem?_set_ne hn, h1], hl0⟩

/-- An attempt on the nonce of τ, after τ, shuts τ. -/
theorem host_shut_of {τ : ℕ} {mu : Bytes → Bytes} {k : Kern} (hk : KStops τ k) {s : St} (hw : s.Wf)
    (hs : stopsAt τ s) {n : ℕ} {nr : NonceRec} {P : Piece → AttemptPiece} {msg : Bytes} (h : s.nonces[n]? = some nr)
    (hsp : nr.spent = false) (hl : nr.last = some τ) :
    ∀ r ∈ (Cut.host false mu k (.inr (.attempt n P msg)) s).support, shut τ r.2 := by
  intro r hr
  simp only [Cut.host, h, hsp, Bool.false_eq_true, if_false, PMF.mem_support_map_iff] at hr
  obtain ⟨g, hg, rfl⟩ := hr
  obtain ⟨t0, h0, htn⟩ := hw n nr τ h hl
  have hτ := lt_of_get h0
  have hstop : s.stopped = false := by
    by_contra hc
    obtain ⟨t1, nr1, h1, h2, h3⟩ := hs.2 (by simpa using hc)
    rw [h0] at h1; obtain rfl := Option.some.inj h1
    rw [htn, h] at h2; obtain rfl := Option.some.inj h2
    simp [hsp] at h3
  refine ⟨hstop, fun i t ht hts => ?_, t0, { nr with X := g.X, last := some s.attempts.length }, get_append h0, ?_, ?_⟩
  · simp only [St.addAttempt, List.getElem?_append] at ht
    split_ifs at ht with hi
    · exact hs.1 i t ht hts
    · obtain ⟨hk0, rfl⟩ := List.getElem?_eq_some_iff.1 ht
      have := hk _ _ _ _ _ _ _ g hg
      simp only [List.getElem_singleton] at hts
      rw [hts] at this
      have h' := decide_eq_true_iff.1 this.symm
      omega
  · simp only [St.addAttempt, htn, List.getElem?_set_self (lt_of_get h)]
  · simp only [ne_eq, Option.some.injEq]; omega

/-- **Runs in which τ is opened.** Two kernels that stop the run at τ alone, and that agree at every attempt whose previous
attempt on the nonce is not τ, give one mean to a test that is zero on runs that have not stopped. -/
theorem opened_eq {τ : ℕ} (mu : Bytes → Bytes) {k k' : Kern} (hk : KStops τ k) (hk' : KStops τ k')
    (e : ∀ j J X prev P msg mu, prev ≠ some τ → k j J X prev P msg mu = k' j J X prev P msg mu)
    {F : (Bytes × Sig) × St → ℝ≥0∞} (hF : ∀ r, r.2.stopped = false → F r = 0) (p : Run) :
    mean (lawWith (Cut.host false mu k) p St.empty) F = mean (lawWith (Cut.host false mu k') p St.empty) F := by
  refine mean_lawWith_dead (Inv := fun s => s.Wf ∧ stopsAt τ s) (Dead := shut τ) ?_ ?_ ?_
    (fun r hr => hF r hr.1) p ⟨wf_empty, stopsAt_empty τ⟩
  · intro x s ⟨hw, hs⟩ _ r hr
    by_cases hx : ∃ n P msg nr, x = .inr (.attempt n P msg) ∧ s.nonces[n]? = some nr ∧ nr.spent = false ∧
        nr.last = some τ
    · obtain ⟨n, P, msg, nr, rfl, h, hsp, hl⟩ := hx
      rw [(PMF.apply_eq_zero_iff _ _).2 fun m => hr (host_shut_of hk hw hs h hsp hl r m),
        (PMF.apply_eq_zero_iff _ _).2 fun m => hr (host_shut_of hk' hw hs h hsp hl r m)]
    · rw [host_kern (k' := k') fun n P msg nr hxe h hsp =>
        e _ _ _ _ _ _ _ fun hl => hx ⟨n, P, msg, nr, hxe, h, hsp, hl⟩]
  · intro x s _ hd
    exact ⟨host_shut hk hd, host_shut hk' hd⟩
  · intro x s ⟨hw, hs⟩
    exact ⟨fun r hr => ⟨host_wf hw r hr, host_stopsAt hk hs r hr⟩,
      fun r hr => ⟨host_wf hw r hr, host_stopsAt hk' hs r hr⟩⟩
end Nunatak.Detach
