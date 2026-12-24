import LowerBounds.Cheaters.Proof.Links
/-! # Silence is named exactly from `2f + 1` key holders on -/
noncomputable section
namespace LowerBounds.Cheaters
open Classical Common Finset
open scoped ENNReal

variable {ι St Msg Out : Type}

/-- A world, read as a trace. -/
def worldTrace (w : ι → Code ι St Msg Out) (s₀ : ι → St) (n : ℕ) : Trace ι St Msg Out :=
  ⟨states w s₀, fun t a b => sent w s₀ t a b, handed w s₀ n⟩

theorem worldTrace_follows (P w : ι → Code ι St Msg Out) (C : ι → Prop) (hw : IsWorld P w C) (s₀ : ι → St)
    (n : ℕ) : (worldTrace w s₀ n).Follows P C s₀ n := by
  intro i hi
  refine ⟨rfl, fun t j => by simp [worldTrace, sent, hw i hi], fun t => by simp [worldTrace, states, sent, hw i hi],
    by simp [worldTrace, handed, hw i hi]⟩

theorem card_near (N f : ℕ) (d : Fin N) :
    (univ.filter fun k : Fin N => ((k - d : Fin N) : ℕ) < f).card = min N f := by
  have : NeZero N := ⟨(Fin.pos d).ne'⟩
  rw [← Fin.card_filter_val_lt (n := N) (m := f)]
  refine Finset.card_bij (fun k _ => k - d) (fun k hk => by simpa using hk) (fun a _ b _ h => sub_left_inj.1 h)
    (fun x hx => ⟨x + d, by simpa [add_sub_cancel_right] using hx, by simp [add_sub_cancel_right]⟩)

theorem covers_pair (C : ι → Prop) : Covers C (fun a b => (C a ↔ ¬ C b)) ∧ Covers (¬ C ·) fun a b => (C a ↔ ¬ C b) :=
  ⟨fun a b hab => by
    by_cases ha : C a
    · exact Or.inl ha
    · exact Or.inr (by simpa [ha] using hab), fun a b hab => by
    by_cases ha : C a
    · exact Or.inr (hab.1 ha)
    · exact Or.inl ha⟩

theorem two_sets (N f : ℕ) (d : Fin N) (hN : N ≤ 2 * f) : ∃ C : Option (Fin N) → Prop,
    Threshold N f C ∧ Threshold N f (¬ C ·) ∧ C (some d) ∧ ¬ C none := by
  have : NeZero N := ⟨(Fin.pos d).ne'⟩
  have hf : 0 < f := by have := d.pos; omega
  refine ⟨fun x => ∃ k, x = some k ∧ ((k - d : Fin N) : ℕ) < f, ?_, ?_, ⟨d, rfl, by simpa [sub_self] using hf⟩, by simp⟩
  · unfold Threshold; simp only [Option.some.injEq, exists_eq_left']; rw [card_near]; exact min_le_right _ _
  · unfold Threshold; simp only [Option.some.injEq, exists_eq_left']
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (fun k : Fin N => ((k - d : Fin N) : ℕ) < f)
    rw [card_near, card_univ, Fintype.card_fin] at this
    omega

theorem belowTwoF_holds : BelowTwoF := fun N f d hN => by
  obtain ⟨C, h1, h2, hd, hc⟩ := two_sets N f d hN
  exact ⟨C, h1, h2, hd, hc, fun St Msg Out P init n J =>
    ((witnessesNeeded_holds _ St Msg Out P init n none (some d) C (¬ C ·) hd hc (fun h => h hd) fun _ h => h).2.2 J).2⟩

theorem threshold_needs (N f : ℕ) (h0 : 0 < N) (St Msg Out : Type)
    (P : Option (Fin N) → Code (Option (Fin N)) St Msg Out) (s₀ : Option (Fin N) → St) (n : ℕ)
    (J : (Option (Fin N) → Out) → Option (Option (Fin N))) (h : NamesSilence P s₀ n J (Threshold N f) none) :
    2 * f + 1 ≤ N := by
  by_contra hN
  obtain ⟨C, h1, h2, hd, hc⟩ := two_sets N f ⟨0, h0⟩ (by omega)
  let K := fun a b => (C a ↔ ¬ C b)
  have f1 := worldTrace_follows P (cut P K C) C (fun k hk => by simp [cut, hk]) s₀ n
  have f2 := worldTrace_follows P (cut P K (¬ C ·)) (¬ C ·) (fun k hk => by simp [cut, not_not.1 hk]) s₀ n
  obtain ⟨i, hi⟩ := h.2 C _ _ h1 hc hd f1 fun t j hj => by simp [worldTrace, sent, cut, hd, Code.omit, K, hj]
  have hout : (worldTrace (cut P K C) s₀ n).out = (worldTrace (cut P K (¬ C ·)) s₀ n).out :=
    (cutSame_holds _ St Msg Out P K _ _ (covers_pair C).1 (covers_pair C).2 s₀ n).2
  exact h.1 _ _ h2 f2 i (hout ▸ hi) (h.1 C _ h1 f1 i hi)

/-- The heartbeat: each party sends a signal to all, and hands in the parties that it did not hear. -/
def beat (N : ℕ) : Option (Fin N) → Code (Option (Fin N)) (Option (Fin N) → Prop) Unit (Option (Fin N) → Prop) :=
  fun _ => ⟨fun _ _ => some (), fun _ m x => m x = none, id⟩

/-- The judge names a party of which more than `q` key holders report. -/
def reported (N q : ℕ) (out : Option (Fin N) → Option (Fin N) → Prop) : Option (Option (Fin N)) :=
  if h : ∃ x, q < (univ.filter fun k : Fin N => out (some k) x).card then some h.choose else none

theorem reported_spec {N q : ℕ} {out : Option (Fin N) → Option (Fin N) → Prop} {i} (h : reported N q out = some i) :
    q < (univ.filter fun k : Fin N => out (some k) i).card := by
  unfold reported at h
  split_ifs at h with hx
  cases h; exact hx.choose_spec

theorem honest_count {N f : ℕ} {C : Option (Fin N) → Prop} (hC : Threshold N f C) :
    N ≤ (univ.filter fun k : Fin N => ¬ C (some k)).card + f := by
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) fun k : Fin N => C (some k)
  rw [card_univ, Fintype.card_fin] at this
  unfold Threshold at hC
  omega

theorem beat_names (N f : ℕ) (hN : 2 * f + 1 ≤ N) :
    NamesSilence (beat N) (fun _ _ => False) 1 (reported N f) (Threshold N f) none := by
  have out : ∀ {C} {tr : Trace _ _ _ _}, tr.Follows (beat N) C (fun _ _ => False) 1 → ∀ k, ¬ C k → ∀ x,
      (tr.out k x ↔ tr.msg 0 x k = none) := fun h k hk x => by rw [(h k hk).2.2.2, (h k hk).2.2.1 0]; rfl
  refine ⟨fun C tr hC h i hi => ?_, fun C tr d hC _ _ h hs => ?_⟩
  · by_contra hd
    refine absurd (reported_spec hi) (not_lt.2 (le_trans (card_le_card fun k hk => ?_) hC))
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    by_contra hk'
    rw [out h _ hk', (h i hd).2.1 0] at hk
    cases hk
  · have : f < (univ.filter fun k : Fin N => tr.out (some k) d).card := by
      have h1 := honest_count hC
      have h2 : (univ.filter fun k : Fin N => ¬ C (some k)) ⊆ univ.filter fun k : Fin N => tr.out (some k) d :=
        fun k hk => by
          simp only [mem_filter, mem_univ, true_and] at hk ⊢
          exact (out h _ hk d).2 (hs 0 _ hk)
      have := card_le_card h2
      omega
    exact ⟨_, dif_pos ⟨d, this⟩⟩

theorem witnessThreshold_holds : WitnessThreshold := fun N f h0 =>
  ⟨fun ⟨St, Msg, Out, P, s₀, n, J, h⟩ => threshold_needs N f h0 St Msg Out P s₀ n J h,
    fun hN => ⟨_, _, _, _, _, _, _, beat_names N f hN⟩⟩

end LowerBounds.Cheaters
