import Common.Regularity.Proof.Cells
/-! # The pieces of one coefficient: their sizes and envelopes -/
noncomputable section
namespace Common.Regularity
open Classical Finset
open scoped BigOperators
variable {S T : Finset Fq} {a : ZMod 16} {e e₁ e₂ e' : Fq}

/-- The values of S with the mark b. -/
def piece {β : Type} (S : Finset Fq) (mark : Fq → β) (b : β) : Finset Fq := {s ∈ S | mark s = b}
theorem piece_eq {β : Type} {mark : Fq → β} {b : β} (h : ∀ s, s ∈ S ∧ mark s = b ↔ s ∈ T) : piece S mark b = T :=
  Finset.ext fun s => by rw [piece, mem_filter, h]
theorem mem_cell {κ : Type} (cell : Fq → κ) (a : κ) (s : Fq) : s ∈ ({w | cell w = a} : Finset Fq) ↔ cell s = a := by
  rw [mem_filter, and_iff_right (mem_univ s)]
def Small (e : Fq) (B : ℤ) : Prop := ∃ m : ℤ, e = m ∧ |m| ≤ B

theorem z_sets (he : Small e 196) : ∃ b : ℤ, span b 1048183 ⊆ span (-524287) 1048576 ∧
    piece (span (-524287) 1048576) (zMark e) true = span b 1048183 ∧
    piece (span (-524287) 1048576) (zMark e) false = span (-524287) 1048576 \ span b 1048183 := by
  obtain ⟨m, rfl, hm⟩ := he
  refine ⟨-524091 - m, fun s hs => ((zMark_iff hm s).2 hs).1, piece_eq (zMark_iff hm), piece_eq fun s => ?_⟩
  rw [mem_sdiff, ← zMark_iff hm, ← Bool.not_eq_true, not_and, and_congr_right_iff]
  exact fun hs => ⟨fun h _ => h, fun h => h hs⟩

theorem z_envelope (env : EnvY) (he : Small e 196) : Envelope psiY (span (-524287) 1048576) (zMark e) := by
  obtain ⟨b, hb, h1, h2⟩ := z_sets he
  intro x
  show ∑ c, ‖hat (piece _ (zMark e) c) x‖ ≤ _
  rw [Fintype.sum_bool, h1, h2, card_span _ (by norm_num [q])]
  exact_mod_cast env _ _ hb x

theorem z_card (he : Small e 196) (c : Bool) :
    #(piece (span (-524287) 1048576) (zMark e) c) = if c then 1048183 else 393 := by
  obtain ⟨b, hb, h1, h2⟩ := z_sets he
  cases c
  · rw [h2, card_sdiff_of_subset hb, card_span _ (by norm_num [q]), card_span _ (by norm_num [q])]
    rfl
  · rw [h1, card_span _ (by norm_num [q])]
    rfl

theorem low_sets (hS : ∀ s, s ∈ S ↔ hi s = a) (he' : Small e' 200704) : ∃ (n₁ n₂ : ℕ) (h : Bool),
    n₁ + n₂ = 523383 ∧ ∀ e, Small e 196 → ∃ b : ℤ, span b 523383 ⊆ S ∧
      piece S (lowMark e e') none = S \ span b 523383 ∧ piece S (lowMark e e') (some h) = span b n₁ ∧
      piece S (lowMark e e') (some (!h)) = span (b + n₁) n₂ := by
  obtain ⟨m', rfl, hm'⟩ := he'
  obtain ⟨n₁, n₂, h, hn, hp⟩ := low_pieces a hm'
  refine ⟨n₁, n₂, h, hn, ?_⟩
  rintro _ ⟨m, rfl, hm⟩
  refine ⟨_, fun s hs => (hS s).2 ((hp m hm s).2.2.2 hs).1, piece_eq fun s => ?_,
    piece_eq fun s => by rw [hS]; exact (hp m hm s).1, piece_eq fun s => by rw [hS]; exact (hp m hm s).2.1⟩
  rw [mem_sdiff, ← (hp m hm s).2.2, hS]
  tauto

theorem low_envelope (env : EnvF) (hS : ∀ s, s ∈ S ↔ hi s = a) (he : Small e 196) (he' : Small e' 200704) :
    Envelope psiF S (lowMark e e') := by
  obtain ⟨n₁, n₂, h, hn, hp⟩ := low_sets hS he'
  obtain ⟨b, hb, h0, h1, h2⟩ := hp e he
  have hl := least_cases a
  have hC : (261889 - least a).toNat = 523776 ∨ (261889 - least a).toNat = 523777 := by omega
  obtain rfl : S = span (523776 * a.val + least a) (261889 - least a).toNat :=
    Finset.ext fun s => (hS s).trans (cell_iff a s)
  intro x
  have key := env _ _ _ _ _ hC hn hb x
  show ∑ c, ‖hat (piece _ (lowMark e e') c) x‖ ≤ _
  rw [Fintype.sum_option, Fintype.sum_bool, h0, card_span _ (by unfold q; omega)]
  rw [← h1, ← h2] at key
  cases h
  · rw [Bool.not_false] at key; linarith
  · rw [Bool.not_true] at key; linarith

theorem low_card (hS : ∀ s, s ∈ S ↔ hi s = a) (h₁ : Small e₁ 196) (h₂ : Small e₂ 196) (he' : Small e' 200704)
    (c : Option Bool) : #(piece S (lowMark e₁ e') c) = #(piece S (lowMark e₂ e') c) := by
  obtain ⟨n₁, n₂, h, hn, hp⟩ := low_sets hS he'
  obtain ⟨b, hb, p0, p1, p2⟩ := hp e₁ h₁
  obtain ⟨b', hb', q0, q1, q2⟩ := hp e₂ h₂
  have k₁ : n₁ ≤ q := by unfold q; omega
  have k₂ : n₂ ≤ q := by unfold q; omega
  rcases c with _ | c
  · rw [p0, q0, card_sdiff_of_subset hb, card_sdiff_of_subset hb', card_span _ (by norm_num [q]),
      card_span _ (by norm_num [q])]
  · by_cases hc : c = h
    · rw [hc, p1, q1, card_span _ k₁, card_span _ k₁]
    · rw [Bool.eq_not_of_ne hc, p2, q2, card_span _ k₂, card_span _ k₂]

theorem small_zero : Small 0 196 := ⟨0, by simp, by simp⟩
theorem small_key {n : ℕ} (o : Out) {s : Vec n ℤ} (h : size s ≤ 4) (i : Fin (n * 256)) :
    Small (scale (sampleInBall o) (modq s) i) 196 := ⟨_, by rw [scale_modq]; rfl, abs_scale_key o h i⟩
theorem small_low (o : Out) (t : Vec 6 Fq) (k : Fin (6 * 256)) :
    Small (scale (sampleInBall o) (modq (low t)) k) 200704 := ⟨_, by rw [scale_modq]; rfl, abs_scale_low o t k⟩

end Common.Regularity
