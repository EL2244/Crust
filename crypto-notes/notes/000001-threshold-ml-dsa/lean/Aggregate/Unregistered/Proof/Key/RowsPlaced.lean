import Aggregate.Unregistered.Proof.Key.RowsGoodA
import Aggregate.Unregistered.Proof.Key.RowsGoodB
import Aggregate.Unregistered.Proof.Key.RowsGoodC
import Aggregate.Unregistered.Proof.Key.RowsGoodD

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.Rows

open Aggregate.Circuit.Rounds.Circ

def Valid : Var → Prop
  | .p1 a k => a < 280 ∧ k < 8
  | .p2 a k => a < 280 ∧ k < 8
  | .p3 a k => a < 280 ∧ k < 4
  | .p4 a k => a < 280 ∧ k < 2
  | .cnt j a => j < 5 ∧ a < 280
  | .high => True
  | .tk b i => (b < 4 ∧ i < 280) ∨ (b = 4 ∧ i < 256)
  | .val b i e => b ≤ 5 ∧ i < places b ∧ e < 23

theorem places_le (b : ℕ) : places b ≤ 280 := by unfold places; split_ifs <;> omega

theorem valid_good (x : Var) (h : Valid x) : (∃ a < 280, ∃ e < 23, x = .val 0 a e) ∨ good x = true := by
  cases x with
  | p1 a k => exact Or.inr (good_of good_p1 a h.1 k h.2)
  | p2 a k => exact Or.inr (good_of good_p2 a h.1 k h.2)
  | p3 a k => exact Or.inr (good_of good_p3 a h.1 k h.2)
  | p4 a k => exact Or.inr (good_of good_p4 a h.1 k h.2)
  | cnt j a => exact Or.inr (good_of good_cnt j h.1 a h.2)
  | high => exact Or.inr good_high
  | tk b i =>
    rcases h with ⟨h1, h2⟩ | ⟨rfl, h2⟩
    · exact Or.inr (good_of good_tk b h1 i h2)
    · exact Or.inr (good_of good_tk4 0 (by norm_num) i h2)
  | val b i e =>
    obtain ⟨h1, h2, h3⟩ := h
    interval_cases b
    · exact Or.inl ⟨i, h2, e, h3, rfl⟩
    · exact Or.inr (good_of good_v1 i h2 e h3)
    · exact Or.inr (good_of good_v2 i h2 e h3)
    · exact Or.inr (good_of good_v3 i h2 e h3)
    · exact Or.inr (good_of good_v4 i h2 e h3)
    · exact Or.inr (good_of good_v5 i h2 e h3)

def fill (z₁ : ℕ → W) (v : Var → Bool) (w : ℕ) : W :=
  if workB w then BitVec.ofFnLE fun p : Fin 64 => v (decW w p.val) else z₁ w

theorem fill_bit (z₁ : ℕ → W) (v : Var → Bool) (hv : ∀ a e, v (.val 0 a e) = bitOf z₁ (.val 0 a e)) (x : Var)
    (h : Valid x) : bitOf (fill z₁ v) x = v x := by
  rcases valid_good x h with ⟨a, ha, e, he, rfl⟩ | hg
  · rw [hv]
    have hw : workB (loc (.val 0 a e)).1 = false := draw_free ((24 * a + e) / 64) (by omega)
    simp only [bitOf, fill, hw, Bool.false_eq_true, if_false]
  · simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨h1, h2⟩, h3⟩ := hg
    simp only [bitOf, fill, h2, if_true]
    rw [BitVec.getLsbD_ofFnLE, dif_pos h1]
    simp only [h3]

def LinValid (l : Lin) : Prop := ∀ x ∈ l.vs, Valid x
def ConValid (c : Con) : Prop := LinValid c.a ∧ LinValid c.b ∧ LinValid c.c

theorem lin_congr {v v' : Var → Bool} (h : ∀ x, Valid x → v' x = v x) (l : Lin) (hl : LinValid l) :
    l.eval v' = l.eval v := by
  obtain ⟨vs, k⟩ := l
  simp only [Lin.eval]
  simp only [LinValid] at hl
  induction vs with
  | nil => rfl
  | cons x vs ih =>
    simp only [List.foldr_cons]
    rw [h x (hl x (by simp)), ih fun y hy => hl y (by simp [hy])]

theorem con_congr {v v' : Var → Bool} (h : ∀ x, Valid x → v' x = v x) (c : Con) (hc : ConValid c) (ho : c.Ok v) :
    c.Ok v' := by
  unfold Con.Ok at ho ⊢
  rw [lin_congr h _ hc.1, lin_congr h _ hc.2.1, lin_congr h _ hc.2.2]
  exact ho

theorem pos_valid {x : Var} (h : Valid x) : LinValid (pos x) := by simpa [LinValid, pos] using h
theorem neg_valid {x : Var} (h : Valid x) : LinValid (neg x) := by simpa [LinValid, neg] using h
theorem nil_valid : LinValid nil := by simp [LinValid, nil]
theorem draw_valid {a e : ℕ} (ha : a < 280) (he : e < 23) : Valid (.val 0 a e) := ⟨by omega, ha, he⟩

theorem c1_valid (a : ℕ) (ha : a < 280) (k : ℕ) (hk : k < 8) : ConValid (c1 a k) := by
  unfold c1
  split_ifs with h
  · exact ⟨neg_valid (draw_valid ha (by omega)), neg_valid (draw_valid ha (by omega)), pos_valid ⟨ha, hk⟩⟩
  · exact ⟨pos_valid (draw_valid ha (by omega)), pos_valid (draw_valid ha (by omega)), pos_valid ⟨ha, hk⟩⟩

theorem c2_valid (a : ℕ) (ha : a < 280) (k : ℕ) (hk : k < 8) : ConValid (c2 a k) := by
  unfold c2
  split_ifs with h h'
  · exact ⟨pos_valid ⟨ha, hk⟩, neg_valid (draw_valid ha (by omega)), pos_valid ⟨ha, hk⟩⟩
  · exact ⟨pos_valid ⟨ha, by omega⟩, pos_valid ⟨ha, by omega⟩, pos_valid ⟨ha, hk⟩⟩
  · exact ⟨pos_valid ⟨ha, by omega⟩, pos_valid (draw_valid ha (by omega)), pos_valid ⟨ha, hk⟩⟩

theorem c3_valid (a : ℕ) (ha : a < 280) (k : ℕ) (hk : k < 4) : ConValid (c3 a k) :=
  ⟨pos_valid ⟨ha, by omega⟩, pos_valid ⟨ha, by omega⟩, pos_valid ⟨ha, hk⟩⟩

theorem c4_valid (a : ℕ) (ha : a < 280) (k : ℕ) (hk : k < 2) : ConValid (c4 a k) :=
  ⟨pos_valid ⟨ha, by omega⟩, pos_valid ⟨ha, by omega⟩, pos_valid ⟨ha, hk⟩⟩

theorem before_valid (j a : ℕ) (hj : j < 5) (ha : a < 280) : ∀ x ∈ before j a, Valid x := by
  unfold before
  split_ifs with h
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨hj, by omega⟩
  · simp

theorem cCnt_valid (j : ℕ) (hj : j < 6) (a : ℕ) (ha : a < 280) : ConValid (cCnt j a) := by
  unfold cCnt
  refine ⟨?_, ?_, ?_⟩
  · show LinValid (if j = 0 then _ else _)
    split_ifs with h
    · exact pos_valid ⟨ha, by omega⟩
    · exact before_valid (j - 1) a (by omega) ha
  · show LinValid (if j = 0 then _ else _)
    split_ifs with h
    · exact neg_valid ⟨ha, by omega⟩
    · exact neg_valid ⟨by omega, ha⟩
  · show LinValid (if j < 5 then _ else _)
    split_ifs with h
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨h, ha⟩
      · exact before_valid j a h ha x hx
    · exact nil_valid

theorem tk_valid (b : ℕ) (hb : b < 5) (i : ℕ) (hi : i < places (b + 1)) : Valid (.tk b i) := by
  by_cases h : b = 4
  · subst h; exact Or.inr ⟨rfl, hi⟩
  · exact Or.inl ⟨by omega, lt_of_lt_of_le hi (places_le _)⟩

theorem cTk_valid (b : ℕ) (hb : b < 5) (i : ℕ) (hi : i < takers b) : ConValid (cTk b i) := by
  have h1 : i < places (b + 1) := lt_of_lt_of_le hi (min_le_left _ _)
  have h2 : i < places b - 2 ^ b := lt_of_lt_of_le hi (min_le_right _ _)
  have hp : i + 2 ^ b < 280 := by have := places_le b; omega
  refine ⟨?_, pos_valid ⟨hb, hp⟩, pos_valid (tk_valid b hb i h1)⟩
  intro x hx
  simp only [cTk, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range] at hx
  rcases hx with (hx | rfl) | ⟨s, hs, hx | rfl⟩
  · split_ifs at hx
    · rw [List.mem_singleton] at hx; subst hx; exact ⟨by omega, hp⟩
    · simp at hx
  · exact ⟨by omega, by omega⟩
  · split_ifs at hx
    · rw [List.mem_singleton] at hx; subst hx; exact Or.inl ⟨by omega, hp⟩
    · simp at hx
  · exact Or.inl ⟨by omega, lt_of_le_of_lt (Nat.sub_le _ _) hp⟩

theorem places_anti (b : ℕ) : places (b + 1) ≤ places b := by unfold places; split_ifs <;> omega

theorem cVal_valid (b : ℕ) (hb : b < 5) (i : ℕ) (hi : i < places (b + 1)) (e : ℕ) (he : e < 23) :
    ConValid (cVal b i e) := by
  have h0 : Valid (.val b i e) := ⟨by omega, lt_of_lt_of_le hi (places_anti b), he⟩
  have h1 : Valid (.val (b + 1) i e) := ⟨by omega, hi, he⟩
  have hc : LinValid ⟨[.val b i e, .val (b + 1) i e], false⟩ := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h0
    · exact h1
  unfold cVal
  split_ifs with h
  · refine ⟨pos_valid (tk_valid b hb i hi), ?_, hc⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h0
    · exact ⟨by omega, h, he⟩
  · exact ⟨nil_valid, nil_valid, hc⟩

theorem sys_congr {v v' : Var → Bool} (h : ∀ x, Valid x → v' x = v x) (s : Sys v) : Sys v' where
  l1 a ha k hk := con_congr h _ (c1_valid a ha k hk) (s.l1 a ha k hk)
  l2 a ha k hk := con_congr h _ (c2_valid a ha k hk) (s.l2 a ha k hk)
  l3 a ha k hk := con_congr h _ (c3_valid a ha k hk) (s.l3 a ha k hk)
  l4 a ha k hk := con_congr h _ (c4_valid a ha k hk) (s.l4 a ha k hk)
  cnt j hj a ha := con_congr h _ (cCnt_valid j hj a ha) (s.cnt j hj a ha)
  high := con_congr h _ ⟨pos_valid ⟨by omega, by omega⟩, pos_valid ⟨by omega, by omega⟩, pos_valid trivial⟩ s.high
  low j hj := con_congr h _ ⟨pos_valid trivial, pos_valid ⟨by omega, by omega⟩, nil_valid⟩ (s.low j hj)
  tk b hb i hi := con_congr h _ (cTk_valid b hb i hi) (s.tk b hb i hi)
  val b hb i hi e he := con_congr h _ (cVal_valid b hb i hi e he) (s.val b hb i hi e he)

end Aggregate.Circuit.Unregistered.Rows

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Unregistered.Rows

theorem placed : Placed := by
  intro z₁ v hv s
  refine ⟨fill z₁ v, fun j hj => ?_, sys_congr (fill_bit z₁ v hv) s⟩
  have : workB j = false := by
    by_contra h
    exact hj (work_of j (by simpa using h))
  simp only [fill, this, Bool.false_eq_true, if_false]

end Aggregate.Circuit.Unregistered
