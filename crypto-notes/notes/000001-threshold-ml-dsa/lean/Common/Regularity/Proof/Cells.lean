import Common.Regularity.Proof.CellsBall
/-! # The pieces of one coefficient are intervals or differences of intervals

A cell is an interval. The values that pass a norm test after a short shift form an interval inside the range of the
nonce or inside the cell. The hint cuts the passing values of a cell into two intervals, at a place that does not
depend on the shift. -/

noncomputable section
namespace Common.Regularity
open Classical Finset

/-- The test on a coefficient of z = y + e. -/
def zMark (e s : Fq) : Bool := (s + e).valMinAbs.natAbs < 524288 - 196
/-- The test on a coefficient of w - e, with its hint for the coefficient e' of c t0. -/
def lowMark (e e' s : Fq) : Option Bool :=
  if |lo (s - e)| < 261888 - 196 then some (hint (-e') (s - e + e')) else none

theorem zMark_iff {e : ℤ} (he : |e| ≤ 196) (s : Fq) :
    s ∈ span (-524287) 1048576 ∧ zMark e s = true ↔ s ∈ span (-524091 - e) 1048183 := by
  obtain ⟨e0, e1⟩ := abs_le.1 he
  simp only [mem_span, zMark, decide_eq_true_eq, Nat.cast_ofNat]
  constructor
  · rintro ⟨⟨j, j0, j1, rfl⟩, h⟩
    rw [centred_of (m := j + e) (by push_cast; rfl) (by omega) (by omega)] at h
    exact ⟨j, by omega, by omega, rfl⟩
  · rintro ⟨j, j0, j1, rfl⟩
    rw [centred_of (m := j + e) (by push_cast; rfl) (by omega) (by omega)]
    exact ⟨⟨j, by omega, by omega, rfl⟩, by omega⟩

/-- The least low part in the cell a. -/
def least (a : ZMod 16) : ℤ := if a = 0 then -261888 else -261887

theorem least_cases (a : ZMod 16) : a.val = 0 ∧ least a = -261888 ∨ a.val ≠ 0 ∧ least a = -261887 := by
  unfold least
  split_ifs with h
  · exact .inl ⟨h ▸ rfl, rfl⟩
  · exact .inr ⟨fun x => h ((ZMod.val_eq_zero a).1 x), rfl⟩

theorem in_cell {a : ZMod 16} {r : Fq} {j : ℤ} (hr : r = 523776 * (a.val : Fq) + j) (j0 : -1000000 ≤ j)
    (j1 : j ≤ 1000000) : hi r = a ↔ least a ≤ j ∧ j ≤ 261888 := by
  have ha : a.val < 16 := ZMod.val_lt a
  have hl := least_cases a
  obtain ⟨h, h0, h1, hh, hv, l0, l1⟩ := parts r
  have hlt : (r.val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt r
  have hc : ((r.val : ℤ) : Fq) = ((523776 * (a.val : ℤ) + j : ℤ) : Fq) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, hr]; push_cast; rfl
  obtain ⟨k, hk⟩ := dvd_of_cast hc
  rw [hh, cast16, Int.emod_eq_of_lt h0 h1]
  have : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl | rfl <;> omega

theorem cell_iff (a : ZMod 16) (s : Fq) :
    hi s = a ↔ s ∈ span (523776 * a.val + least a) (261889 - least a).toNat := by
  have hl := least_cases a
  rw [mem_span]
  constructor
  · intro h
    have hs := hi_lo s
    have hr := lo_range s
    rw [h] at hs
    have := (in_cell hs (by omega) (by omega)).1 h
    exact ⟨523776 * a.val + lo s, by omega, by omega, by push_cast; exact hs⟩
  · rintro ⟨j, j0, j1, rfl⟩
    exact (in_cell (j := j - 523776 * a.val) (by push_cast; ring) (by omega) (by omega)).2 (by omega)

/-- A value of the cell a passes with the hint h exactly if it lies near the middle, and h says whether e' moves it out
of the cell. -/
theorem lowMark_iff {a : ZMod 16} {e e' : ℤ} (he : |e| ≤ 196) (he' : |e'| ≤ 200704) (s : Fq) (h : Bool) :
    hi s = a ∧ lowMark e e' s = some h ↔ ∃ l : ℤ, -261691 ≤ l ∧ l ≤ 261691 ∧
      s = ((523776 * a.val + e + l : ℤ) : Fq) ∧ (h = false ↔ least a ≤ l + e' ∧ l + e' ≤ 261888) := by
  obtain ⟨e0, e1⟩ := abs_le.1 he
  obtain ⟨f0, f1⟩ := abs_le.1 he'
  have key {l : ℤ} (l0 : -261691 ≤ l) (l1 : l ≤ 261691) (hs : s - e = 523776 * (a.val : Fq) + l) :
      hint (-e') (s - e + e') = false ↔ least a ≤ l + e' ∧ l + e' ≤ 261888 := by
    rw [hint, add_neg_cancel_right, hi_of hs (by omega) (by omega), decide_eq_false_iff_not, not_not]
    exact in_cell (by rw [hs]; push_cast; ring) (by omega) (by omega)
  unfold lowMark
  constructor
  · rintro ⟨ha, hm⟩
    split_ifs at hm with hl
    have hu : hi (s - e) = a := by rw [← hi_add hl e0 e1, sub_add_cancel, ha]
    have hs := hi_lo (s - e)
    rw [hu] at hs
    obtain ⟨l0, l1⟩ := abs_lt.1 hl
    refine ⟨lo (s - e), by omega, by omega, by push_cast; linear_combination hs, ?_⟩
    rw [← Option.some.inj hm]
    exact key (by omega) (by omega) hs
  · rintro ⟨l, l0, l1, hs, hh⟩
    have hs' : s - e = 523776 * (a.val : Fq) + l := by rw [hs]; push_cast; ring
    have hl : |lo (s - e)| < 261888 - 196 := by rw [lo_of hs' (by omega) (by omega), abs_lt]; omega
    refine ⟨hi_of (e := e + l) (by rw [hs]; push_cast; ring) (by omega) (by omega), ?_⟩
    rw [if_pos hl, Option.some.injEq, Bool.eq_iff_iff, ← not_iff_not, Bool.not_eq_true, Bool.not_eq_true, hh]
    exact key l0 l1 hs'

/-- The place of the cut and the hint below it depend on the cell and on e' alone. -/
theorem cut (a : ZMod 16) {e' : ℤ} (he' : |e'| ≤ 200704) : ∃ (n : ℕ) (h : Bool), n ≤ 523383 ∧ ∀ l : ℤ,
    -261691 ≤ l → l ≤ 261691 → ((h = false ↔ least a ≤ l + e' ∧ l + e' ≤ 261888) ↔ l < -261691 + n) := by
  obtain ⟨f0, f1⟩ := abs_le.1 he'
  have hl := least_cases a
  by_cases c : 0 ≤ e'
  · exact ⟨min 523383 (523580 - e').toNat, false, by omega, fun l l0 l1 => by simp only [true_iff]; omega⟩
  · exact ⟨(least a - e' + 261691).toNat, true, by omega, fun l l0 l1 => by
      simp only [Bool.true_eq_false, false_iff]; omega⟩

theorem low_pieces (a : ZMod 16) {e' : ℤ} (he' : |e'| ≤ 200704) : ∃ (n₁ n₂ : ℕ) (h : Bool), n₁ + n₂ = 523383 ∧
    ∀ e : ℤ, |e| ≤ 196 → ∀ s : Fq,
      (hi s = a ∧ lowMark e e' s = some h ↔ s ∈ span (523776 * a.val + e - 261691) n₁) ∧
      (hi s = a ∧ lowMark e e' s = some (!h) ↔ s ∈ span (523776 * a.val + e - 261691 + n₁) n₂) ∧
      (hi s = a ∧ lowMark e e' s ≠ none ↔ s ∈ span (523776 * a.val + e - 261691) 523383) := by
  obtain ⟨n, h, hn, hc⟩ := cut a he'
  refine ⟨n, 523383 - n, h, by omega, fun e he s => ⟨?_, ?_, ?_⟩⟩
  · rw [lowMark_iff he he', mem_span]
    constructor
    · rintro ⟨l, l0, l1, rfl, hh⟩
      have := (hc l l0 l1).1 hh
      exact ⟨_, by omega, by omega, rfl⟩
    · rintro ⟨j, j0, j1, rfl⟩
      exact ⟨j - 523776 * a.val - e, by omega, by omega, by congr 1; ring,
        (hc _ (by omega) (by omega)).2 (by omega)⟩
  · have flip (p : Prop) : ((!h) = false ↔ p) ↔ ¬ (h = false ↔ p) := by cases h <;> simp
    rw [lowMark_iff he he', mem_span]
    constructor
    · rintro ⟨l, l0, l1, rfl, hh⟩
      have := mt (hc l l0 l1).2 ((flip _).1 hh)
      exact ⟨_, by omega, by omega, rfl⟩
    · rintro ⟨j, j0, j1, rfl⟩
      exact ⟨j - 523776 * a.val - e, by omega, by omega, by congr 1; ring,
        (flip _).2 (mt (hc _ (by omega) (by omega)).1 (by omega))⟩
  · rw [Option.ne_none_iff_exists', ← exists_and_left, mem_span]
    simp only [lowMark_iff he he', Nat.cast_ofNat]
    constructor
    · rintro ⟨_, l, l0, l1, rfl, -⟩
      exact ⟨_, by omega, by omega, rfl⟩
    · rintro ⟨j, j0, j1, rfl⟩
      exact ⟨!decide (least a ≤ j - 523776 * a.val - e + e' ∧ j - 523776 * a.val - e + e' ≤ 261888),
        j - 523776 * a.val - e, by omega, by omega, by congr 1; ring, by simp⟩

end Common.Regularity
