import Refine.Graupel.Proof.Wire
/-! # The public side of the rejection test, and the test on noise bounds -/
set_option exponentiation.threshold 11000
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset Result ControlFlow

namespace Gate
/-! ## Binary64 numbers -/
/-- The value of a binary64 number in units of 2 ^ -1074. -/
def units (w : ℕ) : ℕ := (if w / 2 ^ 52 = 0 then w else 2 ^ 52 + w % 2 ^ 52) * 2 ^ (max (w / 2 ^ 52) 1 - 1)
theorem binary64_eq (w : ℕ) : binary64 w = units w / 2 ^ 1074 := by
  unfold binary64 units
  obtain ⟨e, he⟩ : ∃ e, max (w / 2 ^ 52) 1 = e + 1 := ⟨max (w / 2 ^ 52) 1 - 1, by omega⟩
  rw [he, Nat.add_sub_cancel, show ((e + 1 : ℕ) : ℤ) - 1075 = (e : ℤ) - (1074 : ℕ) by push_cast; ring,
    zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, Nat.cast_mul, Nat.cast_pow, mul_div_assoc]
  rfl
theorem units_mono {w w' : ℕ} (h : w ≤ w') : units w ≤ units w' := by
  unfold units
  have he : w / 2 ^ 52 ≤ w' / 2 ^ 52 := Nat.div_le_div_right h
  rcases he.eq_or_lt with he | he
  · rw [← he]
    refine Nat.mul_le_mul_right _ ?_
    split <;> omega
  · obtain ⟨d, hd⟩ : ∃ d, w' / 2 ^ 52 = w / 2 ^ 52 + d + 1 := ⟨w' / 2 ^ 52 - w / 2 ^ 52 - 1, by omega⟩
    rw [if_neg (show ¬ w' / 2 ^ 52 = 0 by omega), show max (w' / 2 ^ 52) 1 - 1 = w / 2 ^ 52 + d by omega]
    split
    · rename_i h0
      rw [h0]
      calc w * 2 ^ (max 0 1 - 1) = w * 1 := rfl
        _ ≤ _ := Nat.mul_le_mul (by omega) Nat.one_le_two_pow
    · rename_i h0
      obtain ⟨c, hc⟩ : ∃ c, w / 2 ^ 52 = c + 1 := ⟨w / 2 ^ 52 - 1, by omega⟩
      rw [hc, show max (c + 1) 1 - 1 = c by omega]
      calc (2 ^ 52 + w % 2 ^ 52) * 2 ^ c ≤ (2 ^ 52 * 2) * 2 ^ c := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ 52 * 2 ^ (c + 1) := by rw [pow_succ 2 c]; ring
        _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
theorem le_rpow_iff (n k : ℕ) (x : ℝ) (hx : x = -(k : ℝ) / 10) :
    (n : ℝ) / 2 ^ 1074 ≤ 2 ^ x ↔ n ^ 10 * 2 ^ k ≤ 2 ^ 10740 := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 10 ≠ 0 by omega), ← Real.rpow_natCast (2 ^ x),
    ← Real.rpow_mul (by norm_num), show x * ((10 : ℕ) : ℝ) = -(k : ℝ) by rw [hx]; push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast, div_pow, ← pow_mul, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast Iff.rfl
theorem threshold (T k : ℕ) (x : ℝ) (hx : x = -(k : ℝ) / 10) (h0 : units T ^ 10 * 2 ^ k ≤ 2 ^ 10740)
    (h1 : ¬ units (T + 1) ^ 10 * 2 ^ k ≤ 2 ^ 10740) (w : ℕ) : binary64 w ≤ 2 ^ x ↔ w ≤ T := by
  rw [binary64_eq, le_rpow_iff _ k x hx]
  constructor
  · intro h
    by_contra hw
    exact h1 ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (units_mono (by omega)) _)).trans h)
  · exact fun h => (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (units_mono h) _)).trans h0
theorem first (w : ℕ) : binary64 w ≤ 2 ^ (-104.3 : ℝ) ↔ w ≤ 4137116977477866301 :=
  threshold _ 1043 _ (by norm_num) (by decide +kernel) (by decide +kernel) w
theorem second (w : ℕ) : binary64 w ≤ 2 ^ (-120.5 : ℝ) ↔ w ≤ 4064112315933342668 :=
  threshold _ 1205 _ (by norm_num) (by decide +kernel) (by decide +kernel) w
theorem third (w : ℕ) : binary64 w ≤ 2 ^ (-123 : ℝ) ↔ w ≤ 4053239664633446400 :=
  threshold _ 1230 _ (by norm_num) (by decide +kernel) (by decide +kernel) w
theorem ceil_div (a b : ℕ) (hb : 0 < b) : ⌈(a : ℝ) / b⌉₊ = (a + b - 1) / b := by
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Nat.ceil_le, div_le_iff₀ (by exact_mod_cast hb), Nat.div_le_iff_le_mul_add_pred hb, mul_comm b k]
  norm_cast
  omega
/-- The count of steps of 2 ^ -170 in a bound, rounded up. -/
theorem ceil_steps (w : ℕ) (h : w / 2 ^ 52 ≤ 905) : ⌈2 ^ 170 * binary64 w⌉₊ =
    ((if w / 2 ^ 52 = 0 then w else 2 ^ 52 + w % 2 ^ 52) + 2 ^ (905 - max (w / 2 ^ 52) 1) - 1) /
      2 ^ (905 - max (w / 2 ^ 52) 1) := by
  rw [← ceil_div _ _ (by positivity), binary64_eq, units]
  congr 1
  obtain ⟨e, he⟩ : ∃ e, max (w / 2 ^ 52) 1 = e + 1 := ⟨max (w / 2 ^ 52) 1 - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, 904 = e + d := ⟨904 - e, by omega⟩
  rw [he, Nat.add_sub_cancel, show 905 - (e + 1) = d by omega, show 1074 = 170 + (e + d) by omega]
  push_cast
  rw [pow_add, pow_add]
  field_simp

/-! ## The window -/
theorem P_val : gate.P.val = 769 := by simp [gate.P]
theorem cells_val : gate.CELLS.val = 32 := by simp [gate.CELLS]
theorem cast_usize (x : U64) (h : x.val < 2 ^ 32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by omega) ?_))
  rcases System.Platform.numBits_eq with h' | h' <;> simp [UScalarTy.numBits, h']
theorem powers_spec : gate.POWERS ⦃ a => a.val[3]!.val = 769 ^ 3 ⦄ := by
  unfold gate.POWERS
  have := P_val
  step*
  simp [Array.make, i2_post, i1_post, this]
theorem range_spec (v : U64) (v' : Fin P4) (h : v.val = v'.val) : gate.range v ⦃ r => r.val = (rangeOf v').val ⦄ := by
  unfold gate.range
  have hp := P_val
  have hc := cells_val
  have hv : v'.val < 769 ^ 4 := v'.2
  step as ⟨i, hi⟩
  step with powers_spec as ⟨a, ha⟩
  step as ⟨i1, h1⟩
  have e1 : i1.val = 769 ^ 3 := by rw [h1, ← ha]; simp_lists
  have e0 : i.val = 32 := by rw [hi]; scalar_tac
  step as ⟨i2, h2⟩
  have e2 : i2.val < 769 := by rw [h2, e1, h]; omega
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  have e4 : i4.val = 32 * (v'.val / 769 ^ 3) / 769 := by rw [h4, h3, h2, e0, e1, hp, h]
  have : i4.val < 32 := by rw [e4]; omega
  show _ = 32 * (v'.val / 769 ^ 3) / 769
  rw [← e4, cast_usize _ (by omega)]
@[step] theorem window_spec (j : Usize) : gate.window j ⦃ b => b = decide (5 ≤ j.val ∧ j.val ≤ 25) ⦄ := by
  unfold gate.window
  step*

/-! ## The test on bounds -/
/-- The word at byte i. -/
def word (x : Slice U8) (i : ℕ) : ℕ := number (((bytes x.val).drop i).take 8)
@[step] theorem bits_spec (x : Slice U8) (i : Usize) (h : i.val + 8 ≤ x.length) : gate.bits x i ⦃ w => w.val = word x i.val ⦄ := by
  unfold gate.bits
  step*
  have : s1.val.length = 8 := by scalar_tac
  rw [u64_from_le, to_slice_mut_back_post, s2_post, Array.from_slice_val _ _ (by simpa using this), s1_post, word,
    ← bytes_drop, ← bytes_take, i_post, List.slice, Nat.add_sub_cancel_left]
theorem steps_spec (w : U64) (h : w.val ≤ 4064112315933342668) :
    gate.steps w ⦃ r => r.val = ⌈2 ^ 170 * binary64 w.val⌉₊ ∧ r.val ≤ 2 ^ 53 ⦄ := by
  have he : w.val / 2 ^ 52 ≤ 902 := by omega
  rw [ceil_steps _ (by omega)]
  unfold gate.steps
  have : gate.STEP.val = 170 := by simp [gate.STEP]
  step as ⟨e, he1, _⟩
  rw [Nat.shiftRight_eq_div_pow] at he1
  have hw : (if e > 0#u64 then do
        let i ← 1#u64 <<< 52#i32
        let i1 ← w % i
        let i2 ← 1#u64 <<< 52#i32
        i1 + i2
      else ok w) ⦃ (r : U64) => r.val = if w.val / 2 ^ 52 = 0 then w.val else 2 ^ 52 + w.val % 2 ^ 52 ⦄ := by
    split
    · step*
      have e : 1 <<< 52 % U64.size = 2 ^ 52 := by simp [U64.size, U64.numBits]
      rw [if_neg (by scalar_tac), r_post, i1_post, i_post, i2_post, e, add_comm]
    · simp only [spec_ok]
      rw [if_pos (by scalar_tac)]
  step with hw as ⟨whole, hwhole⟩
  step as ⟨i, hi⟩
  have hx : (if e > 1#u64 then ok e else ok 1#u64) ⦃ (r : U64) => r.val = max (w.val / 2 ^ 52) 1 ⦄ := by
    split <;> simp only [spec_ok] <;> scalar_tac
  step with hx as ⟨e1, he2⟩
  have : e1.val ≤ i.val := by omega
  step as ⟨shift, hs⟩
  have hs' : shift.val = 905 - max (w.val / 2 ^ 52) 1 := by omega
  have hb : whole.val < 2 ^ 53 := by rw [hwhole]; split <;> omega
  rw [← hwhole, ← hs']
  split
  · have hlt : shift.val ≤ 63 := by scalar_tac
    have hp : 2 ^ shift.val ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) hlt
    have h0 : 0 < 2 ^ shift.val := by positivity
    step as ⟨i1, h1, _⟩
    have e1 : i1.val = 2 ^ shift.val := by
      rw [h1, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega)]
    have : whole.val + i1.val ≤ U64.max := by scalar_tac
    step as ⟨i2, h2⟩
    have : 1 ≤ i2.val := by omega
    step as ⟨i3, h3⟩
    step as ⟨r, hr⟩
    have : r.val = (whole.val + 2 ^ shift.val - 1) / 2 ^ shift.val := by rw [hr, h3, h2, e1, Nat.shiftRight_eq_div_pow]
    refine ⟨this, ?_⟩
    rw [this, Nat.div_le_iff_le_mul_add_pred h0]
    have := Nat.le_mul_of_pos_left (2 ^ 53) h0
    omega
  · have hp : 2 ^ 64 ≤ 2 ^ shift.val := Nat.pow_le_pow_right (by omega) (by scalar_tac)
    split <;> simp only [spec_ok]
    · refine ⟨?_, by decide⟩
      symm
      refine Nat.div_eq_of_lt_le (by scalar_tac) (by scalar_tac)
    · have : whole.val = 0 := by scalar_tac
      refine ⟨?_, by decide⟩
      rw [this, Nat.div_eq_of_lt (by omega)]; rfl

/-- The threshold of bound k. -/
def limit (k : ℕ) : ℕ := if k = 0 then 4137116977477866301 else if k = 2 then 4053239664633446400 else 4064112315933342668
/-- Each bound of the attempt that starts at byte i keeps its threshold. -/
def Under (x : Slice U8) (i : ℕ) : Prop := ∀ k < 14, word x (i + 8 * k) ≤ limit k
theorem bounds_val : gate.BOUNDS.val = 14 := by simp [gate.BOUNDS]
theorem thresholds_val (j : ℕ) (h : j < 3) : gate.THRESHOLDS.val[j]!.val = limit j := by
  unfold gate.THRESHOLDS
  interval_cases j <;> rfl
theorem under_spec (x : Slice U8) (i : Usize) (h : i.val + 112 ≤ x.length) :
    gate.under_thresholds x i ⦃ b => (b ↔ Under x i.val) ⦄ := by
  unfold gate.under_thresholds gate.under_thresholds_loop
  have hb := bounds_val
  have : loop (fun i1 => gate.under_thresholds_loop.body x i i1) 0#usize ⦃ (r : Usize) => r.val ≤ 14 ∧
      (∀ k < r.val, word x (i.val + 8 * k) ≤ limit k) ∧ (r.val < 14 → ¬ word x (i.val + 8 * r.val) ≤ limit r.val) ⦄ := by
    refine loop.spec_decr_nat (fun k : Usize => 14 - k.val)
      (fun r => r.val ≤ 14 ∧ ∀ k < r.val, word x (i.val + 8 * k) ≤ limit k) _ _ _ ?_ (by simp)
    rintro k ⟨h1, h2⟩
    unfold gate.under_thresholds_loop.body
    split
    · step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨w, hw⟩
      have hj : (if k < 3#usize then ok k else ok 1#usize) ⦃ (j : Usize) => j.val < 3 ∧ limit j.val = limit k.val ⦄ := by
        split <;> simp only [spec_ok]
        · exact ⟨by scalar_tac, trivial⟩
        · refine ⟨by scalar_tac, ?_⟩
          have : 3 ≤ k.val := by scalar_tac
          rw [limit, limit, if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by omega), if_neg (by omega)]
      step with hj as ⟨j, hj1, hj2⟩
      step as ⟨t, ht⟩
      have et : t.val = limit k.val := by rw [← hj2, ← thresholds_val _ hj1, ht]; simp_lists
      rw [e2, e1] at hw
      split
      · step as ⟨k', hk'⟩
        refine ⟨by scalar_tac, fun m hm => ?_, by scalar_tac⟩
        rcases (show m < k.val ∨ m = k.val by omega) with hm | rfl
        · exact h2 m hm
        · rw [← hw, ← et]; scalar_tac
      · simp only [spec_ok]
        refine ⟨h1, h2, fun _ => ?_⟩
        rw [← hw, ← et]; scalar_tac
    · simp only [spec_ok]
      exact ⟨h1, h2, by scalar_tac⟩
  step with this as ⟨r, h1, h2, h3⟩
  rw [decide_eq_true_iff]
  constructor
  · intro e k hk
    exact h2 k (by scalar_tac)
  · intro hu
    by_contra e
    have : r.val < 14 := by scalar_tac
    exact h3 this (hu _ this)
/-- The sum of squares on the nonce's bounds. -/
def squares (x : Slice U8) (i : ℕ) : ℕ := ∑ k ∈ Ico 3 14, ⌈2 ^ 170 * binary64 (word x (i + 8 * k))⌉₊ ^ 2
theorem squares_spec (x : Slice U8) (i : Usize) (h : i.val + 112 ≤ x.length) (hu : Under x i.val) :
    gate.squares x i ⦃ r => r.val = squares x i.val ⦄ := by
  unfold gate.squares gate.squares_loop
  have hb := bounds_val
  refine index_loop _ (fun k (s : U128) => 3 ≤ k ∧ s.val ≤ k * 2 ^ 106 ∧
    s.val = ∑ k ∈ Ico 3 k, ⌈2 ^ 170 * binary64 (word x (i.val + 8 * k))⌉₊ ^ 2) _ _ _ _ (by scalar_tac) (by simp) ?_ ?_
  · rintro k it it' s hk en ⟨h0, h1, h2⟩
    unfold gate.squares_loop.body
    simp only [en, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨w, hw⟩
    rw [e2, e1] at hw
    have hl := hu k.val (by omega)
    rw [limit, if_neg (by omega), if_neg (by omega), ← hw] at hl
    step with steps_spec as ⟨t, ht1, ht2⟩
    step as ⟨t', ht'⟩
    have et : t'.val = t.val := by rw [ht']; scalar_tac
    have hsq : t'.val * t'.val ≤ 2 ^ 53 * 2 ^ 53 := by rw [et]; exact Nat.mul_le_mul ht2 ht2
    step as ⟨u, hu'⟩
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, by omega, by omega, ?_⟩
    rw [sum_Ico_succ_top h0, ← h2, hs', hu', et, ht1, hw, sq]
  · rintro it it' s en ⟨_, _, h2⟩
    unfold gate.squares_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h2, hb, squares]⟩
/-- Attempt k passes. -/
def Passes (x : Slice U8) (k : ℕ) : Prop := Under x (112 * k) ∧ squares x (112 * k) ≤ 2 ^ 97
theorem passes_iff (x : Slice U8) : BoundsPass (bytes x.val) ↔ x.length = 784 ∧ ∀ k < 7, Passes x k := by
  unfold BoundsPass Passes Under squares word
  rw [bytes_length]
  refine and_congr Iff.rfl (forall₂_congr fun k _ => ?_)
  have e (i : ℕ) : 8 * (14 * k + i) = 112 * k + 8 * i := by ring
  simp only [e, first, second, third, ← and_assoc]
  refine and_congr ⟨?_, fun hu => ⟨⟨⟨hu 0 (by omega), hu 1 (by omega)⟩, hu 2 (by omega)⟩, fun i hi => ?_⟩⟩ Iff.rfl
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i hi
    unfold limit
    split
    · subst i; exact h0
    · split
      · subst i; exact h2
      · rcases (show i = 1 ∨ 3 ≤ i by omega) with rfl | h
        · exact h1
        · exact h3 i (mem_Ico.2 ⟨h, hi⟩)
  · have := hu i (mem_Ico.1 hi).2
    have := (mem_Ico.1 hi).1
    rwa [limit, if_neg (by omega), if_neg (by omega)] at *
theorem attempts_val : graupel_fhe.generator.ATTEMPTS.val = 7 := by simp [graupel_fhe.generator.ATTEMPTS]
theorem bytes_spec : gate.BYTES ⦃ n => n.val = 112 ⦄ := by
  unfold gate.BYTES
  have := bounds_val
  step*
end Gate
open Gate

@[step] theorem refused_cells_spec (v : U64) (v' : Fin P4) (h : v.val = v'.val) :
    gate.refused_cells v ⦃ r => r.val = List.ofFn fun cell : Fin 32 => !window (128 * cell) (rangeOf v') ⦄ := by
  unfold gate.refused_cells gate.refused_cells_loop
  have hc := cells_val
  step with range_spec as ⟨g, hg⟩
  have hg' : g.val < 32 := by rw [hg]; exact (rangeOf v').2
  refine spec_mono (fill_loop _ (fun j b => b = !window (128 * j) (rangeOf v')) _ _ _ (by scalar_tac) (by scalar_tac) ?_ ?_) ?_
  · rintro k it it' x _ hk en _ _
    unfold gate.refused_cells_loop.body
    simp only [en, bind_tc_ok]
    step as ⟨i, i_post⟩
    step as ⟨i1, i1_post⟩
    step as ⟨i2, i2_post⟩
    step as ⟨b, b_post⟩
    step as ⟨a, a_post⟩
    rw [a_post, b_post, window, i2_post, i1_post, i_post, hc, hg, Nat.mul_div_cancel_left _ (by omega)]
    simp only [decide_not, Bool.decide_eq_true]
  · rintro it it' x en
    unfold gate.refused_cells_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro r ⟨h1, _⟩
    have hl : r.val.length = 32 := r.property
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    rw [List.getElem_ofFn, ← h1 j (by scalar_tac) (by scalar_tac)]
    simp_lists
@[step] theorem bounds_pass_spec (x : Slice U8) : gate.bounds_pass x ⦃ b => (b ↔ BoundsPass (bytes x.val)) ⦄ := by
  rw [passes_iff]
  unfold gate.bounds_pass gate.BOUND_BYTES gate.bounds_pass_loop
  have ha := attempts_val
  simp only [bind_assoc]
  step with bytes_spec as ⟨n, hn⟩
  step as ⟨m, hm⟩
  split
  · simp only [spec_ok]
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro h; scalar_tac
  · have hl : x.length = 784 := by scalar_tac
    have : loop (fun k1 => gate.bounds_pass_loop.body x k1) 0#usize ⦃ (r : Usize) => r.val ≤ 7 ∧
        (∀ k < r.val, Passes x k) ∧ (r.val < 7 → ¬ Passes x r.val) ⦄ := by
      refine loop.spec_decr_nat (fun k : Usize => 7 - k.val) (fun r => r.val ≤ 7 ∧ ∀ k < r.val, Passes x k) _ _ _ ?_ (by simp)
      rintro k ⟨h1, h2⟩
      unfold gate.bounds_pass_loop.body
      split
      · step with bytes_spec as ⟨i, hi⟩
        step as ⟨i1, e1⟩
        rw [hi] at e1
        step with under_spec as ⟨b, hb⟩
        split
        · step with bytes_spec as ⟨i2, hi2⟩
          step as ⟨i3, e3⟩
          rw [hi2] at e3
          have hu : Under x i3.val := by rw [e3, ← e1, ← hb]; assumption
          step with squares_spec as ⟨s, hs⟩
          have : gate.SQUARES.val = 97 := by simp [gate.SQUARES]
          step as ⟨t, ht⟩
          have et : t.val = 2 ^ 97 := by rw [ht, this]; simp [U128.size, U128.numBits]
          split
          · step as ⟨k', hk'⟩
            refine ⟨by scalar_tac, fun m hm => ?_, by scalar_tac⟩
            rcases (show m < k.val ∨ m = k.val by omega) with hm | rfl
            · exact h2 m hm
            · exact ⟨e3 ▸ hu, by rw [← e3, ← hs, ← et]; scalar_tac⟩
          · simp only [spec_ok]
            refine ⟨h1, h2, fun _ hp => ?_⟩
            have := hp.2
            rw [← e3, ← hs, ← et] at this
            scalar_tac
        · simp only [spec_ok]
          refine ⟨h1, h2, fun _ hp => ?_⟩
          have := hp.1
          rw [← e1, ← hb] at this
          contradiction
      · simp only [spec_ok]
        exact ⟨h1, h2, by scalar_tac⟩
    step with this as ⟨r, h1, h2, h3⟩
    rw [decide_eq_true_iff]
    constructor
    · exact fun e => ⟨hl, fun k hk => h2 k (by scalar_tac)⟩
    · intro hu
      by_contra e
      have : r.val < 7 := by scalar_tac
      exact h3 this (hu.2 _ this)
end Refine.Graupel
