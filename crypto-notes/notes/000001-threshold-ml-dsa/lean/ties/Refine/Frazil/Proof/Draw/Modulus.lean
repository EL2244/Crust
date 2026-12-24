import Refine.Frazil.Proof.Draw.Base
import Refine.SeedEngine.Proof.Roots.Base
/-! # Moduli and scaled pieces -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)
open Rust.Scalar

theorem size64 : UScalar.size .U64 = 2 ^ 64 := by rw [size_eq]; rfl
theorem size128 : UScalar.size .U128 = 2 ^ 128 := by rw [size_eq]; rfl
theorem wadd64 (a b : U64) (h : a.val + b.val < 2 ^ 64) : (core.num.U64.wrapping_add a b).val = a.val + b.val := by
  rw [core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, size64, Nat.mod_eq_of_lt h]
theorem wmul64 (a b : U64) (h : a.val * b.val < 2 ^ 64) : (core.num.U64.wrapping_mul a b).val = a.val * b.val := by
  rw [core.num.U64.wrapping_mul, UScalar.wrapping_mul_val_eq, size64, Nat.mod_eq_of_lt h]
theorem wadd128 (a b : U128) (h : a.val + b.val < 2 ^ 128) : (core.num.U128.wrapping_add a b).val = a.val + b.val := by
  rw [core.num.U128.wrapping_add, UScalar.wrapping_add_val_eq, size128, Nat.mod_eq_of_lt h]
theorem wmul128 (a b : U128) (h : a.val * b.val < 2 ^ 128) : (core.num.U128.wrapping_mul a b).val = a.val * b.val := by
  rw [core.num.U128.wrapping_mul, UScalar.wrapping_mul_val_eq, size128, Nat.mod_eq_of_lt h]

theorem log_range {m : ℕ} (h1 : 2 ^ 26 ≤ m) (h2 : m < 2 ^ 49) :
    26 ≤ Nat.log 2 m ∧ Nat.log 2 m < 49 ∧ 2 ^ Nat.log 2 m ≤ m ∧ m < 2 ^ (Nat.log 2 m + 1) :=
  ⟨(Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 h1, (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).2 h2,
    Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) m⟩
theorem over_le {m s : ℕ} (h : 2 ^ s ≤ m) : 2 ^ (63 + s) / m ≤ 2 ^ 63 := by
  rw [pow_add]
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm m]; exact Nat.mul_le_mul_left _ h)

theorem new_spec (W : Words64) (m : U64) (h1 : 2 ^ 26 ≤ m.val) (h2 : m.val < 2 ^ 49) : draw.Modulus.new m ⦃ x => IsModulus x m.val ⦄ := by
  unfold draw.Modulus.new
  obtain ⟨l1, l2, l3, l4⟩ := log_range h1 h2
  step as ⟨i, hi⟩
  have ei : i.val = m.val := by
    rw [hi, UScalar.cast_val_eq]
    refine Nat.mod_eq_of_lt ?_
    simp only [UScalarTy.numBits, show System.Platform.numBits = 64 from W]
    omega
  step as ⟨s, hs⟩
  have es : s.val = Nat.log 2 m.val := by rw [hs, ei, Nat.log2_eq_log_two]
  step as ⟨i1, e1⟩
  have em : core.num.U64.MAX.val = 2 ^ 64 - 1 := by simp [U64.rMax]
  have := Nat.div_mul_le_self core.num.U64.MAX.val m.val
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4, _⟩
  have e4' : i4.val = 2 ^ (63 + Nat.log 2 m.val) := by
    rw [e4, e3, es, Nat.shiftLeft_eq]
    show 1 * _ % _ = _
    rw [Nat.one_mul]
    refine Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (show _ < 128 by omega)) ?_)
    simp [U128.size, U128.numBits]
  step as ⟨i5, e5⟩
  have e5' : i5.val = m.val := by rw [e5, U64.cast_U128_val_eq]
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  have := over_le l3
  refine ⟨⟨h1, h2⟩, rfl, by rw [e2, e1]; rfl, es, ?_⟩
  rw [e7, UScalar.cast_val_eq, e6, e4', e5']
  exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)

theorem lt_next (y : ℕ) {d : ℕ} (h : 0 < d) : y < (y / d + 1) * d := by
  rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ y h
/-- The guess of the quotient is short by two at most. -/
theorem guess_near {y m s : ℕ} (h1 : 2 ^ s ≤ m) (hs : 26 ≤ s) (hy : y < 2 ^ 78) :
    y / 2 ^ s < 2 ^ 52 ∧ y / 2 ^ s * (2 ^ (63 + s) / m) / 2 ^ 63 * m ≤ y ∧ y < (y / 2 ^ s * (2 ^ (63 + s) / m) / 2 ^ 63 + 3) * m := by
  have hS : 0 < 2 ^ s := by positivity
  have hm : 0 < m := by omega
  have big : 2 ^ 26 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have hA : y / 2 ^ s < 2 ^ 52 := (Nat.div_lt_iff_lt_mul hS).2 (by nlinarith)
  rw [pow_add]
  have a1 := Nat.div_mul_le_self y (2 ^ s)
  have a2 := lt_next y hS
  have b1 := Nat.div_mul_le_self (2 ^ 63 * 2 ^ s) m
  have b2 := lt_next (2 ^ 63 * 2 ^ s) hm
  generalize y / 2 ^ s = A at *
  generalize 2 ^ 63 * 2 ^ s / m = B at *
  have c1 := Nat.div_mul_le_self (A * B) (2 ^ 63)
  have c2 := lt_next (A * B) (show 0 < 2 ^ 63 by norm_num)
  generalize A * B / 2 ^ 63 = g at *
  generalize 2 ^ s = S at *
  refine ⟨hA, ?_, ?_⟩
  · refine Nat.le_of_mul_le_mul_left (c := 2 ^ 63) ?_ (by norm_num)
    calc 2 ^ 63 * (g * m) = g * 2 ^ 63 * m := by ring
      _ ≤ A * B * m := Nat.mul_le_mul_right _ c1
      _ = A * (B * m) := by ring
      _ ≤ A * (2 ^ 63 * S) := Nat.mul_le_mul_left _ b1
      _ = 2 ^ 63 * (A * S) := by ring
      _ ≤ 2 ^ 63 * y := Nat.mul_le_mul_left _ a1
  · refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ 63) ?_
    have d1 : A * (2 ^ 63 * S) ≤ A * ((B + 1) * m) := Nat.mul_le_mul_left _ b2.le
    have d2 : A * B * m ≤ (g + 1) * 2 ^ 63 * m := Nat.mul_le_mul_right _ c2.le
    have d3 : A * m ≤ 2 ^ 63 * m := Nat.mul_le_mul_right _ (by omega)
    have d4 : 2 ^ 63 * S ≤ 2 ^ 63 * m := Nat.mul_le_mul_left _ h1
    have d5 : 2 ^ 63 * y < 2 ^ 63 * ((A + 1) * S) := Nat.mul_lt_mul_of_pos_left a2 (by norm_num)
    calc 2 ^ 63 * y < 2 ^ 63 * ((A + 1) * S) := d5
      _ = A * (2 ^ 63 * S) + 2 ^ 63 * S := by ring
      _ ≤ A * ((B + 1) * m) + 2 ^ 63 * m := Nat.add_le_add d1 d4
      _ = A * B * m + A * m + 2 ^ 63 * m := by ring
      _ ≤ (g + 1) * 2 ^ 63 * m + 2 ^ 63 * m + 2 ^ 63 * m := by omega
      _ = 2 ^ 63 * ((g + 3) * m) := by ring

theorem divide_loop_spec (M g r : U64) (y : ℕ) (hm : 0 < M.val ∧ M.val < 2 ^ 49) (hg : g.val < 2 ^ 60) (e : g.val * M.val + r.val = y)
    (hr : r.val < 3 * M.val) : draw.Modulus.divide_loop ⟨0#usize, 2#usize⟩ M g r ⦃ a b => a.val = y / M.val ∧ b.val = y % M.val ⦄ := by
  unfold draw.Modulus.divide_loop
  refine index_loop _ (fun k (s : U64 × U64) => s.1.val * M.val + s.2.val = y ∧ s.2.val < (3 - k) * M.val ∧ s.1.val ≤ g.val + k) _ _ _ _
    (by simp) ⟨e, by simpa using hr, by simp⟩ ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi nx ⟨p1, p2, p3⟩
    have hi : i.val < 2 := hi
    dsimp only at p1 p2 p3
    have hb : b.val < 3 * M.val := lt_of_lt_of_le p2 (Nat.mul_le_mul_right _ (by omega))
    simp only [draw.Modulus.divide_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨u, hu⟩
    have eu : u.val = if b.val < M.val then 1 else 0 := by
      rw [hu]; exact top_of_sub (k := 63) rfl (by omega) (by omega)
    have mk := (mask_of_pred eu (o := 1#u64) rfl).and_right M
    have ex : (1#u64 ^^^ u).val = if b.val < M.val then 0 else 1 := by
      rw [UScalar.val_xor, eu]; split <;> rfl
    refine ⟨_, rfl, ?_⟩
    dsimp only
    rw [wadd64 _ _ (by rw [ex]; split <;> omega), ex]
    simp only [core.num.U64.wrapping_sub]
    rw [UScalar.wrapping_sub_val_eq, size64, mk]
    have e3 : (3 - i.val) * M.val = (3 - (i.val + 1)) * M.val + M.val := by
      rw [show 3 - i.val = 3 - (i.val + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have e4 : M.val ≤ (3 - (i.val + 1)) * M.val := Nat.le_mul_of_pos_left _ (by omega)
    by_cases c : b.val < M.val
    · simp only [c, if_true, not_true, if_false]
      rw [show b.val + (2 ^ 64 - 0) = b.val + 2 ^ 64 by rfl, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact ⟨by simpa using p1, by omega, by omega⟩
    · simp only [c, if_false, not_false_iff, if_true]
      rw [show b.val + (2 ^ 64 - M.val) = (b.val - M.val) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact ⟨by rw [Nat.add_mul]; omega, by omega, by omega⟩
  · rintro it it' ⟨a, b⟩ nx ⟨p1, p2, -⟩
    simp only [draw.Modulus.divide_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have p2 : b.val < M.val := by simpa using p2
    dsimp only at p1
    show a.val = y / M.val ∧ b.val = y % M.val
    rw [← p1, Nat.add_comm, Nat.add_mul_div_right _ _ hm.1, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt p2, Nat.mod_eq_of_lt p2]
    simp

theorem divide_spec {x : draw.Modulus} {m : ℕ} (h : IsModulus x m) (y : U128) (hy : y.val < 2 ^ 78) :
    draw.Modulus.divide x y ⦃ a b => a.val = y.val / m ∧ b.val = y.val % m ⦄ := by
  unfold draw.Modulus.divide
  obtain ⟨l1, l2, l3, l4⟩ := log_range h.range.1 h.range.2
  obtain ⟨g1, g2, g3⟩ := guess_near l3 l1 hy
  have ov := over_le l3
  have hs := h.shift
  have hr := h.range
  step as ⟨i, hi⟩
  rw [Nat.shiftRight_eq_div_pow, hs] at hi
  simp only [lift, bind_tc_ok]
  have e1 : (UScalar.cast .U64 i).val = y.val / 2 ^ Nat.log 2 m := by
    rw [UScalar.cast_val_eq, hi]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
  have pr : y.val / 2 ^ Nat.log 2 m * (2 ^ (63 + Nat.log 2 m) / m) < 2 ^ 52 * (2 ^ 63 + 1) := Nat.mul_lt_mul'' g1 (by omega)
  step as ⟨i5, h5⟩
  rw [Nat.shiftRight_eq_div_pow, wmul128 _ _ (by rw [U64.cast_U128_val_eq, U64.cast_U128_val_eq, e1, h.inverse]; omega),
    U64.cast_U128_val_eq, U64.cast_U128_val_eq, e1, h.inverse] at h5
  have h5 : i5.val = y.val / 2 ^ Nat.log 2 m * (2 ^ (63 + Nat.log 2 m) / m) / 2 ^ 63 := h5
  rw [← h5] at g2 g3
  have small : i5.val < 2 ^ 60 := by omega
  have eg : (UScalar.cast .U64 i5).val = i5.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
  rw [Nat.add_mul] at g3
  rw [← h.value]
  refine divide_loop_spec _ _ _ _ (by rw [h.value]; omega) (by omega) ?_ ?_
  all_goals
    simp only [core.num.U64.wrapping_mul, UScalar.wrapping_mul_val_eq, core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, size64, eg,
      h.value]
    rw [UScalar.cast_val_eq]
    show _
    simp only [UScalarTy.numBits]
    generalize i5.val * m = Z at *
    omega

theorem mod_step (a b m : ℕ) : (b + a % m * 2 ^ 28) % m = (b + a * 2 ^ 28) % m :=
  ((Nat.mod_modEq a m).mul_right _).add_left _
theorem reduce_spec {x : draw.Modulus} {m : ℕ} (h : IsModulus x m) (y : U128) (hy : y.val < 2 ^ 121) :
    draw.Modulus.reduce x y ⦃ r => r.val = y.val % m ⦄ := by
  unfold draw.Modulus.reduce
  have hr := h.range
  have sz : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
  step as ⟨i, hi⟩
  rw [Nat.shiftRight_eq_div_pow] at hi
  refine spec_bind (divide_spec h i (by omega)) ?_
  rintro ⟨_, b⟩ ⟨-, hb⟩
  have lb : b.val < m := hb ▸ Nat.mod_lt _ (by omega)
  simp only [lift, bind_tc_ok, Std.uncurry_apply_pair]
  step as ⟨i2, h2, _⟩
  rw [U64.cast_U128_val_eq, Nat.shiftLeft_eq, sz, Nat.mod_eq_of_lt (by omega)] at h2
  step as ⟨i3, h3⟩
  rw [Nat.shiftRight_eq_div_pow] at h3
  have a4 : (i3 &&& 268435455#u128).val = i3.val % 2 ^ 28 := and_low rfl
  have o5 : (i2 ||| (i3 &&& 268435455#u128)).val = i3.val % 2 ^ 28 + b.val * 2 ^ 28 := by
    rw [UScalar.val_or, Nat.or_comm, ← UScalar.val_or, or_high (k := 28) (by omega) h2, a4]
  refine spec_bind (divide_spec h _ (by omega)) ?_
  rintro ⟨_, c⟩ ⟨-, hc⟩
  have lc : c.val < m := hc ▸ Nat.mod_lt _ (by omega)
  simp only [bind_tc_ok, Std.uncurry_apply_pair]
  step as ⟨i7, h7, _⟩
  rw [U64.cast_U128_val_eq, Nat.shiftLeft_eq, sz, Nat.mod_eq_of_lt (by omega)] at h7
  have a8 : (y &&& 268435455#u128).val = y.val % 2 ^ 28 := and_low rfl
  have o9 : (i7 ||| (y &&& 268435455#u128)).val = y.val % 2 ^ 28 + c.val * 2 ^ 28 := by
    rw [UScalar.val_or, Nat.or_comm, ← UScalar.val_or, or_high (k := 28) (by omega) h7, a8]
  refine spec_bind (divide_spec h _ (by omega)) ?_
  rintro ⟨_, d⟩ ⟨-, hd⟩
  simp only [Std.uncurry_apply_pair, spec_ok]
  rw [o5, hb, mod_step, show i3.val % 2 ^ 28 + i.val * 2 ^ 28 = i3.val by omega] at hc
  rw [hd, o9, hc, mod_step]
  congr 1; omega

theorem add_spec {x : draw.Modulus} {m : ℕ} (h : IsModulus x m) (a b : U64) (ha : a.val < m) (hb : b.val < m) :
    draw.Modulus.add x a b ⦃ r => r.val = (a.val + b.val) % m ⦄ := by
  unfold draw.Modulus.add
  have hr := h.range
  have hv := h.value
  simp only [lift, bind_tc_ok]
  have e := wadd64 a b (by omega)
  step as ⟨u, hu⟩
  have eu : u.val = if a.val + b.val < m then 1 else 0 := by
    rw [hu, ← e, ← hv]; exact top_of_sub (k := 63) rfl (by omega) (by omega)
  step as ⟨n, hn⟩
  have mk : Mask n (a.val + b.val < m) := Mask.of_val (by rw [hn, eu]; split <;> rfl)
  generalize core.num.U64.wrapping_add a b = z at *
  rw [core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, mk.and_right, core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, e, size64, hv]
  split
  · rw [Nat.mod_eq_of_lt (show a.val + b.val < m from ‹_›)]; omega
  · rw [Nat.mod_eq_sub_mod (show a.val + b.val ≥ m by omega), Nat.mod_eq_of_lt (show a.val + b.val - m < m by omega)]; omega

theorem scaled_spec {x : draw.Modulus} {m : ℕ} (h : IsModulus x m) (a b : U64) (hb : 0 < b.val) :
    draw.Modulus.scaled x a b ⦃ r => r.val = (2 * m * a.val + b.val) / (2 * b.val) % m ⦄ := by
  unfold draw.Modulus.scaled
  have hr := h.range
  have la : a.val < 2 ^ 64 := a.hBounds
  have lb : b.val < 2 ^ 64 := b.hBounds
  have mx : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]
  have pr : 2 * m * a.val < 2 ^ 50 * 2 ^ 64 := Nat.mul_lt_mul'' (by omega) la
  have c1 : (UScalar.cast .U128 x.m).val = m := by rw [U64.cast_U128_val_eq, h.value]
  have c2 : (UScalar.cast .U128 a).val = a.val := U64.cast_U128_val_eq _
  have c3 : (UScalar.cast .U128 b).val = b.val := U64.cast_U128_val_eq _
  simp only [lift, bind_tc_ok]
  step as ⟨i1, e1⟩
  have : i1.val * (UScalar.cast .U128 a).val ≤ U128.max := by rw [e1, c1, c2]; omega
  step as ⟨i3, e3⟩
  rw [e1, c1, c2] at e3
  step as ⟨i5, e5⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨i10, e10⟩
  rw [UScalar.cast_val_eq, e10, e8, e7, e5, e3, c1, c3]
  exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by omega)) (by show _ < 2 ^ 64; omega))

theorem scale_spec {x : draw.Modulus} {m : ℕ} (h : IsModulus x m) (M a c : U64) (hM : M.val ≤ 2 ^ 28) :
    draw.scale x M a c true ⦃ v s => v.val = a.val % m ∧ s.val = scaled M.val ((((a.val % m : ℕ) : ZMod m), ((c.val % m : ℕ) : ZMod m))) ∧
      s.val ≤ M.val ⦄ := by
  unfold draw.scale
  have hr := h.range
  have la : a.val < 2 ^ 64 := a.hBounds
  have lc : c.val < 2 ^ 64 := c.hBounds
  simp only [lift, bind_tc_ok]
  refine spec_bind (divide_spec h _ (by rw [U64.cast_U128_val_eq]; omega)) ?_
  rintro ⟨_, v⟩ ⟨-, hv⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (divide_spec h _ (by rw [U64.cast_U128_val_eq]; omega)) ?_
  rintro ⟨_, w⟩ ⟨-, hw⟩
  rw [U64.cast_U128_val_eq] at hv hw
  have lv : v.val < m := hv ▸ Nat.mod_lt _ (by omega)
  have lw : w.val < m := hw ▸ Nat.mod_lt _ (by omega)
  have pr : v.val * M.val ≤ 2 ^ 49 * 2 ^ 28 := Nat.mul_le_mul (by omega) hM
  have e : (core.num.U128.wrapping_add (core.num.U128.wrapping_mul (UScalar.cast .U128 v) (UScalar.cast .U128 M)) (UScalar.cast .U128 w)).val =
      v.val * M.val + w.val := by
    have m1 := wmul128 (UScalar.cast .U128 v) (UScalar.cast .U128 M) (by rw [U64.cast_U128_val_eq, U64.cast_U128_val_eq]; omega)
    rw [U64.cast_U128_val_eq, U64.cast_U128_val_eq] at m1
    rw [wadd128 _ _ (by rw [m1, U64.cast_U128_val_eq]; omega), m1, U64.cast_U128_val_eq]
  simp only [Std.uncurry_apply_pair, if_true, bind_tc_ok]
  refine spec_bind (divide_spec h _ (by omega)) ?_
  rintro ⟨s, _⟩ ⟨hs, -⟩
  simp only [Std.uncurry_apply_pair, spec_ok]
  refine ⟨hv, ?_, ?_⟩
  · show s.val = _
    rw [hs, e, scaled, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_mod, ← hv, ← hw, Nat.mul_comm]
  · show s.val ≤ _
    rw [hs, e]
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
    have : v.val * M.val ≤ m * M.val := Nat.mul_le_mul_right _ lv.le
    rw [Nat.succ_mul, Nat.mul_comm M.val]; omega

theorem moduli_holds : Moduli := fun W => ⟨new_spec W, fun _ _ h => ⟨fun y => ⟨divide_spec h y, fun c => reduce_spec h y (by omega)⟩,
  fun a b => ⟨add_spec h a b, scaled_spec h a b⟩⟩⟩
theorem scalings_holds : Scalings := by
  refine ⟨fun v => ?_, fun e => ?_, fun _ => rfl, fun m a b h => ?_⟩
  · show (2 * P * v.val + 2 ^ 17) / (2 * 2 ^ 17) = (P * v.val + 2 ^ 16) / 2 ^ 17
    rw [Nat.mul_assoc]; generalize P * v.val = z; omega
  · show (2 * P * e.val + 2 ^ 22) / (2 * 2 ^ 22) = (P * e.val + 2 ^ 21) / 2 ^ 22
    rw [Nat.mul_assoc]; generalize P * e.val = z; omega
  · rw [near, ZMod.val_natCast, Nat.mod_eq_of_lt h]

end Refine.Frazil.Draw
