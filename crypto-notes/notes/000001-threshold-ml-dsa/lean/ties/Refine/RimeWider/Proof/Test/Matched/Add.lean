import Refine.RimeWider.Proof.Test.Matched.Corr
/-! # keycheck.rs: one polynomial's correlations -/
noncomputable section
namespace Refine.RimeWider.Matched
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open AllLive (coef)
open Finset (range sum_range_succ sum_congr Ico)
open Refine.Mldsa (read_spec set_get)

open AllLive.Tie (or_nonneg)

theorem range_spec : keycheck.RANGE ⦃ r => r.val = 2 ^ 30 ⦄ := by
  unfold keycheck.RANGE
  exact spec_mono (IScalar.ShiftLeft_IScalar_spec _ _ (by simp) (by simp)) fun r ⟨h, _⟩ => h.trans (by decide)
/-- The loop that clamps each value to -2^30..2^30. -/
theorem clamp_loop_spec (x : Array I64 256#usize) (hx : ∀ j < 256, |(x.val[j]!).val| ≤ 2 ^ 62) (c : Array I64 256#usize) :
    keycheck.add_correlation_loop0 ⟨0#usize, 256#usize⟩ x c ⦃ r => ∀ j < 256, (r.val[j]!).val = clampV (x.val[j]!).val ⦄ := by
  unfold keycheck.add_correlation_loop0
  refine spec_mono (fill_loop _ (fun j (v : I64) => v.val = clampV (x.val[j]!).val) _ _ c (by simp) (by simp) ?_ ?_)
    fun r h j hj => h.1 j (by simp) (by simpa using hj)
  · intro i it it' y _ hi e _ _
    have hi' : i.val < 256 := by simpa using hi
    unfold keycheck.add_correlation_loop0.body
    simp only [e, bind_tc_ok]
    have hb := abs_le.1 (hx i.val hi')
    refine spec_bind (read_spec x i (by simpa using hi')) fun v hv => ?_
    rw [← hv] at hb
    refine spec_bind range_spec fun t ht => ?_
    step as ⟨lo, hlo⟩
    refine spec_bind range_spec fun hi1 hhi => ?_
    step as ⟨i1, hi1'⟩
    step as ⟨i2, hi2⟩
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (IScalar.ShiftRight_IScalar_spec i2 63#i32 (by simp) (by simp)) fun i3 ⟨h3, _⟩ => ?_
    have h3 : i3.val = if i2.val < 0 then -1 else 0 := h3.trans (Scalar.shr_sign i2 (k := 63) rfl)
    have h4 := not_sign h3
    have h5 := (Scalar.sign_and h4 i1).2
    have e5 : (i1 &&& ~~~i3).val = if v.val < 2 ^ 30 then 0 else v.val - 2 ^ 30 := by
      rw [h5, hi1', hhi]; rw [hi2, hhi] at *; split_ifs <;> omega
    have mn : I64.min = -2 ^ 63 := by simp [I64.min, I64.numBits]
    have mx : I64.max = 2 ^ 63 - 1 := by simp [I64.max, I64.numBits]
    refine spec_bind (I64.sub_spec (x := v) (y := i1 &&& ~~~i3) (by rw [e5, mn]; split_ifs <;> omega)
      (by rw [e5, mx]; split_ifs <;> omega)) fun up hup => ?_
    have eu : up.val = min v.val (2 ^ 30) := by rw [hup, e5]; split_ifs <;> omega
    have elo : lo.val = -2 ^ 30 := by rw [hlo, ht]
    refine spec_bind (I64.sub_spec (x := lo) (y := up) (by rw [elo, eu, mn]; omega) (by rw [elo, eu, mx]; omega)) fun i6 hi6 => ?_
    refine spec_bind (I64.sub_spec (x := lo) (y := up) (by rw [elo, eu, mn]; omega) (by rw [elo, eu, mx]; omega)) fun i7 hi7 => ?_
    refine spec_bind (IScalar.ShiftRight_IScalar_spec i7 63#i32 (by simp) (by simp)) fun i8 ⟨h8, _⟩ => ?_
    have h8 : i8.val = if i7.val < 0 then -1 else 0 := h8.trans (Scalar.shr_sign i7 (k := 63) rfl)
    have h9 := not_sign h8
    have h10 := (Scalar.sign_and h9 i6).2
    have e10 : (i6 &&& ~~~i8).val = if lo.val < up.val then 0 else lo.val - up.val := by
      rw [h10, hi6]; rw [hi7] at *; split_ifs <;> omega
    refine spec_bind (I64.add_spec (x := up) (y := i6 &&& ~~~i8) (by rw [e10, mn]; split_ifs <;> omega)
      (by rw [e10, mx]; split_ifs <;> omega)) fun i11 hi11 => ?_
    refine spec_bind (Array.update_spec y i i11 (by simpa using hi')) fun o ho => (spec_ok _).2 ⟨i11, ?_, by rw [ho]⟩
    rw [hi11, e10, eu, elo, ← hv, clampV]
    split_ifs <;> omega
  · intro it it' y e
    unfold keycheck.add_correlation_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl

/-! ## Products split in two halves -/
def cv (c : Array I64 256#usize) (j : ℕ) : ℤ := (c.val[j]!).val
theorem from64 (x : I64) : (core.convert.num.FromI128I64.from x).val = x.val := by
  show (BitVec.signExtend 128 x.bv).toInt = x.bv.toInt
  exact BitVec.toInt_signExtend_of_le (by decide)
theorem wrap_add128 (x y : I128) (h : |x.val + y.val| < 2 ^ 127) : (core.num.I128.wrapping_add x y).val = x.val + y.val := by
  simp only [core.num.I128.wrapping_add, IScalar.wrapping_add_val_eq, IScalarTy.numBits]
  rw [abs_lt] at h
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem shl15 (x : I128) (h : |x.val| ≤ 2 ^ 50) : x <<< 15#i32 ⦃ y => y.val = x.val * 2 ^ 15 ⦄ := by
  refine spec_mono (IScalar.ShiftLeft_IScalar_spec _ _ (by simp) (by simp)) fun y ⟨hy, _⟩ => ?_
  rw [hy, show (15#i32 : I32).toNat = 15 from rfl, Int.shiftLeft_eq]
  rw [abs_le] at h
  simp only [IScalarTy.numBits]
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem shr15 (x : I64) : x >>> 15#i32 ⦃ y => y.val = x.val / 2 ^ 15 ⦄ :=
  spec_mono (IScalar.ShiftRight_IScalar_spec _ _ (by simp) (by simp)) fun y ⟨hy, _⟩ => by
    rw [hy, show (15#i32 : I32).toNat = 15 from rfl, Int.shiftRight_eq_div_pow]; norm_cast
theorem low15 : (32767#i64 : I64).val = 2 ^ 15 - 1 := rfl
/-- The two halves of one product, added to the sum s. -/
theorem halves (s : I128) (a b i3 i6 : ℤ) (s1 : I128) (hs : |s.val| ≤ 2 ^ 70) (ha : |a| ≤ 2 ^ 30) (hb : |b| ≤ 2 ^ 30)
    (h3 : i3 = b / 2 ^ 15) (h6 : i6 = a * i3 * 2 ^ 15) (hs1 : s1.val = s.val + i6) :
    |s.val + i6| < 2 ^ 127 ∧ |s1.val + a * (b % 2 ^ 15)| < 2 ^ 127 ∧ s1.val + a * (b % 2 ^ 15) = s.val + a * b := by
  have b3 : |i3| ≤ 2 ^ 15 := by
    rw [h3]; rw [abs_le] at hb ⊢; constructor
    · exact (Int.le_ediv_iff_mul_le (by norm_num)).2 (by omega)
    · exact Int.ediv_le_of_le_mul (by norm_num) (by omega)
  have p1 : |a * i3| ≤ 2 ^ 45 := by rw [abs_mul]; exact (mul_le_mul ha b3 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have r15 : 0 ≤ b % 2 ^ 15 ∧ b % 2 ^ 15 < 2 ^ 15 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have p2 : |a * (b % 2 ^ 15)| ≤ 2 ^ 45 := by
    rw [abs_mul]
    exact (mul_le_mul ha (show |b % 2 ^ 15| ≤ 2 ^ 15 by rw [abs_of_nonneg r15.1]; exact r15.2.le) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [hs1, h6]
  rw [abs_le] at p1 p2 hs
  refine ⟨by rw [abs_lt]; constructor <;> nlinarith, by rw [abs_lt]; constructor <;> nlinarith, ?_⟩
  rw [h3, add_assoc, split_mul]
theorem mul_small (a b : I64) (h : |a.val * b.val| ≤ 2 ^ 45) : (core.num.I64.wrapping_mul a b).val = a.val * b.val :=
  AllLive.Tie.wrap_mul64 a b (by omega)

/-- The sum s plus the product a b, which the code takes in two halves of b. -/
theorem both_val (s : I128) (hs : |s.val| ≤ 2 ^ 70) (i1 i2 i8 i9 i3 : I64) (i6 : I128) (a1 : |i1.val| ≤ 2 ^ 30)
    (a2 : |i2.val| ≤ 2 ^ 30) (ea : i8.val = i1.val) (eb : i9.val = i2.val) (h3 : i3.val = i2.val / 2 ^ 15)
    (h6 : i6.val = i1.val * i3.val * 2 ^ 15) :
    (core.num.I128.wrapping_add (core.num.I128.wrapping_add s i6)
      (core.convert.num.FromI128I64.from (core.num.I64.wrapping_mul i8 (i9 &&& 32767#i64)))).val = s.val + i1.val * i2.val := by
  have b3 : |i3.val| ≤ 2 ^ 15 := by
    rw [h3]; rw [abs_le] at a2 ⊢; constructor
    · exact (Int.le_ediv_iff_mul_le (by norm_num)).2 (by omega)
    · exact Int.ediv_le_of_le_mul (by norm_num) (by omega)
  have p1 : |i1.val * i3.val| ≤ 2 ^ 45 := by rw [abs_mul]; exact (mul_le_mul a1 b3 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have q1 : |s.val + i6.val| < 2 ^ 127 := by
    rw [h6]; rw [abs_le] at p1 hs; rw [abs_lt]; constructor <;> nlinarith
  have w1 := wrap_add128 s i6 q1
  obtain ⟨-, q2, q3⟩ := halves s i1.val i2.val i3.val i6.val (core.num.I128.wrapping_add s i6) hs a1 a2 h3 h6 w1
  have m15 := i64_and_low i9 32767#i64 (k := 15) (by norm_num) low15
  have r15 : 0 ≤ i2.val % 2 ^ 15 ∧ i2.val % 2 ^ 15 < 2 ^ 15 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have p2 : |i8.val * (i9 &&& 32767#i64).val| ≤ 2 ^ 45 := by
    rw [m15, eb, ea, abs_mul]
    exact (mul_le_mul a1 (show |i2.val % 2 ^ 15| ≤ 2 ^ 15 by rw [abs_of_nonneg r15.1]; exact r15.2.le) (abs_nonneg _)
      (by norm_num)).trans (by norm_num)
  have e11 := mul_small i8 _ p2
  rw [wrap_add128 _ _ (by rw [from64, e11, m15, ea, eb]; exact q2), from64, e11, m15, ea, eb, q3]
theorem i6_spec (i1 i3 : I64) (a1 : |i1.val| ≤ 2 ^ 30) (b3 : |i3.val| ≤ 2 ^ 15) :
    core.convert.num.FromI128I64.from (core.num.I64.wrapping_mul i1 i3) <<< 15#i32 ⦃ y => y.val = i1.val * i3.val * 2 ^ 15 ⦄ := by
  have p1 : |i1.val * i3.val| ≤ 2 ^ 45 := by rw [abs_mul]; exact (mul_le_mul a1 b3 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  refine spec_mono (shl15 _ (by rw [from64, mul_small i1 i3 p1]; omega)) fun y hy => ?_
  rw [hy, from64, mul_small i1 i3 p1]
theorem shr15_le (x : I64) (h : |x.val| ≤ 2 ^ 30) : |x.val / 2 ^ 15| ≤ 2 ^ 15 := by
  rw [abs_le] at h ⊢; constructor
  · exact (Int.le_ediv_iff_mul_le (by norm_num)).2 (by omega)
  · exact Int.ediv_le_of_le_mul (by norm_num) (by omega)

/-- The sum of c(j + d) c(j) below 256 - d. -/
theorem up_spec (c : Array I64 256#usize) (hc : ∀ j < 256, |cv c j| ≤ 2 ^ 30) (d e : Usize) (hd : d.val < 256) (he : e.val = 256 - d.val) :
    keycheck.add_correlation_loop1_loop0 ⟨0#usize, e⟩ c d 0#i128
      ⦃ r => r.val = ∑ j ∈ range (256 - d.val), cv c (j + d.val) * cv c j ⦄ := by
  unfold keycheck.add_correlation_loop1_loop0
  refine index_loop _ (fun k (s : I128) => s.val = ∑ j ∈ range k, cv c (j + d.val) * cv c j ∧ |s.val| ≤ k * 2 ^ 60) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro j it it' s hj en ⟨h1, h2⟩
    have hj' : j.val < 256 - d.val := by omega
    unfold keycheck.add_correlation_loop1_loop0.body
    simp only [en, bind_tc_ok, Std.lift]
    step as ⟨i, hi⟩
    refine spec_bind (read_spec c i (by simp; omega)) fun i1 hi1 => spec_bind (read_spec c j (by simp; omega)) fun i2 hi2 => ?_
    have a1 : |i1.val| ≤ 2 ^ 30 := by rw [hi1]; exact hc _ (by omega)
    have a2 : |i2.val| ≤ 2 ^ 30 := by rw [hi2]; exact hc _ (by omega)
    refine spec_bind (shr15 i2) fun i3 h3 => ?_
    refine spec_bind (i6_spec i1 i3 a1 (h3 ▸ shr15_le i2 a2)) fun i6 h6 => ?_
    step as ⟨i7, hi7⟩
    refine spec_bind (read_spec c i7 (by simp; omega)) fun i8 hi8 => spec_bind (read_spec c j (by simp; omega)) fun i9 hi9 => ?_
    have hs : |s.val| ≤ 2 ^ 70 := by
      have : (j.val : ℤ) ≤ 256 := by omega
      exact h2.trans (by nlinarith)
    have ev := both_val s hs i1 i2 i8 i9 i3 i6 a1 a2 (by rw [hi8, hi1, hi7, hi]) (by rw [hi9, hi2]) h3 h6
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [ev, h1, sum_range_succ, hi1, hi2, hi]; rfl
    · rw [ev]
      have : |i1.val * i2.val| ≤ 2 ^ 60 := by rw [abs_mul]; exact (mul_le_mul a1 a2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
      push_cast; exact (abs_add_le _ _).trans (by linarith)
  · rintro it it' s en ⟨h1, -⟩
    unfold keycheck.add_correlation_loop1_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, he]⟩

/-- The sum of c(j + d - 256) c(j) from 256 - d on. -/
theorem down_spec (c : Array I64 256#usize) (hc : ∀ j < 256, |cv c j| ≤ 2 ^ 30) (d e : Usize) (hd : d.val < 256) (he : e.val = 256 - d.val) :
    keycheck.add_correlation_loop1_loop1 ⟨e, 256#usize⟩ c d 0#i128
      ⦃ r => r.val = ∑ j ∈ Ico (256 - d.val) 256, cv c (j + d.val - 256) * cv c j ⦄ := by
  unfold keycheck.add_correlation_loop1_loop1
  refine index_loop _ (fun k (s : I128) => 256 - d.val ≤ k ∧ s.val = ∑ j ∈ Ico (256 - d.val) k, cv c (j + d.val - 256) * cv c j ∧
    |s.val| ≤ (k - (256 - d.val) : ℕ) * 2 ^ 60) _ _ _ _ (by simp; omega) (by simp [he]) ?_ ?_
  · rintro j it it' s hj en ⟨h0, h1, h2⟩
    have hj' : j.val < 256 := by simpa using hj
    unfold keycheck.add_correlation_loop1_loop1.body
    simp only [en, bind_tc_ok, Std.lift]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1'⟩
    refine spec_bind (read_spec c i1 (by simp; omega)) fun i2 hi2 => spec_bind (read_spec c j (by simp; omega)) fun i3 hi3 => ?_
    have a1 : |i2.val| ≤ 2 ^ 30 := by rw [hi2]; exact hc _ (by omega)
    have a2 : |i3.val| ≤ 2 ^ 30 := by rw [hi3]; exact hc _ (by omega)
    refine spec_bind (shr15 i3) fun i4 h4 => ?_
    refine spec_bind (i6_spec i2 i4 a1 (h4 ▸ shr15_le i3 a2)) fun i7 h7 => ?_
    step as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    refine spec_bind (read_spec c i9 (by simp; omega)) fun i10 hi10 => spec_bind (read_spec c j (by simp; omega)) fun i11 hi11 => ?_
    have hs : |s.val| ≤ 2 ^ 70 := by
      have : ((j.val - (256 - d.val) : ℕ) : ℤ) ≤ 256 := by omega
      exact h2.trans (by nlinarith)
    have ev := both_val s hs i2 i3 i10 i11 i4 i7 a1 a2 (by rw [hi10, hi2, hi9, hi1', hi8, hi]) (by rw [hi11, hi3]) h4 h7
    refine (spec_ok _).2 ⟨_, rfl, by omega, ?_, ?_⟩
    · rw [ev, h1, Finset.sum_Ico_succ_top h0, hi2, hi3, hi1', hi]; rfl
    · rw [ev]
      have : |i2.val * i3.val| ≤ 2 ^ 60 := by rw [abs_mul]; exact (mul_le_mul a1 a2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
      rw [show j.val + 1 - (256 - d.val) = (j.val - (256 - d.val)) + 1 by omega]
      push_cast; exact (abs_add_le _ _).trans (by linarith)
  · rintro it it' s en ⟨-, h1, -⟩
    unfold keycheck.add_correlation_loop1_loop1.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1]; rfl⟩

/-- The values of an array of 256 words as a polynomial. -/
def poly (x : Array I64 256#usize) : Fin 256 → ℤ := fun k => (x.val[k.val]!).val
theorem wrap_sub128' (x y : I128) (h : |x.val - y.val| < 2 ^ 127) : (core.num.I128.wrapping_sub x y).val = x.val - y.val :=
  AllLive.Tie.wrap_sub128 x y h
theorem wrap_mul128' (x y : I128) (h : |x.val * y.val| < 2 ^ 127) : (core.num.I128.wrapping_mul x y).val = x.val * y.val :=
  AllLive.Tie.wrap_mul128 x y h
/-- The loop over d that adds w times coefficient d of c c* to a. -/
theorem corr_loop_spec (weight : I128) (hw : |weight.val| ≤ 32) (c : Array I64 256#usize) (f : Fin 256 → ℤ)
    (hc : ∀ j < 256, cv c j = clampV (ext f j)) (a : Array I128 128#usize) (ha : ∀ d < 128, |(a.val[d]!).val| ≤ 2 ^ 100) :
    keycheck.add_correlation_loop1 ⟨0#usize, 128#usize⟩ weight a c ⦃ r => ∀ d (hd : d < 128),
      (r.val[d]!).val = (a.val[d]!).val + weight.val * AllLive.Tie.corr (clipf f) ⟨d, by omega⟩ ⦄ := by
  have hc' : ∀ j < 256, |cv c j| ≤ 2 ^ 30 := fun j hj => by rw [hc j hj]; exact clampV_le _
  have ec : ∀ j < 256, cv c j = ext (clipf f) j := fun j hj => by rw [hc j hj]; simp [ext, hj, clipf]
  unfold keycheck.add_correlation_loop1
  refine spec_mono (fill_loop _ (fun d (v : I128) => ∀ (hd : d < 128),
    v.val = (a.val[d]!).val + weight.val * AllLive.Tie.corr (clipf f) ⟨d, by omega⟩) _ _ a (by simp) (by simp) ?_ ?_)
    fun r h d hd => h.1 d (by simp) (by simpa using hd) hd
  · intro d it it' y _ hd en _ h2
    have hd' : d.val < 128 := by simpa using hd
    unfold keycheck.add_correlation_loop1.body
    simp only [en, bind_tc_ok, Std.lift]
    step as ⟨e, he⟩
    refine spec_bind (up_spec c hc' d e (by omega) (by simpa using he)) fun up hup => ?_
    step as ⟨e1, he1⟩
    refine spec_bind (down_spec c hc' d e1 (by omega) (by simpa using he1)) fun down hdown => ?_
    refine spec_bind (read_spec y d (by simpa using hd')) fun ad had => ?_
    have hyd : ad = a.val[d.val]! := by rw [had, h2 d.val (Or.inr le_rfl)]
    have split := corr_split (clipf f) d.val (by omega)
    have eud : up.val - down.val = AllLive.Tie.corr (clipf f) ⟨d.val, by omega⟩ := by
      rw [split, hup, hdown]
      have s1 : ∑ j ∈ range (256 - d.val), cv c (j + d.val) * cv c j =
          ∑ j ∈ range (256 - d.val), ext (clipf f) (j + d.val) * ext (clipf f) j := sum_congr rfl fun j hj => by
        have := Finset.mem_range.1 hj; rw [ec _ (by omega), ec _ (by omega)]
      have s2 : ∑ j ∈ Ico (256 - d.val) 256, cv c (j + d.val - 256) * cv c j =
          ∑ j ∈ Ico (256 - d.val) 256, ext (clipf f) (j + d.val - 256) * ext (clipf f) j := sum_congr rfl fun j hj => by
        have := Finset.mem_Ico.1 hj; rw [ec _ (by omega), ec _ (by omega)]
      rw [s1, s2]
    have cb := corr_clip_le f ⟨d.val, by omega⟩
    have e3 := wrap_sub128' up down (by rw [eud]; exact cb.trans_lt (by norm_num))
    have p4 : |weight.val * (core.num.I128.wrapping_sub up down).val| ≤ 32 * 2 ^ 68 := by
      rw [e3, eud, abs_mul]; exact mul_le_mul hw cb (abs_nonneg _) (by norm_num)
    have e4 := wrap_mul128' weight (core.num.I128.wrapping_sub up down) (p4.trans_lt (by norm_num))
    have ba := ha d.val hd'
    rw [← hyd] at ba
    have e5 := wrap_add128 ad (core.num.I128.wrapping_mul weight (core.num.I128.wrapping_sub up down))
      (by rw [e4]; rw [abs_le] at ba p4; rw [abs_lt]; omega)
    refine spec_bind (Array.update_spec y d _ (by simpa using hd')) fun o ho =>
      (spec_ok _).2 ⟨core.num.I128.wrapping_add ad (core.num.I128.wrapping_mul weight (core.num.I128.wrapping_sub up down)),
        fun _ => ?_, by rw [ho]⟩
    rw [e5, e4, e3, eud, hyd]
  · intro it it' y en
    unfold keycheck.add_correlation_loop1.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 rfl

/-- add_correlation adds w times coefficient d of x x* to a[d], with x clamped to -2^30..2^30. -/
theorem add_correlation_spec (weight : I128) (hw : |weight.val| ≤ 32) (x : Array I64 256#usize)
    (hx : ∀ j < 256, |(x.val[j]!).val| ≤ 2 ^ 62) (a : Array I128 128#usize) (ha : ∀ d < 128, |(a.val[d]!).val| ≤ 2 ^ 100) :
    keycheck.add_correlation weight x a ⦃ r => ∀ d (hd : d < 128),
      (r.val[d]!).val = (a.val[d]!).val + weight.val * AllLive.Tie.corr (clipf (poly x)) ⟨d, by omega⟩ ⦄ := by
  unfold keycheck.add_correlation
  refine spec_bind (clamp_loop_spec x hx _) fun c hc => corr_loop_spec weight hw c (poly x) (fun j hj => ?_) a ha
  rw [cv, hc j hj]; simp [ext, hj, poly]
end Refine.RimeWider.Matched


