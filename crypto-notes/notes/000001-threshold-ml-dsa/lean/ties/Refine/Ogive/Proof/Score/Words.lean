import Refine.Ogive.Proof.Score.Math
import Refine.Ogive.Proof.Bytes.Std
import Refine.AllLive.Proof.Piece
import Refine.Gauss.Proof.Words
/-! # The products, the root and the series of the score -/
noncomputable section
namespace Refine.Ogive.Score
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed part
open Refine.Mldsa (read_spec set_get)
set_option linter.unusedSectionVars false
variable [X : ogive.Ext]

theorem lt128 (x : U128) : x.val < 2 ^ 128 := x.hBounds
theorem lt64 (x : U64) : x.val < 2 ^ 64 := x.hBounds
theorem c64 (x : U128) : (UScalar.cast .U64 x).val = x.val % 2 ^ 64 := by rw [UScalar.cast_val_eq]; rfl
theorem up (x : U64) : (core.convert.num.FromU128U64.from x).val = x.val := core.convert.num.FromU128U64.from_val_eq x
theorem wadd (x y : U128) : (core.num.U128.wrapping_add x y).val = (x.val + y.val) % 2 ^ 128 := by
  rw [core.num.U128.wrapping_add_val_eq, size_eq]; rfl
theorem wsub (x y : U128) : (core.num.U128.wrapping_sub x y).val = (x.val + (2 ^ 128 - y.val)) % 2 ^ 128 := by
  rw [core.num.U128.wrapping_sub_val_eq, size_eq]; rfl
theorem wmul (x y : U128) : (core.num.U128.wrapping_mul x y).val = x.val * y.val % 2 ^ 128 := by
  rw [core.num.U128.wrapping_mul_val_eq, size_eq]; rfl
theorem wsub64 (x y : U64) : (core.num.U64.wrapping_sub x y).val = (x.val + (2 ^ 64 - y.val)) % 2 ^ 64 := by
  rw [core.num.U64.wrapping_sub_val_eq, size_eq]; rfl
theorem wmul64 (x y : U64) : (core.num.U64.wrapping_mul x y).val = x.val * y.val % 2 ^ 64 := by
  rw [core.num.U64.wrapping_mul_val_eq, size_eq]; rfl
theorem low (x : U128) : (x &&& 18446744073709551615#u128).val = x.val % 2 ^ 64 := and_low (k := 64) rfl
theorem shr (x : U128) (k : I32) (n : ℕ) (hk : k.val = n) (hn : n < 128) : x >>> k ⦃ z => z.val = x.val / 2 ^ n ⦄ :=
  spec_mono (U128.ShiftRight_IScalar_spec x k (by omega) (by omega)) fun z h => by
    rw [h.1, Nat.shiftRight_eq_div_pow, show IScalar.toNat k = n by simp [IScalar.toNat, hk]]
theorem shl (x : U128) (k : I32) (n : ℕ) (hk : k.val = n) (hn : n < 128) : x <<< k ⦃ z => z.val = x.val * 2 ^ n % 2 ^ 128 ⦄ :=
  spec_mono (U128.ShiftLeft_IScalar_spec x k (by omega) (by omega)) fun z h => by
    rw [h.1, Nat.shiftLeft_eq, show IScalar.toNat k = n by simp [IScalar.toNat, hk]]; simp [U128.size, U128.numBits]
theorem mul_lt {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a * b ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
  Nat.mul_le_mul (by omega) (by omega)
theorem from64 (x : I64) : (core.convert.num.FromI128I64.from x).val = x.val := by
  show (BitVec.signExtend 128 x.bv).toInt = x.bv.toInt
  exact BitVec.toInt_signExtend_of_le (by decide)
theorem from32 (x : I32) : (core.convert.num.FromI64I32.from x).val = x.val := by
  show (BitVec.signExtend 64 x.bv).toInt = x.bv.toInt
  exact BitVec.toInt_signExtend_of_le (by decide)
theorem wrap_add128_at (x y : I128) (h : |x.val + y.val| < 2 ^ 127) : (core.num.I128.wrapping_add x y).val = x.val + y.val := by
  simp only [core.num.I128.wrapping_add, IScalar.wrapping_add_val_eq, IScalarTy.numBits]
  rw [abs_lt] at h
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem signed (x : U128) (h : x.val < 2 ^ 127) : (UScalar.hcast .I128 x).val = x.val := by
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by show -(((2 ^ 128 : ℕ) : ℤ) / 2) ≤ _; omega) (by show _ < (((2 ^ 128 : ℕ) : ℤ) + 1) / 2; omega)
theorem sar (x : I128) (k : I32) (n : ℕ) (hk : k.val = n) (hn : n < 128) : x >>> k ⦃ y => y.val = x.val / 2 ^ n ⦄ :=
  spec_mono (IScalar.ShiftRight_IScalar_spec _ _ (by omega) (by show _ < ((128 : ℕ) : ℤ); omega)) fun y ⟨hy, _⟩ => by
    rw [hy, show IScalar.toNat k = n by simp [IScalar.toNat, hk], shr_eq]

theorem mul_spec (a b : U128) (h : mul a.val b.val < 2 ^ 128) : score.mul a b ⦃ r => r.val = mul a.val b.val ⦄ := by
  unfold score.mul
  have ha := lt128 a; have hb := lt128 b
  simp only [lift, bind_tc_ok]
  refine spec_bind (shr _ _ 64 rfl (by omega)) fun a1 e1 => ?_
  refine spec_bind (shr _ _ 64 rfl (by omega)) fun b1 e2 => ?_
  refine spec_bind (shl _ _ 1 rfl (by omega)) fun i1 e3 => ?_
  refine spec_bind (shr _ _ 63 rfl (by omega)) fun i3 e4 => ?_
  refine spec_bind (shr _ _ 63 rfl (by omega)) fun i6 e5 => ?_
  rw [wmul] at e3 e4 e5
  rw [low] at e4 e5
  have l01 := mul_lt (a := a.val % 2 ^ 64) (b := b1.val) (by omega) (by omega)
  have l10 := mul_lt (a := a1.val) (b := b.val % 2 ^ 64) (by omega) (by omega)
  have l11 := mul_lt (a := a1.val) (b := b1.val) (by omega) (by omega)
  unfold mul at h ⊢
  simp only [Nat.shiftRight_eq_div_pow, ← e1, ← e2, Nat.mul_assoc] at h ⊢
  simp only [spec_ok, wadd, e3, e4, e5]
  omega

theorem next_i32 (it : core.ops.range.Range I32) : core.iter.range.IteratorRange.next core.iter.range.StepI32 it
    ⦃ (o : Option I32) (it' : core.ops.range.Range I32) => (if it.start.val < it.end.val then
      o = some it.start ∧ it'.start.val = it.start.val + 1 else o = none ∧ it'.start = it.start) ∧ it'.end = it.end ⦄ := by
  have e1 : core.iter.range.StepI32.partialOrdInst.lt it.start it.end = ok (decide (it.start.val < it.end.val)) := rfl
  have e2 : core.iter.range.StepI32.cloneInst.clone it.start = ok it.start := rfl
  unfold core.iter.range.IteratorRange.next
  rw [e1, e2]
  by_cases h : it.start.val < it.end.val
  · have h1 : it.start.val + 1 ≤ IScalar.max .I32 := by scalar_tac
    simp only [h, decide_true, if_true, bind_tc_ok]
    have key : core.iter.range.IScalarStep.forward_checked it.start 1#usize ⦃ o => ∃ n, o = some n ∧ n.val = it.start.val + 1 ⦄ := by
      unfold core.iter.range.IScalarStep.forward_checked
      rw [dif_pos (by simpa using h1)]
      exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    refine spec_bind key ?_
    rintro _ ⟨n, rfl, hn⟩
    simp [hn]
  · simp [h]
/-- The borrow of a difference, read from the top bit. -/
theorem borrow (a b : U128) : (~~~a &&& b ||| ~~~(a ^^^ b) &&& core.num.U128.wrapping_sub a b).val / 2 ^ 127 =
    if a.val < b.val then 1 else 0 := by
  have ha := lt128 a; have hb := lt128 b
  have hd := wsub a b
  generalize core.num.U128.wrapping_sub a b = d at *
  have top (x : U128) : x.bv.msb = decide (2 ^ 127 ≤ x.val) := BitVec.msb_eq_decide _
  have h := top (~~~a &&& b ||| ~~~(a ^^^ b) &&& d)
  have hl : (~~~a &&& b ||| ~~~(a ^^^ b) &&& d).val < 2 ^ 128 := UScalar.hBounds _
  have h' : (~~~a &&& b ||| ~~~(a ^^^ b) &&& d).bv.msb = (!a.bv.msb && b.bv.msb || !(a.bv.msb ^^ b.bv.msb) && d.bv.msb) := by
    show (~~~a.bv &&& b.bv ||| ~~~(a.bv ^^^ b.bv) &&& d.bv).msb = _
    simp [BitVec.msb_or, BitVec.msb_and, BitVec.msb_not, BitVec.msb_xor]
  rw [h', top a, top b, top d] at h
  generalize (~~~a &&& b ||| ~~~(a ^^^ b) &&& d).val = v at *
  by_cases c1 : 2 ^ 127 ≤ a.val <;> by_cases c2 : 2 ^ 127 ≤ b.val <;> by_cases c3 : 2 ^ 127 ≤ d.val <;>
    by_cases c4 : 2 ^ 127 ≤ v <;> simp only [c1, c2, c3, c4, decide_true, decide_false] at h <;>
    first | (exfalso; revert h; decide) | (split <;> omega)
theorem isqrt_spec (x : U128) : score.isqrt x ⦃ r => r.val = Nat.sqrt x.val ⦄ := by
  unfold score.isqrt score.isqrt_loop
  have hX := lt128 x
  refine loop.spec_decr_nat (fun s : core.ops.range.Range I32 × U128 × U128 => (64 - s.1.start.val).toNat)
    (fun s => s.1.end = 64#i32 ∧ ∃ n : ℕ, n ≤ 64 ∧ s.1.start.val = 64 - n ∧ Root x.val n s.2.1.val s.2.2.val) _ _ _ ?_
    ⟨rfl, 64, le_rfl, rfl, 0, by simp, by simp, by simpa using hX⟩
  rintro ⟨it, y, r⟩ ⟨h1, n, hn, h2, h3⟩
  dsimp only at h1 h2 h3
  show score.isqrt_loop.body it y r ⦃ _ ⦄
  unfold score.isqrt_loop.body
  refine spec_bind (next_i32 it) ?_
  rintro ⟨o, it'⟩ ⟨e1, e2⟩
  dsimp only at e1 e2 ⊢
  rw [h1] at e1 e2
  split at e1
  · next c =>
    obtain ⟨rfl, e1⟩ := e1
    have c : it.start.val < 64 := c
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have fit := h3.fits hX (by omega)
    have st := h3.step
    simp only [lift, bind_tc_ok, core.hint.black_box]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    refine spec_bind (shl _ _ (2 * m) (by rw [hi1, hi, h2]; push_cast; omega) (by omega)) fun bit hb => ?_
    have eb : bit.val = 4 ^ m := by
      rw [hb, pow_mul, show (1#u128 : U128).val = 1 from rfl, one_mul, show 2 ^ 2 = 4 from rfl]
      exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) fit)
    have et : (core.num.U128.wrapping_add r bit).val = r.val + 4 ^ m := by rw [wadd, eb]; omega
    generalize core.num.U128.wrapping_add r bit = t at *
    refine spec_bind (shr _ _ 127 rfl (by omega)) fun i8 h8 => ?_
    rw [borrow, et] at h8
    refine spec_bind (shl _ _ 64 rfl (by omega)) fun i11 h11 => ?_
    have mk : Mask (i11 ||| core.convert.num.FromU128U64.from (core.num.U64.wrapping_sub (UScalar.cast .U64 i8) 1#u64))
        (¬ y.val < r.val + 4 ^ m) := by
      refine Mask.of_val ?_
      rw [UScalar.val_or, h11, up, wsub64, c64, h8]
      by_cases k : y.val < r.val + 4 ^ m
      · rw [if_pos k, if_neg (not_not.2 k)]; decide
      · rw [if_neg k, if_pos k]; decide
    refine spec_bind (shr _ _ 1 rfl (by omega)) fun i14 h14 => (spec_ok _).2 ⟨e2, ⟨m, by omega, by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
    dsimp only
    have := lt128 y
    rw [wsub, wadd, mk.and_right, mk.and_right, et, eb, h14]
    generalize 4 ^ m = B at *
    convert st using 1 <;> split_ifs <;> omega
  · next c =>
    obtain ⟨rfl, -⟩ := e1
    have c : ¬ it.start.val < 64 := c
    obtain rfl : n = 0 := by omega
    exact (spec_ok _).2 h3.done

/-- The constants of a row. -/
structure IsScale (s : score.Scale) (ρ : Row) : Prop where
  (c0 : s.c0.val = ρ.C0) (k1 : s.k1.val = ρ.K1) (m0 : s.m0.val = ρ.M0) (k2 : s.k2.val = ρ.K2) (kap : s.kap.val = ρ.KAP)
  (shift : s.shift.val = 65 - ρ.g) (series : ∀ k < 20, (s.series.val[k]!).val = RL / (k + 1))
  (planes : Gauss.IsPlanes s.planes (2 ^ 31, 1) 1)
theorem terms_eq : score.TERMS = 20#usize := by unfold score.TERMS; rfl
theorem rl_val : score.RL.val = RL := by unfold score.RL; rfl
theorem rs_val : score.RS.val = RS := by unfold score.RS; rfl
theorem rl_lt : RL < 2 ^ 128 := by decide
theorem dither_spec {s : score.Scale} {ρ : Row} (h : IsScale s ρ) (hρ : ρ ∈ rows) (u : U64) : score.dither s u ⦃ r =>
    r.val = (mul (series (mul (2 ^ 63 * u.val) ρ.KAP) 19) (mul (2 ^ 63 * u.val) ρ.KAP) >>> 62 : ℕ) ∧ 0 ≤ r.val ∧ r.val < 2 ^ 66 ⦄ := by
  have hk := (sizes ρ hρ).2.2.2.2.2.2.2.2.2.1
  have hu := lt64 u
  have rl := rl_lt
  unfold score.dither
  simp only [lift, bind_tc_ok, terms_eq]
  refine spec_bind (shl _ _ 63 rfl (by omega)) fun i1 e1 => ?_
  have e1 : i1.val = 2 ^ 63 * u.val := by rw [e1, up]; omega
  have bz := mul_le_right (a := 2 ^ 63 * u.val) (b := ρ.KAP) (by omega)
  refine spec_bind (mul_spec _ _ (by rw [e1, h.kap]; omega)) fun z ez => ?_
  rw [e1, h.kap] at ez
  rw [← ez] at bz ⊢
  step as ⟨i2, e2⟩
  refine spec_bind (read_spec _ _ (by simp; omega)) fun p ep => ?_
  have up (j : ℕ) (hj : j ≤ 19) : series z.val j < 2 ^ 128 := ((series_le _ hj).trans (Nat.div_le_self _ _)).trans_lt rl
  refine spec_bind (Pₘ := fun p1 : U128 => p1.val = series z.val 19) ?_ fun p1 e3 => ?_
  · unfold score.dither_loop
    refine index_loop _ (fun k (p : U128) => 1 ≤ k ∧ p.val = series z.val (k - 1)) _ _ _ _ (by simp)
      ⟨le_rfl, by rw [ep, h.series _ (by omega), e2, series, show (1#usize : Usize).val - 1 = 0 from rfl, List.range'_zero, List.foldr_nil]⟩ ?_ ?_
    · rintro i it it' p hi e ⟨h1, h2⟩
      have hi : i.val < 20 := hi
      simp only [score.dither_loop.body, e, bind_tc_ok, lift, terms_eq]
      step as ⟨a, ea⟩
      step as ⟨b, eb⟩
      refine spec_bind (read_spec _ _ (by simp; omega)) fun v ev => ?_
      have l1 := mul_le_left (a := p.val) (b := z.val) (by omega)
      have l2 := series_le z.val (j := i.val - 1) (by omega)
      have l3 : RL / (20 - (i.val - 1)) ≤ RL / (19 - (i.val - 1)) := Nat.div_le_div_left (by omega) (by omega)
      have l4 : RL / (19 - (i.val - 1)) ≤ RL := Nat.div_le_self _ _
      refine spec_bind (mul_spec _ _ (by have := lt128 p; omega)) fun w ew => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      have ev : v.val = RL / (19 - (i.val - 1)) := by rw [ev, h.series _ (by omega), show b.val + 1 = 19 - (i.val - 1) by omega]
      rw [wsub, show i.val + 1 - 1 = i.val - 1 + 1 by omega, series_succ _ (by omega), ← h2, ← ew, ← ev]
      rw [← h2] at l2; rw [← ev] at l3 l4; rw [← ew] at l1
      generalize RL / (20 - (i.val - 1)) = q at *
      omega
    · rintro it it' p e ⟨-, h2⟩
      simp only [score.dither_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h2⟩
  have l1 := mul_le_left (a := p1.val) (b := z.val) (by omega)
  have := lt128 p1
  refine spec_bind (mul_spec _ _ (by omega)) fun i3 e4 => spec_bind (shr _ _ 62 rfl (by omega)) fun i4 e5 => (spec_ok _).2 ?_
  rw [signed _ (by omega), Nat.shiftRight_eq_div_pow, ← e3, ← e4, ← e5]
  omega
end Refine.Ogive.Score
