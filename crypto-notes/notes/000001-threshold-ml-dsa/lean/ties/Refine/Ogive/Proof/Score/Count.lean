import Refine.Ogive.Proof.Score.Words
import Refine.Rime.Proof.Arith
/-! # The constants of a row, Total and Count -/
noncomputable section
namespace Refine.Ogive.Score
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed part
open Finset (range sum_range_succ)
open Refine.Mldsa (read_spec set_get)
open Refine.Gauss (coeff)
open AllLive.Tie (add64 mul64 exact64 sum_flat wt_le wt_self_nonneg wrap_sub128 wrap_mul128 sum_le)
open AllLive (wt shift Filter)
set_option linter.unusedSectionVars false
variable [X : ogive.Ext]

theorem umul {x y : U128} {a b : ℕ} (hx : x.val = a) (hy : y.val = b) (h : a * b < 2 ^ 128) : x * y ⦃ z => z.val = a * b ⦄ :=
  spec_mono (U128.mul_spec (by rw [hx, hy]; simp [U128.max, U128.numBits]; omega)) fun z e => by rw [e, hx, hy]
theorem udiv {x y : U128} {a b : ℕ} (hx : x.val = a) (hy : y.val = b) (h : 0 < b) : x / y ⦃ z => z.val = a / b ⦄ :=
  spec_mono (U128.div_spec x (by omega)) fun z e => by rw [e, hx, hy]
theorem uadd {x y : U128} {a b : ℕ} (hx : x.val = a) (hy : y.val = b) (h : a + b < 2 ^ 128) : x + y ⦃ z => z.val = a + b ⦄ :=
  spec_mono (U128.add_spec (by rw [hx, hy]; simp [U128.max, U128.numBits]; omega)) fun z e => by rw [e, hx, hy]
theorem more_sizes : ∀ ρ ∈ rows, RL / 2 ^ 2 / 600000000 * (200000 * ρ.level + 3 * (ρ.bnd * ρ.bnd)) < 2 ^ 128 ∧
    ρ.C0 = RL / 2 ^ 2 / 600000000 * (200000 * ρ.level + 3 * (ρ.bnd * ρ.bnd)) / 2 ^ 60 ∧ ρ.K1 = RL / 2 ^ 14 / (96 * ρ.V) ∧
    ρ.M0 = 288 * ρ.V * (ρ.bnd * ρ.bnd) ∧ ρ.K2 = RS / (225000000 * ρ.V) := by decide +kernel
theorem scale_full {x : params.Row} {ρ : Row} (hr : IsRow x ρ) : score.Scale.new x ⦃ s => IsScale s ρ ⦄ := by
  obtain ⟨v1, v2, b1, l1, g1, c1, k1, m1, -⟩ := sizes ρ hr.1
  obtain ⟨t1, t2, t3, t4, t5⟩ := more_sizes ρ hr.1
  have ev : x.v.val = ρ.V := (congrArg Row.V hr.2.2.2).symm
  have eb : x.bnd.val = ρ.bnd := (congrArg Row.bnd hr.2.2.2).symm
  have el : x.level.val = ρ.level := (congrArg Row.level hr.2.2.2).symm
  have eg : x.g.val = ρ.g := (congrArg Row.g hr.2.2.2).symm
  have sq : ρ.bnd * ρ.bnd ≤ 2 ^ 10 * 2 ^ 10 := Nat.mul_le_mul b1.le b1.le
  have rl := rl_lt
  unfold score.Scale.new
  simp only [lift, bind_tc_ok, terms_eq]
  refine spec_bind (U64.mul_spec (by rw [eb]; simp [U64.max, U64.numBits]; omega)) fun i ei => ?_
  rw [eb] at ei
  refine spec_bind (Pₘ := fun a : Array U128 20#usize => ∀ k < 20, (a.val[k]!).val = RL / (k + 1)) ?_ fun a ha => ?_
  · unfold score.Scale.new_loop
    refine spec_mono (fill_loop _ (fun k v => v.val = RL / (k + 1)) _ _ _ (by simp) (by simp) ?_ ?_) fun r h k hk => h.1 k (by simp) hk
    · intro k it it' s _ hk e _ _
      have hk : k.val < 20 := hk
      simp only [score.Scale.new_loop.body, e, bind_tc_ok, lift]
      have ec : (UScalar.cast .U128 k).val = k.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 128; omega)
      refine spec_bind (uadd ec rfl (by show k.val + 1 < _; omega)) fun u eu => spec_bind (udiv rl_val eu (by show 0 < k.val + 1; omega)) fun w ew => ?_
      step as ⟨y, hy⟩
      exact ⟨w, ew, by rw [hy]⟩
    · intro it it' s e
      simp [score.Scale.new_loop.body, e]
  refine spec_bind (shr _ _ 2 rfl (by omega)) fun i1 e1 => spec_bind (udiv (b := 600000000) e1 rfl (by omega)) fun i2 e2 => ?_
  refine spec_bind (umul (a := 200000) rfl ((up _).trans el) (by omega)) fun i4 e4 => ?_
  refine spec_bind (umul (a := 3) rfl ((up _).trans ei) (by omega)) fun i5 e5 => spec_bind (uadd e4 e5 (by omega)) fun i6 e6 => ?_
  rw [rl_val] at e2
  refine spec_bind (umul e2 e6 t1) fun i7 e7 => spec_bind (shr _ _ 60 rfl (by omega)) fun i8 e8 => ?_
  rw [e7, ← t2] at e8
  refine spec_bind (shr _ _ 14 rfl (by omega)) fun i10 e10 => spec_bind (umul (a := 96) rfl ((up _).trans ev) (by omega)) fun i11 e11 => ?_
  refine spec_bind (udiv e10 e11 (by omega)) fun i12 e12 => ?_
  rw [rl_val, ← t3] at e12
  refine spec_bind (umul (a := 288) rfl ((up _).trans ev) (by omega)) fun i14 e14 => ?_
  refine spec_bind (umul e14 ((up _).trans ei) (by rw [← t4]; omega)) fun i15 e15 => ?_
  rw [← t4] at e15
  refine spec_bind (umul (a := 225000000) rfl ((up _).trans ev) (by omega)) fun i17 e17 => ?_
  refine spec_bind (udiv rs_val e17 (by omega)) fun i18 e18 => ?_
  rw [← t5] at e18
  refine spec_bind (Pₘ := fun k : U128 => k.val = ρ.KAP) ?_ fun i20 e20 => ?_
  · have f (b : Bool) : (core.convert.num.FromUsizeBool.from b).val = if b then 1 else 0 := by
      cases b <;> simp [core.convert.num.FromUsizeBool.from]
    refine spec_mono (read_spec _ _ (by rw [f]; split <;> simp)) fun k ek => ?_
    rw [ek, f, Row.KAP, ← eg]
    unfold score.KAP
    by_cases c : x.g = 4#u32
    · rw [if_pos (decide_eq_true c), if_pos (by rw [c]; rfl)]; rfl
    · rw [if_neg (by simpa using c), if_neg (show ¬ x.g.val = 4 from fun h => c (UScalar.eq_of_val_eq h))]; rfl
  step as ⟨i21, e21⟩
  refine spec_bind (Pₘ := fun k : U64 => k.val = 2 ^ 31) (by step*) fun i22 e22 => ?_
  refine spec_bind (Gauss.planes_new_spec (i22, 1#u64) 1#usize (by
    show Gauss.FitsPlanes (i22.val, 1) 1
    rw [e22]; decide +kernel)) fun p hp => (spec_ok _).2 ?_
  change Gauss.IsPlanes p (i22.val, 1) 1 at hp
  rw [e22] at hp
  exact ⟨by rw [signed _ (by omega), e8], by rw [signed _ (by omega), e12], by rw [c64, e15]; omega, e18, e20, by rw [e21, eg], ha, hp⟩
theorem scale_of {x : group.Group} {g : Group} (h : IsGroup x g) : IsScale x.scale g.τ.row := by
  have := scale_full h.terms.row
  rwa [h.tables.2.1, spec_ok] at this

theorem sub_fits {k M : ℕ} (a : k ≤ M) (b : M < 2 ^ 56) : (M + (2 ^ 64 - k % 2 ^ 64)) % 2 ^ 64 = M - k := by omega
theorem total_spec {s : score.Scale} {ρ : Row} (h : IsScale s ρ) (hρ : ρ ∈ rows) (h3 : ρ.n ≠ 0) (p S g : I64) (u : U64)
    (hp : |p.val| ≤ 2 ^ 45) (h0 : 0 ≤ S.val) (hS : 10 ^ 8 * S.val ≤ 288 * (ρ.bnd : ℤ) ^ 2 * (ρ.V - 1183 ^ 2)) (hg : |g.val| < 2 ^ 62) :
    score.total s p S g u ⦃ r => r.val = ρ.total p.val S.val g.val u.val ∧ |r.val| ≤ 2 ^ 80 ⦄ := by
  obtain ⟨v1, v2, b1, l1, g1, c1, k1, m1, m2, -, m3⟩ := sizes ρ hρ
  obtain ⟨m3, m4⟩ := m3 h3
  obtain ⟨n, en⟩ := Int.eq_ofNat_of_zero_le h0
  have room : n * 10 ^ 8 + 288 * ρ.bnd ^ 2 * 1183 ^ 2 ≤ ρ.M0 := by
    unfold Row.M0; rw [en] at hS; zify; linarith
  have es : (IScalar.hcast .U64 S).val = n := by
    have : S.val < 2 ^ 63 := S.hBounds.2
    rw [IScalar.hcast_val_eq, en]; show ((n : ℤ) % 2 ^ 64).toNat = n; omega
  have er : (core.num.U64.wrapping_sub s.m0 (core.num.U64.wrapping_mul (IScalar.hcast .U64 S) 100000000#u64)).val = ρ.M0 - n * 10 ^ 8 := by
    have a : n * 10 ^ 8 ≤ ρ.M0 := le_of_add_le_left room
    rw [wsub64, wmul64, es, h.m0, show (100000000#u64 : U64).val = 10 ^ 8 from rfl]
    exact sub_fits a m1
  have a1 : (ρ.M0 - n * 10 ^ 8) * ρ.K2 ≤ ρ.M0 * ρ.K2 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have a2 : 288 * ρ.bnd ^ 2 * 1183 ^ 2 * ρ.K2 ≤ (ρ.M0 - n * 10 ^ 8) * ρ.K2 := Nat.mul_le_mul_right _ (Nat.le_sub_of_add_le' room)
  have ez : ((ρ.M0 : ℤ) - 10 ^ 8 * S.val) * ρ.K2 - 2 ^ 118 = (((ρ.M0 - n * 10 ^ 8) * ρ.K2 - 2 ^ 118 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (m3.trans a2), Nat.cast_mul, Nat.cast_sub (le_of_add_le_left room), en]; push_cast; ring
  replace a2 := m3.trans a2
  replace a1 := a1.trans_lt m2
  clear room hS m3 m2 m4
  have ep := abs_le.1 hp
  have eg := abs_lt.1 hg
  unfold score.total Row.total
  simp only [lift, bind_tc_ok]
  rw [ez, Int.sqrt, Int.toNat_natCast]
  refine spec_bind (shl _ _ 118 rfl (by omega)) fun i4 e4 => spec_bind (isqrt_spec _) fun w ew => ?_
  have e4 : i4.val = 2 ^ 118 := e4.trans (by decide)
  rw [wsub, wmul, up, er, h.k2, e4] at ew
  generalize (ρ.M0 - n * 10 ^ 8) * ρ.K2 = Z at a1 a2 ew ⊢
  rw [show (Z % 2 ^ 128 + (2 ^ 128 - 2 ^ 118)) % 2 ^ 128 = Z - 2 ^ 118 by omega] at ew
  rw [← ew]
  have bw : w.val < 2 ^ 64 := by rw [ew]; exact Nat.sqrt_lt'.2 (by omega)
  have b7 : |p.val * (ρ.K1 : ℤ)| ≤ 2 ^ 45 * 2 ^ 81 := by
    rw [abs_mul]; exact mul_le_mul hp (by rw [Nat.abs_cast]; exact_mod_cast k1.le) (abs_nonneg _) (by norm_num)
  have b10 : |(w.val : ℤ) * g.val| ≤ 2 ^ 64 * 2 ^ 62 := by
    rw [abs_mul]; exact mul_le_mul (by rw [Nat.abs_cast]; exact_mod_cast bw.le) hg.le (abs_nonneg _) (by norm_num)
  refine spec_bind (sar _ _ 48 rfl (by omega)) fun sh es => spec_bind (sar _ _ 59 rfl (by omega)) fun pad ed => ?_
  rw [wrap_mul128 _ _ (by rw [from64, h.k1]; omega), from64, h.k1] at es
  rw [wrap_mul128 _ _ (by rw [from64, signed _ (by omega)]; omega), from64, signed _ (by omega)] at ed
  refine spec_bind (dither_spec h hρ u) fun d ⟨d1, d2, d3⟩ => (spec_ok _).2 ?_
  rw [abs_le] at b7 b10
  have c1 : (ρ.C0 : ℤ) < 2 ^ 66 := by exact_mod_cast c1
  have c2 : (0 : ℤ) ≤ ρ.C0 := Int.natCast_nonneg _
  have s1 : (core.num.I128.wrapping_add s.c0 sh).val = ρ.C0 + sh.val := by rw [wrap_add128_at _ _ (by rw [h.c0, abs_lt]; omega), h.c0]
  have s2 : (core.num.I128.wrapping_sub (core.num.I128.wrapping_add s.c0 sh) pad).val = ρ.C0 + sh.val - pad.val := by
    rw [wrap_sub128 _ _ (by rw [s1, abs_lt]; omega), s1]
  rw [wrap_add128_at _ _ (by rw [s2, abs_lt]; omega), s2]
  refine ⟨?_, by rw [abs_le]; omega⟩
  rw [es, ed, d1]; rfl

theorem dots_spec (a b : Slice (Array I32 256#usize)) (h : a.val.length ≤ b.val.length) :
    score.dots a b ⦃ s => s.val ≡ ∑ l ∈ range a.val.length, ∑ i ∈ range 256, coeff a.val l i * coeff b.val l i [ZMOD 2 ^ 64] ⦄ := by
  unfold score.dots score.dots_loop0
  refine index_loop _ (fun k (s : I64) => s.val ≡ ∑ l ∈ range k, ∑ i ∈ range 256, coeff a.val l i * coeff b.val l i [ZMOD 2 ^ 64])
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro l it it' s hl e hs
    have hl : l.val < a.val.length := by simpa using hl
    simp only [score.dots_loop0.body, e, bind_tc_ok, score.dots_loop0_loop0]
    refine spec_bind (Pₘ := fun t : I64 => t.val ≡ s.val + ∑ i ∈ range 256, coeff a.val l.val i * coeff b.val l.val i [ZMOD 2 ^ 64]) ?_
      fun t ht => (spec_ok _).2 ⟨_, rfl, by rw [sum_range_succ]; exact ht.trans (hs.add_right _)⟩
    refine index_loop _ (fun k (t : I64) => t.val ≡ s.val + ∑ i ∈ range k, coeff a.val l.val i * coeff b.val l.val i [ZMOD 2 ^ 64])
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' t hi e ht
      have hi : i.val < 256 := hi
      simp only [score.dots_loop0_loop0.body, e, bind_tc_ok, lift]
      refine spec_bind (Rime.Tie.slice_index a l hl) fun u hu => spec_bind (read_spec u i hi) fun x hx => ?_
      refine spec_bind (Rime.Tie.slice_index b l (by omega)) fun v hv => spec_bind (read_spec v i hi) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [sum_range_succ, ← add_assoc]
      refine (add64 _ _).trans (ht.add ((mul64 _ _).trans ?_))
      rw [from32, from32, hx, hy, hu, hv]; rfl
    · intro it it' t e ht
      simp only [score.dots_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ht⟩
  · intro it it' s e hs
    simp only [score.dots_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hs⟩
theorem IsVec.le {b : ℕ} {x : rime.arith.Pair} {y : Pair} (h : IsVec b x y) : (∀ j, |y.1 j| ≤ b) ∧ ∀ j, |y.2 j| ≤ b := by
  obtain ⟨⟨l1, l2⟩, rfl, b1, b2⟩ := h
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have := Rime.Tie.in_iff.1 b1 j.val (by have := j.isLt; omega)
    exact abs_le.2 ⟨this.1, Int.lt_add_one_iff.1 this.2⟩
  · have := Rime.Tie.in_iff.1 b2 j.val (by have := j.isLt; omega)
    exact abs_le.2 ⟨this.1, Int.lt_add_one_iff.1 this.2⟩
theorem wt_spec {a b : rime.arith.Pair} {y v : Pair} {A B : ℕ} (ha : IsVec A a y) (hb : IsVec B b v) (h : A * B ≤ 2 ^ 40) :
    score.wt a b ⦃ s => s.val = wt y v ⦄ := by
  have h : (A : ℤ) * B ≤ 2 ^ 40 := by exact_mod_cast h
  have w := abs_le.1 (wt_le (IsVec.le ha) (IsVec.le hb))
  obtain ⟨⟨l1, l2⟩, rfl, -⟩ := ha
  obtain ⟨⟨l3, l4⟩, rfl, -⟩ := hb
  unfold score.wt
  refine spec_bind (one_spec a) fun s e1 => spec_bind (one_spec b) fun s1 e2 => spec_bind (dots_spec _ _ (by rw [e1, e2]; omega)) fun i hi => ?_
  refine spec_bind (two_spec a) fun s2 e3 => spec_bind (two_spec b) fun s3 e4 => spec_bind (dots_spec _ _ (by rw [e3, e4]; omega)) fun j hj => ?_
  refine spec_bind (IScalar.ShiftLeft_IScalar_spec _ _ (by simp) (by simp)) fun k ⟨hk, _⟩ => (spec_ok _).2 ?_
  rw [e1, e2, l1] at hi
  rw [e3, e4, l2] at hj
  refine exact64 ((add64 _ _).trans ?_) (by omega)
  have ek : k.val ≡ j.val * 32 [ZMOD 2 ^ 64] := by
    rw [hk, show (5#i32 : I32).toNat = 5 from rfl, Int.shiftLeft_eq]; exact Int.bmod_emod
  rw [← sum_flat 5 fun l i => coeff a.one.val l i * coeff b.one.val l i] at hi
  rw [← sum_flat 6 fun l i => coeff a.two.val l i * coeff b.two.val l i] at hj
  unfold wt
  rw [mul_comm 32]
  exact hi.add (ek.trans (hj.mul_right _))
theorem count_full {s : score.Scale} {ρ : Row} (h : IsScale s ρ) (hρ : ρ ∈ rows) (h3 : ρ.n ≠ 0) {y w : rime.arith.Pair} {Y S : Pair}
    {c : Rime.Challenge} {n : Array I64 3#usize} {e : Noise} (hy : IsVec (2 ^ 21) y Y) (hw : IsVec (49 * 512) w (shift c S))
    (hS : ρ.Passes S) (hf : Filter c) (h1 : ∀ k, |c k| ≤ 1) (h49 : Rime.Tie.terms c ≤ 49) (hn : IsNoise n e) :
    score.count s y w n ⦃ r => r.val = ρ.count Y c S e ∧ |r.val| ≤ 2 ^ 20 ⦄ := by
  obtain ⟨v1, -, -, -, g4, -, -, -, -, -, m⟩ := sizes ρ hρ
  have room := short hS hf h1 h49
  have small : wt (shift c S) (shift c S) ≤ 2 ^ 29 := by
    have m := (m h3).2
    unfold Row.M0 at m
    zify at m
    nlinarith [sq_nonneg (ρ.bnd : ℤ)]
  have near := wt_short (y := Y) (by simpa using IsVec.le hy) small
  obtain ⟨n1, n2, n3, n4, n5⟩ := hn
  unfold score.count Row.count
  refine spec_bind (wt_spec hy hw (by norm_num)) fun i ei => spec_bind (wt_spec hw hw (by norm_num)) fun i1 e1 => ?_
  refine spec_bind (read_spec _ _ (by simp)) fun i2 e2 => spec_bind (read_spec _ _ (by simp)) fun i3 e3 => ?_
  simp only [lift, bind_tc_ok]
  have e2 : i2.val = e.g2 := by rw [e2]; exact n2
  refine spec_bind (total_spec h hρ h3 i i1 i2 _ (by rw [ei]; exact near) (by rw [e1]; exact wt_self_nonneg _) (by rw [e1]; exact room)
    (by rw [e2]; exact n5)) fun x ⟨x1, x2⟩ => spec_bind (read_spec _ _ (by simp)) fun i5 e5 => ?_
  have e5 : i5.val = e.g1 := by rw [e5]; exact n1
  have e3 : (IScalar.hcast .U64 i3).val = e.k := by rw [e3]; exact n3
  rw [ei, e1, e2, e3] at x1
  refine spec_bind (IScalar.ShiftRight_spec _ _ (by rw [h.shift]; show _ < 128; omega)) fun i8 ⟨e8, _⟩ => (spec_ok _).2 ?_
  rw [abs_le] at x2; rw [abs_lt] at n4
  rw [wrap_sub128 _ _ (by rw [from64, e5, abs_lt]; omega), from64, e5, h.shift, shr_eq] at e8
  have b8 : -2 ^ 20 ≤ i8.val ∧ i8.val ≤ 2 ^ 20 := by
    rw [e8]
    have : ρ.g = 0 ∨ ρ.g = 1 ∨ ρ.g = 2 ∨ ρ.g = 3 ∨ ρ.g = 4 := by omega
    rcases this with k | k | k | k | k <;> rw [k] <;> norm_num <;> omega
  have ec : (IScalar.cast .I64 i8).val = i8.val := by
    rw [IScalar.cast_val_eq]
    exact Int.bmod_eq_of_le (by show -(((2 ^ 64 : ℕ) : ℤ) / 2) ≤ _; omega) (by show _ < (((2 ^ 64 : ℕ) : ℤ) + 1) / 2; omega)
  rw [ec, ← x1]
  exact ⟨e8, abs_le.2 b8⟩
end Refine.Ogive.Score
