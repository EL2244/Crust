import Refine.Pingo.Proof.Squares.Three
/-! # Squares -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow
open _root_.Pingo _root_.Pingo.Squares Rust.Scalar
open Sq

theorem four_list (n : ℤ) : List.ofFn (Squares.four n) = evenRoot n :: List.ofFn (Squares.scan (n - evenRoot n ^ 2) 34 98) :=
  List.ofFn_cons (n := 3) _ _
theorem four_spec (hw : Words64) (n : U64) : squares.four n ⦃ r => ints r.val = List.ofFn (Squares.four n.val) ⦄ := by
  unfold squares.four
  simp only [lift, bind_tc_ok]
  refine spec_bind (Glaze.isqrt_spec _) fun q hq => ?_
  have bn : n.val < 2 ^ 64 := n.hBounds
  have hq : q.val = Nat.sqrt n.val := by simpa using hq
  have q0 := Nat.sqrt_le' n.val; have q1 := Nat.lt_succ_sqrt' n.val
  have q2 : Nat.sqrt n.val < 2 ^ 32 := Nat.sqrt_lt'.2 (by omega)
  have vy := even_part (UScalar.cast .U64 q)
  rw [show (UScalar.cast .U64 q).val = Nat.sqrt n.val by rw [UScalar.cast_val_eq, hq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)] at vy
  generalize UScalar.cast .U64 q &&& ~~~1#u64 = y at *
  have ey : (y.val : ℤ) = evenRoot n.val := by rw [evenRoot, isqrt, Int.sqrt_natCast]; omega
  have y0 : y.val * y.val ≤ n.val := le_trans (Nat.mul_le_mul (by omega) (by omega)) (show Nat.sqrt n.val * Nat.sqrt n.val ≤ _ by nlinarith)
  have y1 : n.val < y.val * y.val + 4 * y.val + 4 := by
    have : Nat.sqrt n.val + 1 ≤ y.val + 2 := by omega
    have := Nat.pow_le_pow_left this 2
    simp only [Nat.succ_eq_add_one] at q1; nlinarith
  have vw : (core.num.U64.wrapping_sub n (core.num.U64.wrapping_mul y y)).val = n.val - y.val * y.val := by
    rw [core.num.U64.wrapping_sub_val_eq, core.num.U64.wrapping_mul_val_eq, size_eq]
    show (_ + (2 ^ 64 - _ % 2 ^ 64)) % 2 ^ 64 = _
    omega
  refine spec_bind (three_spec hw _ squares.RANK ⟨17, by simp [squares.RANK]⟩ (by simp [squares.RANK]) (by simp [squares.RANK])) fun t ht => ?_
  rw [show squares.RANK.bits.val = 34 by simp [squares.RANK], show squares.RANK.tries.val = 98 by simp [squares.RANK], vw] at ht
  have em : (((n.val - y.val * y.val) % 2 ^ 34 : ℕ) : ℤ) = n.val - evenRoot n.val ^ 2 := by
    rw [Nat.mod_eq_of_lt (by omega), Nat.cast_sub y0, Nat.cast_mul, ey, ← sq]
  rw [em] at ht
  refine spec_bind (get_spec t 0#usize (by simp)) ?_; rintro _ rfl
  refine spec_bind (get_spec t 1#usize (by simp)) ?_; rintro _ rfl
  refine spec_bind (get_spec t 2#usize (by simp)) ?_; rintro _ rfl
  have e : [t.val[0]!, t.val[1]!, t.val[2]!] = t.val := by
    have := t.property
    match h : t.val, this with
    | [_, _, _], _ => rfl
  have vh : (UScalar.hcast .I128 y).val = y.val := by
    rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by show -(((2 ^ 128 : ℕ) : ℤ) / 2) ≤ _; omega) (by show _ < (((2 ^ 128 : ℕ) : ℤ) + 1) / 2; omega)
  rw [spec_ok, mk_val, four_list, ← ht, ← ey, ← vh, ← e]
  rfl
theorem rest_returns (a b : U128) : ∃ r, squares.rest a b = ok r := by
  have : squares.rest a b ⦃ _ => True ⦄ := by
    unfold squares.rest
    simp only [lift, bind_tc_ok]
    refine spec_bind (Glaze.wide_mul_spec a b) ?_; rintro ⟨hi, lo⟩ -
    refine spec_bind (Glaze.isqrt_wide_spec hi lo) fun y _ => ?_
    exact spec_bind (Glaze.isqrt_spec _) fun z _ => (spec_ok _).2 trivial
  obtain ⟨r, e, -⟩ := spec_imp_exists this
  exact ⟨r, e⟩
theorem rest_spec (a b : U128) (ha : a.val < 2 ^ 100) (hb : b.val < 2 ^ 100) : squares.rest a b ⦃ r =>
    let x := Squares.rest (a.val * b.val); ints r.val = [x.1, x.2.1, x.2.2] ⦄ := by
  unfold squares.rest
  simp only [lift, bind_tc_ok]
  refine spec_bind (Glaze.wide_mul_spec a b) ?_; rintro ⟨hi, lo⟩ hm
  refine spec_bind (Glaze.isqrt_wide_spec hi lo) fun y hy => ?_
  rw [show hi.val * 2 ^ 128 + lo.val = _ from hm] at hy
  have hm : hi.val * 2 ^ 128 + lo.val = a.val * b.val := hm
  have bl : lo.val < 2 ^ 128 := lo.hBounds
  have bp : a.val * b.val < 2 ^ 100 * 2 ^ 100 := Nat.mul_lt_mul'' ha hb
  rw [← Nat.cast_mul]
  generalize a.val * b.val = P at *
  have p0 := Nat.sqrt_le P; have p1 := Nat.lt_succ_sqrt P
  have p2 : Nat.sqrt P < 2 ^ 100 := Nat.sqrt_lt.2 bp
  rw [← hy] at p0 p1 p2
  simp only [Nat.succ_eq_add_one] at p1
  have vl : (core.num.U128.wrapping_sub lo (core.num.U128.wrapping_mul y y)).val = P - y.val * y.val := by
    rw [core.num.U128.wrapping_sub_val_eq, core.num.U128.wrapping_mul_val_eq, size_eq]
    show (_ + (2 ^ 128 - _ % 2 ^ 128)) % 2 ^ 128 = _
    have : P ≤ y.val * y.val + 2 * y.val := by nlinarith
    omega
  generalize core.num.U128.wrapping_sub lo (core.num.U128.wrapping_mul y y) = w at *
  have bw : w.val ≤ 2 * y.val := by rw [vl]; have : P ≤ y.val * y.val + 2 * y.val := by nlinarith
                                    omega
  refine spec_bind (Glaze.isqrt_spec w) fun z hz => ?_
  have z0 := Nat.sqrt_le w.val; have z1 := Nat.sqrt_le_self w.val
  rw [← hz] at z0 z1
  have vz : (core.num.U128.wrapping_sub w (core.num.U128.wrapping_mul z z)).val = w.val - z.val * z.val := by
    rw [core.num.U128.wrapping_sub_val_eq, core.num.U128.wrapping_mul_val_eq, size_eq]
    show (_ + (2 ^ 128 - _ % 2 ^ 128)) % 2 ^ 128 = _
    omega
  have e1 : isqrt (P : ℤ) = y.val := by rw [isqrt, Int.sqrt_natCast, hy]
  have e2 : (P : ℤ) - y.val ^ 2 = w.val := by rw [vl, Nat.cast_sub p0]; push_cast; ring
  simp only [spec_ok, ints, mk_val, List.map_cons, List.map_nil, Squares.rest, e1, e2]
  rw [h128 y (by omega), h128 z (by omega), h128 _ (by omega), vz, isqrt, Int.sqrt_natCast, ← hz, Nat.cast_sub z0]
  push_cast; rw [sq]

theorem scans : Scans := fun hw => ⟨fun s hs n => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;>
      exact three_spec hw n _ (by simp [squares.NORM, squares.PAD, squares.RANK, squares.RADIUS]; try decide)
        (by simp [squares.NORM, squares.PAD, squares.RANK, squares.RADIUS]) (by simp [squares.NORM, squares.PAD, squares.RANK, squares.RADIUS]),
  by simp [squares.NORM, squares.PAD, squares.RANK, squares.RADIUS], four_spec hw, rest_returns, rest_spec⟩

end Refine.Pingo
