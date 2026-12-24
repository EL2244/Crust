import Refine.Glaze.Proof.Nonce
import Rust.GlazeJoinedSign.Funs.Nonce
/-! # Words modulo 2^64 and 2^128, masks and the series -/
noncomputable section
namespace Refine.GlazeJoined.Fast
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes q)
open Fips204 (R Rq)
open Mldsa (Gives intProduct par shifted set_get read_spec read)
open Glaze (Flow Runs Words64 Ints Vec ip rounded roundedUp)
open Glaze.Fx Glaze.Nm Rust.Scalar

abbrev Z64 := ZMod (2 ^ 64)
abbrev Z128 := ZMod (2 ^ 128)
def u64 (x : U64) : Z64 := x.val
def i64 (x : I64) : Z64 := x.val
def u128 (x : U128) : Z128 := x.val
def i128 (x : I128) : Z128 := x.val
theorem size64 : UScalar.size .U64 = 2 ^ 64 := by rw [size_eq]; rfl
theorem cast_bmod (x : ℤ) (n : ℕ) : ((x.bmod n : ℤ) : ZMod n) = x := (ZMod.intCast_eq_intCast_iff _ _ _).2 Int.bmod_emod
theorem cast_sub (n x y : ℕ) (h : y ≤ n) : (((x + (n - y)) % n : ℕ) : ZMod n) = x - y := by
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub h, ZMod.natCast_self]; ring
theorem u64_add (x y : U64) : u64 (core.num.U64.wrapping_add x y) = u64 x + u64 y := by
  rw [u64, core.num.U64.wrapping_add_val_eq, size64, ZMod.natCast_mod, Nat.cast_add]; rfl
theorem u64_sub (x y : U64) : u64 (core.num.U64.wrapping_sub x y) = u64 x - u64 y := by
  rw [u64, core.num.U64.wrapping_sub_val_eq, size64, cast_sub _ _ _ (lt64 y).le]; rfl
theorem u64_mul (x y : U64) : u64 (core.num.U64.wrapping_mul x y) = u64 x * u64 y := by
  rw [u64, core.num.U64.wrapping_mul_val_eq, size64, ZMod.natCast_mod, Nat.cast_mul]; rfl
theorem i64_add (x y : I64) : i64 (core.num.I64.wrapping_add x y) = i64 x + i64 y := by
  rw [i64, core.num.I64.wrapping_add_val_eq]; exact (cast_bmod _ (2 ^ 64)).trans (Int.cast_add _ _)
theorem i64_hcast (x : U64) : i64 (UScalar.hcast .I64 x) = u64 x := by
  rw [i64, UScalar.hcast_val_eq]; exact (cast_bmod _ (2 ^ 64)).trans (Int.cast_natCast _)
theorem u128_add (x y : U128) : u128 (core.num.U128.wrapping_add x y) = u128 x + u128 y := by
  rw [u128, core.num.U128.wrapping_add_val_eq, size128, ZMod.natCast_mod, Nat.cast_add]; rfl
theorem u128_sub (x y : U128) : u128 (core.num.U128.wrapping_sub x y) = u128 x - u128 y := by
  rw [u128, core.num.U128.wrapping_sub_val_eq, size128, cast_sub _ _ _ (lt128 y).le]; rfl
theorem i128_add (x y : I128) : i128 (core.num.I128.wrapping_add x y) = i128 x + i128 y := by
  rw [i128, core.num.I128.wrapping_add_val_eq]; exact (cast_bmod _ (2 ^ 128)).trans (Int.cast_add _ _)
theorem i128_hcast (x : U128) : i128 (UScalar.hcast .I128 x) = u128 x := by
  rw [i128, hcastI]; exact (cast_bmod _ (2 ^ 128)).trans (Int.cast_natCast _)
theorem i64_eq {x : I64} {n : ℤ} (h : i64 x = n) (hn : |n| < 2 ^ 63) : x.val = n := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h
  have b : -2 ^ 63 ≤ x.val ∧ x.val < 2 ^ 63 := x.hBounds
  have := abs_lt.1 hn
  push_cast at *; omega
theorem i128_eq {x : I128} {n : ℤ} (h : i128 x = n) (hn : |n| < 2 ^ 127) : x.val = n := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h
  have b := bnd x
  have := abs_lt.1 hn
  push_cast at *; omega
theorem wadd128 (x y : I128) (h : |x.val + y.val| < 2 ^ 127) : (core.num.I128.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I128.wrapping_add_val_eq]; exact bmod128 h
theorem wsub128 (x y : I128) (h : |x.val - y.val| < 2 ^ 127) : (core.num.I128.wrapping_sub x y).val = x.val - y.val := by
  rw [core.num.I128.wrapping_sub_val_eq]; exact bmod128 h
theorem up128 (x : I64) : (IScalar.cast .I128 x).val = x.val := by
  have b : -2 ^ 63 ≤ x.val ∧ x.val < 2 ^ 63 := x.hBounds
  rw [IScalar.cast_val_eq]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
theorem down64 (x : I128) (h : |x.val| < 2 ^ 63) : (IScalar.cast .I64 x).val = x.val := by
  have := abs_lt.1 h
  rw [IScalar.cast_val_eq]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
theorem nat128 (x : U64) : (UScalar.hcast .I128 x).val = x.val := by
  have := lt64 x
  rw [UScalar.hcast_val_eq]; exact bmod128 (by rw [Nat.abs_cast]; omega)
theorem SERIES_val : nonce.SERIES.val = 112 := by simp [nonce.SERIES]
theorem REACH_val : nonce.REACH.val = 224 := by simp [nonce.REACH]
theorem SMALL_val : nonce.SMALL.val = 212 := by simp [nonce.SMALL]
theorem DOWN_val : nonce.DOWN.val = 16 := by simp [nonce.DOWN]
theorem LIMB_val : nonce.LIMB.val = 27 := by simp [nonce.LIMB]
theorem PLACES_spec : nonce.PLACES ⦃ r => r.val = 449 ⦄ := by
  have := REACH_val
  unfold nonce.PLACES
  step as ⟨i, e⟩
  step as ⟨r, er⟩
  omega

theorem under_spec (a b : U128) : nonce.under a b ⦃ m => Mask m (a.val < b.val) ⦄ := by
  unfold nonce.under
  have o := (osub a b).2
  simp only [lift, bind_tc_ok, core.hint.black_box]
  generalize core.num.U128.overflowing_sub a b = p at o ⊢
  obtain ⟨_, c⟩ := p
  simp only [uncurry_apply_pair, spec_ok]
  refine Mask.of_val ?_
  rw [wsub, c128, fromBool64]
  dsimp only at o
  by_cases w : c = true
  · rw [if_pos w, if_pos (o.1 w)]; rfl
  · rw [if_neg w, if_neg (mt o.2 w)]; rfl
theorem minus_spec (x : I128) : nonce.minus x ⦃ m => m.val = if x.val < 0 then -1 else 0 ⦄ := by
  unfold nonce.minus
  have := bnd x
  step as ⟨i, e⟩
  have v : i.val = if x.val < 0 then -1 else 0 := by
    rw [e, Glaze.Nonce.shr_eq]; split <;> simp <;> omega
  simp only [lift, bind_tc_ok, core.hint.black_box, spec_ok]
  rw [up128, down64 _ (by rw [v]; split <;> norm_num), v]

theorem mul_series_spec (a b : I128) (h : |a.val * b.val / 2 ^ 112| < 2 ^ 127) :
    nonce.mul_series a b ⦃ r => r.val = a.val * b.val / 2 ^ 112 ⦄ := by
  unfold nonce.mul_series
  have hW := SERIES_val
  simp only [lift, bind_tc_ok]
  step as ⟨hi, lo, e⟩
  step with minus_spec as ⟨i5, e5⟩
  step with minus_spec as ⟨i9, e9⟩
  step as ⟨i13, e13⟩
  step as ⟨i14, e14⟩
  step as ⟨i15, e15⟩
  have oa := hcastU (i5 &&& b)
  have ob := hcastU (i9 &&& a)
  rw [(sign_and e5 b).1] at oa
  rw [(sign_and e9 a).1] at ob
  have l := lt128 lo
  have v15 : i15.val = lo.val / 2 ^ 112 := by rw [e15, hW, Nat.shiftRight_eq_div_pow]
  generalize hH : core.num.U128.wrapping_sub (core.num.U128.wrapping_sub hi _) _ = H at e14
  have v14 : i14.val = H.val % 2 ^ 112 * 2 ^ 16 := by
    rw [e14, e13, hW, Nat.shiftLeft_eq]; simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega
  obtain ⟨j, ej⟩ := high_word a.val b.val (bnd a) (bnd b)
  have e' : ((hi.val * 2 ^ 128 + lo.val : ℕ) : ℤ) = a.val % 2 ^ 128 * (b.val % 2 ^ 128) := by
    rw [e, Nat.cast_mul, hcastU, hcastU]
  rw [hcastI, UScalar.val_or, Nat.or_comm, ← UScalar.val_or, or_high (k := 16) (by omega) v14, v15, ← bmod128 h]
  apply bmod_congr
  have vH := congrArg (·.val) hH
  simp only [wsub] at vH
  have l1 := lt128 (IScalar.hcast .U128 (i5 &&& b))
  have l2 := lt128 (IScalar.hcast .U128 (i9 &&& a))
  generalize (IScalar.hcast .U128 (i5 &&& b)).val = A at *
  generalize (IScalar.hcast .U128 (i9 &&& a)).val = B at *
  rw [ej] at e'
  generalize (if a.val < 0 then b.val else 0) = u at *
  generalize (if b.val < 0 then a.val else 0) = v at *
  generalize a.val * b.val = p at *
  clear h ej e e13 e14 e15 e5 e9 v14 v15
  omega

theorem clenshaw_spec (c : Slice I128) (t : I128) {τ : ℤ} (ht : |t.val| ≤ τ) (h : Glaze.Nm.Fine (ints c.val) τ) :
    nonce.clenshaw c t ⦃ r => r.val = Glaze.Normal.chebyshev (ints c.val) t.val ⦄ := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have grow := (cap_grows h0 (ints c.val)).2.2
  have n : 0 < c.val.length := by simpa [ints, List.length_pos_iff] using h3
  have cons : ∀ k (hk : k < c.val.length), (ints c.val).drop k = c.val[k].val :: (ints c.val).drop (k + 1) := fun k hk => by
    rw [List.drop_eq_getElem_cons (by simpa using hk)]; simp [ints]
  have at' := abs_le.1 ht
  have loop : nonce.clenshaw_loop ⟨1#usize, c.len⟩ c t (Array.repeat 2#usize 0#i128) ⦃ b =>
      ((b.val[0]!).val, (b.val[1]!).val) = terms ((ints c.val).drop 1) t.val ⦄ := by
    unfold nonce.clenshaw_loop
    refine index_loop _ (fun k b => 1 ≤ k ∧ ((b.val[0]!).val, (b.val[1]!).val) =
      terms ((ints c.val).drop (c.val.length - k + 1)) t.val) _ _ _ _ (by simpa using Nat.succ_le_of_lt n) ⟨le_rfl, ?_⟩ ?_ ?_
    · rw [List.drop_of_length_le (by simp; omega)]; rfl
    · rintro i it it' b hi e ⟨k1, a⟩
      have hi : i.val < c.val.length := by simpa using hi
      simp only [nonce.clenshaw_loop.body, e, bind_tc_ok, lift]
      step as ⟨j, ej⟩
      have ej : j.val = c.val.length - i.val := by simpa using ej
      step as ⟨x, ex⟩
      step as ⟨s, es⟩
      have es : s.val = 2 * t.val := by rw [es, Int.shiftLeft_eq, bmod_small (by rw [abs_lt]; simp; omega)]; simp [mul_comm]
      step as ⟨b0, e0⟩
      have cj := cons j.val (by omega)
      rw [← ex, ej] at cj
      have v0 : b0.val = (terms ((ints c.val).drop (c.val.length - i.val + 1)) t.val).1 := by
        rw [← a, e0, getElem!_pos _ 0 (by simp)]
      have fit := turn_fits ht h0 (cj ▸ (grow _).trans_lt h2) s.val (by rw [es, abs_mul]; simp; omega)
      rw [← v0] at fit
      step with mul_series_spec s b0 (by omega) as ⟨m, em⟩
      rw [← em] at fit
      step as ⟨b1, e1⟩
      have v1 : b1.val = (terms ((ints c.val).drop (c.val.length - i.val + 1)) t.val).2 := by
        rw [← a, e1, getElem!_pos _ 1 (by simp)]
      rw [← v1] at fit
      step as ⟨b2, e2⟩
      have ey := wadd128 x m (by omega)
      have ez := wsub128 (core.num.I128.wrapping_add x m) b1 (by rw [ey]; omega)
      refine ⟨_, rfl, by omega, ?_⟩
      rw [show c.val.length - (i.val + 1) + 1 = c.val.length - i.val by omega, cj]
      show ((core.num.I128.wrapping_sub _ b1).val, b2.val) = (x.val + 2 * t.val * (terms _ _).1 / 2 ^ 112 - (terms _ _).2, (terms _ _).1)
      rw [← v0, ← v1, ez, ey, em, es, e2, e0]
    · rintro it it' b e ⟨_, a⟩
      simp only [nonce.clenshaw_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using a⟩
  unfold nonce.clenshaw
  step with loop as ⟨b, a⟩
  step as ⟨x, ex⟩
  step as ⟨b0, e0⟩
  have c0 := cons 0 n
  rw [List.drop_zero] at c0
  have ex : c.val[0] = x := ex.symm
  rw [ex] at c0
  have v0 : b0.val = (terms ((ints c.val).drop 1) t.val).1 := by rw [← a, e0, getElem!_pos _ 0 (by simp)]
  have fit := turn_fits ht h0 (c0 ▸ h2) t.val (by omega)
  rw [← v0] at fit
  step with mul_series_spec t b0 (by omega) as ⟨m, em⟩
  rw [← em] at fit
  simp only [lift, bind_tc_ok]
  step as ⟨b1, e1⟩
  have v1 : b1.val = (terms ((ints c.val).drop 1) t.val).2 := by rw [← a, e1, getElem!_pos _ 1 (by simp)]
  rw [← v1] at fit
  have ey := wadd128 x m (by omega)
  have ez := wsub128 (core.num.I128.wrapping_add x m) b1 (by rw [ey]; omega)
  rw [c0]
  show _ = x.val + t.val * (terms ((ints c.val).drop 1) _).1 / 2 ^ 112 - (terms ((ints c.val).drop 1) _).2
  rw [← v0, ← v1, ez, ey, em]

end Refine.GlazeJoined.Fast
