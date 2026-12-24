import Refine.Glaze.Proof.Normal.Standard
/-! # The radius -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

open Rust.Scalar ControlFlow Fx Nm
namespace Nm
/-- The lesser tail of the level in shell s. -/
def tail (s u : ℕ) : ℕ :=
  let p := Normal.level s + (u * (Normal.level (s + 1) - Normal.level s) + (2 ^ 128 - 1)) / 2 ^ 128
  if s < 16 then p else 2 ^ 192 - p
theorem tail_eq (s u : ℕ) (hs : s < 63) (hu : u < 2 ^ 128) : 2 ^ 64 ≤ tail s u ∧ tail s u ≤ 2 ^ 191 ∧
    let a := if 31 ≤ s then 63 - s else if 16 ≤ s then 1024 - 32 * s else 32 * s
    let base := (if s = 0 then 2 ^ 50 else 0) * 2 ^ 64 + a * 2 ^ 54 * 2 ^ 128
    let part := u * if 31 ≤ s then 2 ^ 54 else 2 ^ 59
    let less := if s = 0 ∨ s = 62 then u / 2 ^ 14 else 0
    a < 1024 ∧ part < 2 ^ 192 ∧ if 16 ≤ s then tail s u + part = base + less else tail s u + less = base + part := by
  unfold tail Normal.level
  interval_cases s <;> simp only [Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
    Nat.reducePow, reduceIte, or_self, or_false, or_true, true_and, OfNat.ofNat_ne_zero, one_ne_zero, le_refl,
    nonpos_iff_eq_zero] <;> omega
theorem put0 {u v z c t m c1 W : ℕ} (a0 : u + v * 2 ^ 64 + z * 2 ^ 128 < 2 ^ 0)
    (a : u + v * 2 ^ 64 + z * 2 ^ 128 + c * 2 ^ 0 = 0 + 0 * 2 ^ 64 + 0 * 2 ^ 128 + 1) (et : t = W + c) (em : m = t % 2 ^ 64)
    (ec : c1 = t / 2 ^ 64) : m + v * 2 ^ 64 + z * 2 ^ 128 < 2 ^ 64 ∧
      m + v * 2 ^ 64 + z * 2 ^ 128 + c1 * 2 ^ 64 = W + 0 * 2 ^ 64 + 0 * 2 ^ 128 + 1 := by
  have h : m + 2 ^ 64 * c1 = W + c := by rw [em, ec, Nat.mod_add_div, et]
  have l : m < 2 ^ 64 := em ▸ Nat.mod_lt _ (by positivity)
  obtain ⟨rfl, rfl, rfl⟩ : u = 0 ∧ v = 0 ∧ z = 0 := by omega
  clear em ec et
  constructor <;> linarith
theorem put1 {u v z c t m c1 W V : ℕ} (a0 : u + v * 2 ^ 64 + z * 2 ^ 128 < 2 ^ 64)
    (a : u + v * 2 ^ 64 + z * 2 ^ 128 + c * 2 ^ 64 = V + 0 * 2 ^ 64 + 0 * 2 ^ 128 + 1) (et : t = W + c) (em : m = t % 2 ^ 64)
    (ec : c1 = t / 2 ^ 64) : u + m * 2 ^ 64 + z * 2 ^ 128 < 2 ^ 128 ∧
      u + m * 2 ^ 64 + z * 2 ^ 128 + c1 * 2 ^ 128 = V + W * 2 ^ 64 + 0 * 2 ^ 128 + 1 := by
  have h : m + 2 ^ 64 * c1 = W + c := by rw [em, ec, Nat.mod_add_div, et]
  have l : m < 2 ^ 64 := em ▸ Nat.mod_lt _ (by positivity)
  obtain ⟨rfl, rfl⟩ : v = 0 ∧ z = 0 := by omega
  clear em ec et
  constructor <;> linarith
theorem put2 {u v z c t m c1 W V U : ℕ} (a0 : u + v * 2 ^ 64 + z * 2 ^ 128 < 2 ^ 128)
    (a : u + v * 2 ^ 64 + z * 2 ^ 128 + c * 2 ^ 128 = U + V * 2 ^ 64 + 0 * 2 ^ 128 + 1) (et : t = W + c) (em : m = t % 2 ^ 64)
    (ec : c1 = t / 2 ^ 64) : u + v * 2 ^ 64 + m * 2 ^ 128 < 2 ^ 192 ∧
      u + v * 2 ^ 64 + m * 2 ^ 128 + c1 * 2 ^ 192 = U + V * 2 ^ 64 + W * 2 ^ 128 + 1 := by
  have h : m + 2 ^ 64 * c1 = W + c := by rw [em, ec, Nat.mod_add_div, et]
  have l : m < 2 ^ 64 := em ▸ Nat.mod_lt _ (by positivity)
  obtain rfl : z = 0 := by omega
  clear em ec et
  constructor <;> linarith
theorem put3 {a k b0 b1 b2 p0 p1 p2 l0 l1 l2 : ℕ} {c : Prop} [Decidable c] (_ : p0 < 2 ^ 64) (_ : p1 < 2 ^ 64) (_ : p2 < 2 ^ 64)
    (_ : l0 < 2 ^ 64) (_ : l1 < 2 ^ 64) (_ : l2 < 2 ^ 64) (a0 : a < 2 ^ 192)
    (a2 : a + k * 2 ^ 192 = b0 + (if c then 2 ^ 64 - 1 - p0 else p0) + (if ¬ c then 2 ^ 64 - 1 - l0 else l0) +
      (b1 + (if c then 2 ^ 64 - 1 - p1 else p1) + if ¬ c then 2 ^ 64 - 1 - l1 else l1) * 2 ^ 64 +
      (b2 + (if c then 2 ^ 64 - 1 - p2 else p2) + if ¬ c then 2 ^ 64 - 1 - l2 else l2) * 2 ^ 128 + 1) :
    a = (b0 + b1 * 2 ^ 64 + b2 * 2 ^ 128 + (if c then 2 ^ 192 - 1 - (p0 + p1 * 2 ^ 64 + p2 * 2 ^ 128) else p0 + p1 * 2 ^ 64 + p2 * 2 ^ 128) +
      (if c then l0 + l1 * 2 ^ 64 + l2 * 2 ^ 128 else 2 ^ 192 - 1 - (l0 + l1 * 2 ^ 64 + l2 * 2 ^ 128)) + 1) % 2 ^ 192 := by
  by_cases u : c <;> simp only [u, if_true, if_false, not_true, not_false_iff] at a2 ⊢ <;> omega
theorem sum_loop (high : U64) (b p l : Std.Array U64 3#usize) {c : Prop} [Decidable c] (hm : Mask high c) :
    normal.level_loop ⟨0#usize, 3#usize⟩ high b p l (Array.repeat 3#usize 0#u64) 1#u128 ⦃ a => val3 a =
      (val3 b + (if c then 2 ^ 192 - 1 - val3 p else val3 p) + (if c then val3 l else 2 ^ 192 - 1 - val3 l) + 1) % 2 ^ 192 ⦄ := by
  obtain ⟨b0, b1, b2, rfl⟩ := three_words b
  obtain ⟨p0, p1, p2, rfl⟩ := three_words p
  obtain ⟨l0, l1, l2, rfl⟩ := three_words l
  let w (x y z : U64) : ℕ := x.val + (y ^^^ high).val + (z ^^^ ~~~high).val
  let upto (k : ℕ) : ℕ := (if 0 < k then w b0 p0 l0 else 0) + (if 1 < k then w b1 p1 l1 else 0) * 2 ^ 64 +
    (if 2 < k then w b2 p2 l2 else 0) * 2 ^ 128 + 1
  unfold normal.level_loop
  refine index_loop _ (fun k s => s.2.val ≤ 3 ∧ val3 s.1 < 2 ^ (64 * k) ∧ val3 s.1 + s.2.val * 2 ^ (64 * k) = upto k)
    _ _ _ _ (by simp) ⟨by simp, by decide, (by decide : val3 (Array.repeat 3#usize 0#u64) + 1 * 2 ^ 0 = 0 + 0 * 2 ^ 64 + 0 * 2 ^ 128 + 1)⟩ ?_ ?_
  · rintro i it it' ⟨a, c⟩ hi e ⟨a1, a0, a2⟩
    obtain ⟨u, v, z, rfl⟩ := three_words a
    dsimp only at a0 a1 a2
    simp only [normal.level_loop.body, e, bind_tc_ok, lift]
    have hm := max128
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    have lx := lt64 x; have ly := lt64 (y ^^^ high)
    have vx := c128 x; have vy := c128 (y ^^^ high)
    step as ⟨s, es⟩
    step as ⟨r, er⟩
    have lr := lt64 (r ^^^ ~~~high); have vr := c128 (r ^^^ ~~~high)
    step as ⟨s', es'⟩
    step as ⟨t, et⟩
    step as ⟨n, en⟩
    step as ⟨c1, ec⟩
    rw [Nat.shiftRight_eq_div_pow] at ec
    have vt := c64 t
    have wt : t.val = w x y r + c.val := by rw [et, es', es, vx, vy, vr]
    refine ⟨_, rfl, by show c1.val ≤ 3; omega, ?_⟩
    rw [val3_make] at a0 a2
    have hi : i.val < 3 := hi
    have : i = 0#usize ∨ i = 1#usize ∨ i = 2#usize := by scalar_tac
    clear et es es' vx vy vr lx ly lr hm
    rcases this with rfl | rfl | rfl
    · obtain rfl : b0 = x := ex.symm
      obtain rfl : p0 = y := ey.symm
      obtain rfl : l0 = r := er.symm
      obtain rfl : n = Array.make 3#usize [UScalar.cast .U64 t, v, z] := en
      exact put0 a0 a2 wt vt ec
    · obtain rfl : b1 = x := ex.symm
      obtain rfl : p1 = y := ey.symm
      obtain rfl : l1 = r := er.symm
      obtain rfl : n = Array.make 3#usize [u, UScalar.cast .U64 t, z] := en
      exact put1 a0 a2 wt vt ec
    · obtain rfl : b2 = x := ex.symm
      obtain rfl : p2 = y := ey.symm
      obtain rfl : l2 = r := er.symm
      obtain rfl : n = Array.make 3#usize [u, v, UScalar.cast .U64 t] := en
      exact put2 a0 a2 wt vt ec
  · rintro it it' ⟨a, k⟩ e ⟨a1, a0, a2⟩
    simp only [normal.level_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    change val3 a < 2 ^ 192 at a0
    change val3 a + k.val * 2 ^ 192 = w b0 p0 l0 + w b1 p1 l1 * 2 ^ 64 + w b2 p2 l2 * 2 ^ 128 + 1 at a2
    simp only [w, hm.xor_val, hm.not.xor_val, UScalarTy.numBits] at a2
    exact put3 (lt64 p0) (lt64 p1) (lt64 p2) (lt64 l0) (lt64 l1) (lt64 l2) a0 a2
theorem wsub64 (x y : U64) : (core.num.U64.wrapping_sub x y).val = (x.val + (2 ^ 64 - y.val)) % 2 ^ 64 := by
  rw [core.num.U64.wrapping_sub_val_eq, size_eq]; rfl
theorem Mask.or {m m' : U64} {c c' : Prop} [Decidable c] [Decidable c'] (h : Mask m c) (h' : Mask m' c') :
    Mask (m ||| m') (c ∨ c') := by
  show m.bv ||| m'.bv = _
  rw [show m.bv = _ from h, show m'.bv = _ from h']; by_cases hc : c <;> by_cases hc' : c' <;> simp [hc, hc']
theorem parts3 (u k : ℕ) (hu : u < 2 ^ 128) (hk : k = 54 ∨ k = 59) :
    u % 2 ^ 64 * 2 ^ k % 2 ^ 64 + u / 2 ^ (64 - k) % 2 ^ 64 * 2 ^ 64 + u / 2 ^ (128 - k) % 2 ^ 64 * 2 ^ 128 = u * 2 ^ k := by
  rcases hk with rfl | rfl <;> simp only [Nat.reduceSub] <;> omega
theorem wrap {B P L T : ℕ} {c : Prop} [Decidable c] (hP : P < 2 ^ 192) (hL : L < 2 ^ 192) (hT : T ≤ 2 ^ 191)
    (h : if c then T + P = B + L else T + L = B + P) :
    (B + (if c then 2 ^ 192 - 1 - P else P) + (if c then L else 2 ^ 192 - 1 - L) + 1) % 2 ^ 192 = T := by
  have lt : T < 2 ^ 192 := hT.trans_lt (by norm_num)
  generalize 2 ^ 192 = M at *
  rw [show B + (if c then M - 1 - P else P) + (if c then L else M - 1 - L) + 1 = T + M by split at h <;> simp only [*, if_true, if_false] <;> omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt lt]
theorem level_spec (s : U64) (u : U128) (high : U64) (hs : s.val < 63) (hm : Mask high (16 ≤ s.val)) :
    normal.level s u high ⦃ a => val3 a = tail s.val u.val ⦄ := by
  unfold normal.level
  simp only [lift, bind_tc_ok]
  step as ⟨top, ht⟩
  have ht : Mask top (31 ≤ s.val) := ht.congr (by rw [wsub64]; show 2 ^ 63 ≤ (30 + _) % _ ↔ _; omega)
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i4, e4⟩
  step with pick_spec high _ i4 hm as ⟨i5, e5⟩
  step with pick_spec top i1 i5 ht as ⟨a, ea⟩
  step with zero_mask s as ⟨z, hz⟩
  step as ⟨i7, e7⟩
  step as ⟨i9, e9⟩
  step as ⟨i11, e11⟩
  step as ⟨i13, e13⟩
  step with pick_spec top i11 i13 ht as ⟨p0, q0⟩
  step as ⟨i15, e15⟩
  step as ⟨i17, e17⟩
  step with pick_spec top _ _ ht as ⟨p1, q1⟩
  step as ⟨i20, e20⟩
  step as ⟨i22, e22⟩
  step with pick_spec top _ _ ht as ⟨p2, q2⟩
  step with zero_mask s as ⟨z', hz'⟩
  step with zero_mask as ⟨y, hy⟩
  have hy : Mask y (s.val = 62) := hy.congr (by rw [UScalar.val_xor]; exact Nat.xor_eq_zero_iff)
  step as ⟨i28, e28⟩
  step as ⟨i31, e31⟩
  refine spec_mono (sum_loop high _ _ _ hm) fun r hr => ?_
  have lu := lt128 u
  obtain ⟨-, t2, a1, a2, a3⟩ := tail_eq s.val u.val hs lu
  have va : a.val = if 31 ≤ s.val then 63 - s.val else if 16 ≤ s.val then 1024 - 32 * s.val else 32 * s.val := by
    rw [ea, e5]
    split
    · exact e1
    · split
      · rw [wsub64, e2]; show (1024 + (_ - 32 * _)) % _ = _; omega
      · exact e4
  rw [← va] at a1 a3
  have vb : val3 (Array.make 3#usize [0#u64, z &&& i7, i9]) = (if s.val = 0 then 2 ^ 50 else 0) * 2 ^ 64 + a.val * 2 ^ 54 * 2 ^ 128 := by
    rw [val3_make, hz.and_left, e7, e9, Nat.shiftLeft_eq, Nat.shiftLeft_eq, size64, Nat.mod_eq_of_lt (a := a.val * _) (by omega)]
    split <;> simp
  have vp : val3 (Array.make 3#usize [p0, p1, p2]) = u.val * if 31 ≤ s.val then 2 ^ 54 else 2 ^ 59 := by
    rw [val3_make, q0, q1, q2]
    split
    · rw [e11, c64, c64, c64, e15, e20, Nat.shiftLeft_eq, size64, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      exact parts3 _ 54 lu (.inl rfl)
    · rw [e13, c64, c64, c64, e17, e22, Nat.shiftLeft_eq, size64, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      exact parts3 _ 59 lu (.inr rfl)
  have vl : val3 (Array.make 3#usize [UScalar.cast .U64 i28 &&& (z' ||| y), UScalar.cast .U64 i31 &&& (z' ||| y), 0#u64]) =
      if s.val = 0 ∨ s.val = 62 then u.val / 2 ^ 14 else 0 := by
    rw [val3_make, (Mask.or hz' hy).and_right, (Mask.or hz' hy).and_right, c64, c64, e28, e31, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow]
    show _ + _ + 0 * _ = _
    clear a2 a3 vp vb hr
    split <;> omega
  rw [hr, vb, vp, vl]
  have ll : (if s.val = 0 ∨ s.val = 62 then u.val / 2 ^ 14 else 0) < 2 ^ 192 := by clear a2 a3 vp vb hr vl; split <;> omega
  exact wrap a2 ll t2 a3
theorem radius_tail (s f i) : Normal.radius s f i = roundedUp (Normal.invert (if s < 16 then tables.RADIUS_LOW else tables.RADIUS_HIGH)
    (tail s (Normal.wide (read f i 16)))) 48 := by
  unfold Normal.radius tail
  split <;> rfl
theorem both_between (s : ℕ) : Between (if s < 16 then tables.RADIUS_LOW else tables.RADIUS_HIGH) 0 (31 * 2 ^ 112) := by
  split
  · exact low_between
  · exact high_between
theorem number_lt (b : Bytes) : number b < 256 ^ b.length := by
  have := Nat.ofDigits_lt_base_pow_length (b := 256) (l := b.map Fin.val) (by norm_num) fun d hd => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hd; exact x.isLt
  simpa [number] using this
theorem wide_lt (f : Flow) (i n : ℕ) : Normal.wide (read f i (16 + n)) < 2 ^ 128 := by
  have h1 := number_lt (read f i 8); have h2 := number_lt (read f (i + 8) 8)
  rw [read_length] at h1 h2
  rw [wide_read]; omega
end Nm
theorem radius_spec {f i} (d) (s : Usize) (hs : s.val < 63) (h : Gives d f i) :
    normal.radius d s ⦃ r d' => r.val = Normal.radius s.val f i ∧ Gives d' f (i + 16) ⦄ := by
  unfold normal.radius
  step with wide_spec d h as ⟨u, d1, eu, g⟩
  rw [← wide_read f i 0] at eu
  suffices normal.radius_at s u ⦃ r => r.val = Normal.radius s.val f i ⦄ by
    step with this as ⟨r, er⟩
    exact ⟨er, g⟩
  unfold normal.radius_at
  simp only [lift, bind_tc_ok]
  have vs : (UScalar.cast .U64 s).val = s.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  step as ⟨high, hm⟩
  have hm : Mask high (16 ≤ s.val) := hm.congr (by rw [wsub64, vs]; show 2 ^ 63 ≤ (15 + _) % _ ↔ _; omega)
  step with level_spec _ u high (vs ▸ hs) (vs ▸ hm) as ⟨a, ea⟩
  obtain ⟨p1, p2, -⟩ := tail_eq s.val u.val hs (lt128 u)
  rw [vs] at ea
  rw [radius_tail, ← show u.val = Normal.wide (read f i 16) from eu]
  generalize tail s.val u.val = p at *
  step with locate_spec a (ea ▸ p1) (ea ▸ p2) as ⟨here, t, hh, ht⟩
  rw [ea] at hh ht
  have l := (locate_le p1 p2).1
  step with gather_spec _ tables.RADIUS_LOW here _ _ l hh hm.not (fun _ => zeros) as ⟨c1, h1⟩
  step with gather_spec c1 tables.RADIUS_HIGH here _ _ l hh hm (fun w n hn => by rw [h1 n hn, if_neg (not_not.2 w), zeros n hn])
    as ⟨c2, h2⟩
  step with series_spec (both_between s.val) (by norm_num) p1 p2 c2 t ht (fun n hn => by
    rw [h2 n hn, h1 n hn]
    by_cases w : 16 ≤ s.val
    · rw [if_pos w, if_neg (by omega)]
    · rw [if_neg w, if_pos w, if_pos (by omega)]) as ⟨v, ev, bv⟩
  have := FRAC_val
  refine spec_mono (narrow_spec v fixed.FRAC (by omega) (by omega) bv) fun r er => ?_
  rw [er, ev, this]
theorem radius_le (s f i) (hs : s < 63) : 0 ≤ Normal.radius s f i ∧ Normal.radius s f i < 2 ^ 69 := by
  obtain ⟨p1, p2, -⟩ := tail_eq s (Normal.wide (read f i 16)) hs (wide_lt f i 0)
  have := (both_between s).invert p1 p2
  have := round_abs (s := 48) (lo := 0) (hi := 31 * 2 ^ 64) (by simpa using this.1) (this.2.trans (by norm_num)) (by omega)
  rw [radius_tail]; omega

end Refine.Glaze
