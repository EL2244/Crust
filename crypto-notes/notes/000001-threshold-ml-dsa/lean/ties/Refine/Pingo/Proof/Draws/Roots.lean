import Refine.Pingo.Proof.Draws.Wide
/-! # Roots, quotients and the ring -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace Fx
open Rust.Scalar Wd Dr latent.direction
open Refine.Pingo.Fd (low lt64 c64 c128)
open Glaze.Fx (lt128)

theorem get_set {α} [Inhabited α] (l : List α) (i j : ℕ) (v : α) (h : i < l.length) : (l.set i v)[j]! = if j = i then v else l[j]! := by
  split_ifs with c
  · subst c; simp [h]
  · simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
theorem bang {α} [Inhabited α] (l : List α) (i : ℕ) (h : i < l.length) : l[i] = l[i]! := (getElem!_pos l i h).symm
theorem short_spec (a b : U128) (ha : a.val < 2 ^ 127) (hb : b.val < 2 ^ 127) : short a b ⦃ r => Mask r (a.val < b.val) ⦄ := by
  unfold short
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have t : i.val = if a.val < b.val then 1 else 0 := hi.trans (top_of_sub (k := 127) rfl ha hb)
  have vj : j.val = if a.val < b.val then 1 else 0 := by rw [hj, c64, t]; split_ifs <;> rfl
  step with Fd.neg_mask j (by rw [vj]; split_ifs <;> omega) as ⟨m, hm⟩
  refine mask_of_sign ?_ _
  have := hm.val
  rw [IScalar.cast_val_eq, s64, this, vj]
  by_cases c : a.val < b.val <;> simp only [c, if_true, if_false] <;> decide +kernel
theorem or_low {x y : U128} {k v : ℕ} (hx : x.val = v * 2 ^ k) (hy : y.val < 2 ^ k) : (x ||| y).val = v * 2 ^ k + y.val := by
  rw [UScalar.val_or, Nat.or_comm, ← UScalar.val_or, or_high hy hx, Nat.add_comm]
/-- One step of restoring division: r less d if it fits, and the bit that says so. -/
theorem restore {m r d : U128} (h : Mask m (r.val < d.val)) :
    (core.num.U128.wrapping_add (core.num.U128.wrapping_sub r d) (d &&& m)).val = (if r.val < d.val then r.val else r.val - d.val) ∧
    (core.num.U128.wrapping_add m 1#u128).val = if r.val < d.val then 0 else 1 := by
  have a := wadd128 (core.num.U128.wrapping_sub r d) (d &&& m)
  have b := wadd128 m 1#u128
  have := lt128 r; have := lt128 d
  rw [wsub128, h.and_right] at a
  rw [h.val, show (1#u128).val = 1 from rfl] at b
  simp only [UScalarTy.numBits] at b
  split_ifs at * <;> omega

theorem shift_two {top hi lo g v w : ℕ} (eg : g = hi / 2 ^ 126) (ev : v = lo / 2 ^ 126) (ew : w = lo * 2 ^ 2 % 2 ^ 128) :
    (4 * top + g) * 2 ^ 256 + ((hi % 2 ^ 126 * 2 ^ 2 + v) * 2 ^ 128 + w) = (top * 2 ^ 256 + (hi * 2 ^ 128 + lo)) * 4 := by omega
theorem shift_one {p x m q y g r t : ℕ} (h1 : y = m + q) (h2 : m % 2 ^ 127 + q < 2 ^ 127) (eg : g = y / 2 ^ 127) (h : t + r = 2 * p + (x * 2 ^ 1 + g)) :
    ((p + x) * 2 ^ 128 + m) * 2 = (t + r) * 2 ^ 128 + m % 2 ^ 127 * 2 := by omega
def RootAt (X k : ℕ) (p : U128 × U128) (left root : U128) : Prop := ∃ top, top * 2 ^ 256 + (p.1.val * 2 ^ 128 + p.2.val) = X * 2 ^ 48 * 4 ^ k ∧
  root.val * root.val + left.val = top ∧ left.val ≤ 2 * root.val ∧ root.val < 2 ^ k
theorem root_turn (X : ℕ → ℕ) (k : ℕ) (hk : k < 104) (rest left root) (h : ∀ l < 2, RootAt (X l) k rest.val[l]! left.val[l]! root.val[l]!) :
    roots_loop0_loop0 ⟨0#usize, 2#usize⟩ rest left root ⦃ a b c => ∀ l < 2, RootAt (X l) (k + 1) a.val[l]! b.val[l]! c.val[l]! ⦄ := by
  unfold roots_loop0_loop0
  refine index_loop _ (fun j (s : Std.Array (U128 × U128) 2#usize × Std.Array U128 2#usize × Std.Array U128 2#usize) =>
    ∀ l < 2, RootAt (X l) (if l < j then k + 1 else k) s.1.val[l]! s.2.1.val[l]! s.2.2.val[l]!) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro j it it' ⟨a, b, c⟩ hj e h
    have hj : j.val < 2 := by simpa using hj
    obtain ⟨top, h1, h2, h3, h4⟩ := h j.val hj
    rw [if_neg (lt_irrefl _)] at h1 h4
    have p : 2 ^ k ≤ 2 ^ 103 := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [roots_loop0_loop0.body, e, lift, bind_tc_ok]
    dsimp only at h h1 h2 h3 h4
    step as ⟨hi, lo', e1⟩
    step as ⟨hi', lo, e2⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e1.trans e2.symm)
    step as ⟨x, ex⟩
    step as ⟨x4, ex4⟩
    step as ⟨g, eg⟩
    step as ⟨y, ey⟩
    step as ⟨y4, ey4⟩
    rw [bang] at e1 ex ey
    rw [← e1] at h1
    rw [← ex, ← ey] at h2 h3
    rw [← ey] at h4
    dsimp only at h1
    have := lt128 hi; have := lt128 lo'
    simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, size128] at ex4 eg ey4
    have vr := or_low (x := x4) (y := g) (k := 2) (v := x.val) (by omega) (by omega)
    have vt := or_low (x := y4) (y := 1#u128) (k := 2) (v := y.val) (by omega) (by decide)
    rw [show (1#u128).val = 1 from rfl] at vt
    step with short_spec (x4 ||| g) (y4 ||| 1#u128) (by omega) (by omega) as ⟨m, hm⟩
    step as ⟨u, eu⟩
    step as ⟨v, ev⟩
    step as ⟨w, ew⟩
    step as ⟨a', ea⟩
    step as ⟨b', eb⟩
    step as ⟨y', ey'⟩
    step as ⟨y2, ey2⟩
    step as ⟨c', ec⟩
    rw [bang, ← ey] at ey'
    subst ey'
    obtain ⟨r1, r2⟩ := restore hm
    simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, size128] at eu ev ew ey2
    have vu := or_low (x := u) (y := v) (k := 2) (v := hi.val % 2 ^ 126) (by omega) (by omega)
    have vc := or_low (x := y2) (y := core.num.U128.wrapping_add m 1#u128) (k := 1) (v := y'.val) (by omega) (by rw [r2]; split_ifs <;> omega)
    refine ⟨_, rfl, fun l hl => ?_⟩
    dsimp only
    rw [ea, eb, ec, Array.set_val_eq, Array.set_val_eq, Array.set_val_eq, get_set _ _ _ _ (by simpa using hj), get_set _ _ _ _ (by simpa using hj),
      get_set _ _ _ _ (by simpa using hj)]
    by_cases d : l = j.val
    · simp only [d, if_true, Nat.lt_succ_self]
      refine ⟨4 * top + g.val, ?_, ?_⟩
      · dsimp only; rw [pow_succ 4 k, ← mul_assoc, ← h1, vu]; exact shift_two eg ev ew
      · rw [r1, vc, r2, vr, vt, pow_succ 2 k, ← h2]
        split_ifs
        · exact ⟨by ring, by omega, by omega⟩
        · refine ⟨?_, by omega, by omega⟩
          have : (y'.val * 2 ^ 1 + 1) * (y'.val * 2 ^ 1 + 1) = 4 * (y'.val * y'.val) + 4 * y'.val + 1 := by ring
          omega
    · simp only [d, if_false]
      have := h l hl
      rwa [if_congr (show l < j.val ↔ l < j.val + 1 by omega) rfl rfl] at this
  · rintro it it' ⟨a, b, c⟩ e h
    simp only [roots_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun l hl => by simpa [hl] using h l hl⟩
theorem root_start (w : wide.Wide) (h0 : 0 ≤ wv w) (h1 : wv w < 2 ^ 208) (u : wide.Wide) (hu : wv u = Int.bmod (wv w * 2 ^ 48) (2 ^ 256)) (p : U128 × U128)
    (hp : (p.1.val * 2 ^ 128 + p.2.val : ℤ) = wv u % 2 ^ 256) : RootAt (wv w).toNat 0 p 0#u128 0#u128 := by
  refine ⟨0, ?_, rfl, by decide, by decide⟩
  have e : Int.bmod (wv w * 2 ^ 48) (2 ^ 256) % 2 ^ 256 = wv w * 2 ^ 48 % 2 ^ 256 := by
    rw [show (2 : ℤ) ^ 256 = ((2 ^ 256 : ℕ) : ℤ) by norm_num, Int.bmod_emod]
  rw [hu, e] at hp
  rw [pow_zero, mul_one, Nat.zero_mul, Nat.zero_add]
  clear e hu
  omega
theorem roots_spec (x y : wide.Wide) (x0 : 0 ≤ wv x) (x1 : wv x < 2 ^ 208) (y0 : 0 ≤ wv y) (y1 : wv y < 2 ^ 208) :
    latent.direction.roots (Array.make 2#usize [x, y]) 104#u32 ⦃ r => (r.val[0]!).val = Squares.isqrt (wv x) ∧ (r.val[1]!).val = Squares.isqrt (wv y) ⦄ := by
  unfold latent.direction.roots roots_loop0
  step as ⟨w, ew⟩
  step as ⟨i, ei⟩
  step as ⟨n, en⟩
  step with up_mod as ⟨u, eu⟩
  step as ⟨p, ep⟩
  step as ⟨w', ew'⟩
  step as ⟨i', ei'⟩
  step as ⟨n', en'⟩
  step with up_mod as ⟨u', eu'⟩
  step as ⟨q, eq⟩
  obtain rfl : w = x := ew
  obtain rfl : w' = y := ew'
  rw [show n.val = 48 by scalar_tac] at eu
  rw [show n'.val = 48 by scalar_tac] at eu'
  let X (l : ℕ) := if l = 0 then (wv w).toNat else (wv w').toNat
  refine span_loop steps32 _ (fun k (s : Std.Array (U128 × U128) 2#usize × Std.Array U128 2#usize × Std.Array U128 2#usize) =>
    ∀ l < 2, RootAt (X l) k s.1.val[l]! s.2.1.val[l]! s.2.2.val[l]!) _ _ _ _ (fun l hl => ?_) ?_ ?_
  · interval_cases l
    · simp only [X, if_true]; exact root_start w x0 x1 u eu p ep
    · simp only [X, one_ne_zero, if_false]; exact root_start w' y0 y1 u' eu' q eq
  · rintro k it it' ⟨a, b, c⟩ - hk e h
    simp only [roots_loop0.body, e, bind_tc_ok]
    step with root_turn X k.val (by simpa using hk) a b c h as ⟨a', b', c', h'⟩
    exact .inl ⟨_, rfl, h'⟩
  · rintro it it' ⟨a, b, c⟩ e h
    simp only [roots_loop0.body, e, bind_tc_ok]
    have f (l) (hl : l < 2) : (c.val[l]!).val = Nat.sqrt (X l) := by
      obtain ⟨top, h1, h2, h3, -⟩ := h l hl
      have := lt128 (a.val[l]!).1; have := lt128 (a.val[l]!).2
      rw [show max (0#u32).val (104#u32).val = 104 from rfl] at h1
      dsimp only at h1 h2 h3
      have : top = X l := by omega
      rw [← this, Nat.eq_sqrt, ← h2]
      exact ⟨by omega, by nlinarith⟩
    exact (spec_ok _).2 ⟨_, rfl, by rw [f 0 (by omega), Squares.isqrt, Int.sqrt]; simp only [X, if_true],
      by rw [f 1 (by omega), Squares.isqrt, Int.sqrt]; simp only [X, one_ne_zero, if_false]⟩

def QuotAt (X d k : ℕ) (left out : U128) : Prop := ∃ q m, out.val = m + q ∧ q < 2 ^ k ∧ 2 ^ 47 * 2 ^ k ∣ m ∧
  X * 2 ^ 47 * 2 ^ k = (q * d + left.val) * 2 ^ 128 + m ∧ left.val < d
theorem quot_turn (X : ℕ → ℕ) (d : U128) (hd : d.val < 2 ^ 126) (k : ℕ) (hk : k < 81) (left out)
    (h : ∀ l < 2, QuotAt (X l) d.val k left.val[l]! out.val[l]!) :
    quotients_loop0_loop0 ⟨0#usize, 2#usize⟩ d left out ⦃ a b => ∀ l < 2, QuotAt (X l) d.val (k + 1) a.val[l]! b.val[l]! ⦄ := by
  unfold quotients_loop0_loop0
  refine index_loop _ (fun j (s : Std.Array U128 2#usize × Std.Array U128 2#usize) =>
    ∀ l < 2, QuotAt (X l) d.val (if l < j then k + 1 else k) s.1.val[l]! s.2.val[l]!) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro j it it' ⟨a, b⟩ hj e h
    have hj : j.val < 2 := by simpa using hj
    obtain ⟨q, m, h1, h2, h3, h4, h5⟩ := h j.val hj
    rw [if_neg (lt_irrefl _)] at h2 h3 h4
    simp only [quotients_loop0_loop0.body, e, lift, bind_tc_ok]
    dsimp only at h h1 h4 h5
    step as ⟨x, ex⟩
    step as ⟨x2, ex2⟩
    step as ⟨y, ey⟩
    step as ⟨g, eg⟩
    rw [bang] at ex ey
    rw [← ex] at h4 h5
    rw [← ey] at h1
    have := lt128 y
    have dv : 2 ^ 47 * 2 ^ k ∣ 2 ^ 127 := by rw [← pow_add]; exact pow_dvd_pow _ (by omega)
    have d2 : 2 ^ 47 * 2 ^ k ∣ m % 2 ^ 127 := (Nat.dvd_mod_iff dv).2 h3
    have d3 : 2 ^ 47 * 2 ^ k ≤ 2 ^ 127 - m % 2 ^ 127 := Nat.le_of_dvd (by omega) (Nat.dvd_sub dv d2)
    simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, size128] at ex2 eg
    have vr := or_low (x := x2) (y := g) (k := 1) (v := x.val) (by omega) (by omega)
    step with short_spec (x2 ||| g) d (by omega) (by omega) as ⟨n, hn⟩
    step as ⟨a', ea⟩
    step as ⟨y', ey'⟩
    step as ⟨y2, ey2⟩
    step as ⟨b', eb⟩
    rw [bang, ← ey] at ey'
    subst ey'
    obtain ⟨r1, r2⟩ := restore hn
    simp only [Nat.shiftLeft_eq, size128] at ey2
    have vc := or_low (x := y2) (y := core.num.U128.wrapping_add n 1#u128) (k := 1) (v := m % 2 ^ 127 + q) (by omega) (by rw [r2]; split_ifs <;> omega)
    refine ⟨_, rfl, fun l hl => ?_⟩
    dsimp only
    rw [ea, eb, Array.set_val_eq, Array.set_val_eq, get_set _ _ _ _ (by simpa using hj), get_set _ _ _ _ (by simpa using hj)]
    by_cases c : l = j.val
    · simp only [c, if_true, Nat.lt_succ_self]
      have d4 : 2 ^ 47 * 2 ^ (k + 1) ∣ m % 2 ^ 127 * 2 := by rw [pow_succ 2 k, ← mul_assoc]; exact Nat.mul_dvd_mul_right d2 2
      unfold QuotAt
      rw [r1, vc, r2, vr, pow_succ 2 k, ← mul_assoc (X _ * _), h4]
      split_ifs
      · refine ⟨2 * q, _, by omega, by omega, pow_succ 2 k ▸ d4, ?_, by omega⟩
        exact shift_one h1 (by omega) eg (by rw [mul_assoc 2])
      · refine ⟨2 * q + 1, _, by omega, by omega, pow_succ 2 k ▸ d4, ?_, by omega⟩
        exact shift_one h1 (by omega) eg (by rw [add_mul (2 * q), mul_assoc 2]; clear h4; omega)
    · simp only [c, if_false]
      have := h l hl
      rwa [if_congr (show l < j.val ↔ l < j.val + 1 by omega) rfl rfl] at this
  · rintro it it' ⟨a, b⟩ e h
    simp only [quotients_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun l hl => by simpa [hl] using h l hl⟩
theorem quot_start {W : ℤ} {d : ℕ} (h0 : 0 ≤ W) (h1 : W < d * 2 ^ 81) (hd : d < 2 ^ 126) (i : I128) (hi : i.val = W / 2 ^ 81) (hi' lo o : U128)
    (hp : (hi'.val * 2 ^ 128 + lo.val : ℤ) = W % 2 ^ 256) (ho : o.val = lo.val * 2 ^ 47 % 2 ^ 128) : QuotAt W.toNat d 0 (IScalar.hcast .U128 i) o := by
  have := h128 i; have := lt128 lo
  exact ⟨0, o.val, rfl, by decide, by omega, by omega, by omega⟩
theorem quotients_spec (x : Std.Array wide.Wide 2#usize) (d : U128) (hd : d.val < 2 ^ 126) (W : ℕ → ℤ)
    (h : ∀ l (hl : l < x.val.length), wv x.val[l] = W l ∧ 0 ≤ W l ∧ W l < d.val * 2 ^ 81) :
    quotients x d 81#u32 ⦃ r => ∀ l < 2, (r.val[l]!).val = W l / d.val ⦄ := by
  obtain ⟨a0, a1, a2⟩ := h 0 (by simp)
  obtain ⟨b0, b1, b2⟩ := h 1 (by simp)
  have e81 : (81#u32).val = 81 := rfl
  unfold quotients quotients_loop0
  simp only [lift, bind_tc_ok]
  step as ⟨w, ew⟩
  step with down_spec w 81#u32 (by decide) (by decide) (by rw [ew, e81, abs_lt]; erw [a0]; omega) as ⟨i, ei⟩
  step as ⟨w', ew'⟩
  step with down_spec w' 81#u32 (by decide) (by decide) (by rw [ew', e81, abs_lt]; erw [b0]; omega) as ⟨i', ei'⟩
  step as ⟨v, ev⟩
  step as ⟨p1, p2, ep⟩
  step as ⟨n, en⟩
  step as ⟨o, eo⟩
  step as ⟨v', ev'⟩
  step as ⟨q1, q2, eq⟩
  step as ⟨n', en'⟩
  step as ⟨o', eo'⟩
  rw [show n.val = 47 by scalar_tac, Nat.shiftLeft_eq, size128] at eo
  rw [show n'.val = 47 by scalar_tac, Nat.shiftLeft_eq, size128] at eo'
  refine span_loop steps32 _ (fun k (s : Std.Array U128 2#usize × Std.Array U128 2#usize) =>
    ∀ l < 2, QuotAt (W l).toNat d.val k s.1.val[l]! s.2.val[l]!) _ _ _ _ (fun l hl => ?_) ?_ ?_
  · interval_cases l
    exacts [quot_start a1 a2 hd i (by rw [ei, ew]; erw [a0]) p1 p2 o (by rw [ep, ev]; erw [a0]) eo,
      quot_start b1 b2 hd i' (by rw [ei', ew']; erw [b0]) q1 q2 o' (by rw [eq, ev']; erw [b0]) eo']
  · rintro k it it' ⟨a, b⟩ - hk e h
    simp only [quotients_loop0.body, e, bind_tc_ok]
    step with quot_turn _ d hd k.val (by simpa using hk) a b h as ⟨a', b', h'⟩
    exact .inl ⟨_, rfl, h'⟩
  · rintro it it' ⟨a, b⟩ e h'
    simp only [quotients_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun l hl => ?_⟩
    obtain ⟨q, m, h1, -, h3, h4, h5⟩ := h' l hl
    have := lt128 b.val[l]!
    have w0 := (h l (by simpa using hl)).2.1
    rw [show max (0#u32).val (81#u32).val = 81 from rfl] at h3 h4
    dsimp only at h1 h4 h5
    have e : W l = (a.val[l]!).val + d.val * (q : ℤ) := by rw [mul_comm, ← Nat.cast_mul]; omega
    rw [e, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    omega
end Fx

end Refine.Pingo
