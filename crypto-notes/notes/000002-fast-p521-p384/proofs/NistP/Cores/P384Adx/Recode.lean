import NistP.Cores.P384Adx.Select
/-!
# [k] P: the recoding of the scalar
-/
set_option exponentiation.threshold 800
namespace NistP.Cores.P384Adx
open Isa NistP.Word NistP.Arith NistP.Shell NistP.Models.P384Adx

/-- `n - k`; the odd one `v` and the even one `u` of `k` and `n - k`; `n + u` in place of `v` if `u < 256`; the shift. -/
def recodeFn : Fn := ⟨6, [
   .op .sbb (.c 0xecec196accc52973) (.n 0) (.c 0), .op (.borrow 64) (.c 0xecec196accc52973) (.n 0) (.c 0),
   .op .sbb (.c 0x581a0db248b0a77a) (.n 1) (.n 7), .op (.borrow 64) (.c 0x581a0db248b0a77a) (.n 1) (.n 7),
   .op .sbb (.c 0xc7634d81f4372ddf) (.n 2) (.n 9), .op (.borrow 64) (.c 0xc7634d81f4372ddf) (.n 2) (.n 9),
   .op .sbb (.c 0xffffffffffffffff) (.n 3) (.n 11), .op (.borrow 64) (.c 0xffffffffffffffff) (.n 3) (.n 11),
   .op .sbb (.c 0xffffffffffffffff) (.n 4) (.n 13), .op (.borrow 64) (.c 0xffffffffffffffff) (.n 4) (.n 13),
   .op .sbb (.c 0xffffffffffffffff) (.n 5) (.n 15), .op (.borrow 64) (.c 0xffffffffffffffff) (.n 5) (.n 15),
   .cat [⟨.n 0, 0, 1⟩], .op .sub (.n 18) (.c 1) (.c 0),
   .op (.borrow 64) (.n 18) (.c 1) (.c 0), .op (.borrow 64) (.n 18) (.c 1) (.c 0),
   .op .mux (.n 20) (.n 6) (.n 0), .op .mux (.n 20) (.n 0) (.n 6),
   .op (.borrow 64) (.n 18) (.c 1) (.c 0), .op .add (.n 23) (.c 0xecec196accc52973) (.c 0),
   .op .mux (.n 24) (.n 8) (.n 1), .op .mux (.n 24) (.n 1) (.n 8),
   .op (.borrow 64) (.n 18) (.c 1) (.c 0), .op (.borrow 64) (.n 18) (.c 1) (.c 0),
   .op .mux (.n 28) (.n 10) (.n 2), .op .mux (.n 28) (.n 2) (.n 10),
   .op (.borrow 64) (.n 18) (.c 1) (.c 0), .op (.borrow 64) (.n 18) (.c 1) (.c 0),
   .op .mux (.n 32) (.n 12) (.n 3), .op .mux (.n 32) (.n 3) (.n 12),
   .op (.borrow 64) (.n 18) (.c 1) (.c 0), .op (.borrow 64) (.n 18) (.c 1) (.c 0),
   .op .mux (.n 36) (.n 14) (.n 4), .op .mux (.n 36) (.n 4) (.n 14),
   .op (.borrow 64) (.n 18) (.c 1) (.c 0), .op (.borrow 64) (.n 18) (.c 1) (.c 0),
   .op .mux (.n 40) (.n 16) (.n 5), .op .mux (.n 40) (.n 5) (.n 16),
   .cat [⟨.n 23, 8, 56⟩], .op .or (.n 27) (.n 44) (.c 0), .op .or (.n 31) (.n 45) (.c 0),
   .op .or (.n 35) (.n 46) (.c 0), .op .or (.n 39) (.n 47) (.c 0),
   .op .or (.n 43) (.n 48) (.c 0), .op (.borrow 64) (.n 49) (.c 1) (.c 0), .op .mux (.n 50) (.n 25) (.n 22),
   .op .mux (.n 50) (.c 0x581a0db248b0a77a) (.n 26), .op .mux (.n 50) (.c 0xc7634d81f4372ddf) (.n 30),
   .op .mux (.n 50) (.c 0xffffffffffffffff) (.n 34), .op .mux (.n 50) (.c 0xffffffffffffffff) (.n 38),
   .op .mux (.n 50) (.c 0xffffffffffffffff) (.n 42), .op (.borrow 64) (.n 49) (.c 1) (.c 0),
   .op .sbb (.c 0) (.c 0) (.n 57), .op .xor (.n 19) (.n 58) (.c 0),
   .cat [⟨.n 51, 1, 63⟩, ⟨.n 52, 0, 1⟩], .cat [⟨.n 52, 1, 63⟩, ⟨.n 53, 0, 1⟩],
   .cat [⟨.n 53, 1, 63⟩, ⟨.n 54, 0, 1⟩], .cat [⟨.n 54, 1, 63⟩, ⟨.n 55, 0, 1⟩],
   .cat [⟨.n 55, 1, 63⟩, ⟨.n 56, 0, 1⟩], .cat [⟨.n 56, 1, 63⟩, ⟨.c 1, 0, 1⟩]],
  [.n 60, .n 61, .n 62, .n 63, .n 64, .n 65, .n 59, .n 59]⟩

theorem atom_c (σ : Nat → W) (v : W) : (Atom.c v).eval σ = v := by rw [Atom.eval]
theorem atom_n (σ : Nat → W) (i : Nat) : (Atom.n i).eval σ = σ i := by rw [Atom.eval]
theorem sat_op {F σ i o a b c r} (h : Sat F σ i (.op o a b c :: r)) : σ i = o.eval (a.eval σ) (b.eval σ) (c.eval σ) := h.1
theorem sat_cat {F σ i l r} (h : Sat F σ i (.cat l :: r)) : σ i = catEval σ l := h.1
theorem sat_next {F σ i s r} (h : Sat F σ i (s :: r)) (hs : s.width = 1 := by rfl) : Sat F σ (i + 1) r := hs ▸ h.2

theorem swap_words {a b m l t v u : W} (hm : m = Op.eval .sub l 1 0) (hl : l.toNat ≤ 1) (h1 : t = Op.eval (.borrow 64) l 1 0)
    (h3 : v = Op.eval .mux t b a) (h4 : u = Op.eval .mux t a b) : (m = 0 → v = a ∧ u = b) ∧ (m = -1 → v = b ∧ u = a) := by
  subst hm h1 h3 h4
  obtain rfl | rfl : l = 0 ∨ l = 1 := (Nat.le_one_iff_eq_zero_or_eq_one.1 hl).imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq
  · exact ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, rfl⟩⟩
  · exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by decide)⟩

theorem sbb_pair {a b c r s : W} (h : r = Op.eval .sbb a b c) (h' : s = Op.eval (.borrow 64) a b c) (hc : c.toNat ≤ 1) :
    r.toNat + b.toNat + c.toNat = a.toNat + 18446744073709551616 * s.toNat ∧ s.toNat ≤ 1 := by
  subst h h'
  have := a.isLt; have := b.isLt
  simp only [Op.eval, BitVec.toNat_sub, and_one, ofBool_toNat, decide_eq_true_eq]
  split <;> omega

theorem or_zero {a b r : W} (h : r = Op.eval .or a b 0) : r.toNat = 0 ↔ a.toNat = 0 ∧ b.toNat = 0 := by
  subst h; simp only [Op.eval, BitVec.toNat_or, Nat.or_eq_zero_iff]

theorem half_words {σ : Nat → W} {r : W} {a b : Atom} (h : r = catEval σ [⟨a, 1, 63⟩, ⟨b, 0, 1⟩]) :
    r.toNat = (a.eval σ).toNat / 2 + 9223372036854775808 * ((b.eval σ).toNat % 2) := by
  have := n_cat h; have := (a.eval σ).isLt
  simp only [catNat, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.mul_zero, Nat.add_zero] at *
  omega

theorem half_nodes {σ : Nat → W} {r : W} {i j : Nat} (h : r = catEval σ [⟨.n i, 1, 63⟩, ⟨.n j, 0, 1⟩]) :
    r.toNat = (σ i).toNat / 2 + 9223372036854775808 * ((σ j).toNat % 2) := by
  have := half_words h; rwa [atom_n, atom_n] at this

theorem half_top {σ : Nat → W} {r : W} {i : Nat} (h : r = catEval σ [⟨.n i, 1, 63⟩, ⟨.c 1, 0, 1⟩]) :
    r.toNat = (σ i).toNat / 2 + 9223372036854775808 := by
  have := half_words h; rwa [atom_n, atom_c, show (1 : W).toNat % 2 = 1 from rfl, Nat.mul_one] at this

theorem low_bit {σ : Nat → W} {r : W} {i : Nat} (h : r = catEval σ [⟨.n i, 0, 1⟩]) : r.toNat = (σ i).toNat % 2 := by
  have := n_cat h
  simp only [catNat, Atom.eval, Nat.shiftRight_zero, Nat.reducePow, Nat.mul_zero, Nat.add_zero] at this; omega

theorem high_bits {σ : Nat → W} {r : W} {i : Nat} (h : r = catEval σ [⟨.n i, 8, 56⟩]) : r.toNat = (σ i).toNat / 256 := by
  have := n_cat h; have h2 := (σ i).isLt
  simp only [catNat, Atom.eval, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.mul_zero, Nat.add_zero] at this; omega

theorem parity_mask {a b m : W} (lo : b.toNat = a.toNat % 2) (hm : m = Op.eval .sub b 1 0) :
    (a.toNat % 2 = 1 ∧ m = 0) ∨ (a.toNat % 2 = 0 ∧ m = -1) := by
  have hm := n_sub hm
  rw [show (1 : W).toNat = 1 from rfl] at hm
  rcases Nat.mod_two_eq_zero_or_one a.toNat with h | h
  · exact .inr ⟨h, BitVec.eq_of_toNat_eq (show _ = 18446744073709551615 by omega)⟩
  · exact .inl ⟨h, BitVec.eq_of_toNat_eq (show _ = 0 by omega)⟩

theorem order_less {a0 a1 a2 a3 a4 a5 d0 d1 d2 d3 d4 d5 : W} {b0 b1 b2 b3 b4 b5 : Nat}
    (c0 : d0.toNat + a0.toNat + 0 = 17072048233947408755 + 18446744073709551616 * b0)
    (c1 : d1.toNat + a1.toNat + b0 = 6348401684107011962 + 18446744073709551616 * b1)
    (c2 : d2.toNat + a2.toNat + b1 = 14367412456785391071 + 18446744073709551616 * b2)
    (c3 : d3.toNat + a3.toNat + b2 = 18446744073709551615 + 18446744073709551616 * b3)
    (c4 : d4.toNat + a4.toNat + b3 = 18446744073709551615 + 18446744073709551616 * b4)
    (c5 : d5.toNat + a5.toNat + b4 = 18446744073709551615 + 18446744073709551616 * b5)
    (h : b5 ≤ 1) (h2 : wv [a0, a1, a2, a3, a4, a5] < params384.n) :
    wv [d0, d1, d2, d3, d4, d5] + wv [a0, a1, a2, a3, a4, a5] = params384.n := by
  have := d0.isLt; have := d1.isLt; have := d2.isLt; have := d3.isLt; have := d4.isLt; have := d5.isLt
  have hn : params384.n = 39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643 := rfl
  simp only [hn, val, Nat.reducePow, Nat.mul_zero, Nat.add_zero, Nat.mul_add, ← Nat.mul_assoc, Nat.reduceMul] at h2 ⊢
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h <;> subst h <;> omega

theorem order_plus {r u0 u1 u2 u3 u4 u5 : W} (h : r.toNat = (u0.toNat + 17072048233947408755) % 18446744073709551616)
    (z0 : u0.toNat / 256 = 0) (z1 : u1.toNat = 0) (z2 : u2.toNat = 0) (z3 : u3.toNat = 0) (z4 : u4.toNat = 0) (z5 : u5.toNat = 0) :
    wv [r, 6348401684107011962, 14367412456785391071, 18446744073709551615, 18446744073709551615, 18446744073709551615]
      = params384.n + wv [u0, u1, u2, u3, u4, u5] := by
  have hn : params384.n = 17072048233947408755 + 2 ^ 64 *
    wv [6348401684107011962, 14367412456785391071, 18446744073709551615, 18446744073709551615, 18446744073709551615] := by decide +kernel
  have : wv [u0, u1, u2, u3, u4, u5] = u0.toNat := by simp only [val, z1, z2, z3, z4, z5, Nat.mul_zero, Nat.add_zero]
  rw [hn, this, wv, val]
  omega

theorem away_small {K A U V n t : Nat} {q : Nat × Bool} {m : W} (sh : K = A / 2 + t) (e : A = n + U) (ev : q.1 = V) (en : n = V + U)
    (hu : U < 256) (hm : m = if !q.2 then -1 else 0) :
    K = (if n - q.1 < 2 ^ 8 then (2 * n - q.1, !q.2) else q).1 / 2 + t ∧ m = m ∧
      m = if (if n - q.1 < 2 ^ 8 then (2 * n - q.1, !q.2) else q).2 then -1 else 0 := by
  rw [ite_eq_left (by omega)]
  exact ⟨by simp only; omega, rfl, hm⟩

theorem away_large {K U V n t : Nat} {q : Nat × Bool} {m : W} (sh : K = V / 2 + t) (ev : q.1 = V) (en : n = V + U)
    (hu : ¬ U < 256) (hm : m = if q.2 then -1 else 0) :
    K = (if n - q.1 < 2 ^ 8 then (2 * n - q.1, !q.2) else q).1 / 2 + t ∧ m = m ∧
      m = if (if n - q.1 < 2 ^ 8 then (2 * n - q.1, !q.2) else q).2 then -1 else 0 := by
  rw [ite_eq_right (by omega)]
  exact ⟨by omega, rfl, hm⟩

theorem shifted {a0 a1 a2 a3 a4 a5 k0 k1 k2 k3 k4 k5 : W}
    (h0 : k0.toNat = a0.toNat / 2 + 9223372036854775808 * (a1.toNat % 2)) (h1 : k1.toNat = a1.toNat / 2 + 9223372036854775808 * (a2.toNat % 2))
    (h2 : k2.toNat = a2.toNat / 2 + 9223372036854775808 * (a3.toNat % 2)) (h3 : k3.toNat = a3.toNat / 2 + 9223372036854775808 * (a4.toNat % 2))
    (h4 : k4.toNat = a4.toNat / 2 + 9223372036854775808 * (a5.toNat % 2)) (h5 : k5.toNat = a5.toNat / 2 + 9223372036854775808) :
    wv [k0, k1, k2, k3, k4, k5] = wv [a0, a1, a2, a3, a4, a5] / 2 + 2 ^ 383 := by
  simp only [val, h0, h1, h2, h3, h4, h5, Nat.reducePow, Nat.mul_zero, Nat.add_zero]
  omega

theorem small_iff {u0 u1 u2 u3 u4 u5 : W} :
    wv [u0, u1, u2, u3, u4, u5] < 256 ↔
      u5.toNat = 0 ∧ u4.toNat = 0 ∧ u3.toNat = 0 ∧ u2.toNat = 0 ∧ u1.toNat = 0 ∧ u0.toNat / 256 = 0 := by
  simp only [val, Nat.reducePow, Nat.mul_zero, Nat.add_zero]
  omega

theorem recode_words (F : Calls) (x : List W) (h2 : wv (sub x 0 6) < params384.n) :
    wv (sub (recodeFn.eval F x) 0 6) = halved (wv (sub x 0 6)) ∧ (recodeFn.eval F x).getD 7 0 = (recodeFn.eval F x).getD 6 0 ∧
      (recodeFn.eval F x).getD 6 0 = if (recode (wv (sub x 0 6))).2 then -1 else 0 := by
  have hin := fun i h => recodeFn.nodes_in F x i h
  have hs := recodeFn.nodes_sat F x (by decide +kernel)
  unfold Fn.eval
  generalize recodeFn.nodes F.fn x = σ at hin hs
  have e0 : sub x 0 6 = seg σ 0 6 := seg_congr fun k hk => (hin _ (show 0 + k < 6 by omega)).symm
  rw [e0] at h2 ⊢
  change Sat F σ 6 recodeFn.body at hs
  unfold recodeFn at hs
  have d0 := sat_op hs; replace hs := sat_next hs; have b0 := sat_op hs; replace hs := sat_next hs; have d1 := sat_op hs; replace hs := sat_next hs; have b1 := sat_op hs; replace hs := sat_next hs
  have d2 := sat_op hs; replace hs := sat_next hs; have b2 := sat_op hs; replace hs := sat_next hs; have d3 := sat_op hs; replace hs := sat_next hs; have b3 := sat_op hs; replace hs := sat_next hs
  have d4 := sat_op hs; replace hs := sat_next hs; have b4 := sat_op hs; replace hs := sat_next hs; have d5 := sat_op hs; replace hs := sat_next hs; have b5 := sat_op hs; replace hs := sat_next hs
  have lo := sat_cat hs; replace hs := sat_next hs; have hm := sat_op hs; replace hs := sat_next hs; have t0 := sat_op hs; replace hs := sat_next hs; have s0 := sat_op hs; replace hs := sat_next hs
  have v0 := sat_op hs; replace hs := sat_next hs; have u0 := sat_op hs; replace hs := sat_next hs; have t1 := sat_op hs; replace hs := sat_next hs; have ad := sat_op hs; replace hs := sat_next hs
  have v1 := sat_op hs; replace hs := sat_next hs; have u1 := sat_op hs; replace hs := sat_next hs; have t2 := sat_op hs; replace hs := sat_next hs; have s2 := sat_op hs; replace hs := sat_next hs
  have v2 := sat_op hs; replace hs := sat_next hs; have u2 := sat_op hs; replace hs := sat_next hs; have t3 := sat_op hs; replace hs := sat_next hs; have s3 := sat_op hs; replace hs := sat_next hs
  have v3 := sat_op hs; replace hs := sat_next hs; have u3 := sat_op hs; replace hs := sat_next hs; have t4 := sat_op hs; replace hs := sat_next hs; have s4 := sat_op hs; replace hs := sat_next hs
  have v4 := sat_op hs; replace hs := sat_next hs; have u4 := sat_op hs; replace hs := sat_next hs; have t5 := sat_op hs; replace hs := sat_next hs; have s5 := sat_op hs; replace hs := sat_next hs
  have v5 := sat_op hs; replace hs := sat_next hs; have u5 := sat_op hs; replace hs := sat_next hs; have hi := sat_cat hs; replace hs := sat_next hs
  have o1 := sat_op hs; replace hs := sat_next hs; have o2 := sat_op hs; replace hs := sat_next hs; have o3 := sat_op hs; replace hs := sat_next hs; have o4 := sat_op hs; replace hs := sat_next hs
  have o5 := sat_op hs; replace hs := sat_next hs; have y := sat_op hs; replace hs := sat_next hs; have m0 := sat_op hs; replace hs := sat_next hs; have m1 := sat_op hs; replace hs := sat_next hs; have m2 := sat_op hs; replace hs := sat_next hs
  have m3 := sat_op hs; replace hs := sat_next hs; have m4 := sat_op hs; replace hs := sat_next hs; have m5 := sat_op hs; replace hs := sat_next hs; have z := sat_op hs; replace hs := sat_next hs
  have zm := sat_op hs; replace hs := sat_next hs; have sg := sat_op hs; replace hs := sat_next hs; have k0 := sat_cat hs; replace hs := sat_next hs; have k1 := sat_cat hs; replace hs := sat_next hs
  have k2 := sat_cat hs; replace hs := sat_next hs; have k3 := sat_cat hs; replace hs := sat_next hs; have k4 := sat_cat hs; replace hs := sat_next hs; have k5 := sat_cat hs; replace hs := sat_next hs
  clear hs hin e0
  simp only [atom_c, atom_n, Nat.reduceAdd] at *
  have c0 := sbb_pair d0 b0 (by decide)
  have c1 := sbb_pair d1 b1 c0.2
  have c2 := sbb_pair d2 b2 c1.2
  have c3 := sbb_pair d3 b3 c2.2
  have c4 := sbb_pair d4 b4 c3.2
  have c5 := sbb_pair d5 b5 c4.2
  have lo := low_bit lo
  have hi := high_bits hi
  have hm' := parity_mask lo hm
  have hm2 : (σ 18).toNat ≤ 1 := by clear * - lo; omega
  have w0 := swap_words hm hm2 t0 v0 u0
  have w1 := swap_words hm hm2 t1 v1 u1
  have w2 := swap_words hm hm2 t2 v2 u2
  have w3 := swap_words hm hm2 t3 v3 u3
  have w4 := swap_words hm hm2 t4 v4 u4
  have w5 := swap_words hm hm2 t5 v5 u5
  have ad := n_add ad
  have o1 := or_zero o1; have o2 := or_zero o2; have o3 := or_zero o3; have o4 := or_zero o4; have o5 := or_zero o5
  have k0 := half_nodes k0; have k1 := half_nodes k1; have k2 := half_nodes k2
  have k3 := half_nodes k3; have k4 := half_nodes k4; have k5 := half_top k5
  have d : wv [σ 6, σ 8, σ 10, σ 12, σ 14, σ 16] + wv (seg σ 0 6) = params384.n :=
    order_less c0.1 c1.1 c2.1 c3.1 c4.1 c5.1 c5.2 h2
  have par : wv (seg σ 0 6) % 2 = (σ 0).toNat % 2 := by
    simp only [seg, val, Nat.reducePow]; clear * -; omega
  have hodd : params384.n % 2 = 1 := by decide +kernel
  have odd : (makeOdd params384.n (wv (seg σ 0 6))).1 = wv [σ 22, σ 26, σ 30, σ 34, σ 38, σ 42] ∧
      params384.n = wv [σ 22, σ 26, σ 30, σ 34, σ 38, σ 42] + wv [σ 23, σ 27, σ 31, σ 35, σ 39, σ 43] ∧
      wv [σ 23, σ 27, σ 31, σ 35, σ 39, σ 43] % 2 = 0 ∧
      σ 19 = if (makeOdd params384.n (wv (seg σ 0 6))).2 then -1 else 0 := by
    unfold makeOdd
    rcases hm' with ⟨h, e⟩ | ⟨h, e⟩
    · rw [ite_eq_left (par.trans h), (w0.1 e).1, (w0.1 e).2, (w1.1 e).1, (w1.1 e).2, (w2.1 e).1, (w2.1 e).2, (w3.1 e).1, (w3.1 e).2, (w4.1 e).1, (w4.1 e).2, (w5.1 e).1, (w5.1 e).2]
      exact ⟨rfl, by change _ = wv (seg σ 0 6) + _; clear * - d; omega, by clear * - d par h hodd; omega, e⟩
    · rw [ite_eq_right (by clear * - par h; omega), (w0.2 e).1, (w0.2 e).2, (w1.2 e).1, (w1.2 e).2, (w2.2 e).1, (w2.2 e).2, (w3.2 e).1, (w3.2 e).2, (w4.2 e).1, (w4.2 e).2, (w5.2 e).1, (w5.2 e).2]
      exact ⟨by clear * - d; simp only; omega, d.symm, par.trans h, e⟩
  obtain ⟨ev, en, eu, es⟩ := odd
  clear d par hm' hm2 w0 w1 w2 w3 w4 w5 c0 c1 c2 c3 c4 c5 h2 d0 d1 d2 d3 d4 d5 b0 b1 b2 b3 b4 b5 t0 s0 v0 u0 t1 v1 u1 t2 s2 v2 u2 t3 s3 v3 u3 t4 s4 v4 u4 t5 s5 v5 u5
  have sh := shifted k0 k1 k2 k3 k4 k5
  have sm : wv [σ 23, σ 27, σ 31, σ 35, σ 39, σ 43] < 256 ↔ (σ 49).toNat = 0 := by rw [small_iff, o5, o4, o3, o2, o1, hi]
  clear k0 k1 k2 k3 k4 k5 lo hm
  change wv [σ 60, σ 61, σ 62, σ 63, σ 64, σ 65] = _ ∧ σ 59 = σ 59 ∧ σ 59 = _
  unfold halved recode makeOddAway
  generalize makeOdd params384.n (wv (seg σ 0 6)) = q at ev es
  simp only [Op.eval] at m0 m1 m2 m3 m4 m5 y z zm sg
  have op := @order_plus (σ 25) (σ 23) (σ 27) (σ 31) (σ 35) (σ 39) (σ 43) ad
  generalize params384.n = n at en op ⊢
  generalize 2 ^ 383 = t at sh ⊢
  dsimp only
  generalize wv [σ 60, σ 61, σ 62, σ 63, σ 64, σ 65] = K at sh ⊢
  by_cases h : σ 49 = 0
  · have h' : (σ 49).toNat = 0 := by rw [h]; rfl
    have hu := sm.2 h'
    rw [h] at y z
    rw [ite_eq_right (by rw [y]; decide)] at m0 m1 m2 m3 m4 m5
    rw [z] at zm
    have e : wv [σ 51, σ 52, σ 53, σ 54, σ 55, σ 56] = n + wv [σ 23, σ 27, σ 31, σ 35, σ 39, σ 43] := by
      obtain ⟨z5, z4, z3, z2, z1, z0⟩ := small_iff.1 hu
      rw [m0, m1, m2, m3, m4, m5]
      exact op z0 z1 z2 z3 z4 z5
    refine away_small sh e ev en hu ?_
    rw [sg, zm, es]; cases q.2 <;> rfl
  · have h' : (σ 49).toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
    have hu := mt sm.1 h'
    have z' : σ 57 = 0 := by
      have := (σ 49).isLt
      rw [z, decide_eq_false (by change ¬ _ < 1 + 0; clear * - this h'; omega)]; rfl
    rw [ite_eq_left (y.trans (z.symm.trans z'))] at m0 m1 m2 m3 m4 m5
    rw [z'] at zm
    rewrite [m0, m1, m2, m3, m4, m5] at sh
    refine away_large sh ev en hu ?_
    rw [sg, zm, es]; cases q.2 <;> rfl

def RecodesWindows (a b : List (ZMod params384.p)) : Prop :=
  (b.getD 0 0).val = halved (a.getD 0 0).val ∧ b.getD 1 0 = if (recode (a.getD 0 0).val).2 then 1 else 0

theorem halved_lt {k : Nat} (h : k < params384.n) : halved k < params384.p := by
  have hn : params384.n = 39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643 := rfl
  change _ < pp
  unfold halved recode makeOddAway makeOdd
  simp only [pp, hn] at *
  split <;> split <;> simp only at * <;> omega

theorem recode_meets (F : Calls) :
    Meets params384.p (baseIn params384.n fmt384) digitsSide (recodeFn.eval F) RecodesWindows := by
  intro x hx
  have ek : (limbs 64 0 6).val [] x = (wv (sub x 0 6) : Nat) := limbs_val x (by decide) fun _ _ => rfl
  have hk := hx.2.1 _ (List.mem_singleton_self _)
  change 1 ≤ (limbs 64 0 6).val [] x ∧ (limbs 64 0 6).val [] x ≤ (params384.n : Int) - 1 at hk
  rw [ek] at hk
  have h2 : wv (sub x 0 6) < params384.n := by omega
  obtain ⟨e1, e7, e6⟩ := recode_words F x h2
  generalize recodeFn.eval F x = y at *
  have eK : (limbs 64 0 6).val digitsSide.words y = (halved (wv (sub x 0 6)) : Nat) := by
    rw [limbs_val y (by decide) fun j hj => digits_lo (by omega), e1]
  have i6 : digitsSide.words.int y 6 = if (recode (wv (sub x 0 6))).2 then -1 else 0 := by
    rw [Ranges.int_lt _ _ (by decide), e6]; cases (recode (wv (sub x 0 6))).2 <;> rfl
  have i7 : digitsSide.words.int y 7 = digitsSide.words.int y 6 := by
    rw [Ranges.int_lt _ _ (by decide), Ranges.int_lt _ _ (by decide), e7]; rfl
  have hl := halved_lt h2
  have ea : (((baseIn params384.n fmt384).res params384.p x).getD 0 0).val = wv (sub x 0 6) := by
    change (((limbs 64 0 6).val [] x : Int) : ZMod params384.p).val = _
    rw [ek, Int.cast_natCast, ZMod.val_cast_of_lt (n := params384.p) (h2.trans (by decide +kernel))]
  refine ⟨⟨?_, ?_, fun e he => (nomatch he), fun e he => (nomatch he)⟩, ?_, ?_⟩
  · intro e he
    have : digitsSide.words.int y 6 ≤ 0 := by rw [i6]; split <;> omega
    rcases List.mem_cons.1 he with rfl | he
    · exact this
    · obtain rfl := List.mem_singleton.1 he; exact i7 ▸ this
  · intro e he
    rcases List.mem_cons.1 he with rfl | he
    · rw [canon, eK]; change (0 : Int) ≤ _ ∧ _ ≤ (params384.p : Int) - 1; omega
    · obtain rfl := List.mem_singleton.1 he
      simp only [Fe.val, i7]; omega
  · rw [ea]
    change (((limbs 64 0 6).val digitsSide.words y : Int) : ZMod params384.p).val = _
    rw [eK, Int.cast_natCast, ZMod.val_cast_of_lt (n := params384.p) hl]
  · rw [ea]
    change ((-1 * digitsSide.words.int y 6 + 0 : Int) : ZMod params384.p) = _
    rw [i6]; cases (recode (wv (sub x 0 6))).2 <;> simp

end NistP.Cores.P384Adx
