import CellSpec.CellRelation
/-! The BLAKE3 compression and the product in GF(2^64) on natural numbers, in a form that the kernel evaluates fast, each proved
equal to the definition that the model uses. -/
namespace KernelBlake3
open TowerField Leaf BlakeCompression RowChecker
variable {α : Type}

/-- k x, with x evaluated first -/
noncomputable def force (x : Nat) (k : Nat → α) : α := Nat.rec (motive := fun _ => α) (k 0) (fun n _ => k n.succ) x
theorem force_eq (x : Nat) (k : Nat → α) : force x k = k x := by cases x <;> rfl

def lo (x : Nat) : Nat := Nat.land x (nat_lit 4294967295)
/-- the rotation of a 32-bit word, read off two copies of the word side by side -/
def rot (x r : Nat) : Nat := Nat.land (Nat.shiftRight (Nat.mul x (nat_lit 4294967297)) r) (nat_lit 4294967295)
theorem lo_eq (x : Nat) : lo x = x % 2 ^ 32 := Nat.and_two_pow_sub_one_eq_mod x 32
theorem add2 (a b : W) : lo (Nat.add a.toNat b.toNat) = (a + b).toNat := by rw [lo_eq, BitVec.toNat_add]; rfl
theorem add3 (a b c : W) : lo (Nat.add (Nat.add a.toNat b.toNat) c.toNat) = (a + b + c).toNat := by
  rw [lo_eq, BitVec.toNat_add, BitVec.toNat_add, Nat.mod_add_mod]; rfl
theorem rot_eq (a b : W) (r : Nat) (h : r = 16 ∨ r = 12 ∨ r = 8 ∨ r = 7) :
    rot (Nat.xor a.toNat b.toNat) r = ((a ^^^ b).rotateRight r).toNat := by
  show lo ((((a ^^^ b).toNat * 4294967297) >>> r)) = _
  generalize a ^^^ b = v
  have := v.isLt
  have k : ∀ r ≤ 32, v.toNat >>> r ||| v.toNat % 2 ^ r * 2 ^ (32 - r) = v.toNat % 2 ^ r * 2 ^ (32 - r) + v.toNat >>> r := fun r hr => by
    rw [Nat.or_comm, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt]
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), ← Nat.pow_add, Nat.sub_add_cancel hr]; exact this
  rw [lo_eq, BitVec.toNat_rotateRight]
  rcases h with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceMod, Nat.reduceSub, Nat.shiftLeft_eq]
  · rw [show v.toNat * 2 ^ 16 % 2 ^ 32 = v.toNat % 2 ^ 16 * 2 ^ (32 - 16) by omega, k 16 (by omega)]
    simp only [Nat.shiftRight_eq_div_pow]
    rw [show v.toNat * 4294967297 / 2 ^ 16 = v.toNat / 2 ^ 16 * 2 ^ 32 + (v.toNat % 2 ^ 16 * 2 ^ 16 + v.toNat / 2 ^ 16) by omega, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · rw [show v.toNat * 2 ^ 20 % 2 ^ 32 = v.toNat % 2 ^ 12 * 2 ^ (32 - 12) by omega, k 12 (by omega)]
    simp only [Nat.shiftRight_eq_div_pow]
    rw [show v.toNat * 4294967297 / 2 ^ 12 = v.toNat / 2 ^ 12 * 2 ^ 32 + (v.toNat % 2 ^ 12 * 2 ^ 20 + v.toNat / 2 ^ 12) by omega, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · rw [show v.toNat * 2 ^ 24 % 2 ^ 32 = v.toNat % 2 ^ 8 * 2 ^ (32 - 8) by omega, k 8 (by omega)]
    simp only [Nat.shiftRight_eq_div_pow]
    rw [show v.toNat * 4294967297 / 2 ^ 8 = v.toNat / 2 ^ 8 * 2 ^ 32 + (v.toNat % 2 ^ 8 * 2 ^ 24 + v.toNat / 2 ^ 8) by omega, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · rw [show v.toNat * 2 ^ 25 % 2 ^ 32 = v.toNat % 2 ^ 7 * 2 ^ (32 - 7) by omega, k 7 (by omega)]
    simp only [Nat.shiftRight_eq_div_pow]
    rw [show v.toNat * 4294967297 / 2 ^ 7 = v.toNat / 2 ^ 7 * 2 ^ 32 + (v.toNat % 2 ^ 7 * 2 ^ 25 + v.toNat / 2 ^ 7) by omega, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

noncomputable def gN (a b c d x y : Nat) (k : Nat → Nat → Nat → Nat → α) : α :=
  force (lo (Nat.add (Nat.add a b) x)) fun a => force (rot (Nat.xor d a) (nat_lit 16)) fun d =>
  force (lo (Nat.add c d)) fun c => force (rot (Nat.xor b c) (nat_lit 12)) fun b =>
  force (lo (Nat.add (Nat.add a b) y)) fun a => force (rot (Nat.xor d a) (nat_lit 8)) fun d =>
  force (lo (Nat.add c d)) fun c => force (rot (Nat.xor b c) (nat_lit 7)) fun b => k a b c d
/-- the quarter round on four words -/
def gq (a b c d x y : W) : W × W × W × W :=
  let a := a + b + x; let d := (d ^^^ a).rotateRight 16; let c := c + d; let b := (b ^^^ c).rotateRight 12
  let a := a + b + y; let d := (d ^^^ a).rotateRight 8; let c := c + d; let b := (b ^^^ c).rotateRight 7
  (a, b, c, d)
theorem gN_eq (a b c d x y : W) (k : Nat → Nat → Nat → Nat → α) : gN a.toNat b.toNat c.toNat d.toNat x.toNat y.toNat k =
    k (gq a b c d x y).1.toNat (gq a b c d x y).2.1.toNat (gq a b c d x y).2.2.1.toNat (gq a b c d x y).2.2.2.toNat := by
  unfold gN
  rw [force_eq, add3, force_eq, rot_eq _ _ _ (.inl rfl), force_eq, add2, force_eq, rot_eq _ _ _ (.inr (.inl rfl)),
    force_eq, add3, force_eq, rot_eq _ _ _ (.inr (.inr (.inl rfl))), force_eq, add2, force_eq, rot_eq _ _ _ (.inr (.inr (.inr rfl)))]
  rfl

abbrev K16 (α : Type) := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α
noncomputable def roundN (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : Nat) (k : K16 α) : α :=
  gN s0 s4 s8 s12 m0 m1 fun s0 s4 s8 s12 =>
  gN s1 s5 s9 s13 m2 m3 fun s1 s5 s9 s13 =>
  gN s2 s6 s10 s14 m4 m5 fun s2 s6 s10 s14 =>
  gN s3 s7 s11 s15 m6 m7 fun s3 s7 s11 s15 =>
  gN s0 s5 s10 s15 m8 m9 fun s0 s5 s10 s15 =>
  gN s1 s6 s11 s12 m10 m11 fun s1 s6 s11 s12 =>
  gN s2 s7 s8 s13 m12 m13 fun s2 s7 s8 s13 =>
  gN s3 s4 s9 s14 m14 m15 fun s3 s4 s9 s14 =>
  k s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15
noncomputable def roundsN (n : Nat) : (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : Nat) → K16 α → α :=
  Nat.rec (motive := fun _ => (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : Nat) → K16 α → α)
    (fun s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k => k s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15)
    (fun _ rest s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 k =>
      roundN s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 fun s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 =>
      rest s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 m2 m6 m3 m10 m7 m0 m4 m13 m1 m11 m12 m5 m9 m14 m15 m8 k) n
def app (k : K16 α) (l : List W) : α := k (rd l 0).toNat (rd l 1).toNat (rd l 2).toNat (rd l 3).toNat (rd l 4).toNat (rd l 5).toNat (rd l 6).toNat (rd l 7).toNat (rd l 8).toNat (rd l 9).toNat (rd l 10).toNat (rd l 11).toNat (rd l 12).toNat (rd l 13).toNat (rd l 14).toNat (rd l 15).toNat
section
variable (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 x y : W)
theorem g0 : g [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] 0 4 8 12 x y =
    [(gq s0 s4 s8 s12 x y).1, s1, s2, s3, (gq s0 s4 s8 s12 x y).2.1, s5, s6, s7, (gq s0 s4 s8 s12 x y).2.2.1, s9, s10, s11, (gq s0 s4 s8 s12 x y).2.2.2, s13, s14, s15] := rfl
theorem g1 : g [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] 1 5 9 13 x y =
    [s0, (gq s1 s5 s9 s13 x y).1, s2, s3, s4, (gq s1 s5 s9 s13 x y).2.1, s6, s7, s8, (gq s1 s5 s9 s13 x y).2.2.1, s10, s11, s12, (gq s1 s5 s9 s13 x y).2.2.2, s14, s15] := rfl
theorem g2 : g [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] 2 6 10 14 x y =
    [s0, s1, (gq s2 s6 s10 s14 x y).1, s3, s4, s5, (gq s2 s6 s10 s14 x y).2.1, s7, s8, s9, (gq s2 s6 s10 s14 x y).2.2.1, s11, s12, s13, (gq s2 s6 s10 s14 x y).2.2.2, s15] := rfl
theorem g3 : g [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] 3 7 11 15 x y =
    [s0, s1, s2, (gq s3 s7 s11 s15 x y).1, s4, s5, s6, (gq s3 s7 s11 s15 x y).2.1, s8, s9, s10, (gq s3 s7 s11 s15 x y).2.2.1, s12, s13, s14, (gq s3 s7 s11 s15 x y).2.2.2] := rfl
theorem g4 : g [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] 0 5 10 15 x y =
    [(gq s0 s5 s10 s15 x y).1, s1, s2, s3, s4, (gq s0 s5 s10 s15 x y).2.1, s6, s7, s8, s9, (gq s0 s5 s10 s15 x y).2.2.1, s11, s12, s13, s14, (gq s0 s5 s10 s15 x y).2.2.2] := rfl
theorem g5 : g [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] 1 6 11 12 x y =
    [s0, (gq s1 s6 s11 s12 x y).1, s2, s3, s4, s5, (gq s1 s6 s11 s12 x y).2.1, s7, s8, s9, s10, (gq s1 s6 s11 s12 x y).2.2.1, (gq s1 s6 s11 s12 x y).2.2.2, s13, s14, s15] := rfl
theorem g6 : g [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] 2 7 8 13 x y =
    [s0, s1, (gq s2 s7 s8 s13 x y).1, s3, s4, s5, s6, (gq s2 s7 s8 s13 x y).2.1, (gq s2 s7 s8 s13 x y).2.2.1, s9, s10, s11, s12, (gq s2 s7 s8 s13 x y).2.2.2, s14, s15] := rfl
theorem g7 : g [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] 3 4 9 14 x y =
    [s0, s1, s2, (gq s3 s4 s9 s14 x y).1, (gq s3 s4 s9 s14 x y).2.1, s5, s6, s7, s8, (gq s3 s4 s9 s14 x y).2.2.1, s10, s11, s12, s13, (gq s3 s4 s9 s14 x y).2.2.2, s15] := rfl
theorem round_eq : ∃ t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 : W,
    round [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15] = [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15] ∧
    ∀ k : K16 α, roundN s0.toNat s1.toNat s2.toNat s3.toNat s4.toNat s5.toNat s6.toNat s7.toNat s8.toNat s9.toNat s10.toNat s11.toNat s12.toNat s13.toNat s14.toNat s15.toNat m0.toNat m1.toNat m2.toNat m3.toNat m4.toNat m5.toNat m6.toNat m7.toNat m8.toNat m9.toNat m10.toNat m11.toNat m12.toNat m13.toNat m14.toNat m15.toNat k = k t0.toNat t1.toNat t2.toNat t3.toNat t4.toNat t5.toNat t6.toNat t7.toNat t8.toNat t9.toNat t10.toNat t11.toNat t12.toNat t13.toNat t14.toNat t15.toNat :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, by simp only [round, g0, g1, g2, g3, g4, g5, g6, g7, rd, List.getD_cons_succ, List.getD_cons_zero]; rfl,
    fun k => by simp only [roundN, gN_eq]⟩
end
theorem rounds_eq (k : K16 α) : ∀ n (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : W),
    roundsN n s0.toNat s1.toNat s2.toNat s3.toNat s4.toNat s5.toNat s6.toNat s7.toNat s8.toNat s9.toNat s10.toNat s11.toNat s12.toNat s13.toNat s14.toNat s15.toNat m0.toNat m1.toNat m2.toNat m3.toNat m4.toNat m5.toNat m6.toNat m7.toNat m8.toNat m9.toNat m10.toNat m11.toNat m12.toNat m13.toNat m14.toNat m15.toNat k = app k (rounds n [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15])
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | n+1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15 => by
    obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, e, f⟩ := round_eq (α := α) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
    rw [rounds, e]; exact (f _).trans (rounds_eq k n ..)

def hi (x : Nat) : Nat := Nat.shiftRight x (nat_lit 32)
/-- the seven rounds on a key of four words and a block of eight -/
noncomputable def core (t : K) (len fl : Nat) (z : Dg) (m : List K) (k : (c0 c1 c2 c3 c4 c5 c6 c7 : Nat) → K16 α) : α :=
  force z.a.toNat fun a => force z.b.toNat fun b => force z.c.toNat fun c => force z.d.toNat fun d => force t.toNat fun t =>
  force (m.getD 0 0).toNat fun w0 => force (m.getD 1 0).toNat fun w1 => force (m.getD 2 0).toNat fun w2 => force (m.getD 3 0).toNat fun w3 => force (m.getD 4 0).toNat fun w4 => force (m.getD 5 0).toNat fun w5 => force (m.getD 6 0).toNat fun w6 => force (m.getD 7 0).toNat fun w7 =>
  roundsN 7 (lo a) (hi a) (lo b) (hi b) (lo c) (hi c) (lo d) (hi d) (nat_lit 0x6A09E667) (nat_lit 0xBB67AE85) (nat_lit 0x3C6EF372) (nat_lit 0xA54FF53A)
    (lo t) (hi t) (lo len) (lo fl) (lo w0) (hi w0) (lo w1) (hi w1) (lo w2) (hi w2) (lo w3) (hi w3) (lo w4) (hi w4) (lo w5) (hi w5) (lo w6) (hi w6) (lo w7) (hi w7)
    (k (lo a) (hi a) (lo b) (hi b) (lo c) (hi c) (lo d) (hi d))
/-- four 64-bit words from eight pairs of 32-bit words, each pair added bit by bit -/
noncomputable def pack (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : Nat) : Dg :=
  force (Nat.lor (Nat.shiftLeft (Nat.xor a1 b1) (nat_lit 32)) (Nat.xor a0 b0)) fun x0 =>
  force (Nat.lor (Nat.shiftLeft (Nat.xor a3 b3) (nat_lit 32)) (Nat.xor a2 b2)) fun x1 =>
  force (Nat.lor (Nat.shiftLeft (Nat.xor a5 b5) (nat_lit 32)) (Nat.xor a4 b4)) fun x2 =>
  force (Nat.lor (Nat.shiftLeft (Nat.xor a7 b7) (nat_lit 32)) (Nat.xor a6 b6)) fun x3 =>
  ⟨.ofNat 64 x0, .ofNat 64 x1, .ofNat 64 x2, .ofNat 64 x3⟩
noncomputable def cmpN (t : K) (len fl : Nat) (c : Dg) (m : List K) : Dg :=
  core t len fl c m fun _ _ _ _ _ _ _ _ s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 => pack s0 s8 s1 s9 s2 s10 s3 s11 s4 s12 s5 s13 s6 s14 s7 s15
noncomputable def cmpHiN (t : K) (len fl : Nat) (c : Dg) (m : List K) : Dg :=
  core t len fl c m fun c0 c1 c2 c3 c4 c5 c6 c7 _ _ _ _ _ _ _ _ s8 s9 s10 s11 s12 s13 s14 s15 => pack s8 c0 s9 c1 s10 c2 s11 c3 s12 c4 s13 c5 s14 c6 s15 c7

theorem lo_w (x : K) : lo x.toNat = (x.extractLsb' 0 32).toNat := by rw [lo_eq]; simp
theorem hi_w (x : K) : hi x.toNat = (x.extractLsb' 32 32).toNat := by
  have := x.isLt
  show x.toNat >>> 32 = _; rw [BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt (by rw [Nat.shiftRight_eq_div_pow]; omega)]
theorem lo_n (n : Nat) : lo n = (BitVec.ofNat 32 n).toNat := lo_eq n
theorem core_eq (t len fl c m) (k : (c0 c1 c2 c3 c4 c5 c6 c7 : Nat) → K16 α) : core t len fl c m k =
    app (k (rd (flat c.l) 0).toNat (rd (flat c.l) 1).toNat (rd (flat c.l) 2).toNat (rd (flat c.l) 3).toNat (rd (flat c.l) 4).toNat (rd (flat c.l) 5).toNat (rd (flat c.l) 6).toNat (rd (flat c.l) 7).toNat)
      (rounds 7 (flat c.l ++ IV.take 4 ++ [t.extractLsb' 0 32, t.extractLsb' 32 32, .ofNat 32 len, .ofNat 32 fl]) (flat ((List.range 8).map (m.getD · 0)))) := by
  simp only [core, force_eq, lo_w, hi_w]
  rw [lo_n len, lo_n fl]
  exact rounds_eq _ 7 _ _ _ _ _ _ _ _ 0x6A09E667#32 0xBB67AE85#32 0x3C6EF372#32 0xA54FF53A#32 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 
theorem word (a b c d : W) : BitVec.ofNat 64 (Nat.lor (Nat.shiftLeft (Nat.xor c.toNat d.toNat) 32) (Nat.xor a.toNat b.toNat)) = (c ^^^ d) ++ (a ^^^ b) := by
  apply BitVec.eq_of_toNat_eq
  have := ((c ^^^ d) ++ (a ^^^ b)).isLt
  rw [BitVec.toNat_append] at this ⊢
  exact Nat.mod_eq_of_lt this
theorem cmp_eq : cmp = cmpN := by
  funext t len fl c m
  rw [cmpN, core_eq]; simp only [app, pack, force_eq, word]; unfold cmp; rfl
theorem cmpHi_eq : Cell.cmpHi = cmpHiN := by
  funext t len fl c m
  rw [cmpHiN, core_eq]; simp only [app, pack, force_eq, word]; unfold Cell.cmpHi; rfl

/-- n steps of shift and add: a is multiplied by x, b loses its lowest bit -/
noncomputable def mulN (n : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ s => s) (fun _ rest a b s =>
    force (Nat.xor s (Nat.mul a (Nat.land b (nat_lit 1)))) fun s =>
    force (Nat.xor (Nat.land (Nat.shiftLeft a (nat_lit 1)) (nat_lit 18446744073709551615)) (Nat.mul (nat_lit 27) (Nat.shiftRight a (nat_lit 63)))) fun a =>
    force (Nat.shiftRight b (nat_lit 1)) fun b => rest a b s) n
noncomputable def kmulN (a b : K) : K := force b.toNat fun b => force a.toNat fun a =>
  force (Nat.rec (motive := fun _ => Nat) (nat_lit 0) (fun _ _ => mulN 64 a b (nat_lit 0)) b) (.ofNat 64)
theorem xt_eq (a : K) : Nat.xor (Nat.land (Nat.shiftLeft a.toNat 1) 18446744073709551615) (Nat.mul 27 (Nat.shiftRight a.toNat 63)) = (xt a).toNat := by
  have := a.isLt
  rw [xt, BitVec.toNat_xor, BitVec.toNat_shiftLeft, ← Nat.and_two_pow_sub_one_eq_mod, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  show _ ^^^ 27 * (a.toNat >>> 63) = _
  rw [Nat.shiftRight_eq_div_pow]
  by_cases h : a.toNat / 2 ^ 63 % 2 = 1
  · rw [show a.toNat / 2 ^ 63 = 1 by omega]; rfl
  · rw [show a.toNat / 2 ^ 63 = 0 by omega]; rfl
theorem mulN_succ (n a b s) : mulN (n + 1) a b s = mulN n (Nat.xor (Nat.land (Nat.shiftLeft a 1) 18446744073709551615) (Nat.mul 27 (Nat.shiftRight a 63)))
    (Nat.shiftRight b 1) (Nat.xor s (Nat.mul a (Nat.land b 1))) := by
  unfold mulN; simp only [force_eq]
theorem mulN_eq (b : K) : ∀ n (a : K) i (s : K), mulN n a.toNat (b.toNat >>> i) s.toNat = (s ^^^ go b n a i).toNat
  | 0, _, _, s => by rw [go, BitVec.xor_zero]; rfl
  | n+1, a, i, s => by
    have e : Nat.xor s.toNat (Nat.mul a.toNat (Nat.land (b.toNat >>> i) 1)) = (s ^^^ if b.getLsbD i then a else 0#64).toNat := by
      rw [BitVec.toNat_xor, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      show _ ^^^ a.toNat * (b.toNat >>> i &&& 1) = _
      rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
      rcases Nat.mod_two_eq_zero_or_one (b.toNat / 2 ^ i) with h | h <;> simp [h]
    rw [mulN_succ, go, ← BitVec.xor_assoc, ← mulN_eq b n (xt a) (i + 1), ← e, ← xt_eq]; rfl
theorem go_zero : ∀ n a i, go 0#64 n a i = 0#64
  | 0, _, _ => rfl
  | n+1, a, i => by simp [go, go_zero n]
theorem kmul_eq : kmul = kmulN := by
  funext a b
  unfold kmul; simp only [kmulN, force_eq]
  cases h : b.toNat with
  | zero => rw [show b = 0#64 from BitVec.eq_of_toNat_eq h, go_zero]; rfl
  | succ n =>
    have := mulN_eq b 64 a 0 0#64
    rw [BitVec.zero_xor, Nat.shiftRight_zero, h] at this
    show _ = BitVec.ofNat 64 (mulN 64 a.toNat (n + 1) (0#64).toNat)
    rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
end KernelBlake3
#print axioms KernelBlake3.cmp_eq
#print axioms KernelBlake3.cmpHi_eq
#print axioms KernelBlake3.kmul_eq
