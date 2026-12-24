import LedgerRules.QuadSlotBytes
/-! k = GF(2)[X]/(X^64+X^4+X^3+X+1) on 64-bit words: the products that the hidden child's terms use; bits; the comparator. -/
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.ChildRowRelation
def tb (x : U) (n : Nat) : Bool := x.toNat.testBit n
def xt (x : U) : U := x <<< 1 ^^^ if tb x 63 then 0x1b else 0
def xp (c : U) : Nat → U | 0 => c | n+1 => xt (xp c n)
def sumB (f : Nat → U) (y : U) : Nat → U | 0 => 0 | n+1 => (if tb y n then f n else 0) ^^^ sumB f y n
def km (c y : U) : U := sumB (xp c) y 64
theorem tb_xor (a b n) : tb (a ^^^ b) n = (tb a n ^^ tb b n) := by simp [tb]
theorem tb_and (a b n) : tb (a &&& b) n = (tb a n && tb b n) := by simp [tb]
theorem tb_or (a b n) : tb (a ||| b) n = (tb a n || tb b n) := by simp [tb]
theorem tb_zero (n) : tb 0 n = false := by simp [tb]
theorem tb_hi (x : U) {n} (h : 64 ≤ n) : tb x n = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by omega) h))
def Lin (g : U → U) : Prop := ∀ a b, g (a ^^^ b) = g a ^^^ g b
def eb (i : Nat) : U := .ofNat (2^i)
theorem tb_dec (y : U) (j) : ∀ n, n ≤ 64 → tb (sumB eb y n) j = (decide (j < n) && tb y j)
  | 0, _ => by simp [sumB, tb]
  | n+1, h => by
    have e : tb (eb n) j = decide (n = j) := by
      rw [tb, eb, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) h), Nat.testBit_two_pow]
    rw [sumB, tb_xor, tb_dec y j n (by omega)]
    by_cases q : n = j
    · subst q; cases t : tb y n <;> simp [e, tb_zero]
    · have : (j < n + 1) = (j < n) := propext (by omega)
      cases tb y n <;> simp [e, q, tb_zero, this]
theorem dec (y : U) : sumB eb y 64 = y := UInt64.toNat_inj.1 (Nat.eq_of_testBit_eq fun j => by
  refine (tb_dec y j 64 (Nat.le_refl _)).trans ?_
  by_cases h : j < 64
  · simp [h, tb]
  · have := tb_hi y (Nat.le_of_not_lt h); simp [h]; exact this)
theorem ext {g h : U → U} (a : Lin g) (b : Lin h) (e : ∀ i, i < 64 → g (eb i) = h (eb i)) (y) : g y = h y := by
  have z : ∀ {g}, Lin g → g 0 = 0 := fun {g} a => by simpa using a 0 0
  have : ∀ n, n ≤ 64 → g (sumB eb y n) = h (sumB eb y n) := by
    intro n
    induction n with
    | zero => intro _; exact (z a).trans (z b).symm
    | succ n ih => intro l; rw [sumB, a, b, ih (by omega)]; split <;> simp [e n l, z a, z b]
  exact dec y ▸ this 64 (Nat.le_refl _)
theorem xx (a b : U) : a ^^^ b ^^^ b = a := by simp [UInt64.xor_assoc]
theorem Lin.xor {g h} (a : Lin g) (b : Lin h) : Lin fun y => g y ^^^ h y := fun u v => by simp only [a u v, b u v]; ac_rfl
theorem km_lin (c) : Lin (km c) := fun a b => by
  unfold km; generalize 64 = n
  induction n with
  | zero => simp [sumB]
  | succ n ih =>
    simp only [sumB, ih, tb_xor]
    cases tb a n <;> cases tb b n <;> simp <;> first | ac_rfl | (rw [← xx (sumB _ a n ^^^ _) (xp c n)]; ac_rfl)
theorem Lin.comp {g h} (a : Lin g) (b : Lin h) : Lin fun y => g (h y) := fun u v => by simp only [b u v, a _ _]
theorem and_lin (m) : Lin (· &&& m) := fun a b => UInt64.toNat_inj.1 (by simp [Nat.and_xor_distrib_right])
theorem shl_lin (k) : Lin (· <<< k) := fun a b => UInt64.shiftLeft_xor
theorem shr_lin (k) : Lin (· >>> k) := fun a b => UInt64.shiftRight_xor
theorem km_1 (y) : km 1 y = y := ext (km_lin _) (h := id) (fun _ _ => rfl) (by decide +kernel) y
theorem km_c (c) : km c 1 = c := by
  have : ∀ n, sumB (xp c) 1 (n+1) = c := fun n => by
    induction n with
    | zero => simp [sumB, tb, xp]
    | succ n ih => rw [sumB, ih]; simp [tb, Nat.testBit_succ]
  exact this 63
theorem km_w (y : U) : km 4294967297 (y &&& 0xffffff) = (y &&& (0xffffff : U)) ^^^ (y &&& (0xffffff : U)) <<< (32 : U) :=
  ext ((km_lin _).comp (and_lin _)) ((and_lin _).xor ((shl_lin _).comp (and_lin _))) (by decide +kernel) y
theorem km_l (y : U) : km 65536 (y &&& 0x0000ffff0000ffff) = (y &&& 0x0000ffff0000ffff) <<< 16 :=
  ext ((km_lin _).comp (and_lin _)) ((shl_lin _).comp (and_lin _)) (by decide +kernel) y
theorem km_r (y : U) : km 8198521646651277316 (y &&& 0xffff0000ffff0000) = (y &&& 0xffff0000ffff0000) >>> 16 :=
  ext ((km_lin _).comp (and_lin _)) ((shr_lin _).comp (and_lin _)) (by decide +kernel) y
theorem km_lo {lo y : U} (h : km 16777216 lo = y &&& 0x0000ffffff000000) : y >>> 24 &&& 0xffffff = lo := by
  have a : km 2049638108244213761 (km 16777216 lo) = lo :=
    ext ((km_lin _).comp (km_lin _)) (h := id) (fun _ _ => rfl) (by decide +kernel) lo
  rw [← a, h]
  exact ext ((and_lin _).comp (shr_lin _)) ((km_lin _).comp (and_lin _)) (by decide +kernel) y
theorem low_lt (y : U) : (y &&& 0xffffff).toNat < 2^24 := Nat.lt_of_le_of_lt (by rw [UInt64.toNat_and]; exact Nat.and_le_right) (by decide)
theorem pos_eq {y : U} (h : y &&& 0xff00000000000000 = 0xac00000000000000) :
    posC (y &&& 0xffffff) (y >>> 24 &&& 0xffffff) (y >>> 48 &&& 0xff) = y := by
  have a : y >>> 56 = (y &&& 0xff00000000000000) >>> 56 := ext (shr_lin _) ((shr_lin _).comp (and_lin _)) (by decide +kernel) y
  rw [h] at a
  have a := congrArg UInt64.toNat a
  have m1 : ∀ n : Nat, n &&& 16777215 = n % 2^24 := fun n => Nat.and_two_pow_sub_one_eq_mod n 24
  have m2 : ∀ n : Nat, n &&& 255 = n % 2^8 := fun n => Nat.and_two_pow_sub_one_eq_mod n 8
  have := y.toNat_lt
  apply UInt64.toNat_inj.1
  simp [posC, m1, m2, Nat.shiftRight_eq_div_pow] at a ⊢
  omega
theorem tb_carry (D p : U) (z) (h : z < 64) : tb (D <<< 1 ||| p >>> 63) z = if z = 0 then tb p 63 else tb D (z-1) := by
  have := tb_hi p (n := 63 + z)
  rw [tb_or]
  have a : tb (D <<< 1) z = (decide (z ≥ 1) && tb D (z-1)) := by
    rw [tb, UInt64.toNat_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]; simp [h, tb]
  have b : tb (p >>> 63) z = tb p (63 + z) := by rw [tb, UInt64.toNat_shiftRight, Nat.testBit_shiftRight]; rfl
  rw [a, b]
  cases z with
  | zero => simp
  | succ z => simp [this (by omega)]
theorem limb {x y D : U} {c : Bool} (h : ∀ z, z < 64 → tb D z =
    (((tb x z ^^ (if z = 0 then c else tb D (z-1))) && (tb y z ^^ (if z = 0 then c else tb D (z-1)))) ^^ tb y z)) :
    (tb D 63 = true ↔ x.toNat < y.toNat + c.toNat) := by
  have k : ∀ z, z ≤ 64 → ((if z = 0 then c else tb D (z-1)) = true ↔ x.toNat % 2^z < y.toNat % 2^z + c.toNat) := by
    intro z
    induction z with
    | zero => intro _; cases c <;> simp [Nat.mod_one]
    | succ z ih =>
      intro l
      have ih := ih (by omega); have e := h z (by omega)
      have a := Nat.mod_lt x.toNat (Nat.two_pow_pos z); have b := Nat.mod_lt y.toNat (Nat.two_pow_pos z)
      have := c.toNat_le
      rw [if_neg (by omega), Nat.add_sub_cancel, e, Nat.mod_pow_succ, Nat.mod_pow_succ]
      simp only [tb, Nat.testBit_eq_decide_div_mod_eq] at ih ⊢
      generalize (if z = 0 then c else decide (D.toNat / 2^(z-1) % 2 = 1)) = u at *
      rcases Nat.mod_two_eq_zero_or_one (x.toNat / 2^z) with p | p <;> rcases Nat.mod_two_eq_zero_or_one (y.toNat / 2^z) with q | q <;>
        cases u <;> simp [p, q] at ih ⊢ <;> omega
  have := k 64 (Nat.le_refl _)
  rwa [Nat.mod_eq_of_lt x.toNat_lt, Nat.mod_eq_of_lt y.toNat_lt] at this
/-- one borrow row; p = the borrow word below (0 for the lowest limb) -/
def Bor (x y D p : U) : Prop := (x ^^^ (D <<< 1 ||| p >>> 63)) &&& (y ^^^ (D <<< 1 ||| p >>> 63)) = y ^^^ D
theorem Bor.lt {x y D p : U} (h : Bor x y D p) : (tb D 63 = true ↔ x.toNat < y.toNat + (tb p 63).toNat) := limb fun z l => by
  have := congrArg (tb · z) h
  simp only [tb_and, tb_xor, tb_carry _ _ _ l] at this
  rw [this]; cases tb y z <;> simp
theorem lt4 {x y D : W4} (a : Bor x.a y.a D.a 0) (b : Bor x.b y.b D.b D.a) (c : Bor x.c y.c D.c D.b) (d : Bor x.d y.d D.d D.c)
    (t : tb D.d 63 = true) : W4.lt x y = true := by
  have l0 := a.lt; have l1 := b.lt; have l2 := c.lt; have l3 := d.lt.1 t
  rw [W4.lt_iff, decide_eq_true_eq]
  simp only [W4.toNat, limbs, tb_zero] at *
  have := x.a.toNat_lt; have := x.b.toNat_lt; have := x.c.toNat_lt
  generalize tb D.a 63 = c0 at *; generalize tb D.b 63 = c1 at *; generalize tb D.c 63 = c2 at *
  cases c0 <;> cases c1 <;> cases c2 <;> simp at l0 l1 l2 l3 <;> omega
end LedgerRules.ChainCircuits.ChildRowRelation
