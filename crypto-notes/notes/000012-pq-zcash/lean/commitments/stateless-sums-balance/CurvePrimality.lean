import Mathlib
/-! Primality by elliptic curves, after Goldwasser, Kilian, Atkin and Morain. If a curve modulo N has a point whose
order modulo every prime p ∣ N is a multiple of a prime r > 2√N + 1, then N is prime, because a curve over F_p has at
most 2p + 1 points. The kernel evaluates `check`; `prime_of_chain` is all that other files use. -/
open WeierstrassCurve
namespace CurvePrimality

/-- evaluates x before it is used -/
def force {α : Type} (x : ℕ) (k : ℕ → α) : α := Nat.casesOn x (k 0) fun n => k n.succ
theorem force_eq {α : Type} (x : ℕ) (k : ℕ → α) : force x k = k x := by cases x <;> rfl

abbrev Jac := ℕ × ℕ × ℕ

/-- doubling in Jacobian coordinates modulo N = n + 1, so that n stands for -1 -/
def dbl (n a : ℕ) : Jac → Jac
  | (X, Y, Z) =>
    force (Y * Y % (n + 1)) fun YY => force (Z * Z % (n + 1)) fun ZZ =>
    force ((3 * (X * X) + a * (ZZ * ZZ % (n + 1))) % (n + 1)) fun M => force (4 * (X * YY) % (n + 1)) fun S =>
    force ((M * M + n * (2 * S)) % (n + 1)) fun X' =>
    force ((M * S + n * ((M * X' + 8 * (YY * YY)) % (n + 1))) % (n + 1)) fun Y' =>
    force (2 * (Y * Z) % (n + 1)) fun Z' => (X', Y', Z')

/-- addition of the affine point (x, y) -/
def add (n x y : ℕ) : Jac → Jac
  | (X, Y, Z) =>
    force (Z * Z % (n + 1)) fun ZZ => force ((x * ZZ + n * X) % (n + 1)) fun H =>
    force ((y * (Z * ZZ % (n + 1)) + n * Y) % (n + 1)) fun R => force (H * H % (n + 1)) fun HH =>
    force (H * HH % (n + 1)) fun HHH => force (X * HH % (n + 1)) fun V =>
    force ((R * R + n * (HHH + 2 * V)) % (n + 1)) fun X' =>
    force ((R * V + n * ((R * X' + Y * HHH) % (n + 1))) % (n + 1)) fun Y' =>
    force (Z * H % (n + 1)) fun Z' => (X', Y', Z')

/-- runs through the bits i - 1, ..., 0 of m -/
def ladder (n a x y m : ℕ) (i : ℕ) : Jac → Jac :=
  Nat.rec id (fun j ih T => match (bif m / 2 ^ j % 2 == 1 then add n x y (dbl n a T) else dbl n a T) with
    | (X, Y, Z) => ih (X, Y, Z)) i

def mul (n a x y m : ℕ) : Jac := ladder n a x y m m.log2 (x, y, 1)

section
variable {F : Type} [Field F] [DecidableEq F] {n a : ℕ} {b : F}

abbrev curve (a : ℕ) (b : F) : Affine F := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b }

def At (Q : (curve a b).Point) (x y : F) : Prop := ∃ h, Q = .some x y h

/-- if Z is nonzero, (X, Y, Z) are coordinates of Q -/
def Rep (T : Jac) (Q : (curve a b).Point) : Prop :=
  (T.2.2 : F) ≠ 0 → At Q (T.1 / (T.2.2 : F) ^ 2) (T.2.1 / (T.2.2 : F) ^ 3)

theorem cast_mod (hn : (n : F) = -1) (e : ℕ) : ((e % (n + 1) : ℕ) : F) = e := by
  conv_rhs => rw [← Nat.mod_add_div e (n + 1)]
  push_cast; rw [hn]; ring

theorem some_congr {x y x' y' : F} (h : (curve a b).Nonsingular x y) (hx : x = x') (hy : y = y') :
    At (.some x y h) x' y' := by subst hx hy; exact ⟨h, rfl⟩

theorem rep_dbl (hn : (n : F) = -1) {T : Jac} {Q : (curve a b).Point} (h : Rep T Q) :
    Rep (dbl n a T) (Q + Q) := by
  obtain ⟨X, Y, Z⟩ := T
  simp only [Rep, dbl, force_eq, cast_mod hn, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hn] at h ⊢
  intro hz
  have h2 : (2 : F) ≠ 0 := left_ne_zero_of_mul hz
  have hY : (Y : F) ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hz)
  have hZ : (Z : F) ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hz)
  obtain ⟨h, rfl⟩ := h hZ
  have hy : (Y : F) / Z ^ 3 ≠ (curve a b).negY (X / Z ^ 2) (Y / Z ^ 3) := by
    simp only [Affine.negY, zero_mul, sub_zero]
    intro e
    exact div_ne_zero (mul_ne_zero h2 hY) (pow_ne_zero 3 hZ) (by linear_combination e)
  have hs : (curve a b).slope (X / Z ^ 2) (X / Z ^ 2) (Y / Z ^ 3) (Y / Z ^ 3)
      = (3 * (X * X) + a * (Z * Z * (Z * Z))) / (2 * (Y * Z)) := by
    rw [Affine.slope_of_Y_ne rfl hy]
    simp only [Affine.negY, zero_mul, sub_zero, mul_zero, add_zero, sub_neg_eq_add, ← two_mul]
    field_simp
  rw [Affine.Point.add_self_of_Y_ne hy]
  refine some_congr _ ?_ ?_
  · rw [hs]; simp only [Affine.addX, zero_mul, sub_zero, add_zero]; field_simp; ring
  · rw [hs]; simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, zero_mul, sub_zero, add_zero]
    field_simp; ring

theorem rep_add (hn : (n : F) = -1) {x y : ℕ} (hP : (curve a b).Nonsingular x y) {T : Jac}
    {Q : (curve a b).Point} (h : Rep T Q) : Rep (add n x y T) (Q + .some _ _ hP) := by
  obtain ⟨X, Y, Z⟩ := T
  simp only [Rep, add, force_eq, cast_mod hn, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hn] at h ⊢
  intro hz
  have hZ : (Z : F) ≠ 0 := left_ne_zero_of_mul hz
  obtain ⟨H, hH⟩ : ∃ H : F, H = x * (Z * Z) + -1 * X := ⟨_, rfl⟩
  rw [← hH] at hz ⊢
  have hH0 : H ≠ 0 := right_ne_zero_of_mul hz
  obtain ⟨h, rfl⟩ := h hZ
  have hX : (X : F) = x * (Z * Z) - H := by rw [hH]; ring
  have hx : (X : F) / Z ^ 2 ≠ x := by
    intro e; rw [div_eq_iff (pow_ne_zero 2 hZ)] at e; exact hH0 (by linear_combination hH - e)
  have hs : (curve a b).slope (X / Z ^ 2) x (Y / Z ^ 3) y = (y * (Z * (Z * Z)) + -1 * Y) / (Z * H) := by
    rw [Affine.slope_of_X_ne hx, div_eq_div_iff (sub_ne_zero.2 hx) hz, hX]
    field_simp; ring
  rw [Affine.Point.add_of_X_ne hx]
  refine some_congr _ ?_ ?_
  · rw [hs]; simp only [Affine.addX, zero_mul, sub_zero, add_zero, hX]; field_simp; ring
  · rw [hs]; simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, zero_mul, sub_zero, add_zero, hX]
    field_simp; ring

theorem rep_ladder (hn : (n : F) = -1) {x y : ℕ} (hP : (curve a b).Nonsingular x y) (m i : ℕ) :
    ∀ T : Jac, Rep T ((m / 2 ^ i) • Affine.Point.some _ _ hP) →
      Rep (ladder n a x y m i T) (m • Affine.Point.some _ _ hP) := by
  induction i with
  | zero => intro T h; simpa [ladder] using h
  | succ j ih =>
    intro T h
    refine ih _ ?_
    have e : m / 2 ^ j = m / 2 ^ (j + 1) + m / 2 ^ (j + 1) + m / 2 ^ j % 2 := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega
    rw [congrArg (· • Affine.Point.some _ _ hP) e, add_smul, add_smul]
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ j) with c | c
    · simpa [c] using rep_dbl hn h
    · simpa [c] using rep_add hn hP (rep_dbl hn h)

theorem rep_mul (hn : (n : F) = -1) {x y : ℕ} (hP : (curve a b).Nonsingular x y) {m : ℕ} (hm : m ≠ 0) :
    Rep (mul n a x y m) (m • Affine.Point.some _ _ hP) := by
  refine rep_ladder hn hP m _ _ ?_
  have : m / 2 ^ m.log2 = 1 := by
    refine Nat.div_eq_of_lt_le ?_ ?_
    · simpa using Nat.log2_self_le hm
    · have := @Nat.lt_log2_self m; omega
  rw [this, one_smul]; intro _; exact some_congr _ (by simp) (by simp)

/-- a curve over a finite field has at most two points over each x, and the point at infinity -/
theorem card_le [Fintype F] (W : Affine F) : Finite W.Point ∧ Nat.card W.Point ≤ 2 * Fintype.card F + 1 := by
  classical
  have e := W.nonsingularPointEquiv
  have : Finite (WithZero {xy : F × F // W.Nonsingular xy.1 xy.2}) := inferInstanceAs (Finite (Option _))
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e]
  refine (Finite.card_option (α := {xy : F × F // W.Nonsingular xy.1 xy.2})).le.trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.add_le_add_iff_right]
  refine (Finset.card_le_mul_card_image (f := Prod.fst) _ 2 ?_).trans (by gcongr; exact Finset.card_le_univ _)
  intro x hx
  obtain ⟨⟨x, y⟩, h, rfl⟩ := Finset.mem_image.1 hx
  refine (Finset.card_le_card (t := {(x, y), (x, W.negY x y)}) ?_).trans Finset.card_le_two
  rintro ⟨x', y'⟩ h'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h h'
  obtain ⟨h', rfl⟩ := h'
  simpa using Affine.Y_eq_of_X_eq h'.1 h.1 rfl
end

/-- The point (x, y) on the curve with coefficient a is killed by s r, and not by s, modulo every prime factor of n + 1. -/
def checkPoint (n s r a x y : ℕ) : Bool :=
  Nat.gcd (2 * y) (n + 1) == 1 && Nat.gcd (mul n a x y s).2.2 (n + 1) == 1 &&
  (match mul n a x y (s * r - 1) with
    | (X, Y, Z) => Nat.gcd Z (n + 1) == 1 && (X + n * (x * Z ^ 2)) % (n + 1) == 0 && (Y + y * Z ^ 3) % (n + 1) == 0) &&
  Nat.blt 0 n && Nat.blt 0 s && Nat.blt (4 * (n + 1)) ((r - 1) ^ 2)

theorem prime_of_point {n s r a x y : ℕ} (h : checkPoint n s r a x y = true) (hr : r.Prime) : (n + 1).Prime := by
  simp only [checkPoint, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨hy, hs⟩, ⟨hZ, hX⟩, hY⟩, hn0⟩, hs0⟩, hbig⟩ := h
  by_contra hN
  have hp : (n + 1).minFac.Prime := Nat.minFac_prime (by omega)
  have hsq := Nat.minFac_sq_le_self (by omega) hN
  have hd := Nat.minFac_dvd (n + 1)
  generalize (n + 1).minFac = p at hp hsq hd
  have := Fact.mk hp
  have hn : (n : ZMod p) = -1 := by
    have := (ZMod.natCast_eq_zero_iff _ _).2 hd
    push_cast at this; exact eq_neg_of_add_eq_zero_left this
  have ne : ∀ z : ℕ, Nat.gcd z (n + 1) = 1 → (z : ZMod p) ≠ 0 := fun z hz e =>
    hp.one_lt.ne' (Nat.eq_one_of_dvd_one (hz ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).1 e) hd))
  have hP : (curve a ((y : ZMod p) ^ 2 - x ^ 3 - a * x)).Nonsingular x y := by
    rw [Affine.nonsingular_iff', Affine.equation_iff]
    exact ⟨by ring, Or.inr (by simpa using ne _ hy)⟩
  have h2 := hr.two_le
  have hm : s * r - 1 ≠ 0 := by have := Nat.mul_le_mul (Nat.succ_le_of_lt hs0) h2; omega
  obtain ⟨_, e1⟩ := rep_mul hn hP hs0.ne' (ne _ hs)
  obtain ⟨h', e2⟩ := rep_mul hn hP hm (ne _ hZ)
  have eX := cast_mod hn _ ▸ congrArg (Nat.cast : ℕ → ZMod p) hX
  have eY := cast_mod hn _ ▸ congrArg (Nat.cast : ℕ → ZMod p) hY
  push_cast at eX eY
  have z0 := ne _ hZ
  have e3 : (s * r - 1) • Affine.Point.some _ _ hP = -Affine.Point.some _ _ hP := by
    rw [e2, Affine.Point.neg_some]
    refine (some_congr h' ?_ ?_).2
    · rw [div_eq_iff (pow_ne_zero _ z0)]; rw [hn] at eX; linear_combination eX
    · rw [div_eq_iff (pow_ne_zero _ z0)]; simp only [Affine.negY]; linear_combination eY
  have e4 : r • s • Affine.Point.some _ _ hP = 0 := by
    rw [← mul_smul, show r * s = s * r - 1 + 1 by rw [mul_comm]; omega, add_smul, e3, one_smul, neg_add_cancel]
  have := Fact.mk hr
  have ho := addOrderOf_eq_prime e4 (e1 ▸ Affine.Point.some_ne_zero _)
  obtain ⟨_, hc⟩ := card_le (curve a ((y : ZMod p) ^ 2 - x ^ 3 - a * x))
  have hle := (ho ▸ addOrderOf_le_card).trans hc
  rw [ZMod.card] at hle
  have : (r - 1) ^ 2 ≤ (2 * p) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith

/-- One step for N: the curve y² = x³ + A L² x + B L³ with L = T³ + A T + B, its point (T L, L²), and the
multiple s r = N + 1 - t of the point's order. B = -1 stands for B = A. -/
structure Step where (t : ℤ) (s A : ℕ) (B : ℤ) (T : ℕ)

def Step.next (c : Step) (N : ℕ) : ℕ := (N + 1 - c.t).toNat / c.s

def Step.check (c : Step) (N : ℕ) : Bool :=
  force ((c.T ^ 3 + c.A * c.T + (bif c.B == -1 then c.A else c.B.toNat)) % N) fun L =>
  force (c.A * L ^ 2 % N) fun a => force (c.T * L % N) fun x => force (L ^ 2 % N) fun y =>
  force (N - 1) fun n => force (c.next N) fun r => checkPoint n c.s r a x y

/-- all steps pass, and the chain ends at r -/
def check (r : ℕ) : List Step → ℕ → Bool
  | [], N => N == r
  | c :: l, N => c.check N && force (c.next N) (check r l)

theorem prime_of_chain {r : ℕ} (hr : r.Prime) : ∀ (l : List Step) (N : ℕ), check r l N = true → N.Prime
  | [], N, h => by simp only [check, beq_iff_eq] at h; exact h ▸ hr
  | c :: l, N, h => by
    simp only [check, Step.check, force_eq, Bool.and_eq_true] at h
    have h1 := prime_of_point h.1 (prime_of_chain hr l _ h.2)
    have : N - 1 + 1 = N := by have := h1.two_le; omega
    exact this ▸ h1
end CurvePrimality
#print axioms CurvePrimality.prime_of_chain
