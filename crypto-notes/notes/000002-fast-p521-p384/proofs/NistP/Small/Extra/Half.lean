import NistP.Small.Extra.Teeth
/-! # Scalars of half the size: the numbers of half_size, modulo 2^576 -/
namespace NistP.Small.Half
open Finset NistP.SmallBase
set_option exponentiation.threshold 600

def sub (a b : ℕ) : ℕ := (a + (2 ^ 576 - b)) % 2 ^ 576
/-- minus_n -/
def minus (n a b : ℕ) : ℕ := if a < b then (sub a b + n) % 2 ^ 576 else sub a b
/-- The number with a sign that the word v holds -/
def signed (v : ℕ) : ℤ := if v < 2 ^ 575 then v else v - 2 ^ 576
def size (v : ℕ) : ℕ := if v < 2 ^ 575 then v else sub 0 v
/-- x, or its opposite modulo n if v is negative -/
def turned (n v x : ℕ) : ℕ := if v < 2 ^ 575 then x else minus n 0 x
def signs (h a : ℕ) : ℕ := (a + 2 ^ h) % 2 ^ 576 / 2
def grown (u v : ℕ) : ℕ := if u % 2 = 1 then if v % 2 = 1 then 2 else 1 else 0
/-- T1: the signs for the teeth of A, above them those for R -/
def both (c u v : ℕ) : ℕ := signs (3 * c) (sub u (2 ^ (c + 1))) + 2 ^ (3 * c) * signs (3 * c) (sub 0 v)
/-- T2: half the scalar of G -/
def ofG (n k u v : ℕ) : ℕ := (turned n v (k * size v % n) + if grown u v = 2 then (n + 1) / 2 else 0) % n
/-- What short_pair tests -/
def Short (n h u v k : ℕ) : Prop := u < 2 ^ h ∧ size v < 2 ^ h ∧ (u % 2 = 1 ∨ v % 2 = 1) ∧ turned n v (k * size v % n) = u
instance (n h u v k) : Decidable (Short n h u v k) := by unfold Short; infer_instance

theorem size_eq {v} (hv : v < 2 ^ 576) : (size v : ℤ) = |signed v| := by
  unfold size signed sub
  split
  · simp
  · rw [abs_of_nonpos (by omega)]; omega

theorem signed_odd (v) : signed v % 2 = v % 2 := by unfold signed; split <;> omega

theorem turned_cast {n v x} (hn : n < 2 ^ 576) (hx : x < n) (hv : v < 2 ^ 576) (k : ZMod n) (e : (x : ZMod n) = k * size v) :
    turned n v x < n ∧ (turned n v x : ZMod n) = k * (signed v : ℤ) := by
  have s := size_eq hv
  unfold turned
  split <;> rename_i c
  · refine ⟨hx, ?_⟩
    rw [e, size, signed, if_pos c, if_pos c, Int.cast_natCast]
  have s' : (size v : ℤ) = -signed v := by rw [s, abs_of_nonpos (by unfold signed; rw [if_neg c]; omega)]
  have e' : (x : ZMod n) = -(k * (signed v : ℤ)) := by rw [e, ← Int.cast_natCast, s']; push_cast; ring
  unfold minus sub
  split
  · rw [show ((0 + (2 ^ 576 - x)) % 2 ^ 576 + n) % 2 ^ 576 = n - x by omega]
    exact ⟨by omega, by rw [Nat.cast_sub hx.le, e']; simp⟩
  · obtain rfl : x = 0 := by omega
    exact ⟨by simpa using hx, by simpa [eq_comm] using e'⟩

/-- The signs that the bits of signs h a give add up to a, or to a + 1 if a is even. -/
theorem signs_spec {h a : ℕ} {A : ℤ} (hh : h < 575) (ha : (a : ℤ) % 2 ^ 576 = A % 2 ^ 576) (lt : |A| < 2 ^ h) :
    signs h a < 2 ^ h ∧ (1 ≤ h → 2 * (signs h a : ℤ) - (2 ^ h - 1) = A + if A % 2 = 1 then 0 else 1) := by
  have p : (2 : ℤ) ^ h < 2 ^ 575 := pow_lt_pow_right₀ (by decide) hh
  obtain ⟨l1, l2⟩ := abs_lt.1 lt
  have e : (((a + 2 ^ h) % 2 ^ 576 : ℕ) : ℤ) = A + 2 ^ h := by
    push_cast
    generalize (2 : ℤ) ^ h = t at *
    omega
  have q : (signs h a : ℤ) = (A + 2 ^ h) / 2 := by rw [signs, ← e]; push_cast; rfl
  refine ⟨by zify; rw [q]; omega, fun h1 => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
  rw [q, pow_succ]
  split <;> omega

theorem sub_mod {a b : ℕ} (hb : b ≤ 2 ^ 576) : (sub a b : ℤ) % 2 ^ 576 = (a - b : ℤ) % 2 ^ 576 := by unfold sub; omega

variable {C : Curve}

/-- Three teeth for each of two points -/
theorem spanned_two (B : ℕ → C.Point) (c : ℕ) {a b : ℕ} (ha : a < 2 ^ (3 * c)) (hb : b < 2 ^ (3 * c)) :
    spanned (toothOf B 2 c) c (a + 2 ^ (3 * c) * b) = (2 * (a : ℤ) - (2 ^ (3 * c) - 1)) • B 0 + (2 * (b : ℤ) - (2 ^ (3 * c) - 1)) • B 1 := by
  have one (u : ℕ) (hu : u < 2 ^ (3 * c)) : 2 * (u : ℤ) - (2 ^ (3 * c) - 1) = ∑ j ∈ range c, 2 ^ j * ∑ v ∈ range 3, sg (u.testBit (c * v + j)) * 2 ^ (c * v) := by
    have := sum_sg u (c * 3)
    rw [sum_range_mul', mul_comm c 3, Nat.mod_eq_of_lt hu, sum_comm] at this
    rw [← this]
    exact sum_congr rfl fun j _ => by rw [mul_sum]; exact sum_congr rfl fun v _ => by rw [pow_add]; ring
  have lo (i) (hi : i < 3 * c) : (a + 2 ^ (3 * c) * b).testBit i = a.testBit i := by rw [add_comm, Nat.testBit_two_pow_mul_add _ ha, if_pos hi]
  have hi (i) : (a + 2 ^ (3 * c) * b).testBit (3 * c + i) = b.testBit i := by rw [add_comm a, Nat.testBit_two_pow_mul_add _ ha, if_neg (by omega), Nat.add_sub_cancel_left]
  have g {G : Type} [AddCommGroup G] (f : ℕ → ℤ) (x : G) : (∑ j ∈ range c, f j) • x = ∑ j ∈ range c, f j • x := Finset.sum_smul
  rw [one a ha, one b hb, g, g, ← sum_add_distrib, spanned]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  simp only [sum_range_succ, range_zero, sum_empty, toothOf]
  rw [lo (c * 0 + j) (by omega), lo (c * 1 + j) (by omega), lo (c * 2 + j) (by omega), show c * 3 + j = 3 * c + (c * 0 + j) by ring, show c * 4 + j = 3 * c + (c * 1 + j) by ring,
    show c * 5 + j = 3 * c + (c * 2 + j) by ring, hi, hi, hi]
  norm_num
  module

/-- The sum that HALVES_SUM makes -/
noncomputable def total (C : Curve) (c : ℕ) (B : ℕ → C.Point) (g t : ℕ) : C.Point := (2 * g : C.S) • C.G + (2 ^ c • 2 • B 0 + spanned (toothOf B 2 c) c t)
/-- The point at which it has to end -/
noncomputable def target (C : Curve) (B : ℕ → C.Point) (i : ℕ) : C.Point := if i = 2 then C.G else B i

/-- There is room for the half-size scalars. -/
def Room (C : Curve) (c : ℕ) : Prop := 1 ≤ c ∧ 2 ^ (3 * c) ≤ C.n ∧ 6 * c ≤ 575 ∧ C.n < 2 ^ 574

theorem ofG_lt (k u v) : ofG C.n k u v < C.n := Nat.mod_lt _ C.n_prime.pos

theorem both_spec {c} (r : Room C c) {u v : ℕ} (hv : v < 2 ^ 576) (s1 : u < 2 ^ (3 * c)) (s2 : size v < 2 ^ (3 * c)) : |signed v| < 2 ^ (3 * c) ∧
    let Gives (a : ℕ) (A : ℤ) := signs (3 * c) a < 2 ^ (3 * c) ∧ (1 ≤ 3 * c → 2 * (signs (3 * c) a : ℤ) - (2 ^ (3 * c) - 1) = A + if A % 2 = 1 then 0 else 1)
    Gives (sub u (2 ^ (c + 1))) (u - (2 ^ (c + 1) : ℕ)) ∧ Gives (sub 0 v) (-signed v) := by
  obtain ⟨c1, -, c3, -⟩ := r
  have V : |signed v| < 2 ^ (3 * c) := by rw [← size_eq hv]; exact_mod_cast s2
  have p1 : (2 : ℕ) ^ (c + 1) < 2 ^ (3 * c) := Nat.pow_lt_pow_right (by decide) (by omega)
  have p2 : (2 : ℕ) ^ (3 * c) ≤ 2 ^ 576 := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨V, signs_spec (by omega) (sub_mod (p1.le.trans p2)) (by rw [abs_lt, show (2 : ℤ) ^ (3 * c) = (2 ^ (3 * c) : ℕ) by simp]; have := Nat.two_pow_pos (c + 1); omega),
    signs_spec (by omega) ((sub_mod (a := 0) hv.le).trans (by unfold signed; split <;> omega)) (by rwa [abs_neg])⟩

theorem both_lt {c} (r : Room C c) {u v k : ℕ} (hv : v < 2 ^ 576) (s : Short C.n (3 * c) u v k) : both c u v < 2 ^ 576 := by
  obtain ⟨-, ⟨a, -⟩, b, -⟩ := both_spec r hv s.1 s.2.1
  have : 2 ^ (3 * c) * 2 ^ (3 * c) ≤ 2 ^ 576 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by have := r.2.2.1; omega)
  unfold both; nlinarith

/-- STATUS: for a pair that short_pair accepts, the sum ends at its target exactly if [2 k₁] G + [2 k₂] A = R. -/
theorem half_size {c} (r : Room C c) (B : ℕ → C.Point) {k₁ k₂ u v : ℕ} (hv : v < 2 ^ 576) (s : Short C.n (3 * c) u v ((k₂ + k₂) % C.n)) :
    total C c B (ofG C.n k₁ u v) (both c u v) = target C B (grown u v) ↔ (2 * k₁ : C.S) • C.G + (2 * k₂ : C.S) • B 0 = B 1 := by
  obtain ⟨c1, c2, c3, c4⟩ := r
  obtain ⟨s1, s2, s3, s4⟩ := s
  have pos := C.n_prime.pos
  have tk := (turned_cast (by omega) (Nat.mod_lt ((k₂ + k₂) % C.n * size v) pos) hv (2 * k₂) (by simp [two_mul])).2
  have tg := (turned_cast (by omega) (Nat.mod_lt (k₁ * size v) pos) hv k₁ (by simp)).2
  rw [s4] at tk
  have so := signed_odd v
  obtain ⟨V, ⟨a1, a2⟩, b1, b2⟩ := both_spec ⟨c1, c2, c3, c4⟩ hv s1 s2
  have v0 : ((signed v : ℤ) : C.S) ≠ 0 := fun z => by
    have z0 : signed v = 0 := by
      by_contra q
      exact not_dvd (C := C) q (V.trans_le (by exact_mod_cast c2)) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 z)
    rw [z, mul_zero, ZMod.natCast_eq_zero_iff] at tk
    have := Nat.eq_zero_of_dvd_of_lt tk (by omega)
    omega
  have hf : 2 * (((C.n + 1) / 2 : ℕ) : C.S) = 1 := by
    have := n_odd (C := C)
    rw [show (2 : C.S) = (2 : ℕ) by simp, ← Nat.cast_mul, show 2 * ((C.n + 1) / 2) = C.n + 1 by omega]; simp
  have ev : ((u : ℤ) - (2 ^ (c + 1) : ℕ)) % 2 = u % 2 := by rw [pow_succ]; omega
  have key : total C c B (ofG C.n k₁ u v) (both c u v) - target C B (grown u v) = ((signed v : ℤ) : C.S) • ((2 * k₁ : C.S) • C.G + (2 * k₂ : C.S) • B 0 - B 1) := by
    have st : 2 ^ c • 2 • B 0 = ((2 ^ (c + 1) : ℕ) : ℤ) • B 0 := by rw [natCast_zsmul, pow_succ, mul_smul]
    rw [total, both, spanned_two B c a1 b1, a2 (by omega), b2 (by omega), ev, ofG, ZMod.natCast_mod, Nat.cast_add, tg, st, target, grown]
    have ex : ((u : ℤ) % 2 = 1) = (u % 2 = 1) := propext (by omega)
    have ey : (-signed v % 2 = 1) = (v % 2 = 1) := propext (by omega)
    simp only [ex, ey, ← C.intCast_smul]
    generalize signed v = w at tk
    by_cases x : u % 2 = 1 <;> by_cases y : v % 2 = 1 <;> simp only [x, y, if_true, if_false, Nat.reduceEqDiff, mul_add, hf] <;> push_cast [tk]
    · module
    · module
    · module
    · omega
  rw [← sub_eq_zero, key, smul_eq_zero, or_iff_right v0, sub_eq_zero]

/-- STATUS: EQUAL leaves zero exactly if the sum is the point (x, y), unless F is zero. -/
theorem equal_iff {A Q : C.Point} {E X N x y : C.F} (E0 : E ≠ 0) (o : Over E A (X, N)) (q : IsAff Q x y) :
    (x * E ^ 2 - X) ^ 2 + ((y + y) * E ^ 3 - N) ^ 2 = 0 ↔ A = Q := by
  obtain ⟨a, b, i, e⟩ := o
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  refine ⟨fun z => ?_, fun z => by obtain ⟨rfl, rfl⟩ := (z ▸ i).unique q; ring⟩
  have ns : ¬ IsSquare (-1 : C.F) := fun h => ZMod.exists_sq_eq_neg_one_iff.1 h C.p_mod_four
  have n0 : (y + y) * E ^ 3 - 2 * b * E ^ 3 = 0 := by
    by_contra c
    exact ns ⟨(x * E ^ 2 - a * E ^ 2) / ((y + y) * E ^ 3 - 2 * b * E ^ 3), by rw [div_mul_div_comm, eq_div_iff (mul_ne_zero c c)]; linear_combination -z⟩
  have x0 : x * E ^ 2 - a * E ^ 2 = 0 := by rw [n0] at z; simpa using z
  obtain rfl : x = a := mul_right_cancel₀ (pow_ne_zero 2 E0) (sub_eq_zero.1 x0)
  obtain rfl : y = b := mul_left_cancel₀ two_ne (mul_right_cancel₀ (pow_ne_zero 3 E0) (by linear_combination n0))
  exact i.point_eq q

end NistP.Small.Half
