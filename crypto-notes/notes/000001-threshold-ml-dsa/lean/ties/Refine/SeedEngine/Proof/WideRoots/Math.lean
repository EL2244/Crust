import Refine.SeedEngine.Statement.WideRoots
import Refine.SeedEngine.Proof.Prime.Field
/-! # Squares and cubes modulo P -/
noncomputable section
namespace Refine.SeedEngine.Proof.WideRoots
open Classical Rings

theorem fermat {a : Fp} (h : a ≠ 0) : a ^ 362484545617920 = 1 := ZMod.pow_card_sub_one_eq_one h
theorem inverse_of {a b : Fp} (h : a * b = 1) : Ring.inverse a = b := by
  rw [Ring.inverse_eq_inv]; exact inv_eq_of_mul_eq_one_right h
theorem neg_one_ne : (-1 : Fp) ≠ 1 := by decide +kernel

/-! ## Squares -/
theorem twist_half : ((7 : Fp) ^ 1382768805) ^ 2 ^ 17 = -1 := by
  have : ((powMod wideP 7 181242272808960 : ℕ) : Fp) = -1 := by decide +kernel
  rw [cast_powMod, Nat.cast_ofNat] at this
  rw [← pow_mul, ← this]
  norm_num
theorem square_start {y : Fp} (h : y ≠ 0) (hs : IsSquare y) : (y * (y ^ 691384402 * y ^ 691384402)) ^ 2 ^ 17 = 1 := by
  obtain ⟨c, rfl⟩ := hs
  have hc : c ≠ 0 := fun z => h (by rw [z, mul_zero])
  rw [← pow_add, ← pow_succ', ← sq, ← pow_mul, ← pow_mul]
  exact fermat hc
/-- One turn halves the order of y w². -/
theorem square_step {y w c : Fp} {k : ℕ} (hb : (y * (w * w)) ^ 2 ^ (k + 1) = 1) (hc : c ^ 2 ^ (k + 1) = -1)
    (ne : (y * (w * w)) ^ 2 ^ k ≠ 1) : (y * (w * c * (w * c))) ^ 2 ^ k = 1 := by
  rw [pow_succ, pow_mul, sq, mul_self_eq_one_iff] at hb
  rw [show y * (w * c * (w * c)) = y * (w * w) * c ^ 2 by ring, mul_pow, ← pow_mul c, ← pow_succ', hc, hb.resolve_left ne, neg_mul_neg, one_mul]

theorem root_eq {y r : Fp} (h1 : r.val ≤ (wideP - 1) / 2) (h2 : r ^ 2 = y) : rootP y = r := by
  obtain ⟨s1, s2⟩ : (rootP y).val ≤ (wideP - 1) / 2 ∧ rootP y ^ 2 = y :=
    epsilon_spec (p := fun r : Fp => r.val ≤ (wideP - 1) / 2 ∧ r ^ 2 = y) ⟨r, h1, h2⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (s2.trans h2.symm) with e | e
  · exact e
  · by_cases z : r = 0
    · rw [e, z, neg_zero]
    · rw [e, ZMod.neg_val, if_neg z] at s1
      have := wideP_eq
      omega
theorem root_neg {y r : Fp} (h1 : ¬ r.val ≤ (wideP - 1) / 2) (h2 : r ^ 2 = y) : rootP y = -r := by
  refine root_eq ?_ (by rw [neg_sq, h2])
  rw [ZMod.neg_val]
  have := wideP_eq
  split <;> omega
/-- The inverse of the root, from a root y w of y. -/
theorem inverse_root {y w : Fp} (h : y * w * (y * w) = y) (z : y = 0 → w = 0) :
    Ring.inverse (rootP y) = if (wideP - 1) / 2 < (y * w).val then -w else w := by
  by_cases y0 : y = 0
  · rw [z y0, y0, root_eq (r := 0) (by simp) (by simp)]; simp
  have one : y * w * w = 1 := mul_left_cancel₀ y0 (by linear_combination h)
  split
  · rw [root_neg (r := y * w) (by omega) (by rw [sq, h])]; exact inverse_of (by linear_combination one)
  · rw [root_eq (r := y * w) (by omega) (by rw [sq, h])]; exact inverse_of one
theorem inverse_two : Ring.inverse (2 : Fp) = 181242272808961 := inverse_of (by decide +kernel)
theorem bit_value {a : Fp} (h : a ≠ 0) : bitPointP a (a ^ 2) = if a.val ≤ (wideP - 1) / 2 then 1 else 0 := by
  unfold bitPointP
  split
  · rw [root_eq ‹_› rfl, Ring.inverse_eq_inv a, mul_inv_cancel₀ h, inverse_two]; decide +kernel
  · rw [root_neg ‹_› rfl, Ring.inverse_eq_inv (-a), inv_neg, mul_neg, mul_inv_cancel₀ h, neg_add_cancel, zero_mul]

/-! ## Cubes -/
theorem both {y : Fp} (h : y ≠ 0) : y ^ 80552121248427 * y ^ 281932424369493 = 1 := by rw [← pow_add]; exact fermat h
theorem inverse_third (y : Fp) : Ring.inverse (y ^ 80552121248427) = y ^ 281932424369493 := by
  by_cases h : y = 0
  · rw [h, zero_pow (by norm_num), zero_pow (by norm_num), Ring.inverse_zero]
  · exact inverse_of (both h)
theorem cube_test {y : Fp} (h : y ≠ 0) : (y ^ 281932424369493) ^ 3 * y = 1 ↔ ∃ c, y = c ^ 3 := by
  constructor
  · intro e
    have b := both h
    refine ⟨y ^ 80552121248427, ?_⟩
    generalize y ^ 281932424369493 = t at *
    generalize y ^ 80552121248427 = s at *
    linear_combination s ^ 3 * e - y * ((s * t) ^ 2 + s * t + 1) * b
  · rintro ⟨c, rfl⟩
    have hc : c ≠ 0 := fun z => h (by rw [z]; norm_num)
    rw [← pow_mul, ← pow_mul, ← pow_add, show 3 * (281932424369493 * 3) + 3 = 362484545617920 * 7 by norm_num, pow_mul, fermat hc, one_pow]
theorem trit_eq (a b y : Fp) :
    tritPointP a b y = (a - b * y ^ 281932424369493) * (y ^ 281932424369493 * Ring.inverse 16231567131392) := by
  unfold tritPointP
  dsimp only
  rw [← Ring.inverse_pow (y ^ 80552121248427) 2, inverse_third]
  generalize y ^ 281932424369493 = t
  ring
theorem unit_cube {a c : Fp} (h : a ≠ 0) : (c * (a ^ 3) ^ 281932424369493) ^ 3 = 1 ↔ c ^ 3 = a ^ 3 := by
  have h3 : a ^ 3 ≠ 0 := pow_ne_zero _ h
  have e := (cube_test h3).2 ⟨a, rfl⟩
  generalize (a ^ 3) ^ 281932424369493 = t at *
  generalize a ^ 3 = y at *
  constructor
  · intro u; linear_combination y * u - c ^ 3 * e
  · intro u; linear_combination t ^ 3 * u + e
theorem cube_roots {u : Fp} (h : u ^ 3 = 1) : u = 1 ∨ u = 189358056374656 ∨ u = -189358056374657 := by
  have k : (189358056374656 * 189358056374657 : Fp) = -1 := by decide +kernel
  have : (u - 1) * ((u - 189358056374656) * (u - -189358056374657)) = 0 := by linear_combination h - (u - 1) * k
  simpa only [mul_eq_zero, sub_eq_zero] using this
/-- The trit as a function of a cube root of 1. -/
def third (u : Fp) : Fp := (u - u ^ 2) * Ring.inverse 16231567131392
theorem trit_third (c y : Fp) : tritPointP c (c ^ 2) y = third (c * y ^ 281932424369493) := by
  rw [trit_eq, third]; generalize y ^ 281932424369493 = t; ring
theorem third_values : third 1 = 0 ∧ third 189358056374656 = 1 ∧ third (-189358056374657) = -1 := by
  have k : Ring.inverse (16231567131392 : Fp) = 236245841368150 := inverse_of (by decide +kernel)
  simp only [third, k]
  decide +kernel
theorem trit_value {a : Fp} (h : a ≠ 0) : tritPointP a (a ^ 2) (a ^ 3) ∈ ({-1, 0, 1} : Set Fp) := by
  obtain ⟨e1, e2, e3⟩ := third_values
  rw [trit_third]
  rcases cube_roots ((unit_cube h).2 rfl) with e | e | e <;> rw [e] <;> simp [e1, e2, e3]
theorem trit_once {a : Fp} (h : a ≠ 0) (t : Fp) (ht : t ∈ ({-1, 0, 1} : Set Fp)) :
    ∃! c, c ^ 3 = a ^ 3 ∧ tritPointP c (c ^ 2) (a ^ 3) = t := by
  obtain ⟨e1, e2, e3⟩ := third_values
  have b := both (pow_ne_zero 3 h)
  obtain ⟨u, u1, u2, u3⟩ : ∃ u : Fp, u ^ 3 = 1 ∧ third u = t ∧ ∀ v, v ^ 3 = 1 → third v = t → v = u := by
    have n1 : (0 : Fp) ≠ 1 := by decide +kernel
    have n2 : (0 : Fp) ≠ -1 := by decide +kernel
    have n3 := neg_one_ne
    rcases ht with rfl | rfl | rfl
    · refine ⟨-189358056374657, by decide +kernel, e3, fun v hv e => ?_⟩
      rcases cube_roots hv with rfl | rfl | rfl
      exacts [absurd (e1.symm.trans e) n2, absurd (e2.symm.trans e).symm n3, rfl]
    · refine ⟨1, by decide +kernel, e1, fun v hv e => ?_⟩
      rcases cube_roots hv with rfl | rfl | rfl
      exacts [rfl, absurd (e2.symm.trans e).symm n1, absurd (e3.symm.trans e).symm n2]
    · refine ⟨189358056374656, by decide +kernel, e2, fun v hv e => ?_⟩
      rcases cube_roots hv with rfl | rfl | rfl
      exacts [absurd (e1.symm.trans e) n1, rfl, absurd (e3.symm.trans e) n3]
  have back : u * (a ^ 3) ^ 80552121248427 * (a ^ 3) ^ 281932424369493 = u := by rw [mul_assoc, b, mul_one]
  refine ⟨u * (a ^ 3) ^ 80552121248427, ⟨(unit_cube h).1 (by rw [back, u1]), by rw [trit_third, back, u2]⟩, ?_⟩
  rintro c ⟨c1, c2⟩
  rw [trit_third] at c2
  rw [← u3 _ ((unit_cube h).2 c1) c2, mul_assoc, mul_comm ((a ^ 3) ^ 281932424369493), b, mul_one]

end Refine.SeedEngine.Proof.WideRoots
