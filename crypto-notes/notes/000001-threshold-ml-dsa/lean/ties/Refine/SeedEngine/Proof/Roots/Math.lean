import Refine.SeedEngine.Statement.Roots
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime
/-! # Square roots and cube roots modulo q -/
noncomputable section
namespace Refine.SeedEngine.Proof.Roots
open Classical

instance prime : Fact (Nat.Prime q) := ⟨by norm_num⟩

theorem fermat {a : Fq} (h : a ≠ 0) : a ^ 8380416 = 1 := ZMod.pow_card_sub_one_eq_one h
theorem inverse_of {a b : Fq} (h : a * b = 1) : Ring.inverse a = b := by
  rw [Ring.inverse_eq_inv]; exact inv_eq_of_mul_eq_one_right h

/-- The generator of the residues whose order is a power of two. -/
def T : Fq := 1938117
theorem T_half : T ^ 4096 = -1 := by
  show (1938117 : ZMod 8380417) ^ 4096 = -1
  reduce_mod_char
theorem neg_one_ne : (-1 : Fq) ≠ 1 := by decide +kernel
theorem T_full : T ^ 8192 = 1 := by rw [show 8192 = 4096 * 2 by norm_num, pow_mul, T_half, neg_one_sq]
theorem T_prim : IsPrimitiveRoot T 8192 := by
  have : orderOf T = 2 ^ (12 + 1) := orderOf_eq_prime_pow (by rw [show 2 ^ 12 = 4096 by norm_num, T_half]; exact neg_one_ne)
    (by rw [show 2 ^ (12 + 1) = 8192 by norm_num, T_full])
  rw [show (8192 : ℕ) = orderOf T by rw [this]; norm_num]
  exact IsPrimitiveRoot.orderOf T
theorem member {y : Fq} (h : y ≠ 0) : ∃ j < 8192, T ^ j = y * (y ^ 511 * y ^ 511) := by
  apply T_prim.eq_pow_of_pow_eq_one
  rw [show y * (y ^ 511 * y ^ 511) = y ^ 1023 by ring, ← pow_mul]
  exact fermat h
theorem even_of_square {y : Fq} {e : ℕ} (h : y ≠ 0) (hs : IsSquare y) (he : T ^ e = y * (y ^ 511 * y ^ 511)) : e % 2 = 0 := by
  obtain ⟨c, rfl⟩ := hs
  have hc : c ≠ 0 := fun z => h (by rw [z, mul_zero])
  have h1 : (T ^ e) ^ 4096 = 1 := by
    rw [he, show c * c * ((c * c) ^ 511 * (c * c) ^ 511) = c ^ 2046 by ring, ← pow_mul]
    exact fermat hc
  rw [← pow_mul, mul_comm, pow_mul, T_half] at h1
  by_contra o
  rw [(Nat.odd_iff.2 (by omega) : Odd e).neg_one_pow] at h1
  exact neg_one_ne h1
theorem inverts {y w : Fq} {e : ℕ} (h : e % 2 = 0) (hl : e < 8192) (he : T ^ e = y * (w * w)) :
    w * T ^ ((8192 - e / 2) % 8192) * (w * T ^ ((8192 - e / 2) % 8192)) * y = 1 := by
  generalize hk : (8192 - e / 2) % 8192 = k
  calc w * T ^ k * (w * T ^ k) * y = y * (w * w) * (T ^ k * T ^ k) := by ring
    _ = T ^ (8192 * ((e + (k + k)) / 8192)) := by rw [← he, ← pow_add, ← pow_add]; congr 1; omega
    _ = 1 := by rw [pow_mul, T_full, one_pow]
theorem square_of {y v : Fq} (h : v * v * y = 1) : IsSquare y := ⟨y * v, by linear_combination (-y) * h⟩

theorem root_eq {y r : Fq} (h1 : r.val ≤ (q - 1) / 2) (h2 : r ^ 2 = y) : root y = r := by
  obtain ⟨s1, s2⟩ : (root y).val ≤ (q - 1) / 2 ∧ root y ^ 2 = y :=
    epsilon_spec (p := fun r : Fq => r.val ≤ (q - 1) / 2 ∧ r ^ 2 = y) ⟨r, h1, h2⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (s2.trans h2.symm) with e | e
  · exact e
  · by_cases z : r = 0
    · rw [e, z, neg_zero]
    · rw [e, ZMod.neg_val, if_neg z] at s1
      simp only [q] at *; omega
theorem root_neg {y r : Fq} (h1 : ¬ r.val ≤ (q - 1) / 2) (h2 : r ^ 2 = y) : root y = -r := by
  refine root_eq ?_ (by rw [neg_sq, h2])
  rw [ZMod.neg_val]
  split
  · omega
  · simp only [q] at *; omega
theorem inverse_root {y v : Fq} (h : v * v * y = 1) :
    Ring.inverse (root y) = if 4190208 < (y * v).val then -v else v := by
  have h2 : (y * v) ^ 2 = y := by linear_combination y * h
  split
  · rw [root_neg (by simp only [q] at *; omega) h2]; exact inverse_of (by linear_combination h)
  · rw [root_eq (by simp only [q] at *; omega) h2]; exact inverse_of (by linear_combination h)
theorem inverse_root_zero : Ring.inverse (root 0) = (0 : Fq) ^ 511 := by
  rw [root_eq (r := 0) (by simp) (by simp)]; simp
theorem inverse_two : Ring.inverse (2 : Fq) = 4190209 := inverse_of (by decide +kernel)
theorem bit_value {a : Fq} (h : a ≠ 0) : bitPoint a (a ^ 2) = if a.val ≤ (q - 1) / 2 then 1 else 0 := by
  unfold bitPoint
  split
  · rw [root_eq ‹_› rfl, Ring.inverse_eq_inv a, mul_inv_cancel₀ h, inverse_two]; decide +kernel
  · rw [root_neg ‹_› rfl, Ring.inverse_eq_inv (-a), inv_neg, mul_neg, mul_inv_cancel₀ h, neg_add_cancel, zero_mul]

/-! ## Cubes -/
theorem both {y : Fq} (h : y ≠ 0) : y ^ 1862315 * y ^ 6518101 = 1 := by rw [← pow_add]; exact fermat h
theorem inverse_third (y : Fq) : Ring.inverse (y ^ 1862315) = y ^ 6518101 := by
  by_cases h : y = 0
  · rw [h, zero_pow (by norm_num), zero_pow (by norm_num), Ring.inverse_zero]
  · exact inverse_of (both h)
theorem cube_test {y : Fq} (h : y ≠ 0) : y ^ 6518101 * (y ^ 6518101 * y ^ 6518101) * y = 1 ↔ IsCube y := by
  constructor
  · intro e
    have b := both h
    refine ⟨y ^ 1862315, ?_⟩
    generalize y ^ 6518101 = t at *
    generalize y ^ 1862315 = s at *
    linear_combination s ^ 3 * e - y * ((s * t) ^ 2 + s * t + 1) * b
  · rintro ⟨c, rfl⟩
    have hc : c ≠ 0 := fun z => h (by rw [z]; norm_num)
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, show 3 * 6518101 + (3 * 6518101 + 3 * 6518101) + 3 = 8380416 * 7 by norm_num,
      pow_mul, fermat hc, one_pow]
theorem trit_eq (a b y : Fq) : tritPoint a b y = (a - b * y ^ 6518101) * (y ^ 6518101 * Ring.inverse 1898495) := by
  unfold tritPoint
  dsimp only
  rw [← Ring.inverse_pow (y ^ 1862315) 2, inverse_third]
  generalize y ^ 6518101 = t
  ring
theorem unit_cube {a c : Fq} (h : a ≠ 0) : (c * (a ^ 3) ^ 6518101) ^ 3 = 1 ↔ c ^ 3 = a ^ 3 := by
  have h3 : a ^ 3 ≠ 0 := pow_ne_zero _ h
  have e := (cube_test h3).2 ⟨a, rfl⟩
  generalize (a ^ 3) ^ 6518101 = t at *
  generalize a ^ 3 = y at *
  constructor
  · intro u; linear_combination y * u - c ^ 3 * e
  · intro u; linear_combination t ^ 3 * u + e
theorem cube_roots {u : Fq} (h : u ^ 3 = 1) : u = 1 ∨ u = 949247 ∨ u = -949248 := by
  have k : (949247 * 949248 : Fq) = -1 := by decide +kernel
  have : (u - 1) * ((u - 949247) * (u - -949248)) = 0 := by linear_combination h - (u - 1) * k
  simpa only [mul_eq_zero, sub_eq_zero] using this
/-- The trit as a function of a cube root of 1. -/
def third (u : Fq) : Fq := (u - u ^ 2) * Ring.inverse 1898495
theorem trit_third (c y : Fq) : tritPoint c (c ^ 2) y = third (c * y ^ 6518101) := by
  rw [trit_eq, third]; generalize y ^ 6518101 = t; ring
theorem third_values : third 1 = 0 ∧ third 949247 = 1 ∧ third (-949248) = -1 := by
  have k : Ring.inverse (1898495 : Fq) = 4954113 := inverse_of (by decide +kernel)
  simp only [third, k]
  decide +kernel
theorem trit_value {a : Fq} (h : a ≠ 0) : tritPoint a (a ^ 2) (a ^ 3) ∈ ({-1, 0, 1} : Set Fq) := by
  obtain ⟨e1, e2, e3⟩ := third_values
  rw [trit_third]
  rcases cube_roots ((unit_cube h).2 rfl) with e | e | e <;> rw [e] <;> simp [e1, e2, e3]
theorem trit_once {a : Fq} (h : a ≠ 0) (t : Fq) (ht : t ∈ ({-1, 0, 1} : Set Fq)) :
    ∃! c, c ^ 3 = a ^ 3 ∧ tritPoint c (c ^ 2) (a ^ 3) = t := by
  obtain ⟨e1, e2, e3⟩ := third_values
  have b := both (pow_ne_zero 3 h)
  obtain ⟨u, u1, u2, u3⟩ : ∃ u : Fq, u ^ 3 = 1 ∧ third u = t ∧ ∀ v, v ^ 3 = 1 → third v = t → v = u := by
    have n1 : (0 : Fq) ≠ 1 := by decide +kernel
    have n2 : (0 : Fq) ≠ -1 := by decide +kernel
    have n3 := neg_one_ne
    rcases ht with rfl | rfl | rfl
    · refine ⟨-949248, by decide +kernel, e3, fun v hv e => ?_⟩
      rcases cube_roots hv with rfl | rfl | rfl
      exacts [absurd (e1.symm.trans e) n2, absurd (e2.symm.trans e).symm n3, rfl]
    · refine ⟨1, by decide +kernel, e1, fun v hv e => ?_⟩
      rcases cube_roots hv with rfl | rfl | rfl
      exacts [rfl, absurd (e2.symm.trans e).symm n1, absurd (e3.symm.trans e).symm n2]
    · refine ⟨949247, by decide +kernel, e2, fun v hv e => ?_⟩
      rcases cube_roots hv with rfl | rfl | rfl
      exacts [absurd (e1.symm.trans e) n1, rfl, absurd (e3.symm.trans e) n3]
  have back : u * (a ^ 3) ^ 1862315 * (a ^ 3) ^ 6518101 = u := by rw [mul_assoc, b, mul_one]
  refine ⟨u * (a ^ 3) ^ 1862315, ⟨(unit_cube h).1 (by rw [back, u1]), by rw [trit_third, back, u2]⟩, ?_⟩
  rintro c ⟨c1, c2⟩
  rw [trit_third] at c2
  rw [← u3 _ ((unit_cube h).2 c1) c2, mul_assoc, mul_comm ((a ^ 3) ^ 6518101), b, mul_one]

/-! ## Spares -/
theorem spares_past {l : List ℕ} {a : ℕ} (h : l.length ≤ a) : spareLanes l a = [] := by
  rw [spareLanes, Nat.sub_eq_zero_of_le h]; rfl
theorem spares_step {l : List ℕ} {a : ℕ} (h : a < l.length) :
    spareLanes l a = if l[a]! = 0 then spareLanes l (a + 1) else a :: spareLanes l (a + 1) := by
  rw [spareLanes, spareLanes, show l.length - a = l.length - (a + 1) + 1 by omega, List.range'_succ, List.filter_cons]
  by_cases z : l[a]! = 0
  · rw [if_pos z, if_neg (by simpa using z)]
  · rw [if_neg z, if_pos (by simpa using z)]
theorem mem_spares {l : List ℕ} {a p : ℕ} (h : p ∈ spareLanes l a) : a ≤ p ∧ p < l.length ∧ l[p]! ≠ 0 := by
  rw [spareLanes, List.mem_filter, List.mem_range'_1] at h
  exact ⟨h.1.1, by omega, by simpa using h.2⟩
theorem count_take {l : List ℕ} {i : ℕ} (h : i < l.length) :
    (l.take (i + 1)).count 0 = (l.take i).count 0 + if l[i]! = 0 then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem h, List.count_append, getElem!_pos l i h]
  by_cases z : l[i] = 0 <;> simp [z]
theorem pick_facts (l : List ℕ) (n i p : ℕ) (hi : i < n) (hn : n ≤ l.length) (h : pick l n i = some p) :
    p < l.length ∧ l[p]! ≠ 0 ∧ ∀ j < n, pick l n j = some p → j = i := by
  have apart : ∀ i j, i < j → j < n → l[i]! = 0 → (l.take i).count 0 < (l.take j).count 0 := fun i j hij hj z => by
    have := count_take (l := l) (i := i) (by omega)
    rw [if_pos z] at this
    have := (List.take_prefix_take_left (l := l) (show i + 1 ≤ j by omega)).sublist.count_le 0
    omega
  unfold pick at h ⊢
  split at h
  · obtain rfl := Option.some.inj h
    refine ⟨by omega, ‹_›, fun j _ e => ?_⟩
    split at e
    · exact Option.some.inj e
    · have := mem_spares (List.mem_of_getElem? e); omega
  · obtain ⟨m1, m2, m3⟩ := mem_spares (List.mem_of_getElem? h)
    refine ⟨m2, m3, fun j hj e => ?_⟩
    split at e
    · obtain rfl := Option.some.inj e; omega
    · have nd : (spareLanes l n).Nodup := List.Nodup.filter _ (List.nodup_range' ..)
      have hlt := (List.getElem?_eq_some_iff.1 e).1
      have := (List.getElem?_inj hlt nd).1 (e.trans h.symm)
      rcases Nat.lt_trichotomy i j with c | c | c
      · have := apart i j c hj (by simpa using ‹¬ l[i]! ≠ 0›); omega
      · exact c.symm
      · have := apart j i c hi (by simpa using ‹¬ l[j]! ≠ 0›); omega

theorem bitsAndTrits : BitsAndTrits := ⟨pick_facts, fun _ h => ⟨bit_value h, trit_value h, trit_once h⟩⟩

end Refine.SeedEngine.Proof.Roots
