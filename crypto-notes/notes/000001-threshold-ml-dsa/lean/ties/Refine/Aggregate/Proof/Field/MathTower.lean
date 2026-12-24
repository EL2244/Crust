import Aggregate.Outer.Statement.FieldInstances

open Polynomial

namespace Refine.Aggregate.Math.Field

open Aggregate.Iop.Fields
open Aggregate.Circuit (xK)

theorem word_xor' (a b : ℕ) : word (a ^^^ b) = word a + word b := by
  rw [word, word, word, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp [CharTwo.add_self_eq_zero]

theorem word_zero' : word 0 = 0 := by simp [word]

theorem word_one' : word 1 = 1 := by rw [word_eq_ev (by norm_num)]; simp

theorem word_inj' {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : word a = word b ↔ a = b :=
  ⟨fun h => word_injOn ha hb h, fun h => h ▸ rfl⟩

noncomputable def e2 (k₀ k₁ : K) : E2 := algebraMap K E2 k₀ + algebraMap K E2 k₁ * U

noncomputable def e4 (k₀ k₁ k₂ k₃ : K) : E4 :=
  algebraMap K E4 k₀ + algebraMap K E4 k₁ * Y + algebraMap K E4 k₂ * Y ^ 2 +
    algebraMap K E4 k₃ * Y ^ 3

theorem of2_eq (a b : ℕ) : of2 a b = e2 (word a) (word b) := rfl
theorem of4_eq (a b c d : ℕ) : of4 a b c d = e4 (word a) (word b) (word c) (word d) := rfl

theorem U_root : U ^ 2 + algebraMap K E2 xK * U + 1 = 0 := by
  have h : aeval U mod2 = 0 := by rw [U, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simpa [mod2] using h

theorem Y_root' : Y ^ 4 + Y ^ 3 + (algebraMap K E4 xK + 1) * Y + 1 = 0 := Y_root

theorem limb2_e2 (k₀ k₁ : K) : limb2 (e2 k₀ k₁) 0 = k₀ ∧ limb2 (e2 k₀ k₁) 1 = k₁ := by
  have h1 : e2 k₀ k₁ = AdjoinRoot.mk mod2 (C k₀ + C k₁ * X) := by
    simp [e2, U, AdjoinRoot.algebraMap_eq]
  have h2 : (C k₀ + C k₁ * X : K[X]).degree < mod2.degree := by
    rw [degree_eq_natDegree mod2_monic.ne_zero, mod2_natDegree]
    exact lt_of_le_of_lt (by compute_degree) (by norm_num : (1 : WithBot ℕ) < (2 : ℕ))
  simp only [h1, limb2, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff mod2_monic).2 h2]
  simp [coeff_C]

theorem limb4_e4 (k₀ k₁ k₂ k₃ : K) : limb4 (e4 k₀ k₁ k₂ k₃) 0 = k₀ ∧ limb4 (e4 k₀ k₁ k₂ k₃) 1 = k₁ ∧
    limb4 (e4 k₀ k₁ k₂ k₃) 2 = k₂ ∧ limb4 (e4 k₀ k₁ k₂ k₃) 3 = k₃ := by
  have h1 : e4 k₀ k₁ k₂ k₃ = AdjoinRoot.mk mod4 (C k₀ + C k₁ * X + C k₂ * X ^ 2 + C k₃ * X ^ 3) := by
    simp [e4, Y, AdjoinRoot.algebraMap_eq]
  have h2 : (C k₀ + C k₁ * X + C k₂ * X ^ 2 + C k₃ * X ^ 3 : K[X]).degree < mod4.degree := by
    rw [degree_eq_natDegree mod4_monic.ne_zero, mod4_natDegree]
    exact lt_of_le_of_lt (by compute_degree) (by norm_num : (3 : WithBot ℕ) < (4 : ℕ))
  simp only [h1, limb4, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff mod4_monic).2 h2]
  simp [coeff_C, coeff_X]

theorem e2_inj {a b c d : K} : e2 a b = e2 c d ↔ a = c ∧ b = d := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have h0 := limb2_e2 a b
  rw [h] at h0
  exact ⟨h0.1.symm.trans (limb2_e2 c d).1, h0.2.symm.trans (limb2_e2 c d).2⟩

theorem e4_inj {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : K} :
    e4 a₀ a₁ a₂ a₃ = e4 b₀ b₁ b₂ b₃ ↔ a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2.1, h.2.2.1, h.2.2.2]⟩
  have h0 := limb4_e4 a₀ a₁ a₂ a₃
  have h1 := limb4_e4 b₀ b₁ b₂ b₃
  rw [h] at h0
  exact ⟨h0.1.symm.trans h1.1, h0.2.1.symm.trans h1.2.1, h0.2.2.1.symm.trans h1.2.2.1,
    h0.2.2.2.symm.trans h1.2.2.2⟩

theorem limb2_of2 (a b : ℕ) : limb2 (of2 a b) 0 = word a ∧ limb2 (of2 a b) 1 = word b :=
  limb2_e2 _ _

theorem of2_inj {a b c d : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64)
    (hd : d < 2 ^ 64) : of2 a b = of2 c d ↔ a = c ∧ b = d := by
  rw [of2_eq, of2_eq, e2_inj, word_inj' ha hc, word_inj' hb hd]

theorem of4_inj {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℕ} (h₀ : a₀ < 2 ^ 64) (h₁ : a₁ < 2 ^ 64)
    (h₂ : a₂ < 2 ^ 64) (h₃ : a₃ < 2 ^ 64) (g₀ : b₀ < 2 ^ 64) (g₁ : b₁ < 2 ^ 64) (g₂ : b₂ < 2 ^ 64)
    (g₃ : b₃ < 2 ^ 64) :
    of4 a₀ a₁ a₂ a₃ = of4 b₀ b₁ b₂ b₃ ↔ a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  rw [of4_eq, of4_eq, e4_inj, word_inj' h₀ g₀, word_inj' h₁ g₁, word_inj' h₂ g₂, word_inj' h₃ g₃]

theorem e2_add (a b c d : K) : e2 (a + c) (b + d) = e2 a b + e2 c d := by
  simp only [e2, map_add]; ring

theorem e4_add (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : K) :
    e4 (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) = e4 a₀ a₁ a₂ a₃ + e4 b₀ b₁ b₂ b₃ := by
  simp only [e4, map_add]; ring

theorem of2_xor (a b c d : ℕ) : of2 (a ^^^ c) (b ^^^ d) = of2 a b + of2 c d := by
  simp only [of2_eq, word_xor', e2_add]

theorem of4_xor (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℕ) :
    of4 (a₀ ^^^ b₀) (a₁ ^^^ b₁) (a₂ ^^^ b₂) (a₃ ^^^ b₃) = of4 a₀ a₁ a₂ a₃ + of4 b₀ b₁ b₂ b₃ := by
  simp only [of4_eq, word_xor', e4_add]

theorem e2_k (k : K) : e2 k 0 = algebraMap K E2 k := by simp [e2]
theorem e4_k (k : K) : e4 k 0 0 0 = algebraMap K E4 k := by simp [e4]

theorem of2_zero : of2 0 0 = 0 := by simp [of2_eq, word_zero', e2]
theorem of2_one : of2 1 0 = 1 := by simp [of2_eq, word_zero', word_one', e2]
theorem of4_zero : of4 0 0 0 0 = 0 := by simp [of4_eq, word_zero', e4]
theorem of2_k (w : ℕ) : of2 w 0 = algebraMap K E2 (word w) := by rw [of2_eq, word_zero', e2_k]

theorem of4_k (w : ℕ) : of4 w 0 0 0 = algebraMap K E4 (word w) := by rw [of4_eq, word_zero', e4_k]

theorem of4_basis : of4 1 0 0 0 = Y ^ 0 ∧ of4 0 1 0 0 = Y ^ 1 ∧ of4 0 0 1 0 = Y ^ 2 ∧
    of4 0 0 0 1 = Y ^ 3 := by
  simp [of4_eq, word_zero', word_one', e4]

theorem e2_mul_k (a b k : K) : e2 (a * k) (b * k) = e2 a b * algebraMap K E2 k := by
  simp only [e2, map_mul]; ring

noncomputable def w3 (c₀ c₁ c₂ : K) : E2 :=
  algebraMap K E2 c₀ + algebraMap K E2 c₁ * U + algebraMap K E2 c₂ * U ^ 2

theorem w3_zero : w3 0 0 0 = 0 := by simp [w3]

theorem w3_add (c₀ c₁ c₂ d₀ d₁ d₂ : K) :
    w3 (c₀ + d₀) (c₁ + d₁) (c₂ + d₂) = w3 c₀ c₁ c₂ + w3 d₀ d₁ d₂ := by
  simp only [w3, map_add]; ring

theorem w3_product (a₀ a₁ b₀ b₁ : K) :
    w3 (a₀ * b₀) (a₁ * b₀ + a₀ * b₁) (a₁ * b₁) = e2 a₀ a₁ * e2 b₀ b₁ := by
  simp only [w3, e2, map_add, map_mul]; ring

theorem w3_square (a₀ a₁ : K) : w3 (a₀ * a₀) 0 (a₁ * a₁) = e2 a₀ a₁ * e2 a₀ a₁ := by
  have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
  simp only [w3, e2, map_mul, map_zero]
  linear_combination (-(algebraMap K E2 a₀ * algebraMap K E2 a₁ * U)) * h2

theorem w3_scaled (a₀ a₁ k : K) : w3 (a₀ * k) (a₁ * k) 0 = e2 a₀ a₁ * algebraMap K E2 k := by
  simp only [w3, e2, map_mul, map_zero]; ring

theorem w3_reduce (c₀ c₁ c₂ : K) : e2 (c₀ + c₂) (c₁ + xK * c₂) = w3 c₀ c₁ c₂ := by
  have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
  simp only [w3, e2, map_add, map_mul]
  linear_combination (-(algebraMap K E2 c₂)) * U_root +
    (algebraMap K E2 c₂ + algebraMap K E2 c₂ * algebraMap K E2 xK * U) * h2

noncomputable def w7 (c₀ c₁ c₂ c₃ c₄ c₅ c₆ : K) : E4 :=
  algebraMap K E4 c₀ + algebraMap K E4 c₁ * Y + algebraMap K E4 c₂ * Y ^ 2 +
    algebraMap K E4 c₃ * Y ^ 3 + algebraMap K E4 c₄ * Y ^ 4 + algebraMap K E4 c₅ * Y ^ 5 +
    algebraMap K E4 c₆ * Y ^ 6

theorem w7_zero : w7 0 0 0 0 0 0 0 = 0 := by simp [w7]

theorem w7_add (c₀ c₁ c₂ c₃ c₄ c₅ c₆ d₀ d₁ d₂ d₃ d₄ d₅ d₆ : K) :
    w7 (c₀ + d₀) (c₁ + d₁) (c₂ + d₂) (c₃ + d₃) (c₄ + d₄) (c₅ + d₅) (c₆ + d₆) =
      w7 c₀ c₁ c₂ c₃ c₄ c₅ c₆ + w7 d₀ d₁ d₂ d₃ d₄ d₅ d₆ := by
  simp only [w7, map_add]; ring

theorem w7_add_e (c₀ c₁ c₂ c₃ c₄ c₅ c₆ a₀ a₁ a₂ a₃ : K) :
    w7 (c₀ + a₀) (c₁ + a₁) (c₂ + a₂) (c₃ + a₃) c₄ c₅ c₆ =
      w7 c₀ c₁ c₂ c₃ c₄ c₅ c₆ + e4 a₀ a₁ a₂ a₃ := by
  simp only [w7, e4, map_add]; ring

theorem kara_mid (a₀ a₁ b₀ b₁ : K) :
    (a₀ + a₁) * (b₀ + b₁) + a₀ * b₀ + a₁ * b₁ = a₁ * b₀ + a₀ * b₁ := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  linear_combination (a₀ * b₀ + a₁ * b₁) * h2

theorem w7_wide (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ l₀ l₁ l₂ h₀ h₁ h₂ m₀ m₁ m₂ : K)
    (hl₀ : l₀ = a₀ * b₀) (hl₁ : l₁ = a₁ * b₀ + a₀ * b₁) (hl₂ : l₂ = a₁ * b₁)
    (hh₀ : h₀ = a₂ * b₂) (hh₁ : h₁ = a₃ * b₂ + a₂ * b₃) (hh₂ : h₂ = a₃ * b₃)
    (hm₀ : m₀ = (a₀ + a₂) * (b₀ + b₂)) (hm₁ : m₁ = (a₁ + a₃) * (b₀ + b₂) + (a₀ + a₂) * (b₁ + b₃))
    (hm₂ : m₂ = (a₁ + a₃) * (b₁ + b₃)) :
    w7 l₀ l₁ (m₀ + l₀ + (l₂ + h₀)) (m₁ + l₁ + h₁) (m₂ + h₂ + (l₂ + h₀)) h₁ h₂ =
      e4 a₀ a₁ a₂ a₃ * e4 b₀ b₁ b₂ b₃ := by
  subst hl₀ hl₁ hl₂ hh₀ hh₁ hh₂ hm₀ hm₁ hm₂
  simp only [w7, e4, map_add, map_mul]
  generalize algebraMap K E4 a₀ = A0, algebraMap K E4 a₁ = A1, algebraMap K E4 a₂ = A2,
    algebraMap K E4 a₃ = A3, algebraMap K E4 b₀ = B0, algebraMap K E4 b₁ = B1,
    algebraMap K E4 b₂ = B2, algebraMap K E4 b₃ = B3, Y = y
  have h2 : (2 : E4) = 0 := CharTwo.two_eq_zero
  linear_combination ((A0 * B0 + A2 * B2) * y ^ 2 + (A1 * B0 + A0 * B1 + A3 * B2 + A2 * B3) * y ^ 3 +
    (A1 * B1 + A3 * B3) * y ^ 4) * h2

theorem w7_wide_k (a₀ a₁ a₂ a₃ k : K) :
    w7 (a₀ * k) (a₁ * k) (a₂ * k) (a₃ * k) 0 0 0 = e4 a₀ a₁ a₂ a₃ * algebraMap K E4 k := by
  simp only [w7, e4, map_mul, map_zero]; ring

theorem w7_reduce_low (c₀ c₁ c₂ c₃ : K) : e4 c₀ c₁ c₂ c₃ = w7 c₀ c₁ c₂ c₃ 0 0 0 := by
  simp [w7, e4]

theorem w7_reduce_with (c₀ c₁ c₂ c₃ c₄ c₅ c₆ : K) :
    e4 (c₀ + (c₄ + (c₅ + c₆))) (c₁ + c₄ + xK * (c₄ + (c₅ + c₆))) (c₂ + c₅ + xK * (c₅ + c₆))
      (c₃ + c₄ + c₅ + xK * c₆) = w7 c₀ c₁ c₂ c₃ c₄ c₅ c₆ := by
  have hy := Y_root'
  simp only [w7, e4, map_add, map_mul]
  generalize algebraMap K E4 c₀ = C0, algebraMap K E4 c₁ = C1, algebraMap K E4 c₂ = C2,
    algebraMap K E4 c₃ = C3, algebraMap K E4 c₄ = C4, algebraMap K E4 c₅ = C5,
    algebraMap K E4 c₆ = C6, algebraMap K E4 xK = x, Y = y at hy ⊢
  grind

theorem iota_e2 (k₀ k₁ : K) : iota (e2 k₀ k₁) = algebraMap K E4 k₀ +
    of4 0x8e599c5a232d87bc 0x2adec2f6fb57d3df 0xaab608238858a420 0xc034656ab987bbf2 *
      algebraMap K E4 k₁ := by
  rw [iota, (limb2_e2 k₀ k₁).1, (limb2_e2 k₀ k₁).2, u, mul_comm]

theorem p0_e4 (k₀ k₁ k₂ k₃ : K) : p0 (e4 k₀ k₁ k₂ k₃) = algebraMap K E2 k₀ +
    (of2 0xc5c2c5b07b6f896c 0xc034656ab987bbf2 * algebraMap K E2 k₂ +
      of2 0x39f6a163d13b42e7 0x4034656ab987bbfe * algebraMap K E2 k₃) := by
  obtain ⟨h0, -, h2, h3⟩ := limb4_e4 k₀ k₁ k₂ k₃
  rw [p0, h0, h2, h3, ← parts.2.2.2.2.2.1, b]; ring

theorem p1_e4 (k₀ k₁ k₂ k₃ : K) : p1 (e4 k₀ k₁ k₂ k₃) = algebraMap K E2 k₁ +
    (of2 0x18ef95c0b8a653e4 0x800000000000000d * algebraMap K E2 k₂ +
      of2 0x5d459aa5b0c6ad77 0x4034656ab987bbff * algebraMap K E2 k₃) := by
  obtain ⟨-, h1, h2, h3⟩ := limb4_e4 k₀ k₁ k₂ k₃
  rw [p1, h1, h2, h3, ← parts.2.2.2.2.2.2, a]; ring

theorem lam_add (ρ : E2) (e e' : E4) : lam ρ (e + e') = lam ρ e + lam ρ e' := parts.2.2.1 ρ e e'

theorem lam_k (ρ : E2) (k : K) (e : E4) :
    lam ρ (algebraMap K E4 k * e) = lam ρ e * algebraMap K E2 k := by
  rw [← embed.2.2.2.1 k, parts.2.2.2.1, mul_comm]

theorem lam_e4 (ρ : E2) (k₀ k₁ k₂ k₃ : K) : lam ρ (e4 k₀ k₁ k₂ k₃) =
    lam ρ (Y ^ 0) * algebraMap K E2 k₀ + lam ρ (Y ^ 1) * algebraMap K E2 k₁ +
      lam ρ (Y ^ 2) * algebraMap K E2 k₂ + lam ρ (Y ^ 3) * algebraMap K E2 k₃ := by
  rw [← lam_k, ← lam_k, ← lam_k, ← lam_k, ← lam_add, ← lam_add, ← lam_add, e4, pow_zero, pow_one,
    mul_one]

theorem pow_two_pow_succ {R : Type*} [Monoid R] (v : R) (n : ℕ) :
    v ^ 2 ^ n * v ^ 2 ^ n = v ^ 2 ^ (n + 1) := by
  rw [← pow_add, pow_succ 2 n]; congr 1; omega

theorem chain_odd {R : Type*} [Monoid R] (v r : R) (n : ℕ) (h : r = v ^ (2 ^ n - 1)) :
    (r ^ 2 ^ n * r) ^ 2 ^ 1 * v = v ^ (2 ^ (2 * n + 1) - 1) := by
  have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = m + 1 := ⟨2 ^ n - 1, by omega⟩
  have h1 : 2 ^ (2 * n + 1) = (m + 1) * (m + 1) * 2 := by rw [pow_succ, two_mul, pow_add, hm]
  subst h
  rw [h1, hm, ← pow_mul, ← pow_add, ← pow_mul, ← pow_succ]
  congr 1
  simp only [Nat.add_sub_cancel]
  apply Nat.eq_sub_of_add_eq; ring

theorem pow_card_sub_two {F : Type*} [Field F] {q : ℕ} (hq : Nat.card F = q) (h3 : 3 ≤ q) (v : F) :
    v ^ (q - 2) = v⁻¹ := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype F := Fintype.ofFinite F
  by_cases hv : v = 0
  · rw [hv, inv_zero, zero_pow (by omega)]
  · have h := FiniteField.pow_card_sub_one_eq_one v hv
    rw [← Nat.card_eq_fintype_card, hq, show q - 1 = q - 2 + 1 by omega, pow_succ] at h
    exact eq_inv_of_mul_eq_one_left h

theorem K_inv (v r : K) (h : r = v ^ (2 ^ 63 - 1)) : r * r = v⁻¹ := by
  rw [h, ← pow_add, ← pow_card_sub_two Aggregate.Circuit.card_K64 (by norm_num) v]
  congr 1

theorem e2_norm (a₀ a₁ : K) :
    e2 a₀ a₁ * e2 (a₀ + xK * a₁) a₁ = algebraMap K E2 (a₀ * a₀ + xK * a₀ * a₁ + a₁ * a₁) := by
  have hu := U_root
  simp only [e2, map_add, map_mul]
  generalize algebraMap K E2 a₀ = A, algebraMap K E2 a₁ = B, algebraMap K E2 xK = x, U = y at hu ⊢
  grind

theorem e2_inverse (a₀ a₁ : K) :
    e2 (a₀ + xK * a₁) a₁ * algebraMap K E2 (limb2 (e2 a₀ a₁ * e2 (a₀ + xK * a₁) a₁) 0)⁻¹ =
      (e2 a₀ a₁)⁻¹ := by
  have hn := e2_norm a₀ a₁
  set N := a₀ * a₀ + xK * a₀ * a₁ + a₁ * a₁
  have hl : limb2 (e2 a₀ a₁ * e2 (a₀ + xK * a₁) a₁) 0 = N := by
    rw [hn, ← e2_k]; exact (limb2_e2 N 0).1
  rw [hl]
  by_cases hN : N = 0
  · rw [hN, map_zero, mul_eq_zero] at hn
    have h0 : e2 a₀ a₁ = 0 := by
      rcases hn with h | h
      · exact h
      · have h' : e2 (a₀ + xK * a₁) a₁ = e2 0 0 := by rw [h]; simp [e2]
        obtain ⟨h1, h2⟩ := e2_inj.1 h'
        rw [h2, mul_zero, add_zero] at h1
        rw [h1, h2]; simp [e2]
    rw [hN, h0]; simp
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [← mul_assoc, hn, ← map_mul, mul_inv_cancel₀ hN, map_one]

end Refine.Aggregate.Math.Field
