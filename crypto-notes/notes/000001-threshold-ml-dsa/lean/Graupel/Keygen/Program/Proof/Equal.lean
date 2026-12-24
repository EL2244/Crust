import Graupel.Keygen.Program.Proof.Picks
import Common.Tools.Given
/-! # Fibres of equal size, and the values that give a bit, a trit or a number -/
noncomputable section
namespace Graupel.Keygen.Program
open Classical Finset Layout
open Moulin (Fp coords)
open Moulin.Proof (psi)
open MoulinUnaided.Box (root unity cubeRoot)
open Common Whole
namespace Fibres

/-- If each fibre of π in S maps one to one into each other fibre, then π sends the uniform law on S to the uniform law. -/
theorem given_map {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {S : α → Prop} {π : α → β} (some : ∃ x, S x)
    (f : β → α → α) (into : ∀ p x, S x → S (f p x) ∧ π (f p x) = p)
    (inj : ∀ p x y, S x → S y → π x = π y → f p x = f p y → x = y) : (given (unif α) S).map π = unif β := by
  obtain ⟨x, hx⟩ := some
  have ne : (unif α).toOuterMeasure {x | S x} ≠ 0 := event_ne_zero_iff.2 ⟨x, hx, PMF.mem_support_uniformOfFintype x⟩
  have count (p q : β) : #{x | S x ∧ π x = p} ≤ #{x | S x ∧ π x = q} :=
    card_le_card_of_injOn (f q) (fun x h => by simpa using into q x (mem_filter.1 h).2.1) fun x h y h' =>
      inj q x y (mem_filter.1 h).2.1 (mem_filter.1 h').2.1 ((mem_filter.1 h).2.2.trans (mem_filter.1 h').2.2.symm)
  have mass (p : β) : (given (unif α) S).map π p = #{y | S y ∧ π y = π x} *
      ((Fintype.card α : ENNReal)⁻¹ * ((unif α).toOuterMeasure {x | S x})⁻¹) := by
    rw [(count _ p).antisymm (count p _), PMF.map_apply, tsum_fintype, ← nsmul_eq_mul, ← sum_const, sum_filter]
    exact sum_congr rfl fun y _ => by by_cases a : S y <;> by_cases b : π y = p <;> simp [given_apply ne, a, b, eq_comm (a := p)]
  have all := ((given (unif α) S).map π).tsum_coe
  simp only [mass, tsum_fintype, sum_const, card_univ, nsmul_eq_mul] at all
  exact PMF.ext fun p => (mass p).trans ((ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])).trans (unif_apply p).symm)

theorem testBit_sum {β : ℕ → ℕ} (hβ : ∀ j, β j ≤ 1) : ∀ n k, (∑ j ∈ range n, 2 ^ j * β j).testBit k = decide (k < n ∧ β k = 1)
  | 0, k => by simp
  | n + 1, k => by
    rw [sum_range_succ, add_comm, Nat.testBit_two_pow_mul_add _ (Nat.lt_pow_two_of_testBit _ fun i hi => by
      rw [testBit_sum hβ n]; exact decide_eq_false (by omega)), testBit_sum hβ n]
    split_ifs with c
    · simp [c, c.le]
    · rw [Bool.eq_iff_iff, decide_eq_true_iff]
      obtain e | e : β n = 0 ∨ β n = 1 := by have := hβ n; omega
      · rw [e, Nat.zero_testBit]
        exact ⟨nofun, fun h => by rw [show k = n by omega] at h; omega⟩
      · rw [e, Nat.testBit_one_eq_true_iff_self_eq_zero]
        exact ⟨fun h => by rw [show k = n by omega]; omega, by omega⟩

/-- The root of s with the sign b, and the cube root of 1 that gives the trit d - 1. -/
def signed (b : Bool) (s : Fp) : Fp := if b then root s else -root s
def turn : Fin 3 → Fp := ![unity ^ 2, 1, unity]
theorem turn_cube : ∀ d, turn d ^ 3 = 1 := by decide +kernel
theorem turn_trit : ∀ d, turn d - turn d ^ 2 = (unity - unity ^ 2) * (d.val - 1) := by decide +kernel
theorem exists_turn {z : Fp} (h : z ^ 3 = 1) : ∃ d, z = turn d := by
  have f : (z - unity ^ 2) * ((z - 1) * (z - unity)) = 0 := by linear_combination h + (z - 1) * (unity - 1 - z) * unity_sum
  simp only [mul_eq_zero, sub_eq_zero] at f
  rcases f with e | e | e
  exacts [⟨0, e⟩, ⟨1, e⟩, ⟨2, e⟩]
variable {τ V : ℕ → Fp} {a i : ℕ}
theorem root_sq (S : Squares V) (s : Source a) : root (sq V a) * root (sq V a) = sq V a := by
  obtain ⟨r, e⟩ := (S a s).1
  rw [e, root_mul]
theorem signed_sq (S : Squares V) (s : Source a) {b} (e : τ a = signed b (sq V a)) : sq V a = τ a * τ a := by
  cases b <;> simp [e, signed, root_sq S s]
theorem bit_signed (S : Squares V) (s : Source a) (one : τ one = 1) {b} (e : τ a = signed b (sq V a)) : decide (bit V a τ = 1) = b := by
  have r : root (sq V a) ≠ 0 := fun z => (S a s).2 (by rw [← root_sq S s, z, mul_zero])
  cases b <;> simp [bit, unit, cell, one, e, signed, r, one_add_one_eq_two, two_ne]
theorem own_sign (h : Opened τ V) (S : Squares V) (s : Source a) : τ a = signed (decide (bit V a τ = 1)) (sq V a) := by
  obtain ⟨b, e⟩ : ∃ b, τ a = signed b (sq V a) := by
    rcases mul_self_eq_mul_self_iff.1 ((h.sq a s).symm.trans (root_sq S s).symm) with e | e
    exacts [⟨true, e⟩, ⟨false, e⟩]
  rwa [bit_signed S s h.one e]
theorem root_cube (T : Tests V) (hi : i < 5632) : cubeRoot (told V .cubes i) ^ 3 = told V .cubes i := by
  obtain ⟨⟨y, e⟩, ne⟩ := T.cubes hi
  rw [← e] at ne ⊢
  exact cubeRoot_cube fun z => ne (by simp [z])
theorem trit_turn (h : Opened τ V) (T : Tests V) (hi : i < 5632) {d}
    (e : τ (twin (153728 + i) 1) = cubeRoot (told V .cubes i) * turn d) : Fin.ofNat 3 (trit V i τ + 1).val = d := by
  have r : cubeRoot (told V .cubes i) ≠ 0 := fun z => (T.cubes hi).2 (by rw [← root_cube T hi, z]; simp)
  have : trit V i τ + 1 = d.val := by
    simp only [trit, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cell,
      h.meets (meets_trit (t := 153728 + i) (by omega) (by omega)), e]
    rw [inv_mul_cancel_left₀ r, ← pow_two, ← mul_pow, inv_mul_cancel_left₀ r, turn_trit, inv_mul_cancel_left₀ unity_gap, sub_add_cancel]
  rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (d.2.trans (by decide))]
  simp
theorem own_turn (h : Opened τ V) (T : Tests V) (hi : i < 5632) :
    τ (twin (153728 + i) 1) = cubeRoot (told V .cubes i) * turn (.ofNat 3 (trit V i τ + 1).val) := by
  have r : cubeRoot (told V .cubes i) ≠ 0 := fun z => (T.cubes hi).2 (by rw [← root_cube T hi, z]; simp)
  obtain ⟨d, e⟩ := exists_turn (z := τ (twin (153728 + i) 1) / cubeRoot (told V .cubes i)) (by
    rw [div_pow, root_cube T hi, ← h.cubes i hi, div_self (T.cubes hi).2])
  rw [div_eq_iff r, mul_comm] at e
  rwa [trit_turn h T hi e]
end Fibres
end Graupel.Keygen.Program
