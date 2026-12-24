import Mathlib
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
/-! Switch identity, the squaring chain and packing of errors. -/
open Polynomial Finset
namespace RowLeaf

variable {K : Type*} [Field K] [CharP K 2]

lemma frob_sum {α : Type*} (s : Finset α) (f : α → K) (n : ℕ) :
    (∑ a ∈ s, f a) ^ 2 ^ n = ∑ a ∈ s, f a ^ 2 ^ n := sum_pow_char_pow 2 n s f

/-- **Switch identity.** Symbols x(I,s) = Σ_b T_b bit(I,s,b) with bits in {0,1}; T, T* ⊂ GF(2^e) ⊂ K trace-dual,
e = e0+1. Then b_kj = Σ_I w^(2^j) x, and v^(2^(e-1)) = Σ_j Q_j^(2^(e-1-j)). -/
theorem switch_id {κ I σ β : Type*} [Fintype κ] [Fintype I] [Fintype σ] [Fintype β] [DecidableEq β] (e0 : ℕ)
    (T Ts : β → K) (hd : ∀ b b', ∑ i ∈ range (e0 + 1), (Ts b * T b') ^ 2 ^ i = if b = b' then 1 else 0)
    (bit : I → σ → β → K) (hb : ∀ i s b, bit i s b = 0 ∨ bit i s b = 1)
    (w : κ → I → K) (U : κ → σ → β → K) :
    let S := fun k s b => ∑ i, w k i * bit i s b
    let a := fun k j s => ∑ b, U k s b ^ 2 ^ j * Ts b
    let bb := fun k j s => ∑ b, T b * S k s b ^ 2 ^ j
    (∀ k j s, bb k j s = ∑ i, w k i ^ 2 ^ j * ∑ b, T b * bit i s b) ∧
    (∑ k, ∑ i, w k i * ∑ s, ∑ b, U k s b * bit i s b) ^ 2 ^ e0
      = ∑ j ∈ range (e0 + 1), (∑ k, ∑ s, a k j s * bb k j s) ^ 2 ^ (e0 - j) := by
  intro S a bb
  constructor
  · intro k j s
    have : ∀ i b, bit i s b ^ 2 ^ j = bit i s b := fun i b => by rcases hb i s b with h | h <;> simp [h]
    simp only [bb, S, frob_sum, mul_pow, this, mul_sum]
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have l : ∑ k, ∑ i, w k i * ∑ s, ∑ b, U k s b * bit i s b = ∑ k, ∑ s, ∑ b, U k s b * S k s b := by
    refine sum_congr rfl fun k _ => ?_
    simp only [S, mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have r : ∀ j ∈ range (e0 + 1), (∑ k, ∑ s, a k j s * bb k j s) ^ 2 ^ (e0 - j)
      = ∑ k, ∑ s, ∑ b, ∑ b', (U k s b * S k s b') ^ 2 ^ e0 * (Ts b * T b') ^ 2 ^ (e0 - j) := by
    intro j hj
    have hj' : e0 = j + (e0 - j) := by have := mem_range.1 hj; omega
    simp only [a, bb, sum_mul_sum, frob_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    generalize e0 - j = d at hj'
    subst hj'
    rw [pow_add, pow_mul, ← mul_pow]; congr 1; ring
  rw [l, sum_congr rfl r]
  simp only [frob_sum]
  rw [sum_comm (s := range (e0 + 1))]; refine sum_congr rfl fun k _ => ?_
  rw [sum_comm (s := range (e0 + 1))]; refine sum_congr rfl fun s _ => ?_
  rw [sum_comm (s := range (e0 + 1))]; refine sum_congr rfl fun b _ => ?_
  rw [sum_comm (s := range (e0 + 1))]
  have : ∀ b', ∑ j ∈ range (e0 + 1), (Ts b * T b') ^ 2 ^ (e0 - j) = if b = b' then 1 else 0 := fun b' => by
    rw [← hd, ← sum_range_reflect (fun i => (Ts b * T b') ^ 2 ^ i)]; rfl
  simp [← mul_sum, this]

/-- a false v makes some Q_j false (Q_(e-1) is fixed by the identity). -/
theorem sq_chain_false (e0 : ℕ) (v v' : K) (Q Q' : ℕ → K) (hv : v ≠ v')
    (h : v ^ 2 ^ e0 = ∑ j ∈ range (e0 + 1), Q j ^ 2 ^ (e0 - j))
    (h' : v' ^ 2 ^ e0 = ∑ j ∈ range (e0 + 1), Q' j ^ 2 ^ (e0 - j)) : ∃ j ≤ e0, Q j ≠ Q' j := by
  by_contra hc
  push Not at hc
  apply hv
  apply iterateFrobenius_inj K 2 e0
  simp only [iterateFrobenius_def]
  rw [h, h']
  exact sum_congr rfl fun j hj => by rw [hc j (Nat.lt_succ_iff.1 (mem_range.1 hj))]

/-- **Packing.** Errors in K', B, B, B with [K':B] + 3 ≤ [F:B] are packed by one FIXED B-linear map
into one element of F that vanishes iff all four do. -/
theorem pack4 (B K' F : Type*) [Field B] [Field K'] [Field F] [Algebra B K'] [Algebra B F]
    [FiniteDimensional B K'] [FiniteDimensional B F] (h : Module.finrank B K' + 3 ≤ Module.finrank B F) :
    ∃ φ : (K' × B × B × B) →ₗ[B] F, ∀ x, φ x = 0 ↔ x = 0 := by
  obtain ⟨φ, hφ⟩ := (finrank_le_iff_exists_linearMap (R := B) (M := K' × B × B × B) (M' := F)).1
    (by simpa [Module.finrank_prod] using h)
  exact ⟨φ, fun x => map_eq_zero_iff φ hφ⟩

#print axioms switch_id
#print axioms sq_chain_false
#print axioms pack4
end RowLeaf
