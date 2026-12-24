import Model.Skel.Dom
namespace Skel
open Dist

theorem multi_key {ι : Type} (keys : List ι) (x y : ι → Rat) {b : Nat} {C : Rat}
    (hx : ∀ j ∈ keys, 0 ≤ x j) (hy : ∀ j ∈ keys, 0 ≤ y j)
    (h : ∀ j ∈ keys, x j ^ (b+2) ≤ C * y j ^ (b+1)) (hC : 0 ≤ C) :
    lsum keys x ^ (b+2) ≤ keys.length * C * lsum keys y ^ (b+1) := by
  have hac : ∀ j ∈ keys, y j = 0 → x j = 0 := fun j hj h0 => by
    have := h j hj
    rw [h0, zero_pow', Rat.mul_zero, ← zero_pow' (b+1)] at this
    have := le_of_pow_le_pow _ Rat.le_refl this
    have := hx j hj; grind
  have h1 := atom_sum_le (b+1) keys x y (fun j hj => ⟨hx j hj, hy j hj, hac j hj⟩)
  have h2 : lsum keys (fun j => atom (b+1) (x j) (y j)) ≤ lsum keys (fun _ => C) := by
    apply lsum_le; intro j hj
    by_cases h0 : y j = 0
    · rw [hac j hj h0, atom_zero]; exact hC
    · have hp : 0 < y j ^ (b+1) := Rat.pow_pos (Rat.lt_of_le_of_ne (hy j hj) (Ne.symm h0))
      apply Rat.le_of_mul_le_mul_right _ hp
      unfold atom; rw [Rat.div_mul_cancel (pow_ne_zero' h0 _)]; exact h j hj
  rw [lsum_const] at h2
  have hY : 0 ≤ lsum keys y := lsum_nonneg hy
  by_cases h0 : lsum keys y = 0
  · have : lsum keys x = 0 := by
      have := lsum_eq_zero hy (le_of_eq' h0)
      rw [← lsum_zero keys]; exact lsum_congr (fun j hj => hac j hj (this j hj))
    rw [this, h0, zero_pow', zero_pow']; simp
  · have := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h1 h2) (Rat.pow_nonneg (n := b+1) hY)
    unfold atom at this
    rwa [Rat.div_mul_cancel (pow_ne_zero' h0 _)] at this

theorem avg_bound {ι : Type} (d : Dist ι) (ε e : ι → Rat) {b : Nat} {δ C : Rat} (hδ0 : 0 ≤ δ)
    (hC : 0 ≤ C) (he : ∀ i, 0 ≤ e i) (h : ∀ i, δ ≤ ε i → (ε i - δ) ^ (b+2) ≤ C * e i ^ (b+1))
    (hδ : δ ≤ d.E ε) : (d.E ε - δ) ^ (b+2) ≤ C * d.E e ^ (b+1) := by
  let x : ι → Rat := fun i => if δ ≤ ε i then ε i - δ else 0
  have hx0 : ∀ i, 0 ≤ x i := fun i => by simp only [x]; split <;> grind
  have hx : ∀ i, x i ^ (b+2) ≤ C * e i ^ (b+1) := fun i => by
    simp only [x]; split
    · exact h i ‹_›
    · rw [zero_pow']; exact Rat.mul_nonneg hC (Rat.pow_nonneg (he i))
  have hac : ∀ i, e i = 0 → x i = 0 := fun i h0 => by
    have := hx i
    rw [h0, zero_pow', Rat.mul_zero, ← zero_pow' (b+1)] at this
    have := le_of_pow_le_pow _ Rat.le_refl this
    have := hx0 i; grind
  have hat : ∀ i, atom (b+1) (x i) (e i) ≤ C := fun i => by
    by_cases h0 : e i = 0
    · rw [hac i h0, atom_zero]; exact hC
    · have hp : 0 < e i ^ (b+1) := Rat.pow_pos (Rat.lt_of_le_of_ne (he i) (Ne.symm h0))
      apply Rat.le_of_mul_le_mul_right _ hp
      unfold atom; rw [Rat.div_mul_cancel (pow_ne_zero' h0 _)]; exact hx i
  have h1 := atom_sum_le (b+1) d.atoms (fun p => p.2 * x p.1) (fun p => p.2 * e p.1) (fun p hp =>
    ⟨Rat.mul_nonneg (d.nn p hp) (hx0 _), Rat.mul_nonneg (d.nn p hp) (he _), fun h0 => by
      rcases Rat.mul_eq_zero.mp h0 with a | a
      · rw [a]; simp
      · rw [hac _ a]; simp⟩)
  have h2 : lsum d.atoms (fun p => atom (b+1) (p.2 * x p.1) (p.2 * e p.1))
      = d.E (fun i => atom (b+1) (x i) (e i)) :=
    lsum_congr (fun p _ => by rw [atom_mul, atom_self])
  have h3 : atom (b+1) (d.E x) (d.E e) ≤ C :=
    Rat.le_trans h1 (h2 ▸ d.E_le_const hC (fun i _ => hat i))
  have h4 : d.E ε - δ ≤ d.E x := by
    have a : d.E ε ≤ d.E (fun i => x i + δ) := d.E_mono (fun i => by simp only [x]; split <;> grind)
    rw [E_add, E_const] at a
    have := Rat.mul_le_mul_of_nonneg_right d.mass_le_one hδ0
    grind
  refine Rat.le_trans (pow_le_pow_left (by grind) h4 _) ?_
  have hE := d.E_nonneg he
  by_cases h0 : d.E e = 0
  · have : d.E x = 0 := by
      rw [← d.E_zero]
      exact E_congr_supp (fun i hi => hac i (d.eq_zero_of_E_le_zero he (le_of_eq' h0) i hi))
    rw [this, h0, zero_pow', zero_pow']; simp
  · have := Rat.mul_le_mul_of_nonneg_right h3 (Rat.pow_nonneg (n := b+1) hE)
    unfold atom at this
    rwa [Rat.div_mul_cancel (pow_ne_zero' h0 _)] at this

theorem bernoulli {x : Rat} (hx : 0 ≤ x) : ∀ n : Nat, (1 + x) ^ n * (1 - n * x) ≤ 1
  | 0 => by simp [Rat.pow_zero]; grind
  | n + 1 => by
    have ih := bernoulli hx n
    have h1 : 0 ≤ (1 + x) ^ n * (((n : Rat) + 1) * (x * x)) :=
      Rat.mul_nonneg (Rat.pow_nonneg (by grind))
        (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := n); grind) (Rat.mul_nonneg hx hx))
    have e : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    rw [Rat.pow_succ, e]; grind

theorem pow_le_two_pow {x : Rat} (hx : 0 ≤ x) {n n₀ m : Nat} (h₀ : 128 * (n₀ * x) ≤ 1)
    (hn : n ≤ n₀ * 88 * m) : (1 + x) ^ n ≤ 2 ^ m := by
  have h1 : (1 + x) ^ n₀ ≤ 128 / 127 := by
    have hb := bernoulli hx n₀
    have hp : 0 ≤ (1 + x) ^ n₀ := Rat.pow_nonneg (by grind)
    have := Rat.mul_le_mul_of_nonneg_left (a := 127 / 128) (b := 1 - n₀ * x) (by grind) hp
    grind
  have h2 : ((128 : Rat) / 127) ^ 88 ≤ 2 := by decide +kernel
  have h3 : (1 + x) ^ (n₀ * 88) ≤ 2 := by
    rw [pow_mul']
    exact Rat.le_trans (pow_le_pow_left (Rat.pow_nonneg (by grind)) h1 88) h2
  refine Rat.le_trans (pow_le_pow_right (by grind) hn) ?_
  rw [pow_mul']
  exact pow_le_pow_left (Rat.pow_nonneg (by grind)) h3 m

end Skel
