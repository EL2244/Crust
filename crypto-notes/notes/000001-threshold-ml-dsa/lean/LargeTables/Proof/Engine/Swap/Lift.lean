import Mathlib

/-! Lemma 3 (d): the map p ↦ p² + p + 2 ψ(p) modulo 2^m is one to one on lanes with given parities, and it reaches zero. -/
namespace LargeTables.Engine.Swap
variable {ι R : Type} [CommRing R] {ψ : (ι → R) → ι → R}
/-- ψ keeps congruences modulo powers of 2. -/
def Steady (ψ : (ι → R) → ι → R) : Prop := ∀ (k : ℕ) p p', (∀ i, (2 : R) ^ k ∣ p i - p' i) → ∀ i, (2 : R) ^ k ∣ ψ p i - ψ p' i
theorem root_exists (hψ : Steady ψ) (π : ι → R) (even : ∀ a : R, 2 ∣ a ^ 2 + a) (m : ℕ) :
    ∃ p, (∀ i, 2 ∣ p i - π i) ∧ ∀ i, (2 : R) ^ (m + 1) ∣ p i ^ 2 + p i + 2 * ψ p i := by
  induction m with
  | zero => exact ⟨π, fun i => by simp, fun i => by simpa using dvd_add (even _) (dvd_mul_right _ _)⟩
  | succ m ih =>
    obtain ⟨p, a, b⟩ := ih
    choose c hc using b
    refine ⟨fun i => p i - 2 ^ (m + 1) * c i, fun i => ?_, fun i => ?_⟩
    · rw [sub_right_comm]; exact dvd_sub (a i) ⟨2 ^ m * c i, by ring⟩
    · obtain ⟨d, hd⟩ := hψ (m + 1) (fun i => p i - 2 ^ (m + 1) * c i) p (fun i => ⟨-c i, by ring⟩) i
      refine ⟨-p i * c i + 2 ^ m * c i ^ 2 + d, ?_⟩
      linear_combination hc i + 2 * hd
theorem root_unique (hψ : Steady ψ) (odd : ∀ a : R, IsUnit (2 * a + 1)) {p p' : ι → R} (par : ∀ i, 2 ∣ p i - p' i) {m : ℕ}
    (h : ∀ i, (2 : R) ^ m ∣ (p i ^ 2 + p i + 2 * ψ p i) - (p' i ^ 2 + p' i + 2 * ψ p' i)) : ∀ i, (2 : R) ^ m ∣ p i - p' i := by
  have key (k : ℕ) (hk : k ≤ m) : ∀ i, (2 : R) ^ k ∣ p i - p' i := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro i
      obtain ⟨d, hd⟩ := hψ k p p' (ih (by omega)) i
      obtain ⟨a, ha⟩ := par i
      obtain ⟨c, hc⟩ := (pow_dvd_pow 2 hk).trans (h i)
      refine (odd (p' i + a)).dvd_mul_right.1 ⟨c - d, ?_⟩
      linear_combination hc - 2 * hd - (p i - p' i) * ha
  exact key m le_rfl
end LargeTables.Engine.Swap
