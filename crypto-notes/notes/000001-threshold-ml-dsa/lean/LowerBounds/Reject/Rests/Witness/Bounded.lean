import LowerBounds.Reject.Rests.Statement
/-! # A bound on the shown sum lies outside the class -/
noncomputable section
namespace LowerBounds.Reject.Rests.Witness
open Finset
open LowerBounds.Reject.Masked
open LowerBounds.Reject.Gauss (Vec)

variable {T R n M : ℕ} {D : Type} [MeasurableSpace D]

/-- The products of a vector with `n` given ones. -/
def prods (S : Model T R n M D) (x : Fin n → Vec R n) : Vec R n →ₗ[ℝ] (Fin n → ℝ) where
  toFun y j := pair S y (x j)
  map_add' y y' := by ext j; simp [pair, add_mul, add_div, sum_add_distrib]
  map_smul' c y := by ext j; simp [pair, mul_sum, mul_assoc, mul_div_assoc]

/-- The vectors that live on two polynomials. -/
def two (r₀ r₁ : Fin R) : (Bool × Fin n → ℝ) →ₗ[ℝ] Vec R n where
  toFun w rk := if rk.1 = r₀ then w (false, rk.2) else if rk.1 = r₁ then w (true, rk.2) else 0
  map_add' w w' := by ext rk; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' t w := by ext rk; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

theorem exists_blind_two (S : Model T R n M D) (x : Fin n → Vec R n) {r₀ r₁ : Fin R} (h01 : r₀ ≠ r₁) (hn : 0 < n) :
    ∃ (u : Vec R n) (rk : Fin R × Fin n), (rk.1 = r₀ ∨ rk.1 = r₁) ∧ u rk ≠ 0 ∧ ∀ j, pair S u (x j) = 0 := by
  have : LinearMap.ker ((prods S x).comp (two (n := n) r₀ r₁)) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
  obtain ⟨w, hw, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  obtain ⟨⟨b, j⟩, hj⟩ := Function.ne_iff.1 h0
  refine ⟨two r₀ r₁ w, (if b then r₁ else r₀, j), by cases b <;> simp, ?_, fun j => congrFun hw j⟩
  cases b
  · simpa [two] using hj
  · simpa [two, h01.symm] using hj

theorem pair_move (S : Model T R n M D) (y u x : Vec R n) (t : ℝ) (h : pair S u x = 0) :
    pair S (y + t • u) x = pair S y x := by
  have : pair S (y + t • u) x = pair S y x + t * pair S u x := by
    simp [pair, add_mul, add_div, sum_add_distrib, mul_sum, mul_assoc, mul_div_assoc]
  rw [this, h]; simp

/-- **A test of the class cannot bound what it shows.** A test of either kind that passes only when two polynomials of the shown
sum, or of one piece, lie under some bound never passes. -/
theorem bounded_never (S : Model T R n M D) (v : Fin T → Fin M → ℝ) (k : Kind) (h0 : Fin T) (hn : 0 < n)
    {r₀ r₁ : Fin R} (h01 : r₀ ≠ r₁) (hr : Reads S v k) (B : ℝ)
    (hB : (∀ d E y, S.acc d E y ≠ 0 → ∀ rk : Fin R × Fin n, rk.1 = r₀ ∨ rk.1 = r₁ → |S.shown d E y rk| ≤ B) ∨
      ∀ d E y, S.acc d E y ≠ 0 → ∀ rk : Fin R × Fin n, rk.1 = r₀ ∨ rk.1 = r₁ → |y h0 rk| ≤ B) :
    ∀ d E y, S.acc d E y = 0 := by
  intro d E y
  by_contra hne
  let C : Fin n → Matrix (Fin n) (Fin n) ℝ := fun j => match k with | .score => S.chal d | .latent => rot j
  obtain ⟨u, rk, hrk', hrk, hz⟩ := exists_blind_two S (fun j => act (C j) (comb E (v h0))) h01 hn
  let t : ℝ := (2 * B + 1) / u rk
  let y' : Fin T → Vec R n := Function.update y h0 (y h0 + t • u)
  have same : ∀ h j, pair S (y h) (act (C j) (comb E (v h))) = pair S (y' h) (act (C j) (comb E (v h))) := by
    intro h j
    by_cases hh : h = h0
    · subst hh; simp only [y', Function.update_self]; exact (pair_move S _ _ _ t (hz j)).symm
    · simp only [y', Function.update_of_ne hh]
  have eq : S.acc d E y = S.acc d E y' := by
    cases k with
    | score => exact hr d E y y' fun h => same h ⟨0, hn⟩
    | latent => exact hr.2.2 d E y y' same
  have ht : t * u rk = 2 * B + 1 := div_mul_cancel₀ _ hrk
  rcases hB with hB | hB
  · have b1 := hB d E y hne rk hrk'
    have b2 := hB d E y' (eq ▸ hne) rk hrk'
    have hs : S.shown d E y' rk = S.shown d E y rk + (2 * B + 1) := by
      have : ∑ h, y' h = ∑ h, y h + t • u := by
        simp only [y']
        rw [Finset.sum_update_of_mem (mem_univ _), ← Finset.add_sum_erase _ _ (mem_univ h0), Finset.sdiff_singleton_eq_erase]
        abel
      simp only [Model.shown, this, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ht]; ring
    rw [hs] at b2
    have := abs_le.1 b1; have := abs_le.1 b2; linarith [this.2]
  · have b1 := hB d E y hne rk hrk'
    have b2 := hB d E y' (eq ▸ hne) rk hrk'
    have hs : y' h0 rk = y h0 rk + (2 * B + 1) := by
      simp only [y', Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ht]
    rw [hs] at b2
    have := abs_le.1 b1; have := abs_le.1 b2; linarith [this.2]

end LowerBounds.Reject.Rests.Witness
