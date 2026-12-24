import KeyMoves.Witness.EngineLimits
import Mathlib.FieldTheory.Finite.Basic

/-! # The degree of the points under the claim on messages

The coin of the engine is all of `K²`, so `K` has `2^256` elements. Rule (F1) of proofs/key-moves-by-rows.md takes for `E` the residue field of the rings of
points, which embeds in `K`. So their degree divides 256, and the degrees 5 and 6, which seat 25 points, meet no plan. -/
noncomputable section
namespace KeyMoves.Witness.Engine
open Function KeyMoves.OnEngine

/-- Under the premises, if `E` is a field of `2^n` elements, then `n` divides 256. -/
def Degree : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (g : ℕ) (π : Plan D g) k most ε, π.Ok C k most ε → ∀ (w : Serving D g) (n : ℕ),
  let F := (π.at' w).F; @IsField F.E F.ringE.toSemiring → Nat.card F.E = 2 ^ n → n ∣ 256

theorem degree_dvd {E K : Type} [CommRing E] [Field K] [Fintype K] (e : E →+* K) (f : IsField E) {n : ℕ} (hE : Nat.card E = 2 ^ n)
    (hK : Fintype.card K = 2 ^ 256) : n ∣ 256 := by
  letI := f.toField
  letI := e.toAlgebra
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  letI := Fintype.ofFinite E
  have a := Module.card_eq_pow_finrank (K := E) (V := K)
  rw [hK, ← Nat.card_eq_fintype_card, hE, ← pow_mul] at a
  exact ⟨_, Nat.pow_right_injective le_rfl a⟩
theorem degree : Degree := fun _ _ _ _ π _ _ _ ok w _ f hE =>
  @degree_dvd _ _ (π.at' w).F.ringE _ _ (π.at' w).F.embE f _ hE (card_field π ok w)

end KeyMoves.Witness.Engine
