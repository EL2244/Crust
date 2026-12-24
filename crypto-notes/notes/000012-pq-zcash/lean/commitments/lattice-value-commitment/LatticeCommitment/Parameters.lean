import LatticeCommitment.Key
import Mathlib.NumberTheory.LucasPrimality

/-! The modulus and condition (W) of Section G, balance at both parameter sets, a key without SIS solutions and a
variant that fails. -/
open Finset BigOperators FiniteLaw

namespace LatticeCommitment

/-- The modulus of both sets. -/
abbrev q₀ : ℕ := 67694954581

theorem q₀_prime : q₀.Prime := by
  refine lucas_primality q₀ (2 : ZMod 67694954581) (by reduce_mod_char) fun p hp hd => ?_
  have : p ∣ 2 ^ 2 * 3 ^ 13 * 5 * 11 * 193 := hd
  simp only [hp.dvd_mul, or_assoc] at this
  rcases this with h | h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 (hp.dvd_of_dvd_pow h)
    reduce_mod_char; decide
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 (hp.dvd_of_dvd_pow h)
    reduce_mod_char; decide
  all_goals
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h
    reduce_mod_char; decide

instance : Fact q₀.Prime := ⟨q₀_prime⟩

theorem noWrap_smaller : (Ranges.std 7).NoWrap q₀ := by simp [Ranges.NoWrap, Ranges.std, Xb, kb, β]
theorem noWrap_larger : (Ranges.std 15).NoWrap q₀ := by simp [Ranges.NoWrap, Ranges.std, Xb, kb, β]

/-- (W) also holds with the ranges widened to whole bits. -/
theorem noWrap_wide : (Ranges.mk 7 (2 ^ 24) (2 ^ 11)).NoWrap q₀ ∧ (Ranges.mk 15 (2 ^ 24) (2 ^ 12)).NoWrap q₀ := by
  simp [Ranges.NoWrap, β]

theorem balance_smaller (Kh : Key q₀ 2 173) (B : Bundle _ _ q₀) (h : B.Valid (keyMap Kh) (.std 7)) :
    (B.leaves.map (·.1)).sum = B.b ∨ ∃ y ∈ B.differences, SolvesSIS (keyMap Kh) 7 y :=
  balance noWrap_smaller (by decide) B h

theorem balance_larger (Kh : Key q₀ 3 261) (B : Bundle _ _ q₀) (h : B.Valid (keyMap Kh) (.std 15)) :
    (B.leaves.map (·.1)).sum = B.b ∨ ∃ y ∈ B.differences, SolvesSIS (keyMap Kh) 15 y :=
  balance noWrap_larger (by decide) B h

/-- A key with one column, whose block A reads the entry modulo q. -/
def toyKey : (Fin 1 → ℤ) →+ Out (ZMod q₀) q₀ := .mk' (fun y => (y 0, 0)) fun _ _ => by simp

/-- The second case of balance is a real restriction: for this key SIS has no solution, so valid bundles balance. -/
theorem toyKey_balance : (∀ y, ¬ SolvesSIS toyKey 7 y) ∧
    ∀ B : Bundle _ _ q₀, B.Valid toyKey (.std 7) → (B.leaves.map (·.1)).sum = B.b :=
  have h : ∀ y, ¬ SolvesSIS toyKey 7 y := fun y ⟨h0, h1, h2⟩ => h0 (funext fun i => by
    obtain rfl := Subsingleton.elim i 0
    exact Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1) ((h2 0).trans_lt (by decide)))
  ⟨h, fun B v => (balance noWrap_smaller (by decide) B v).resolve_right fun ⟨y, _, e⟩ => h y e⟩

variable {ι V : Type*} [AddCommGroup V]

/-- Balance fails without (W). With carries up to 2^21, one leaf of value 0 closes to the balance q for every key,
and the reduction's vector is zero. -/
theorem wide_carries_create_value (K : (ι → ℤ) →+ Out V q₀) : ∃ B : Bundle ι V q₀, B.Valid K ⟨7, Xb, 2 ^ 21⟩ ∧
    B.leaves.map (·.1) = [0] ∧ B.b = q₀ ∧ B.differences = [0] ∧ ¬ ∃ y ∈ B.differences, SolvesSIS K 7 y := by
  refine ⟨⟨q₀, [(0, ⟨0, 0, 0⟩)], [], ⟨0, ![-1032943, -15, 0]⟩⟩, ⟨by norm_num, ?_, by simp, by simp [InRange], ?_, ?_⟩,
    rfl, rfl, by simp [Bundle.differences, differences, sumR], by simp [Bundle.differences, differences, sumR, SolvesSIS]⟩
  · simp [Open, InRange, Bdd, val_zero, Xb, β]
  · simp only [Bdd]; decide
  · dsimp only
    rw [show lim (q₀ : ℕ) + Λ ![-1032943, -15, 0] = ![(q₀ : ℤ), 0, 0, 0] by decide]
    simp only [sumCv, map_zero, zero_add, limbs, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    refine Prod.ext (by simp) (funext fun j => ?_)
    fin_cases j <;> simp <;> decide

#print axioms q₀_prime
#print axioms noWrap_smaller
#print axioms noWrap_larger
#print axioms noWrap_wide
#print axioms balance_smaller
#print axioms balance_larger
#print axioms toyKey_balance
#print axioms wide_carries_create_value
end LatticeCommitment
