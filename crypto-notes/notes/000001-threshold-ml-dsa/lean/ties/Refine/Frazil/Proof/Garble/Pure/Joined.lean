import Refine.Frazil.Proof.Garble.Facts
import Refine.Frazil.Proof.Profile.Levels
/-! # The maps of the walk are those of the model -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.Mldsa (read Gives)
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.small (Modulus)
open seed_engine (Abort)
open _root_.MoulinTables hiding Profile

/-- One term of d'(v), on plain numbers. -/
theorem near_eq (q π M v : ℕ) (hp : π.Prime) : Two.near q ((v : ZMod π) * ((M / π : ℕ) : ZMod π)⁻¹) =
    (2 * q * (v % π * (Ring.inverse (M / π : ℕ) : ZMod π).val % π) + π) / (2 * π) := by
  have : Fact π.Prime := ⟨hp⟩
  rw [Two.near, ZMod.val_mul, ZMod.val_natCast, Ring.inverse_eq_inv']
theorem ceilDiv_cast (a b : ℕ) (hb : 0 < b) : (ceilDiv a b : ℤ) = ⌈(a : ℝ) / b⌉ := by
  have e : (a : ℝ) / b = ((a : ℚ) / b : ℚ) := by push_cast; rfl
  rw [e, Rat.ceil_cast, ceilDiv, eq_comm, Int.ceil_eq_iff]
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have d := Nat.div_add_mod (a + b - 1) b
  have m := Nat.mod_lt (a + b - 1) hb
  generalize (a + b - 1) / b = c at d ⊢
  have l : b * c < a + b := by omega
  have u : a ≤ b * c := by omega
  rw [lt_div_iff₀ hb', div_le_iff₀ hb']
  constructor
  · have : ((b * c : ℕ) : ℚ) < (a + b : ℕ) := by exact_mod_cast l
    push_cast at this ⊢; linarith
  · have : (a : ℚ) ≤ (b * c : ℕ) := by exact_mod_cast u
    push_cast at this ⊢; linarith

theorem walkJoined_holds : WalkJoined := by
  intro p h
  refine ⟨fun i hi => (firstOf_lt h hi).1, laterRows_length h, fun v => ?_⟩
  obtain ⟨-, hl⟩ := levels_holds p h.1.toTabled (h.1.two_loose h.2)
  rw [if_neg h.2] at hl
  obtain ⟨lead, pr, -⟩ := hl
  have e1 : ∀ i : Fin 5, primeAt p i.val = Two.primes (known p) i := fun i => by
    rw [primeAt, pr]; fin_cases i <;> rfl
  have e2 : M₀ p = Two.modulus (known p) := by rw [M₀, pr, List.prod_ofFn, Two.modulus]
  have d : endOf p v.val = Two.digit (lastPrime p) v := by
    rw [endOf, Two.digit, Finset.sum_range, Finset.sum_nat_mod _ _ fun i => Two.near _ _]
    refine congrArg (· % lastPrime p) (Finset.sum_congr rfl fun i _ => ?_)
    rw [near_eq _ _ _ _ (e1 i ▸ (primeAt_facts p i.isLt).1), shareOf, iota, e2]
    exact congrArg (fun π => (2 * lastPrime p * (v.val % π * (Ring.inverse (Two.modulus (known p) / π : ℕ) : ZMod π).val % π) + π) / (2 * π) %
      lastPrime p) (e1 i)
  refine ⟨d, ?_⟩
  have pos : (0 : ℝ) < lastPrime p := by exact_mod_cast (last_pos h).1
  rw [Two.arc, ← d, arcOf, Int.natCast_mod, ceilDiv_cast _ _ (by have := (last_pos h).1; positivity)]
  congr 2
  push_cast
  rw [lead, cells]
  field_simp
  ring

end Refine.Frazil.Proof
