import Refine.Frazil.Proof.Batch.Base
/-! # Lifts give bits -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order Made)
open frazil.key (Share)
open frazil.batch (Lift Nonces Kits Layout)
open seed_engine.program (Plan Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.Frazil.Script (word)
open Refine.SeedEngine.Large (P)
open _root_.MoulinTables.Two (near)

theorem lift_bit {n k x θ : ℕ} (e : Bool) (hk : k < n) (h : θ ≡ x ^ 2 + x [MOD 2 ^ (n - k)]) :
    (2 : Zn n) ^ k * (e.toNat + (1 - 2 * e.toNat) * (x - evenRoot n θ) * Ring.inverse (-1 - 2 * evenRoot n θ)) =
      2 ^ k * ((x + e.toNat) % 2 : ℕ) := by
  have z := SeedEngine.Proof.two_pow_Z n
  have even : 2 ∣ θ := by
    have := (h.of_dvd (dvd_pow_self 2 (by omega))).dvd_iff dvd_rfl
    exact this.2 (by rw [sq, ← Nat.mul_succ]; exact (Nat.even_mul_succ_self x).two_dvd)
  obtain ⟨y, ⟨⟨a, ha⟩, root⟩, -⟩ := SeedEngine.Proof.exists_evenRoot (θ := (θ : Zn n)) (by omega) (by exact_mod_cast Nat.cast_dvd_cast even)
  rw [← SeedEngine.Proof.eq_evenRoot (by omega) ⟨a, ha⟩ root]
  have zero : (2 : Zn n) ^ k * ((x - y) * (x + y + 1)) = 0 := by
    obtain ⟨d, hd⟩ := h.dvd
    have : ((x : Zn n) ^ 2 + x) - θ = 2 ^ (n - k) * (d : ℤ) := by exact_mod_cast congrArg (Int.cast : ℤ → Zn n) hd
    rw [show ((x : Zn n) - y) * (x + y + 1) = x ^ 2 + x - (y ^ 2 + y) by ring, root, this, ← mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hk.le, z, zero_mul]
  have unit : IsUnit (-1 - 2 * y) := SeedEngine.Proof.unit_of_odd z (b := -1) ⟨y, by ring⟩
  have inv := Ring.mul_inverse_cancel _ unit
  obtain ⟨c, rfl | rfl⟩ := Nat.even_or_odd' x
  · have u : IsUnit (((2 * c : ℕ) : Zn n) + y + 1) := SeedEngine.Proof.unit_of_odd z (b := 1) ⟨c + a, by push_cast; rw [ha]; ring⟩
    have : (2 : Zn n) ^ k * ((2 * c : ℕ) - y) = 0 := u.mul_left_eq_zero.1 (by rw [mul_assoc, zero])
    rw [show (2 * c + e.toNat) % 2 = e.toNat by cases e <;> simp <;> omega]
    linear_combination (1 - 2 * e.toNat) * Ring.inverse (-1 - 2 * y) * this
  · have u : IsUnit (((2 * c + 1 : ℕ) : Zn n) - y) := SeedEngine.Proof.unit_of_odd z (b := 1) ⟨c - a, by push_cast; rw [ha]; ring⟩
    have : (2 : Zn n) ^ k * ((2 * c + 1 : ℕ) + y + 1) = 0 := u.mul_left_eq_zero.1 (by rw [mul_assoc, mul_comm _ (_ - y), zero])
    have bit : (((2 * c + 1 + e.toNat) % 2 : ℕ) : Zn n) = 1 - e.toNat := by cases e <;> simp [Nat.add_mod, Nat.add_assoc]
    rw [bit]
    linear_combination (1 - 2 * e.toNat) * Ring.inverse (-1 - 2 * y) * this + 2 ^ k * (1 - 2 * e.toNat) * inv

theorem values_holds : Values := fun m n => by
  refine ⟨fun k x θ e hk h => ?_, fun r count i w c b bits sign h hs => ?_⟩
  · have := congrArg (AdjoinRoot.of (modulusE m Polynomial.X : Polynomial (Zn n))) (lift_bit e hk h)
    simpa [liftedG, map_ofNat] using this
  · rw [signed, List.dropLast_concat, List.getLast?_concat, Option.map_some, Option.getD_some, hs, binary,
      MoulinTables.Run.PlaceCircuit.value, MoulinCores.Circuits.number,
      show (List.ofFn bits).mapIdx (fun k l => 2 ^ k * lifted r m n count l i) = List.ofFn fun k => 2 ^ k.val * lifted r m n count (bits k) i from
        List.ext_getElem (by simp) fun j _ _ => by simp, List.sum_ofFn, Finset.sum_congr rfl fun k _ => h k]
    simp

end Refine.Frazil.Batch
