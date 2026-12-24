import Refine.SeedEngine.Statement.LiftModel
import Refine.SeedEngine.Proof.Galois
import Refine.SeedEngine.Proof.Prime.Field
/-! # Lifted bits and trits modulo P are those of the model -/
noncomputable section
namespace Refine.SeedEngine.Proof
open _root_.MoulinCores _root_.SeedEngine

theorem parity_zero {n : ℕ} (r : Zn (n + 1)) : parity r = 0 ↔ 2 ∣ r := by
  rw [parity, ZMod.natCast_eq_zero_iff]
  refine ⟨fun ⟨t, e⟩ => ⟨t, by rw [← ZMod.natCast_zmod_val r, e]; push_cast; rfl⟩, fun ⟨t, e⟩ => ?_⟩
  rw [e, ← ZMod.natCast_zmod_val t, show (2 : Zn (n + 1)) * (t.val : ℕ) = (2 * t.val : ℕ) by push_cast; rfl, ZMod.val_natCast]
  exact (Nat.dvd_mod_iff (dvd_pow_self 2 n.succ_ne_zero)).2 (dvd_mul_right ..)

theorem trit_form (p : ℕ) (hp : p.Prime) (a s g : ZMod p) :
    (a * Ring.inverse s - a ^ 2 * Ring.inverse (s ^ 2)) * Ring.inverse g = (a * s⁻¹ - a ^ 2 * s⁻¹ ^ 2) * g⁻¹ := by
  have := Fact.mk hp
  simp only [Ring.inverse_eq_inv', ← inv_pow]

theorem liftModel_holds : LiftModel := by
  refine ⟨fun m n ϱ θ e h => ?_, fun a y => ?_⟩
  · have root : evenRoot (n + 1) θ = Circuits.root θ := by
      obtain ⟨x, h1, h2⟩ := (exists_evenRoot (Nat.le_add_left 1 n) h).exists
      have ex : ∃ r, parity r = 0 ∧ Circuits.square r = θ := ⟨x, (parity_zero x).2 h1, h2⟩
      rw [Circuits.root, dif_pos ex]
      exact (eq_evenRoot (Nat.le_add_left 1 n) ((parity_zero _).1 ex.choose_spec.1) ex.choose_spec.2).symm
    refine ⟨root, ?_⟩
    simp only [liftedG, Circuits.lifted, root, map_add, map_mul, map_sub, map_natCast, map_one, map_ofNat, mul_assoc]
  · exact trit_form wideP wideP_prime a _ _

end Refine.SeedEngine.Proof
