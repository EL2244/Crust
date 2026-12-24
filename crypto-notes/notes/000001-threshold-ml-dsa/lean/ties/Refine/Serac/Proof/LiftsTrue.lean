import Refine.Serac.Statement.Lifts
import Refine.SeedEngine.Proof.Galois
import MoulinCores.Proof.Circuits.Lifts
/-! # Lifted wires on values -/
noncomputable section
namespace Refine.Serac.Proof
open Refine.SeedEngine _root_.SeedEngine _root_.SeedEngine.Proof
open _root_.MoulinCores.Circuits
variable {n h : ℕ}

theorem root_facts (h1 : 1 ≤ h) {θ : ℕ} (e : Even θ) : 2 ∣ evenRoot h θ ∧ evenRoot h θ ^ 2 + evenRoot h θ = θ :=
  Classical.epsilon_spec ((SeedEngine.Proof.galois_holds h h1).2.2.2.2.2.1 θ (by exact_mod_cast Nat.cast_dvd_cast e.two_dvd)).exists
theorem two_dvd_iff (x : ZMod (2 ^ (n + 1))) : parity x = 0 ↔ 2 ∣ x := by
  rw [parity_eq]
  refine ⟨fun e => ?_, fun ⟨y, e⟩ => by rw [e, map_mul, map_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_mul]⟩
  rw [parityHom, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at e
  rw [← ZMod.natCast_zmod_val x]
  exact_mod_cast Nat.cast_dvd_cast e
theorem root_eq (hn : n + 1 ≤ h) {θ : ℕ} (e : Even θ) :
    ZMod.castHom (pow_dvd_pow 2 hn) (ZMod (2 ^ (n + 1))) (evenRoot h θ) = MoulinCores.Circuits.root (θ : ZMod (2 ^ (n + 1))) := by
  obtain ⟨⟨y, a⟩, b⟩ := root_facts (h := h) (by omega) e
  set φ := ZMod.castHom (pow_dvd_pow 2 hn) (ZMod (2 ^ (n + 1)))
  have one : 2 ∣ φ (evenRoot h θ) ∧ φ (evenRoot h θ) ^ 2 + φ (evenRoot h θ) = θ :=
    ⟨⟨φ y, by rw [a, map_mul, map_ofNat]⟩, by rw [← map_pow, ← map_add, b, map_natCast]⟩
  have ex : ∃ r : ZMod (2 ^ (n + 1)), parity r = 0 ∧ square r = θ := ⟨_, (two_dvd_iff _).2 one.1, one.2⟩
  rw [MoulinCores.Circuits.root, dif_pos ex]
  exact ((SeedEngine.Proof.galois_holds (n + 1) (by omega)).2.2.2.2.2.1 θ (by exact_mod_cast Nat.cast_dvd_cast e.two_dvd)).unique one
    ⟨(two_dvd_iff _).1 ex.choose_spec.1, ex.choose_spec.2⟩
theorem odd_unit (x : Zn h) : IsUnit (-1 - 2 * x) := by
  have : IsNilpotent (2 * x) := ⟨h, by rw [mul_pow, show (2 : Zn h) ^ h = 0 by exact_mod_cast ZMod.natCast_self (2 ^ h), zero_mul]⟩
  simpa [sub_eq_add_neg, add_comm] using this.isUnit_add_one.neg
/-- A value read in the narrow ring and lifted again, times the matching power of 2. -/
theorem narrow (hn : n + 1 ≤ h) (x : Zn h) : 2 ^ (h - (n + 1)) * x =
    2 ^ (h - (n + 1)) * ((ZMod.castHom (pow_dvd_pow 2 hn) (ZMod (2 ^ (n + 1))) x).val : Zn h) := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Nat.mod_add_div x.val (2 ^ (n + 1))]
  push_cast
  rw [mul_add, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hn, show (2 : Zn h) ^ h = 0 by exact_mod_cast ZMod.natCast_self (2 ^ h), zero_mul, add_zero]
theorem lifted_cast (hn : n + 1 ≤ h) (ϱ : Zn h) {θ : ℕ} (e : Even θ) (b : ℕ) :
    ZMod.castHom (pow_dvd_pow 2 hn) (ZMod (2 ^ (n + 1))) ((b : Zn h) + (1 - 2 * (b : Zn h)) * (ϱ - evenRoot h θ) * Ring.inverse (-1 - 2 * evenRoot h θ)) =
      (b : ZMod (2 ^ (n + 1))) + (1 - 2 * (b : ZMod (2 ^ (n + 1)))) * lifted (ϱ.val : ZMod (2 ^ (n + 1))) θ := by
  have inv {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {x : R} (u : IsUnit x) : φ (Ring.inverse x) = Ring.inverse (φ x) := by
    rw [eq_comm, ← mul_one (Ring.inverse _), ← map_one φ, ← Ring.mul_inverse_cancel x u, map_mul, ← mul_assoc,
      Ring.inverse_mul_cancel _ (u.map φ), one_mul]
  rw [map_add, map_mul, map_mul, inv _ (odd_unit _), MoulinCores.Circuits.lifted, mul_assoc]
  simp only [map_sub, map_mul, map_neg, map_one, map_ofNat, map_natCast, root_eq hn e]
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
theorem liftedG_constant (m : ℕ) (ϱ θ : Zn h) (b : Bool) : liftedG (constant m ϱ) θ b =
    constant m ((b.toNat : Zn h) + (1 - 2 * (b.toNat : Zn h)) * (ϱ - evenRoot h θ) * Ring.inverse (-1 - 2 * evenRoot h θ)) := by
  simp [liftedG, map_ofNat]
theorem term (m i : ℕ) (hn : n + 1 + i = h) (ϱ : Zn h) {θ : ℕ} (e : Even θ) (b : Bool) : 2 ^ i * liftedG (constant m ϱ) (θ : Zn h) b =
    constant m (2 ^ i * (((b.toNat : ZMod (2 ^ (n + 1))) + (1 - 2 * (b.toNat : ZMod (2 ^ (n + 1)))) * lifted (ϱ.val : ZMod (2 ^ (n + 1))) θ).val : Zn h)) := by
  have le : n + 1 ≤ h := by omega
  obtain rfl : i = h - (n + 1) := by omega
  rw [liftedG_constant, ← lifted_cast le ϱ e, ← narrow le]
  simp only [constant, map_mul, map_pow, map_ofNat]

theorem liftsTrue_holds : LiftsTrue := fun m => by
  refine ⟨fun ϱ s θ η e y hθ hη => ?_, fun ϱ β θ hθ => ?_⟩
  · have last := term (n := 16) m 0 rfl s hη false
    simp only [pow_zero, one_mul, Bool.toNat_false, Nat.cast_zero, mul_zero, sub_zero, zero_add, ZMod.natCast_zmod_val] at last
    rw [last]
    refine Eq.trans ?_ (map_sub (AdjoinRoot.of _) _ _).symm
    refine congrArg₂ _ (Eq.trans ?_ (map_sum (AdjoinRoot.of _) _ _).symm) (by rw [map_mul, map_ofNat])
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [term (n := 16 - i.val) m i (by omega) (ϱ i) (hθ i)]
    have : (((e i).toNat : ZMod 2)).val = (e i).toNat := by cases e i <;> rfl
    simp only [constant, this]
  · refine Eq.trans ?_ (map_sub (AdjoinRoot.of _) _ _).symm
    refine congrArg₂ _ rfl (Eq.trans ?_ (map_sum (AdjoinRoot.of _) _ _).symm)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [term (n := 40 - i.val) m i (by omega) (β i) (hθ i)]
    simp

end Refine.Serac.Proof
