import Graupel.Proof.NoiseRuleSpec
import Graupel.Proof.NoiseSlotRing
import Graupel.Proof.RowsLimbs
import Graupel.Proof.RowsSlots
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Noise.Slots
open Finset Function Graupel.Proof.Rows
open Graupel.RingOk (zeta7 zeta11)

theorem wide_at (s : Slot) : wideHom s RingSk.zeta5 = pairRoot (77 * 2 ^ (1 + 2 * (s.2.1.val / 10))) ∧
    wideHom s (RingSk.ofOk RingOk.X) = point (slotExponent s.2.2) ∧ wideHom s (RingSk.ofOk zeta7) = pairRoot (55 * 3 ^ (2 * s.1.val)) ∧
    wideHom s (RingSk.ofOk zeta11) = pairRoot (35 * 2 ^ (s.2.1.val % 10)) := (exists_slot s).choose_spec
theorem wide_five (s : Slot) (t : Zeta5) :
    wideHom s (five t) = ∑ a, t a • pairRoot (77 * 2 ^ (1 + 2 * (s.2.1.val / 10)) * 2 ^ a.val) := by
  simp only [five, map_sum, map_zsmul, map_pow, (wide_at s).1, zeta_pow]
theorem named : Named := fun s => by
  simp only [slots_apply, map_sum, map_mul, map_pow, map_neg, map_one, wide_at s, Rows.tp, cof, five_fourth, wide_five, zeta_pow]
  generalize s.1 = z, s.2.1 = q
  have cast (u : ℕ) : (769 * u : PairRing) = ⟨769 * u, 0⟩ := by rw [show (769 : PairRing) = ⟨769, 0⟩ from rfl]; ext <;> simp
  simp only [delta_eq, cofactor_eq, zeta_eq, cast, QuadraticAlgebra.ext_iff]
  exact ⟨trivial, by revert z; decide +kernel, ⟨44374486, by revert q; decide +kernel⟩, by revert q; decide +kernel⟩

def allHom : RingSk →+* Values := RingHom.pi wideHom
theorem slots_all : slots = allHom := funext fun y => funext (slots_apply y)
theorem tp_unit : ∃ u : Values, IsUnit u ∧ allHom Rows.tp = 769 * u := by
  choose u h k using fun s => (named s).2.2.1
  refine ⟨fun s => u s, Pi.isUnit_iff.2 fun s => unit_of_low fun z => ?_, slots_all ▸ funext k⟩
  have : (u s : ZP) = 0 := by simpa [low_eq] using congrArg (·.re) z
  have : 769 ∣ u s := (ZMod.natCast_eq_zero_iff ..).1 this
  have := h s
  omega
theorem dvd_of_low {y : RingSk} (h : 769 ∣ allHom y) : Rows.tp ∣ y := by
  obtain ⟨v, rfl⟩ := elt_surjective y
  have : blocks v = blocks 0 := spots_bijective.1 (funext fun t => by
    obtain ⟨s, rfl⟩ := site_bijective.2 t
    rw [spots_blocks, spots_blocks, elt_zero, map_zero, ← low_slots, low_zero, slots_all]
    exact pi_dvd_iff.1 h s)
  simpa [elt_zero] using dvd_of_blocks this
theorem apart : Apart := by
  obtain ⟨u, hu, ht⟩ := tp_unit
  intro e he y
  rw [slots_all]
  refine ⟨fun h => ?_, fun ⟨c, h⟩ => ⟨u ^ e * allHom c, by rw [h, map_mul, map_pow, ht]; ring⟩⟩
  induction e generalizing y with
  | zero => simp
  | succ e ih =>
    obtain ⟨y, rfl⟩ := dvd_of_low ((dvd_pow_self _ e.succ_ne_zero).trans h)
    obtain ⟨c, h⟩ := h
    have : 769 ^ 3 ∣ u * allHom y - 769 ^ e * c := pi_dvd_iff.2 fun s => dvd_of_mul (congrFun
      (show 769 * (u * allHom y - 769 ^ e * c) = 0 by rw [map_mul, ht] at h; linear_combination h) s)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih (by omega) y (hu.dvd_mul_left.1
      ((dvd_sub_left (dvd_mul_right ..)).1 ((pow_dvd_pow _ (by omega)).trans this))))
theorem onto : Onto := by
  obtain ⟨u, hu, ht⟩ := tp_unit
  have (n : ℕ) (g : Values) : ∃ y, 769 ^ n ∣ g - allHom y := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨y, h, hy⟩ := ih
      obtain ⟨h, rfl⟩ := (hu.pow n).dvd (a := h)
      obtain ⟨v, hv⟩ := homs_onto fun t => low (h (invFun (fun s => (site s, step s)) t))
      obtain ⟨k, hk⟩ : 769 ∣ h - allHom (RingSk.element v) := pi_dvd_iff.2 fun s => low_zero.1 (by
        rw [← lowHom_apply, Pi.sub_apply, map_sub, lowHom_apply, lowHom_apply, ← slots_all, low_slots, hv,
          leftInverse_invFun site_bijective.1 s, sub_self])
      exact ⟨y + Rows.tp ^ n * RingSk.element v, u ^ n * k, by
        rw [map_add, map_mul, map_pow, ht]; linear_combination hy + 769 ^ n * u ^ n * hk⟩
  intro g
  obtain ⟨y, h⟩ := this 4 g
  rw [show (769 : Values) ^ 4 = 0 from funext fun _ => four_zero, zero_dvd_iff, sub_eq_zero] at h
  exact ⟨y, slots_all ▸ h.symm⟩

theorem hom_ext {φ ψ : RingSk →+* PairRing} (a : φ RingSk.zeta5 = ψ RingSk.zeta5) (b : φ (RingSk.ofOk RingOk.X) = ψ (RingSk.ofOk RingOk.X))
    (c : φ (RingSk.ofOk zeta7) = ψ (RingSk.ofOk zeta7)) (d : φ (RingSk.ofOk zeta11) = ψ (RingSk.ofOk zeta11)) (y : RingSk) : φ y = ψ y := by
  obtain ⟨v, rfl⟩ := elt_surjective y
  rw [RingSk.element, map_value, map_value, a, b, c, d]
theorem moved (hA : Autos) (m : Automorphism) (pz : Fin 3 → Fin 3) (pq : Fin 20 → Fin 20) (pa : Fin 256 → Fin 256)
    (h : m.1 % 2 = 1 ∧ (∀ a : Fin 256, slotExponent a * m.1 % 512 = slotExponent (pa a) % 512) ∧
      (∀ z : Fin 3, 55 * 3 ^ (2 * z.val) * 3 ^ m.2.2.1 % 385 = 55 * 3 ^ (2 * (pz z).val) % 385) ∧ ∀ q : Fin 20,
      77 * 2 ^ (1 + 2 * (q.val / 10)) * 2 ^ m.2.1 % 385 = 77 * 2 ^ (1 + 2 * ((pq q).val / 10)) % 385 ∧
      35 * 2 ^ (q.val % 10) * 2 ^ m.2.2.2 % 385 = 35 * 2 ^ ((pq q).val % 10) % 385) (y : RingSk) (z q a) :
    slots (auto m y) (z, q, a) = slots y (pz z, pq q, pa a) := by
  obtain ⟨-, b, a', c, d, -⟩ := hA m (Nat.odd_iff.2 h.1)
  rw [slots_apply, slots_apply]
  refine hom_ext (φ := (wideHom _).comp (auto m)) ?_ ?_ ?_ ?_ y <;>
    simp only [RingHom.comp_apply, RingHom.coe_coe, a', b, c, d, map_pow, wide_at, zeta_pow, point_pow]
  exacts [zeta_mod (h.2.2.2 q).1, point_mod (h.2.1 a), zeta_mod (h.2.2.1 z), zeta_mod (h.2.2.2 q).2]
theorem star_zeta (e : ℕ) : star (pairRoot e) = pairRoot (e * 384) := by
  have : star (pairRoot 1) = pairRoot 384 := by rw [zeta_eq, QuadraticAlgebra.ext_iff]; decide +kernel
  rw [mul_comm, ← zeta_pow, ← this, ← star_pow, zeta_pow, one_mul]
theorem star_point (e : ℕ) : star (point e) = point (e * (256 + 1)) := by
  have : star (point 1) = -point 1 := by rw [point_one, QuadraticAlgebra.ext_iff]; decide +kernel
  rw [point_eq, star_pow, this, mul_comm, ← point_pow, point_add, point_half, neg_one_mul]
theorem moves_held (hA : Autos) : Moves := fun y z ⟨q, a⟩ => by
  refine ⟨fun k => ?_, fun i h1 h5 => ?_, moved hA _ (· + 1) id id (by decide +kernel) .., moved hA _ (· + 2) id id (by decide +kernel) ..,
    moved hA _ id id (rotate · 16) (by decide +kernel) .., moved hA _ id id (rotate · 96) (by decide +kernel) .., ?_,
    moved hA _ id id (rotate · 1) (by decide +kernel) .., moved hA _ id (fun q => (shiftRow 1 (q, 0)).1) id (by decide +kernel) ..,
    moved hA _ (· + 1) id (· + 128) (by decide +kernel) ..⟩
  · fin_cases k
    iterate 7 exact moved hA _ id id (rotate · _) (by decide +kernel) ..
    · exact moved hA _ id id (· + 128) (by decide +kernel) ..
    · exact moved hA _ id (· + 10) id (by decide +kernel) ..
  · obtain ⟨i, hi⟩ := i
    interval_cases i <;> exact moved hA _ id (fun q => (shiftRow _ (q, 0)).1) id (by decide +kernel +revert) ..
  · obtain ⟨-, b, a', c, d, -⟩ := hA (257, 2, 3, 5) (by decide)
    simp only [slots_apply]
    refine hom_ext (φ := (wideHom _).comp (auto (257, 2, 3, 5))) (ψ := (starRingEnd PairRing).comp (wideHom _)) ?_ ?_ ?_ ?_ y <;>
      simp only [RingHom.comp_apply, RingHom.coe_coe, a', b, c, d, map_pow, wide_at, zeta_pow, point_pow, starRingEnd_apply,
        star_zeta, star_point] <;> exact zeta_mod (by omega)
end Graupel.Proof.Noise.Slots
