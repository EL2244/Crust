import Graupel.Proof.RowsSbar
import Graupel.Statement.Circuit.Slots
noncomputable section
namespace Graupel.Proof.Noise.Slots
open Finset Function Polynomial Graupel.Proof.Rows
open Graupel.RingOk (zeta7 zeta11)
open Graupel (prim_mul)

def under : ZMod P4 →+* ZP := ZMod.castHom (by decide) _
theorem low_eq (x : PairRing) : low x = ⟨under x.re, under x.im⟩ := by simp [low, under]
def lowHom : PairRing →+* FieldP2 where
  toFun := low
  map_one' := by simp [low_eq]; rfl
  map_zero' := by simp [low_eq]; rfl
  map_mul' x y := by ext <;> simp [low_eq, map_ofNat]
  map_add' x y := by ext <;> simp [low_eq]
theorem lowHom_apply (x) : lowHom x = low x := rfl
theorem dvd_wide {n : ℕ} {x : PairRing} : (n : PairRing) ∣ x ↔ (n : ZMod P4) ∣ x.re ∧ (n : ZMod P4) ∣ x.im :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.re, by simp [h]⟩, c.im, by simp [h]⟩, fun ⟨⟨a, h⟩, b, k⟩ => ⟨⟨a, b⟩, by ext <;> simp [h, k]⟩⟩
theorem dvd_of_val {n : ℕ} {a : ZMod P4} (h : n ∣ a.val) : (n : ZMod P4) ∣ a := by
  simpa using Nat.cast_dvd_cast (α := ZMod P4) h
theorem low_zero {x : PairRing} : low x = 0 ↔ 769 ∣ x := by
  refine ⟨fun h => dvd_wide (n := 769).2 ⟨dvd_of_val ?_, dvd_of_val ?_⟩, fun ⟨c, h⟩ => ?_⟩
  · exact (ZMod.natCast_eq_zero_iff ..).1 (congrArg (·.re) h)
  · exact (ZMod.natCast_eq_zero_iff ..).1 (congrArg (·.im) h)
  · rw [h, ← lowHom_apply, map_mul, map_ofNat, show (769 : FieldP2) = 0 by decide +kernel, zero_mul]
theorem low_onto (y : FieldP2) : ∃ x, low x = y := ⟨⟨y.re.val, y.im.val⟩, by ext <;> simp [low_eq]⟩
theorem four_zero : (769 : PairRing) ^ 4 = 0 := by decide +kernel
theorem unit_of_low {x : PairRing} (h : low x ≠ 0) : IsUnit x := by
  obtain ⟨y, hy⟩ := low_onto (low x)⁻¹
  obtain ⟨c, hc⟩ : 769 ∣ x * y - 1 := low_zero.1 (by
    rw [← lowHom_apply, map_sub, map_mul, map_one, lowHom_apply, lowHom_apply, hy, mul_inv_cancel₀ h, sub_self])
  have : IsNilpotent (x * y - 1) := ⟨4, by rw [hc, mul_pow, four_zero, zero_mul]⟩
  exact isUnit_of_mul_isUnit_left (by simpa using this.isUnit_add_one)
theorem dvd_of_mul {x : PairRing} (h : 769 * x = 0) : 769 ^ 3 ∣ x := by
  have one {a : ZMod P4} (h : 769 * a = 0) : ((769 ^ 3 : ℕ) : ZMod P4) ∣ a := dvd_of_val (Nat.dvd_of_mul_dvd_mul_left
    (by norm_num : 0 < 769) ((ZMod.natCast_eq_zero_iff (769 * a.val) P4).1 (by simpa using h)))
  rw [show (769 : PairRing) = ⟨769, 0⟩ from rfl] at h
  exact_mod_cast dvd_wide.2 ⟨one (by simpa using congrArg (·.re) h), one (by simpa using congrArg (·.im) h)⟩

theorem root_of_low {n : ℕ} (pos : 0 < n) {g : PairRing} (h1 : g ^ n = 1) (h2 : IsPrimitiveRoot (lowHom g) n) :
    aeval g (cyclotomic n ℤ) = 0 := by
  have all := congrArg (aeval g) (prod_cyclotomic_eq_X_pow_sub_one pos ℤ)
  rw [← Nat.insert_self_properDivisors pos.ne', prod_insert Nat.self_notMem_properDivisors, map_mul, map_prod, map_sub,
    map_pow, aeval_X, h1, map_one, sub_self] at all
  refine (IsUnit.prod_iff.2 fun d hd => unit_of_low fun z => ?_).mul_left_eq_zero.1 all
  obtain ⟨c, hc⟩ := cyclotomic.dvd_X_pow_sub_one d ℤ
  have := congrArg (fun f => lowHom (aeval g f)) hc
  simp only [map_mul, map_sub, map_pow, aeval_X, map_one] at this
  rw [lowHom_apply (aeval g _), z, zero_mul, sub_eq_zero] at this
  have lt := Nat.mem_properDivisors.1 hd
  exact absurd (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos lt.1 pos) (h2.dvd_of_pow_eq_one d this)) lt.2.not_ge
theorem exists_wide {y x z u : PairRing} (hy : y ^ 5 = 1) (hx : x ^ 512 = 1) (hz : z ^ 7 = 1) (hu : u ^ 11 = 1)
    (py : IsPrimitiveRoot (lowHom y) 5) (px : IsPrimitiveRoot (lowHom x) 512) (pz : IsPrimitiveRoot (lowHom z) 7)
    (pu : IsPrimitiveRoot (lowHom u) 11) :
    ∃ φ : RingSk →+* PairRing, φ RingSk.zeta5 = y ∧ φ (RingSk.ofOk RingOk.X) = x ∧ φ (RingSk.ofOk zeta7) = z ∧ φ (RingSk.ofOk zeta11) = u := by
  have low : (x * z * u) ^ 39424 = 1 := by
    rw [mul_pow, mul_pow, pow_mod_of_pow_eq_one hx, pow_mod_of_pow_eq_one hz, pow_mod_of_pow_eq_one hu]; norm_num
  have root : aeval (x * z * u * y) (minpoly ℤ power.gen) = 0 := by
    rw [minpoly_gen]
    refine root_of_low (by norm_num) (by rw [mul_pow, pow_mod_of_pow_eq_one low, pow_mod_of_pow_eq_one hy]; norm_num) ?_
    simpa only [map_mul] using prim_mul (prim_three px pz pu) py (by norm_num)
  let φ := (power.lift _ root).toRingHom
  have g : φ gen = x * z * u * y := power_gen ▸ power.lift_gen _ root
  have two := two_pow low hy
  have three := three_pow hx hz hu
  have k (e : ℕ) : φ (RingSk.ofOk (RingOk.gen ^ e)) = (x * z * u) ^ e := by rw [map_pow, ← gen_pow.1, map_pow, map_pow, g, two.1]
  exact ⟨φ, by rw [← gen_pow.2, map_pow, g, two.2], by rw [← RingOk.gen_pow.1, k, three.1],
    by rw [← RingOk.gen_pow.2.1, k, three.2.1], by rw [← RingOk.gen_pow.2.2, k, three.2.2]⟩
theorem zeta_pow (a b : ℕ) : pairRoot a ^ b = pairRoot (a * b) := (pow_mul ..).symm
theorem point_pow (a b : ℕ) : point a ^ b = point (a * b) := (pow_mul ..).symm
theorem zeta_add (a b : ℕ) : pairRoot (a + b) = pairRoot a * pairRoot b := pow_add ..
theorem point_add (a b : ℕ) : point (a + b) = point a * point b := pow_add ..
theorem zeta_mod {a b : ℕ} (h : a % 385 = b % 385) : pairRoot a = pairRoot b := by simp only [zeta_eq, h]
theorem zeta_zero : pairRoot 0 = 1 := pow_zero _
theorem point_one : point 1 = fast ⟨7, 1⟩ 70 (3 * 769 ^ 6 * 385) := (pow_one _).trans (fast_eq _ 70 _ (by norm_num))
theorem point_val : point 1 = ⟨0, 119875402435⟩ :=
  point_one.trans (QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel))
theorem point_eq (e : ℕ) : point e = point 1 ^ e := by rw [point_pow, one_mul]
theorem point_half : point 256 = -1 := by
  rw [point_eq, fast_eq _ 9 256 (by norm_num), point_val]
  exact QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel)
theorem point_mod {a b : ℕ} (h : a % 512 = b % 512) : point a = point b := by
  have : point 1 ^ 512 = 1 := by rw [← point_eq, point_add 256 256, point_half]; simp
  rw [point_eq a, point_eq b, pow_mod_of_pow_eq_one this a, pow_mod_of_pow_eq_one this b, h]
theorem low_point (e : ℕ) : lowHom (point e) = fieldPsi ^ e := by
  rw [point_eq, map_pow, psi_eq, point_val,
    show lowHom _ = (⟨0, 463⟩ : FieldP2) from QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel)]
theorem low_zeta (r : ℕ) (e : ℕ) (h : 197120 / r = 512 * (385 / r) := by norm_num) : lowHom (pairRoot (385 / r * e)) = fieldOmega r ^ e := by
  have : lowHom (pairRoot 1) = fieldW ^ 512 := (QuadraticAlgebra.equivProd 7 0).injective Wit.lifts.2.1
  rw [← zeta_pow, ← one_mul (385 / r), ← zeta_pow, map_pow, map_pow, this, fieldOmega, h, pow_mul]

theorem place_site (s : Slot) : slotPlace (site s).2 (step s) = s.2.2 := by simp only [slotPlace, site, step]; omega
theorem lows (s : Slot) {φ : RingSk →+* FieldP2} : At (site s, step s) φ ↔
    φ RingSk.zeta5 = lowHom (pairRoot (77 * 2 ^ (1 + 2 * (s.2.1.val / 10)))) ∧ φ (RingSk.ofOk RingOk.X) = lowHom (point (slotExponent s.2.2)) ∧
    φ (RingSk.ofOk zeta7) = lowHom (pairRoot (55 * 3 ^ (2 * s.1.val))) ∧ φ (RingSk.ofOk zeta11) = lowHom (pairRoot (35 * 2 ^ (s.2.1.val % 10))) := by
  rw [low_zeta 5, low_zeta 7, low_zeta 11, low_point, At, place_site,
    show (site s).1.val % 20 = s.2.1 by simp only [site]; omega, show (site s).1.val / 20 = s.1 by simp only [site]; omega]
theorem exists_slot (s : Slot) : ∃ φ : RingSk →+* PairRing, φ RingSk.zeta5 = pairRoot (77 * 2 ^ (1 + 2 * (s.2.1.val / 10))) ∧
    φ (RingSk.ofOk RingOk.X) = point (slotExponent s.2.2) ∧ φ (RingSk.ofOk zeta7) = pairRoot (55 * 3 ^ (2 * s.1.val)) ∧
    φ (RingSk.ofOk zeta11) = pairRoot (35 * 2 ^ (s.2.1.val % 10)) := by
  refine exists_wide ?_ ?_ ?_ ?_
    (low_zeta 5 _ ▸ (omega_prim 5).pow_of_coprime _ (Nat.Coprime.pow_left _ (by norm_num)))
    (low_point _ ▸ psi_prim.pow_of_coprime _ ((by decide +kernel : ∀ a : Fin 256, (slotExponent a).gcd 512 = 1) _))
    (low_zeta 7 _ ▸ (omega_prim 7).pow_of_coprime _ (Nat.Coprime.pow_left _ (by norm_num)))
    (low_zeta 11 _ ▸ (omega_prim 11).pow_of_coprime _ (Nat.Coprime.pow_left _ (by norm_num)))
  any_goals rw [zeta_pow, ← zeta_zero]; exact zeta_mod (by omega)
  rw [point_pow, ← pow_zero (point 1), ← point_eq]; exact point_mod (by omega)
def wideHom (s : Slot) : RingSk →+* PairRing := (exists_slot s).choose
theorem slots_apply (y : RingSk) (s : Slot) : slots y s = wideHom s y := by
  obtain ⟨a, b, c, d⟩ := (exists_slot s).choose_spec
  conv_rhs => rw [← invFun_eq (elt_surjective y), RingSk.element, map_value, wideHom, a, b, c, d]
  rfl
theorem maps : Maps := ⟨RingHom.pi wideHom, fun y => funext fun s => (slots_apply y s).symm⟩
theorem low_slots (y : RingSk) (s : Slot) : low (slots y s) = Rows.hom (site s, step s) y := by
  obtain ⟨v, rfl⟩ := elt_surjective y
  obtain ⟨a, b, c, d⟩ := (exists_slot s).choose_spec
  obtain ⟨a', b', c', d'⟩ := (lows s).1 (hom_at _)
  rw [slots_apply, ← lowHom_apply, RingSk.element, map_value, map_value, map_value, wideHom, a, b, c, d, a', b', c', d']
theorem site_bijective : Bijective fun s => (site s, step s) := by
  refine ⟨fun s t h => ?_, fun ⟨⟨i, o⟩, t⟩ => ⟨(⟨i / 20, by omega⟩, ⟨i % 20, by omega⟩, ⟨128 * (o / 16) + o % 16 + 16 * t, by omega⟩), ?_⟩⟩
  · simp only [site, step, Prod.ext_iff, Fin.ext_iff] at h ⊢; omega
  · simp only [site, step, Prod.ext_iff, Fin.ext_iff]; omega
theorem lies_over : Over := ⟨fun s v => by rw [low_slots, slot_eq], site_bijective⟩
end Graupel.Proof.Noise.Slots
