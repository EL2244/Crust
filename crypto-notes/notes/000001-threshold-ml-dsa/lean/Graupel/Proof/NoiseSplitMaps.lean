import Graupel.Proof.NoiseRuleSpec
import Graupel.Statement.Circuit.LastStage
noncomputable section
namespace Graupel.Proof.Noise.Walk
open Finset Graupel.Proof.Rows Graupel.Proof.Noise.Name Graupel.Proof.Rows.Name
open Graupel.RingOk (X zeta7 zeta11)

theorem hom_ext {B : Type} [CommRing B] {φ ψ : RingSk →+* B} (h5 : φ RingSk.zeta5 = ψ RingSk.zeta5) (hX : φ (RingSk.ofOk X) = ψ (RingSk.ofOk X))
    (h7 : φ (RingSk.ofOk zeta7) = ψ (RingSk.ofOk zeta7)) (h11 : φ (RingSk.ofOk zeta11) = ψ (RingSk.ofOk zeta11)) (x : RingSk) : φ x = ψ x := by
  obtain ⟨v, rfl⟩ := elt_surjective x
  rw [RingSk.element, map_value, map_value, h5, hX, h7, h11]
theorem hom_ext2 {B : Type} [CommRing B] {φ ψ : RingOk →+* B} (hX : φ X = ψ X) (h7 : φ zeta7 = ψ zeta7)
    (h11 : φ zeta11 = ψ zeta11) (y : RingOk) : φ y = ψ y := by
  obtain ⟨v, rfl⟩ := RingOk.element_bijective.2 y
  simp only [RingOk.element, RingOk.basis, map_sum, map_zsmul, map_mul, map_pow, hX, h7, h11]
theorem pow_cycle {x : RingSk} {p g o : ℕ} (hx : x ^ p = 1) (hg : g ^ o ≡ 1 [MOD p]) (n : ℕ) : x ^ g ^ n = x ^ g ^ (n % o) := by
  rw [pow_mod_of_pow_eq_one hx, pow_mod_of_pow_eq_one hx (g ^ (n % o))]
  conv_lhs => rw [← Nat.div_add_mod n o, pow_add, pow_mul]
  exact congrArg _ (((hg.pow (n / o)).mul_right _).trans (by rw [one_pow, one_mul]))
theorem X_one : RingSk.ofOk X ^ 512 = 1 := by rw [← map_pow, RingOk.X_prim.pow_eq_one, map_one]
theorem z7_one : RingSk.ofOk zeta7 ^ 7 = 1 := by rw [← map_pow, RingOk.zeta7_prim.pow_eq_one, map_one]
theorem z11_one : RingSk.ofOk zeta11 ^ 11 = 1 := by rw [← map_pow, RingOk.zeta11_prim.pow_eq_one, map_one]
theorem comm (hC : Abelian) (φ ψ : Auto) (x : RingSk) : φ (ψ x) = ψ (φ x) := DFunLike.congr_fun (hC.1 φ ψ) x
variable (hA : Autos)
include hA
theorem auto_X {k : ℕ} (hk : Odd k) (a b c e : ℕ) : auto (k, a, b, c) (RingSk.ofOk X ^ e) = RingSk.ofOk X ^ (k * e) := by
  rw [map_pow, (hA (k, a, b, c) hk).2.1, pow_mul]
theorem auto_auto {k k' : ℕ} (hk : k % 2 = 1) (hk' : k' % 2 = 1) (a b c a' b' c' : ℕ) (x : RingSk) :
    auto (k, a, b, c) (auto (k', a', b', c') x) = auto (k * k' % 512, (a + a') % 4, (b + b') % 6, (c + c') % 10) x := by
  obtain ⟨-, eX, e5, e7, e11, -⟩ := hA (k, a, b, c) (Nat.odd_iff.2 hk)
  obtain ⟨-, fX, f5, f7, f11, -⟩ := hA (k', a', b', c') (Nat.odd_iff.2 hk')
  obtain ⟨-, gX, g5, g7, g11, -⟩ := hA (k * k' % 512, (a + a') % 4, (b + b') % 6, (c + c') % 10) (Nat.odd_iff.2 (by
    rw [Nat.mod_mod_of_dvd _ (by norm_num), Nat.mul_mod, hk, hk']))
  refine hom_ext (φ := (auto (k, a, b, c) : RingSk →+* RingSk).comp (auto (k', a', b', c'))) (ψ := auto _) ?_ ?_ ?_ ?_ x <;>
    simp only [RingHom.comp_apply, RingHom.coe_coe, fX, f5, f7, f11, gX, g5, g7, g11, map_pow, eX, e5, e7, e11, ← pow_mul,
      ← pow_add]
  exacts [pow_cycle zeta5_prim.pow_eq_one (by decide) _, pow_mod_of_pow_eq_one X_one _, pow_cycle z7_one (by decide) _,
    pow_cycle z11_one (by decide) _]
theorem auto_one (x : RingSk) : auto (1, 0, 0, 0) x = x := by
  obtain ⟨-, eX, e5, e7, e11, -⟩ := hA (1, 0, 0, 0) odd_one
  exact hom_ext (φ := auto (1, 0, 0, 0)) (ψ := .id RingSk) (by simpa using e5) (by simpa using eX) (by simpa using e7)
    (by simpa using e11) x
theorem auto_up (a : ℕ) (y : RingOk) : auto (1, a, 0, 0) (RingSk.ofOk y) = RingSk.ofOk y := by
  obtain ⟨-, eX, -, e7, e11, -⟩ := hA (1, a, 0, 0) odd_one
  exact hom_ext2 (φ := (auto (1, a, 0, 0) : RingSk →+* RingSk).comp RingSk.ofOk) (by simpa using eX) (by simpa using e7) (by simpa using e11) y
theorem auto_five (a e : ℕ) : auto (1, a, 0, 0) (RingSk.zeta5 ^ e) = RingSk.zeta5 ^ (2 ^ a * e) := by
  rw [map_pow, (hA (1, a, 0, 0) odd_one).2.2.1, pow_mul]
omit hA

def maps {ι : Type} [Fintype ι] (m : ι → Automorphism) : RingSk →+ RingSk := ∑ i, (auto (m i) : RingSk →+ RingSk)
theorem maps_apply {ι : Type} [Fintype ι] (m : ι → Automorphism) (x : RingSk) : maps m x = ∑ i, auto (m i) x := by
  simp [maps]
theorem maps_comm (hC : Abelian) {ι : Type} [Fintype ι] (m : ι → Automorphism) (φ : Auto) (x : RingSk) : φ (maps m x) = maps m (φ x) := by
  simp only [maps_apply, map_sum, comm hC φ]
theorem maps_maps (hC : Abelian) {ι κ : Type} [Fintype ι] [Fintype κ] (m : ι → Automorphism) (n : κ → Automorphism) (x : RingSk) :
    maps m (maps n x) = maps n (maps m x) := by
  rw [maps_apply m, maps_apply m, map_sum]; simp only [maps_comm hC]
def tr5 : RingSk →+ RingSk := maps fun a : Fin 4 => (1, a, 0, 0)
def tr7 : RingSk →+ RingSk := maps fun b : Fin 6 => (1, 0, b, 0)
def tr11 : RingSk →+ RingSk := maps fun c : Fin 10 => (1, 0, 0, c)
def trace : RingSk →+ RingSk := maps fun m : Fin 4 × Fin 6 × Fin 10 => (1, m.1, m.2.1, m.2.2)
def added (y : RingSk) (ks : List Name) : RingSk := y + (ks.map (·.map y)).sum
def swept (y : RingSk) : RingSk := [[gol 1, gol 2, gol 3, gol 4], [gol 5], [z2, z4]].foldl added y
theorem added_comm (hC : Abelian) (φ : Auto) (y : RingSk) (ks : List Name) : φ (added y ks) = added (φ y) ks := by
  simp only [added, map_add, map_list_sum, List.map_map, Function.comp_def, comm hC φ]
theorem swept_comm (hC : Abelian) (φ : Auto) (y : RingSk) : φ (swept y) = swept (φ y) := by
  simp only [swept, List.foldl, added_comm hC]
include hA
theorem trace_eq (x : RingSk) : trace x = tr5 (tr7 (tr11 x)) := by
  rw [trace, maps_apply, tr5, maps_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [tr7, maps_apply, map_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [tr11, maps_apply, map_sum, map_sum]
  exact sum_congr rfl fun c _ => by simp [auto_auto hA, Nat.mod_eq_of_lt (Fin.isLt _)]
theorem tr5_eq (x : RingSk) : tr5 x = x + auto (1, 2, 0, 0) x + auto (1, 1, 0, 0) (x + auto (1, 2, 0, 0) x) := by
  simp [tr5, maps_apply, Fin.sum_univ_four, auto_auto hA, auto_one hA]; abel
theorem swept_eq (y : RingSk) : swept y = tr11 y + auto (1, 0, 2, 0) (tr11 y) + auto (1, 0, 4, 0) (tr11 y) := by
  have : added (added y [gol 1, gol 2, gol 3, gol 4]) [gol 5] = tr11 y := by
    show y + (auto (1, 0, 0, 1) y + (auto (1, 0, 0, 2) y + (auto (1, 0, 0, 3) y + (auto (1, 0, 0, 4) y + 0)))) +
      (auto (1, 0, 0, 5) (y + (auto (1, 0, 0, 1) y + (auto (1, 0, 0, 2) y + (auto (1, 0, 0, 3) y + (auto (1, 0, 0, 4) y + 0))))) + 0) = _
    simp [tr11, maps_apply, Fin.sum_univ_succ, auto_auto hA, auto_one hA]; abel
  rw [swept, List.foldl, List.foldl, List.foldl, List.foldl, this]
  exact (congrArg _ (congrArg _ (add_zero _))).trans (add_assoc ..).symm
theorem swept_sum (y : RingSk) : swept y + auto (1, 0, 3, 0) (swept y) = tr7 (tr11 y) := by
  rw [swept_eq hA]
  generalize tr11 y = x
  simp [tr7, maps_apply, Fin.sum_univ_succ, auto_auto hA, auto_one hA]; abel
theorem frob_swept (hC : Abelian) {u : RingSk} (hu : auto (1, 2, 0, 0) u = u) :
    frob.map (swept u) = (rs 6).map (auto (1, 0, 3, 0) (swept u)) := by
  have five : auto (1, 0, 0, 5) (swept u) = swept u := by
    have : auto (1, 0, 0, 5) (tr11 u) = tr11 u := by
      simp [tr11, maps_apply, Fin.sum_univ_succ, auto_auto hA, auto_one hA]; abel
    simp only [swept_eq hA, map_add, comm hC (auto (1, 0, 0, 5)), this]
  show auto (257, 2, 3, 5) _ = auto (257, 0, 0, 0) _
  conv_rhs => rw [← five, ← hu, ← swept_comm hC]
  simp [auto_auto hA]
end Graupel.Proof.Noise.Walk
