import Orc.EnvDef
import Orc.Octets
/-! Three uniform bytes as a top bit and 23 uniform bits. -/
namespace MlDsa.Orc
open Skel Skel.Dist
open Problems (unifNat)
open Problems.PF (unifNat_mul unifNat_mass unifNat_supp)

theorem lsum_split (q d : Nat) (f g : Nat → Rat) :
    lsum (List.range (q + d)) (fun z => if z < q then f z else g z) =
      lsum (List.range q) f + lsum ((List.range d).map (q + ·)) g := by
  rw [List.range_add, lsum_append]
  congr 1
  · exact lsum_congr fun z hz => if_pos (List.mem_range.1 hz)
  · exact lsum_congr fun z hz => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hz
      exact if_neg (by omega)

theorem redraw (q d : Nat) (f : Nat → Rat) :
    (unifNat (q + d)).E (fun z => if z < q then (unifNat q).E f else f z) = (unifNat (q + d)).E f := by
  have e : (unifNat (q + d)).E f = (unifNat (q + d)).E fun z => if z < q then f z else f z :=
    E_congr _ fun z => (ite_self _).symm
  rw [e]
  unfold unifNat
  rw [E_unif, E_unif (List.range (q + d)), lsum_split, lsum_split, lsum_const, ← lsum_eq_length_mul_unif]

theorem two_values (q d : Nat) (a b : Rat) :
    (unifNat (q + d)).E (fun z => if z < q then a else b) = ((q + d : Nat) : Rat)⁻¹ * (q * a + d * b) := by
  unfold unifNat
  rw [E_unif, lsum_split, lsum_const, lsum_const, List.length_map, List.length_range, List.length_range, List.length_range]

attribute [local irreducible] unifNat

theorem triple (K : Nat → Nat → Nat → Rat) :
    ((unifNat 256).E fun a => (unifNat 256).E fun b => (unifNat 256).E fun c => K a b c) =
      (unifNat 2).E fun t => (unifNat (8380417 + 8191)).E fun z => K (z % 256) (z / 256 % 256) (z / 65536 + 128 * t) := by
  have h1 : ∀ L : Nat → Rat, (unifNat 256).E L = (unifNat 2).E fun t => (unifNat 128).E fun c => L (c + 128 * t) := fun L => by
    rw [← unifNat_mul 2 128 fun c t => L (c + 128 * t)]
    exact E_congr _ fun x => by rw [Nat.mod_add_div]
  have h2 : ∀ L : Nat → Nat → Nat → Rat, (unifNat (8380417 + 8191)).E (fun z => L (z % 256) (z / 256 % 256) (z / 65536)) =
      (unifNat 128).E fun c => (unifNat 256).E fun b => (unifNat 256).E fun a => L a b c := fun L => by
    have e : ∀ c, ((unifNat 256).E fun b => (unifNat 256).E fun a => L a b c) =
        (unifNat (256 * 256)).E fun w => L (w % 256) (w / 256) c := fun c => (unifNat_mul 256 256 fun a b => L a b c).symm
    simp only [e]
    rw [← unifNat_mul 128 (256 * 256) fun w c => L (w % 256) (w / 256) c]
    exact E_congr _ fun z => by
      rw [show z % (256 * 256) % 256 = z % 256 by omega, show z % (256 * 256) / 256 = z / 256 % 256 by omega]
  have h3 : ∀ t, (unifNat (8380417 + 8191)).E (fun z => K (z % 256) (z / 256 % 256) (z / 65536 + 128 * t)) =
      (unifNat 128).E fun c => (unifNat 256).E fun b => (unifNat 256).E fun a => K a b (c + 128 * t) :=
    fun t => h2 fun a b c => K a b (c + 128 * t)
  simp only [h3]
  rw [← h1 fun c => (unifNat 256).E fun b => (unifNat 256).E fun a => K a b c, E_comm]
  rw [E_congr _ fun b => E_comm _ _ _, E_comm]

theorem low_bits {z t : Nat} (h : z < 8380417 + 8191) :
    65536 * ((z / 65536 + 128 * t) % 128) + 256 * (z / 256 % 256) + z % 256 = z ∧ (z / 65536 + 128 * t) / 128 = t := by omega

/-- An accepted triple may be drawn again. -/
theorem triple_redraw (K : Nat → Nat → Nat → Rat) :
    ((unifNat 256).E fun a => (unifNat 256).E fun b => (unifNat 256).E fun c =>
      if 65536 * (c % 128) + 256 * b + a < 8380417 then
        (unifNat 8380417).E fun v => K (v % 256) (v / 256 % 256) (v / 65536 + 128 * (c / 128)) else K a b c) =
    (unifNat 256).E fun a => (unifNat 256).E fun b => (unifNat 256).E fun c => K a b c := by
  rw [triple, triple]
  refine E_congr _ fun t => ?_
  rw [← redraw 8380417 8191 fun z => K (z % 256) (z / 256 % 256) (z / 65536 + 128 * t)]
  refine E_congr_supp fun z hz => ?_
  have := low_bits (t := t) (unifNat_supp hz)
  rw [this.1, this.2]

theorem triple_two (x y : Rat) :
    ((unifNat 256).E fun a => (unifNat 256).E fun b => (unifNat 256).E fun c =>
      if 65536 * (c % 128) + 256 * b + a < 8380417 then x else y) =
      ((8380417 + 8191 : Nat) : Rat)⁻¹ * ((8380417 : Nat) * x + (8191 : Nat) * y) := by
  rw [triple, ← two_values, ← Problems.PF.E_one (unifNat_mass (n := 2) (by decide)) ((unifNat (8380417 + 8191)).E _)]
  refine E_congr _ fun t => E_congr_supp fun z hz => ?_
  rw [(low_bits (t := t) (unifNat_supp hz)).1]

theorem octets_three (n : Nat) (G : Bytes → Rat) : (octets (n + 3)).E G =
    (unifNat 256).E fun a => (unifNat 256).E fun b => (unifNat 256).E fun c => (octets n).E fun s => G (a :: b :: c :: s) := by
  simp only [octets, iid, E_bind, E_map]
end MlDsa.Orc
