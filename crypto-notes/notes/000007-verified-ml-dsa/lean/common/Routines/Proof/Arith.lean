import Routines.Proof.Rep
import Routines.Code.Arith
/-! Contracts of the arithmetic and of the helpers on arrays. -/
namespace MlDsa.Code
open MlDsa.Lang MlDsa.Pf MlDsa.Spec
open Problems (Y bytesOf Rho Mat tab rhoBytes polysQ polyQ upd)
open Sig.Polys (Rq coef toq ofInts matVec)
variable (O : Oracle)

theorem load32.spec (s : Vec) (hs : s.size = 4) (hb : Bnd s 256) :
    load32.Does O [] [s] fun r _ => r = Num.le s.toList 0 4 ∧ r < 2 ^ 32 := by
  vc_start; vc
  have := hb 0; have := hb 1; have := hb 2; have := hb 3
  rw [le_four]; simp only [Nat.zero_add, true_and]; omega
theorem load64.spec (s : Vec) (hs : s.size = 8) (hb : Bnd s 256) :
    load64.Does O [] [s] fun r _ => r = Num.le s.toList 0 8 ∧ r < 2 ^ 64 := by
  vc_start; vc_step; vc_step; vc
  rw [le_slice_zero (Nat.le_refl _)] at h_load32 h_load32_0
  rw [le_eight]; simp only [Nat.zero_add]; omega
theorem vzero.spec (a : Vec) : vzero.Does O [] [a] fun _ out => out 0 = Lang.zeros a.size := by
  vc_start
  vc_for Fill a a₀ (fun _ => 0) i
  · exact Fill.start
  · vc; exact inv.wr (by omega) rfl
  · vc; exact (inv.is sz_a).eq Is.zeros
theorem vcopy.spec (a b : Vec) (h : a.size = b.size) : vcopy.Does O [] [a, b] fun _ out => out 0 = b := by
  vc_start
  vc_for Fill a a₀ (rd b) i
  · exact Fill.start
  · vc; exact inv.wr (by omega) rfl
  · vc; exact (inv.is sz_a).eq (Is.self rfl)
theorem vin.spec (a : Vec) (lo hi : Nat) :
    vin.Does O [lo, hi] [a] fun r _ => r = bit (∀ i, i < a.size → lo ≤ rd a i ∧ rd a i < hi) := by
  vc_start; vc
  vc_for ok = bit (∀ j, j < i → lo ≤ rd a j ∧ rd a j < hi)
  · exact (bit_pos fun j hj => absurd hj (Nat.not_lt_zero _)).symm
  · vc
    · exact (bit_neg fun h => by have := h i (by omega); omega).symm
    · rw [inv]; exact bit_congr ⟨fun h => forall_lt_succ'.2 ⟨h, by omega⟩, fun h => (forall_lt_succ'.1 h).1⟩
  · vc; exact inv
theorem bzero.spec (a : Vec) : bzero.Does O [] [a] fun _ out => out 0 = Lang.zeros a.size := by
  vc_start
  vc_for Fill a a₀ (fun _ => 0) i
  · exact Fill.start
  · vc; exact inv.wr (by omega) rfl
  · vc; exact (inv.is sz_a).eq Is.zeros
theorem bcopy.spec (a b : Vec) (h : a.size = b.size) : bcopy.Does O [] [a, b] fun _ out => out 0 = b := by
  vc_start
  vc_for Fill a a₀ (rd b) i
  · exact Fill.start
  · vc; exact inv.wr (by omega) rfl
  · vc; exact (inv.is sz_a).eq (Is.self rfl)
theorem same.spec (a b : Vec) (h : a.size = b.size) (ha : Bnd a 256) (hb : Bnd b 256) :
    same.Does O [] [a, b] fun r _ => r = bit (a = b) := by
  vc_start; vc
  vc_for d < 256 ∧ (d = 0 ↔ ∀ j, j < i → rd a j = rd b j)
  · exact ⟨by decide, fun _ j hj => absurd hj (Nat.not_lt_zero _), fun _ => rfl⟩
  · vc
    exact ⟨by omega, by rw [hd, or_eq_zero, xor_eq_zero, forall_lt_succ', inv.2]⟩
  · vc
    exact bit_congr (inv.2.trans ⟨fun e => vec_ext h fun j hj => e j (h ▸ hj), fun e _ _ => e ▸ rfl⟩)

/-! Sums of represented values. -/
section
variable {a b c : Vec} {n k m : Nat} {p p' : Nat → Rq}
theorem coefs_add (ha : Coefs a k p) (hb : Coefs b k p') (h : Is c m fun i => (rd a i + rd b i) % 8380417) (hm : m = 256 * k) :
    Coefs c k fun i => p i + p' i := by
  subst hm
  refine Is.congr h fun i hi => ?_
  show (rd a i + rd b i) % 8380417 = (coef (p (i / 256) + p' (i / 256)) (i % 256)).toNat
  rw [ha.2 i hi, hb.2 i hi, Sig.Polys.coef_add]
  have := Sig.Polys.coef_range (p (i / 256)) (i % 256)
  have := Sig.Polys.coef_range (p' (i / 256)) (i % 256)
  show ((coef (p (i / 256)) (i % 256)).toNat + (coef (p' (i / 256)) (i % 256)).toNat) % 8380417 = _
  omega
end
end MlDsa.Code
