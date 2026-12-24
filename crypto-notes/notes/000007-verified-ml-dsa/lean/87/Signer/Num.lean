import Signer.Mid
import Quant.HideA
/-! The numbers. -/
namespace MlDsa.Signer.Join
open Skel

def u (k : Nat) : Rat := ((2 : Rat) ^ k)⁻¹
theorem div_u (a : Rat) (k : Nat) : a / 2 ^ k = a * u k := Rat.div_def ..
theorem u_nonneg (k : Nat) : 0 ≤ u k := inv_nonneg' (Rat.pow_nonneg (by decide))
theorem frac {a b : Rat} (h : a ≤ b) (k : Nat) : a / 2 ^ k ≤ b / 2 ^ k := by
  rw [div_u, div_u]
  exact Rat.mul_le_mul_of_nonneg_right h (u_nonneg k)
theorem frac_nonneg {a : Rat} (h : 0 ≤ a) (k : Nat) : 0 ≤ a / 2 ^ k := by rw [div_u]; exact Rat.mul_nonneg h (u_nonneg k)
theorem sq_le {a b : Rat} (h0 : 0 ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := pow_le_pow_left h0 h 2
theorem cast_le {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ b := Rat.natCast_le_natCast.2 h
theorem scale {x a b : Rat} (hx : 0 ≤ x) (h : a ≤ b) : x * a ≤ x * b := Rat.mul_le_mul_of_nonneg_left h hx

theorem add_le {a b c d : Rat} (h : a ≤ b) (h' : c ≤ d) : a + c ≤ b + d := by grind
theorem frac_out {a b : Rat} (h0 : 0 ≤ b) (h : a ≤ b) : a / 2 ^ 528 ≤ b / 2 ^ 400 := by
  refine Rat.le_trans (frac h 528) ?_
  rw [div_u, div_u]
  exact scale h0 (by decide +kernel)
theorem num_classical {c adv x r l : Rat} (hc : 1 ≤ c)
    (hx : x ≤ 1 / 2 ^ 279 + (c / 2 ^ 256 + c ^ 2 / 2 ^ 512 + (c ^ 2 / 2 ^ 512 + (adv + c ^ 2 / 2 ^ 540))))
    (hr : r ≤ c / 2 ^ 400) (hl : l ≤ c ^ 2 / 2 ^ 512) : x + r + l ≤ adv + c / 2 ^ 255 + c ^ 2 / 2 ^ 510 := by
  have c0 : 0 ≤ c := Rat.le_trans (by decide) hc
  have a := frac hc 279
  have b := scale c0 (show u 279 + u 256 + u 400 ≤ u 255 by decide +kernel)
  have d := scale (Rat.pow_nonneg (n := 2) c0) (show 3 * u 512 + u 540 ≤ u 510 by decide +kernel)
  simp only [div_u] at a hx hr hl ⊢
  generalize c ^ 2 = c2 at d hx hl ⊢
  grind
theorem num_quantum {c q adv e x r l : Rat} (hc : 1 ≤ c) (he : 0 < e)
    (hx : x ≤ 1 / 2 ^ 279 + (1 + e⁻¹) * (4 * q ^ 2 / 2 ^ 256) + (1 + e) * (c / 2 ^ 256 + c ^ 2 / 2 ^ 512 + c ^ 3 / 2 ^ 449 +
      (1 + 1 / 2 ^ 60) * (c ^ 2 / 2 ^ 512 + (adv + c ^ 2 / 2 ^ 540))))
    (hr : r ≤ c ^ 2 / 2 ^ 398) (hl : l ≤ c ^ 3 / 2 ^ 510) : x + r + l ≤
      (1 + e) * ((1 + 1 / 2 ^ 60) * adv + c / 2 ^ 255 + c ^ 2 / 2 ^ 396 + c ^ 3 / 2 ^ 448) + (1 + 1 / e) * q ^ 2 / 2 ^ 254 := by
  have c0 : 0 ≤ c := Rat.le_trans (by decide) hc
  have e0 : 0 ≤ 1 + e := by grind
  have a := frac hc 279
  have b := scale e0 (scale c0 (show u 279 + u 256 ≤ u 255 by decide +kernel))
  have d := scale e0 (scale (Rat.pow_nonneg (n := 2) c0) (show u 512 + (1 + u 60) * (u 512 + u 540) + u 398 ≤ u 396 by decide +kernel))
  have f := scale e0 (scale (Rat.pow_nonneg (n := 3) c0) (show u 449 + u 510 ≤ u 448 by decide +kernel))
  have g : u 254 = 4 * u 256 := by decide +kernel
  have n1 := Rat.mul_nonneg (Rat.le_of_lt he) (frac_nonneg c0 279)
  have n2 := Rat.mul_nonneg (Rat.le_of_lt he) (frac_nonneg (Rat.pow_nonneg (n := 2) c0) 398)
  have n3 := Rat.mul_nonneg (Rat.le_of_lt he) (frac_nonneg (Rat.pow_nonneg (n := 3) c0) 510)
  rw [Rat.div_def 1 e, Rat.one_mul]
  simp only [div_u] at a hx hr hl n1 n2 n3 ⊢
  rw [g]
  clear g
  generalize c ^ 2 = c2, c ^ 3 = c3, q ^ 2 = q2, e⁻¹ = i at d f hx hr hl n2 n3 ⊢
  grind
/-- Without calls in superposition both factors go to 1. -/
theorem limit {x a b y : Rat} (hb : 0 ≤ b) (hy : 0 ≤ y) (h : ∀ e η, 0 < e → 0 < η → x ≤ a + (1 + e) * (b + (1 + η) * y)) :
    x ≤ a + (b + y) := by
  refine Quant.Hd.le_lim (c := b + y) (Rat.add_nonneg hb hy) fun e he => ?_
  have := Quant.Hd.le_lim (x := x) (y := a + (1 + e) * (b + y)) (c := (1 + e) * y) (Rat.mul_nonneg (by grind) hy) fun η hη => by
    have := h e η he hη
    grind
  grind
theorem num_sup {s c : Rat} (h0 : 0 ≤ s) (h : s ≤ c) : (1 + ((1 : Rat) / 2 ^ 60)⁻¹) * (4 * s ^ 2 * c / 2 ^ 512) ≤ c ^ 3 / 2 ^ 449 := by
  have c0 := Rat.le_trans h0 h
  have a := Rat.mul_le_mul_of_nonneg_right (sq_le h0 h) c0
  have b := scale (Rat.pow_nonneg (n := 3) c0) (show (1 + (1 * u 60)⁻¹) * 4 * u 512 ≤ u 449 by decide +kernel)
  have d := scale (show 0 ≤ (1 + (1 * u 60)⁻¹) * 4 * u 512 by decide +kernel) a
  rw [← Rat.pow_succ] at d
  simp only [div_u]
  generalize (1 * u 60)⁻¹ = v, c ^ 3 = x, s ^ 2 = y at b d ⊢
  grind
theorem num_out {x c : Rat} (z : 0 ≤ x) (a : x + 57 ≤ c) : (x + 2) * ((4 * x + (57 : Nat)) * (1 / 2 ^ 400)) ≤ c ^ 2 / 2 ^ 398 := by
  have b := Rat.mul_le_mul_of_nonneg_right (mul_le_mul' (a := x + 2) (b := c) (c := 4 * x + 57) (d := 4 * c) (by grind) (by grind)
    (by grind) (by grind)) (u_nonneg 400)
  have g : u 398 = 4 * u 400 := by decide +kernel
  rw [div_u, div_u, g, Rat.pow_succ, Rat.pow_one, Rat.natCast_ofNat]
  clear g
  grind
theorem num_coll {x c : Rat} (z : 0 ≤ x) (a : x ≤ c) : 4 * x ^ 3 * (1 / 2 ^ 512) ≤ c ^ 3 / 2 ^ 510 := by
  have b := Rat.mul_le_mul_of_nonneg_right (pow_le_pow_left z a 3) (u_nonneg 512)
  have g : u 510 = 4 * u 512 := by decide +kernel
  rw [div_u, div_u, g]
  clear g
  generalize x ^ 3 = y, c ^ 3 = w at b ⊢
  grind
theorem no_sup (e η a b c y : Rat) : a + (1 + e⁻¹) * (4 * ((0 : Nat) : Rat) ^ 2 / 2 ^ 256) + (1 + e) * (b +
    (1 + η⁻¹) * (4 * ((0 : Nat) : Rat) ^ 2 * c / 2 ^ 512) + y) = a + (1 + e) * (b + y) := by
  have z : ((0 : Nat) : Rat) ^ 2 = 0 := by decide +kernel
  simp only [z, div_u, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
end MlDsa.Signer.Join
