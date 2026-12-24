import SpongeEnd.Priced
import Adaptive.Work
/-! The terms beside the advantages, against the work V. -/
namespace Threshold.Moulin.Perm
open Sponge (term)
set_option exponentiation.threshold 600
variable {V x y n c k g u : Nat}

theorem up (h : x ≤ y) : (x : Rat) ≤ y := Rat.natCast_le_natCast.2 h
theorem nn (x : Nat) : (0 : Rat) ≤ x := Rat.natCast_nonneg
theorem sq_le {a b : Rat} (z : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h z) (Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans z h))
theorem keys_le (h1 : 2 ^ 33 * (n + 1) ≤ x) (h : x ≤ V) (h2 : V ≤ 2 ^ 250) (hn : n ≤ 2 ^ 59) :
    21 / 20 * (g * (1 / 2 ^ 195 + seeds x n)) ≤ g / 2 ^ 194 + V * (g / 2 ^ 259) := by
  have l := Rat.mul_le_mul_of_nonneg_left (work_key h1 (by omega) (by omega)) (nn g)
  have t := tie_nn g x
  have s := Rat.mul_le_mul_of_nonneg_left (up h) (nn g)
  generalize seeds x n = w at *; generalize tieLoss x = v at *
  grind
theorem new_le (h1 : 2 ^ 33 * (n + 1) ≤ V) (h : x ≤ V) (h2 : V ≤ 2 ^ 250) : 21 / 20 * meet k x + term V ≤ V * (17 / 2 ^ 258 + 17 * k / 2 ^ 260) := by
  have a := up (show 2 ^ 33 ≤ V by omega); have b := up h2
  simp only [Rat.natCast_pow, Rat.natCast_ofNat] at a b
  have s1 := Rat.mul_le_mul_of_nonneg_left b (nn V)
  have s2 := sq_le (nn x) (up h)
  have s3 := Rat.mul_le_mul_of_nonneg_left (up h) (nn k)
  have := Rat.mul_nonneg (nn k) (nn V)
  simp only [meet, term]
  grind
section
variable (h : y + 3 * (2 ^ 33 * (n + 1)) ≤ 4 * V) (h2 : V ≤ 2 ^ 250) (hd : c ≤ 2 ^ 11 * n) (hc : c ≤ 2 ^ 24)
include h h2 hd hc
theorem delta_le (h1 : 2 ^ 33 * (n + 1) ≤ V) (hn : n ≤ 2 ^ 59) : 21 / 20 * (delta (1 / 2 ^ 255) y n c + 1 / 2 ^ 289) ≤ V * (47 / 2 ^ 258) := by
  have a := up h1; have b := up h2; have d := up hn; have f := up hd; have e := up h; have i := up hc
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] at a b d f e i
  have s1 := Rat.mul_le_mul_of_nonneg_left b (nn V)
  have s2 := Rat.mul_le_mul_of_nonneg_left d (nn y)
  have s3 := Rat.mul_le_mul_of_nonneg_left i (nn c)
  have s4 := Rat.mul_le_mul_of_nonneg_left i (nn n)
  have s6 := Rat.mul_le_mul_of_nonneg_left (show (y : Rat) ≤ 2 ^ 252 by have := nn n; grind) (nn y)
  have := nn n; have := nn V
  simp only [delta]
  grind
theorem deltaA_le (h1 : 2 ^ 34 * (n + 1) ≤ V) (hu : u ≤ n) :
    21 / 20 * (u * (2 ^ 127 + 2 ^ 110 : Nat) / 2 ^ 384 + deltaA (1 / 2 ^ 255) y n c + 1 / 2 ^ 290) ≤ V * (143 / 2 ^ 258) := by
  have a := up h1; have b := up h2; have d := up hu; have f := up hd; have e := up h; have i := up hc
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] at a b f e i ⊢
  have s1 := Rat.mul_le_mul_of_nonneg_left b (nn V)
  have s3 := Rat.mul_le_mul_of_nonneg_left i (nn c)
  have s4 := Rat.mul_le_mul_of_nonneg_left i (nn n)
  have s6 := Rat.mul_le_mul_of_nonneg_left (show (y : Rat) ≤ 2 ^ 252 by have := nn n; grind) (nn y)
  have := nn n; have := nn V
  simp only [deltaA]
  grind
end
theorem ar {w g e s v d t ε p V G N H : Rat} (h : w ≤ 21 / 20 * (g * (e + 1 / 2 ^ 195 + s) + v + d + t + ε) + p)
    (a : 21 / 20 * (g * (1 / 2 ^ 195 + s)) ≤ H + V * G) (b : 21 / 20 * (d + ε) ≤ V * (47 / 2 ^ 258)) (c : 21 / 20 * t + p ≤ V * (17 / 2 ^ 258 + N)) :
    w ≤ 21 / 20 * (g * e + v) + (H + V * (1 / 2 ^ 252 + G + N)) := by grind
theorem arA {w g e s r v d t ε p V G N H : Rat} (h : w ≤ 21 / 20 * (g * (e + 1 / 2 ^ 195 + s) + r + v + d + t + ε) + p)
    (a : 21 / 20 * (g * (1 / 2 ^ 195 + s)) ≤ H + V * G) (b : 21 / 20 * (r + d + ε) ≤ V * (143 / 2 ^ 258)) (c : 21 / 20 * t + p ≤ V * (17 / 2 ^ 258 + N)) :
    w ≤ 21 / 20 * (g * e + v) + (H + V * (5 / 2 ^ 253 + G + N)) := by grind
theorem sums {q b l : Nat} (h : 2 ^ 33 ≤ b) : 2 ^ 33 * (n + 1) ≤ q + b * (n + 1) ∧ q + b * (n + 1) ≤ q + b * (n + 1) + l ∧
    2 ^ 33 * (n + 1) ≤ q + b * (n + 1) + l ∧ 4 * q + b * (n + 1) + 3 * (2 ^ 33 * (n + 1)) ≤ 4 * (q + b * (n + 1) + l) :=
  (fun x y (_ : y ≤ x) => by omega : ∀ x y, y ≤ x → y ≤ q + x ∧ q + x ≤ q + x + l ∧ y ≤ q + x + l ∧ 4 * q + x + 3 * y ≤ 4 * (q + x + l)) _ _
    (Nat.mul_le_mul_right (n + 1) h)
variable {ι : Type} {B : ι → Processor.Binary Entry} {code at_ φ}
theorem priced_of {red} (h : Secure B code at_ φ red) : Priced B code at_ φ red := fun m W A z l hW hm hA hV b c =>
  have ⟨s1, s2, s3, s4⟩ := sums (Nat.le_refl _)
  ar (h m W A z l hW hm hA).1 (keys_le s1 s2 hV hA.2.1) (delta_le s4 hV (few_ciphertexts b c) c s3 hA.2.1) (new_le s3 s2 hV)
theorem line_of {w R m z l} (hn : z.n ≤ 2 ^ 59) (h : Under φ w R m z l (2 ^ 127)) : Line φ w R m z l := fun hV u b c =>
  have ⟨s1, s2, s3, s4⟩ := sums (b := 2 ^ 34) (by decide)
  arA h.1 (keys_le s1 s2 hV hn) (deltaA_le s4 hV (few_ciphertexts b c) c (Nat.le_trans (Nat.le_add_left ..) s2) u) (new_le s3 s2 hV)
theorem pricedA_of {red} (h : SecureA B code at_ φ red) : PricedA B code at_ φ red := fun m W A z l hW hm hA =>
  line_of hA.2.1 (h m W A z l _ (fun d => ⟨hW d, sets_le (hW d)⟩) hm hA)
theorem pricedT_of {red} (h : SecureT B code at_ φ red) : PricedT B code at_ φ red := fun m W C A z l hW hm hC hA =>
  line_of hA.2.1 (h m W C A z l _ (fun d => ⟨hW d, sets_le (hW d)⟩) hm hC hA)
theorem term_le (h : x ≤ y) : term x ≤ term y := by
  have a := up h
  have b := sq_le (a := x + 1) (b := y + 1) (by have := nn x; grind) (by grind)
  simp only [term]
  grind
end Threshold.Moulin.Perm
