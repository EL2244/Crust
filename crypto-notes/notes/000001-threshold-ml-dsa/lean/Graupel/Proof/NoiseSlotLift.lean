import Graupel.Proof.NoiseSlotJet
import Graupel.Proof.NoiseSlotRing
noncomputable section
namespace Graupel.Proof.Noise.Slots
open Finset Function Polynomial Graupel.Proof.Rows

def Jet.at {y : PairRing} (h : y ^ 4 = 0) : Jet →+* PairRing where
  toFun x := algebraMap _ _ x.re.re + algebraMap _ _ x.im.re * y + algebraMap _ _ x.re.im * y ^ 2 + algebraMap _ _ x.im.im * y ^ 3
  map_one' := by
    change algebraMap _ _ 1 + algebraMap _ _ 0 * y + algebraMap _ _ 0 * y ^ 2 + algebraMap (ZMod P4) _ 0 * y ^ 3 = 1; simp
  map_zero' := by simp
  map_add' x z := by simp; ring
  map_mul' x z := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add,
      map_mul, zero_mul, one_mul, add_zero, zero_add]
    generalize algebraMap (ZMod P4) PairRing = c
    linear_combination (-(c x.im.re * c z.im.im + c x.re.im * c z.re.im + c x.im.im * c z.im.re +
      (c x.re.im * c z.im.im + c x.im.im * c z.re.im) * y + c x.im.im * c z.im.im * y ^ 2)) * h
theorem Jet.at_apply {y : PairRing} (h : y ^ 4 = 0) (x : Jet) : Jet.at h x = algebraMap _ _ x.re.re + algebraMap _ _ x.im.re * y +
    algebraMap _ _ x.re.im * y ^ 2 + algebraMap _ _ x.im.im * y ^ 3 := rfl
theorem map_horner {B B' : Type} [CommRing B] [CommRing B'] (φ : B →+* B') (c z) : φ (horner c z) = horner c (φ z) := by
  induction c <;> simp_all [horner]
theorem map_zeros {B B' : Type} [CommRing B] [CommRing B'] (φ : B →+* B') (y) : φ (zeros y) = zeros (φ y) := by
  unfold zeros; induction List.range' 1 15 <;> simp_all
theorem tables : Tables := fun t s y p hs ⟨d, hy⟩ hp => by
  obtain ⟨n, rfl⟩ : ∃ n : Fin 31, s = n - 15 := ⟨⟨(s + 15).toNat, by have := abs_le.1 hs; omega⟩, by
    have := abs_le.1 hs; simp only; omega⟩
  obtain ⟨h0, h1, h2, h3, hw⟩ : Flat t n := by fin_cases t; exacts [flat_first n, flat_second n]
  have z : (769 * d) ^ 4 = 0 := by rw [mul_pow, four_zero, zero_mul]
  have e : y = Jet.at z ⟨⟨n - 15, 0⟩, ⟨1, 0⟩⟩ := by simp [Jet.at_apply, ← hy, map_ofNat]
  have exact : lifted t y = height t (n - 15) := by
    have : lifted t y = Jet.at z (lifted t ⟨⟨n - 15, 0⟩, ⟨1, 0⟩⟩) := by
      simp only [lifted, map_add, map_mul, map_horner, map_zeros, ← e]
    have k1 := congrArg (algebraMap _ PairRing) h1
    have k2 := congrArg (algebraMap _ PairRing) h2
    have k3 := congrArg (algebraMap _ PairRing) h3
    simp only [map_mul, map_pow, map_ofNat, map_zero] at k1 k2 k3
    rw [this, ← map_intCast (algebraMap (ZMod P4) PairRing), ← h0, Jet.at_apply]
    linear_combination d * k1 + d ^ 2 * k2 + d ^ 3 * k3
  obtain ⟨w, hw⟩ : 769 ∣ zeros y := by
    rw [e, ← map_zeros, Jet.at_apply, hw, map_zero, zero_add]
    have := dvd_mul_right 769 d
    exact dvd_add (dvd_add (this.mul_left _) ((this.pow two_ne_zero).mul_left _)) ((this.pow three_ne_zero).mul_left _)
  obtain ⟨c0, e0⟩ : 769 ^ 4 ∣ _ := hp 0
  obtain ⟨c1, e1⟩ : 769 ^ 3 ∣ _ := hp 1
  obtain ⟨c2, e2⟩ : 769 ^ 2 ∣ _ := hp 2
  obtain ⟨c3, e3⟩ : 769 ^ 1 ∣ _ := hp 3
  rw [← exact, lifted, hw]
  linear_combination (769 * w) ^ 3 * e3 + (769 * w) ^ 2 * y * e2 + 769 * w * e1 + y * e0 +
    (w ^ 3 * c3 + w ^ 2 * y * c2 + w * c1 + y * c0) * four_zero
end Graupel.Proof.Noise.Slots
