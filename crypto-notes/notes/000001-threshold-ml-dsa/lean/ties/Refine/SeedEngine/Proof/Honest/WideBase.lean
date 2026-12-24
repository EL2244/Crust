import Refine.SeedEngine.Statement.HonestWide
import Refine.SeedEngine.Proof.Honest.Curve
import Refine.SeedEngine.Proof.LargeTerms.Bridge
import Refine.SeedEngine.Proof.ImageWeights
/-! # Points, slots and lanes modulo 2^n and P -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Wide
open Aeneas Aeneas.Std Rust seed_engine Classical Finset Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)

theorem shares_of {R : Type} [CommRing R] (A : Reading R) {c s S d y} {Y : ℕ → ℕ → R} {v}
    (hy : ∀ j ∈ members S, A.lanes (y j) = (List.range c).map (Y j)) (h : ∀ i < c, OnCurve A.point (A.slot s) S d (Y · i) (v i)) :
    A.Shares c s S d y v :=
  ⟨fun j hj => by simp [hy j hj], fun i hi => (h i hi).congr (fun j hj => by rw [hy j hj, Bridge.getD_range _ hi]) rfl⟩
theorem own_range {R : Type} [Zero R] {l : List R} {c : ℕ} (h : l.length = c) : l = (List.range c).map (l.getD · 0) :=
  List.ext_getElem (by simp [h]) fun i a _ => by simp [a]
section Apart
variable {t : keys.Terms} (h : Valid t) {n i j s s' : ℕ} (p : 1 ≤ n)
include h p
theorem apartZ (hi : i < t.n.val) (hj : j < t.n.val) (ne : i ≠ j) : IsUnit (pointZ (degreeOf t) n i - pointZ (degreeOf t) n j) := by
  obtain ⟨π, -, e, -⟩ := (slotsJoined_holds t h).2.2.1 n p
  have := π.apart ⟨i, hi⟩ ⟨j, hj⟩ (by simpa using ne)
  rwa [e, e] at this
theorem slotZ_apart (hs : s < t.slots.val) (hj : j < t.n.val) : IsUnit (slotZ t n s - pointZ (degreeOf t) n j) := by
  obtain ⟨π, S, e, e'⟩ := (slotsJoined_holds t h).2.2.1 n p
  have := S.slot ⟨s, hs⟩ ⟨j, hj⟩
  rwa [e, e'] at this
theorem slotsZ_apart (hs : s < t.slots.val) (hs' : s' < t.slots.val) (ne : s ≠ s') : IsUnit (slotZ t n s - slotZ t n s') := by
  obtain ⟨π, S, e, e'⟩ := (slotsJoined_holds t h).2.2.1 n p
  have := S.apart ⟨s, hs⟩ ⟨s', hs'⟩ (by simpa using ne)
  rwa [e', e'] at this
end Apart
theorem small_P {a : ℕ} (h : a ≤ 32) : a < wideP := by rw [wideP_eq]; omega
theorem apartP {i j : ℕ} (hi : i < 32) (hj : j < 32) (ne : i ≠ j) : IsUnit (pointP i - pointP j) :=
  isUnit_sub_P (a := i + 1) (b := j + 1) (small_P hi) (small_P hj) (by omega)
theorem zeroP_apart {j : ℕ} (hj : j < 32) : IsUnit (0 - pointP j) := by
  simpa [pointP] using isUnit_sub_P (a := 0) (b := j + 1) (small_P (by omega)) (small_P hj) (by omega)
/-- The map inSix as a ring map. -/
def toSix : Fp →+* Six := AdjoinRoot.of _
theorem toSix_inverse (y : Fp) : toSix (Ring.inverse y) = Ring.inverse (toSix y) := by
  haveI := Fact.mk wideP_prime
  by_cases h : y = 0
  · simp [h]
  · exact map_unit_inverse _ (Ne.isUnit h)
theorem inSix_phi (U j : ℕ) : inSix (phi pointP 0 U j) = phi (fun j => inSix (pointP j)) 0 U j := by
  show toSix _ = phi (fun j => toSix _) 0 U j
  simp only [phi, map_prod, map_mul, map_sub, toSix_inverse, map_zero]
theorem inSix_weight (U j : ℕ) : inSix (weight pointP 0 U j) = weight (fun j => inSix (pointP j)) 0 U j := by
  show toSix _ = weight (fun j => toSix _) 0 U j
  simp only [weight, map_prod, map_mul, map_sub, toSix_inverse, map_zero]
theorem small_large {a : ℕ} (h : a ≤ 32) : a < Large.P := by rw [Large.P_eq]; omega
theorem apartLarge {i j : ℕ} (hi : i < 32) (hj : j < 32) (ne : i ≠ j) : IsUnit (Large.pointP i - Large.pointP j) :=
  Large.isUnit_sub_P (a := i + 1) (b := j + 1) (small_large hi) (small_large hj) (by omega)
theorem zeroLarge_apart {j : ℕ} (hj : j < 32) : IsUnit (0 - Large.pointP j) := by
  simpa [Large.pointP] using Large.isUnit_sub_P (a := 0) (b := j + 1) (small_large (by omega)) (small_large hj) (by omega)
/-- The same map over the large prime. -/
def toLarge : Large.Fp →+* Large.Six := AdjoinRoot.of _
theorem toLarge_inverse (y : Large.Fp) : toLarge (Ring.inverse y) = Ring.inverse (toLarge y) := by
  by_cases h : y = 0
  · simp [h]
  · exact map_unit_inverse _ (Ne.isUnit h)
theorem inLarge_phi (U j : ℕ) : Large.inSix (phi Large.pointP 0 U j) = phi (fun j => Large.inSix (Large.pointP j)) 0 U j := by
  show toLarge _ = phi (fun j => toLarge _) 0 U j
  simp only [phi, map_prod, map_mul, map_sub, toLarge_inverse, map_zero]
theorem inLarge_weight (U j : ℕ) : Large.inSix (weight Large.pointP 0 U j) = weight (fun j => Large.inSix (Large.pointP j)) 0 U j := by
  show toLarge _ = weight (fun j => toLarge _) 0 U j
  simp only [weight, map_prod, map_mul, map_sub, toLarge_inverse, map_zero]
/-- A ring map that keeps the root of the modulus of E carries a sharing to the images of points and slots. -/
theorem carry {t : keys.Terms} {h : ℕ} {R : Type} [CommRing R] (φ : Lam h →+* R) {z : R} (e : φ (zetaL (degreeOf t) h) = z) {s S d y v}
    (c : OnCurve (pointZ (degreeOf t) h) (slotZ t h s) S d y v) : OnCurve (fun j => digits z (j + 1))
      (if s = 0 then 0 else digits z (t.n.val + s)) S d (fun j => φ (y j)) (φ v) := by
  convert c.map φ using 1
  · funext j; rw [pointZ, digits_map, e]
  · unfold slotZ; split
    exacts [(map_zero φ).symm, by rw [digits_map, e]]

theorem lowWide_holds : LowWide := by
  intro P h c s S d y z hv p ⟨a, b⟩
  have hm := (degree_of hv).1
  refine ⟨fun j hj => by simpa [readE, readZ, Vec.ks, Vec.lows] using a j hj, fun i hi => ?_⟩
  refine (carry (redL p) (zetaL_spec hm p).2 (b i hi)).congr (fun j _ => ?_) ?_
  · simp only [readZ, readE, Vec.ls_two, Vec.ks, Vec.lows, ← readAt_gen p]
    by_cases l : i < (y j).length <;> simp [l]
  · rw [map_natCast, ← cast_mod_pow (R := K) (n := 1) (by simpa using CharTwo.two_eq_zero)]
    rcases Nat.mod_two_eq_zero_or_one (z i) with e | e <;> simp [e, bitK, Nat.testBit_zero]

end Refine.SeedEngine.Batch.Proof.Wide
