import Nunatak.Engine.Proof.Check.Sound
/-! # What an honest prover's messages show

An honest prover's value at each place of a level is the level's polynomial there less `V₁`'s draw from `ST₁` at that place,
and `V₁`'s pair reads `pu` and its share at node 0 of level 4 each with a weight that is not zero. With the final test,
which the honest run passes, each view below is a bijective image of uniform draws. -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Finset Function Polynomial Common
open scoped ENNReal

/-! ## Places in the stream -/

section Places
variable (ns : ℕ)

/-- The place in `ST₁` of the draw for position `p` of level `k`. -/
def place (k p : ℕ) : ℕ := offset ns k + (if k = 4 then 1 else 0) + p

/-- The level of the place `j` of `ST₁`. -/
def lvl (j : ℕ) : ℕ :=
  if j < offset ns 1 then 0 else if j < offset ns 2 then 1 else if j < offset ns 3 then 2
  else if j < offset ns 4 then 3 else 4

/-- The position of the place `j` of `ST₁` within its level. -/
def posIn (j : ℕ) : ℕ := j - offset ns (lvl ns j) - (if lvl ns j = 4 then 1 else 0)

theorem offset_mono {a b : ℕ} (h : a ≤ b) : offset ns a ≤ offset ns b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (show offset ns n ≤ offset ns n + count ns n from Nat.le_add_right _ _)

theorem place_lt (k p : ℕ) (hk : k < 5) (hp : p < count ns k) :
    place ns k p < draws ns ∧ place ns k p ≠ offset ns 4 ∧ (k < 4 → place ns k p < offset ns 4) := by
  have hN : draws ns = offset ns 4 + 1 + count ns 4 := rfl
  rcases (show k < 4 ∨ k = 4 by omega) with h | rfl
  · have hm := offset_mono ns (show k + 1 ≤ 4 by omega)
    have hs : offset ns (k + 1) = offset ns k + count ns k := rfl
    have hpl : place ns k p = offset ns k + p := by simp [place, show k ≠ 4 by omega]
    rw [hpl]; omega
  · have hpl : place ns 4 p = offset ns 4 + 1 + p := by simp [place]
    rw [hpl]; omega

theorem lvl_of (j k : ℕ) (hk : k < 4) (hlo : offset ns k ≤ j) (hhi : j < offset ns (k + 1)) : lvl ns j = k := by
  have m1 := offset_mono ns (show 1 ≤ 2 by norm_num)
  have m2 := offset_mono ns (show 2 ≤ 3 by norm_num)
  have m3 := offset_mono ns (show 3 ≤ 4 by norm_num)
  have m0 := offset_mono ns (show 0 ≤ 1 by norm_num)
  interval_cases k <;> unfold lvl <;> split_ifs <;> omega

theorem lvl_four (j : ℕ) (hj : offset ns 4 ≤ j) : lvl ns j = 4 := by
  have m1 := offset_mono ns (show 1 ≤ 4 by norm_num)
  have m2 := offset_mono ns (show 2 ≤ 4 by norm_num)
  have m3 := offset_mono ns (show 3 ≤ 4 by norm_num)
  unfold lvl; split_ifs <;> omega

theorem lvl_place (k p : ℕ) (hk : k < 5) (hp : p < count ns k) : lvl ns (place ns k p) = k := by
  rcases (show k < 4 ∨ k = 4 by omega) with h | rfl
  · have hs : offset ns (k + 1) = offset ns k + count ns k := rfl
    have hpl : place ns k p = offset ns k + p := by simp [place, show k ≠ 4 by omega]
    rw [hpl]; exact lvl_of ns _ k h (by omega) (by omega)
  · have hpl : place ns 4 p = offset ns 4 + 1 + p := by simp [place]
    rw [hpl]; exact lvl_four ns _ (by omega)

theorem posIn_place (k p : ℕ) (hk : k < 5) (hp : p < count ns k) : posIn ns (place ns k p) = p := by
  rw [posIn, lvl_place ns k p hk hp]
  simp only [place]
  split_ifs <;> omega

theorem off4_lt (hc : 0 < count ns 4) : offset ns 4 + 1 < draws ns := by unfold draws; omega

end Places

section Hides
variable {E K : Type} [Field E] [CommRing K]

/-! ## Small facts -/

theorem value_st (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v : ℕ → K) (w : ℕ → E) {st₁ st₁' : ℕ → E} (pv : E)
    (pts : Fin 5 → E) (k : ℕ) (y : E) (h : st₁ (offset pr.sum 4) = st₁' (offset pr.sum 4)) :
    value φ nd pr u v w st₁ pv pts k y = value φ nd pr u v w st₁' pv pts k y := by
  simp only [value, h]

theorem takeAt_ext (nd : ℕ → E) (L : ℕ) (x : E) (U : ℕ → E) (z : E) :
    takeAt nd 0 L (ext x U) z = lag nd 0 L 0 z * x + takeAt nd 0 L (ext 0 U) z := by
  have h1 : ∀ k ∈ Icc 0 L, ext x U k = (if k = 0 then x else 0) + ext 0 U k := fun k _ => by
    unfold ext; split_ifs <;> simp
  rw [takeAt_congr nd 0 L h1, ← takeAt_add]
  congr 1
  unfold takeAt
  simp only [mul_ite, mul_zero]
  rw [sum_ite_eq' (Icc 0 L) 0]
  simp

/-- The value at a point of shares of a later level reads the share at node 0 with the weight of node 0 alone. -/
theorem takeAt_sharesL_zero (nd : ℕ → E) (L b : ℕ) (hL : 1 ≤ L) (cl : E) (S : ℕ → E) (z : E) :
    takeAt nd 0 b (sharesL L cl S) z = lag nd 0 b 0 z * S 0 + takeAt nd 0 b (sharesL L cl (update S 0 0)) z := by
  have h1 : ∀ k ∈ Icc 0 b, sharesL L cl S k = (if k = 0 then S 0 else 0) + sharesL L cl (update S 0 0) k := by
    intro k _
    unfold sharesL
    have hs : ∑ m ∈ Icc 1 (L - 1), update S 0 0 m = ∑ m ∈ Icc 1 (L - 1), S m :=
      sum_congr rfl fun m hm => update_of_ne (by simp at hm; omega) _ _
    by_cases hk : k = 0
    · subst hk
      have h0L : (0 : ℕ) ≠ L := by omega
      simp [h0L]
    · rw [if_neg hk, zero_add, hs]
      split_ifs
      · rfl
      · rw [update_of_ne hk]
  rw [takeAt_congr nd 0 b h1, ← takeAt_add]
  congr 1
  unfold takeAt
  simp only [mul_ite, mul_zero]
  rw [sum_ite_eq' (Icc 0 b) 0]
  simp

/-- The value at a point of shares of a later level reads the given shares at the sent nodes alone. -/
theorem takeAt_sharesL_congr (nd : ℕ → E) (L a b : ℕ) (ha : a ≤ 1) (hb : L ≤ b) (cl : E) {S S' : ℕ → E}
    (h : ∀ y ∈ Icc a b, y ≠ L → S y = S' y) (z : E) :
    takeAt nd a b (sharesL L cl S) z = takeAt nd a b (sharesL L cl S') z := by
  refine takeAt_congr nd a b (fun y hy => ?_) z
  unfold sharesL
  split_ifs with hy'
  · congr 1
    exact sum_congr rfl fun m hm => h m (by simp at hm ⊢; omega) (by simp at hm; omega)
  · exact h y hy hy'

theorem lag_zero_ne (nd : ℕ → E) (hnd : Set.InjOn nd (Set.Iio (2 ^ 16))) {b : ℕ} (hb : b < 2 ^ 16) {z : E}
    (hz : ¬ IsNode nd z) : lag nd 0 b 0 z ≠ 0 :=
  lag_ne_zero nd 0 b 0 z (injOn_Icc hnd hb) (by simp) fun m hm e => hz ⟨m, by simp at hm; omega, e.symm⟩

/-! ## A uniform vector, read at one or two places -/

theorem mean_unif_coord [Fintype E] {ι : Type} [Fintype ι] [DecidableEq ι] (k : ι) (f : E → ℝ≥0∞) :
    mean (unif (ι → E)) (fun r => f (r k)) = mean (unif E) f :=
  (mean_unif_congr (Equiv.piSplitAt k fun _ => E) (fun p => f p.1)).trans (by rw [mean_unif_prod]; simp)

theorem unif_map_two [Fintype E] {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (unif (Fin n → E)).map (fun r => (r i, r j)) = unif (E × E) := by
  refine ext_mean fun g => ?_
  rw [mean_map, mean_unif_prod]
  have e1 := mean_unif_congr (Equiv.piSplitAt i fun _ => E) (fun p => g (p.1, p.2 ⟨j, hij.symm⟩))
  refine (show mean (unif (Fin n → E)) (fun r => g (r i, r j)) = _ from e1).trans ?_
  rw [mean_unif_prod]
  refine congrArg _ (funext fun a => ?_)
  exact mean_unif_coord (ι := {k // k ≠ i}) ⟨j, hij.symm⟩ (fun b => g (a, b))

end Hides
end Nunatak.Engine.Check
