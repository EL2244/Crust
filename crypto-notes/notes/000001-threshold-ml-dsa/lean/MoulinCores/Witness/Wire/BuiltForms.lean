import MoulinCores.Witness.Wire.Built

/-! # The built messages have the three forms of a build -/
noncomputable section
namespace MoulinCores.Wire.BuiltForms
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} {R : Rings p}

theorem fill_shift {H Λ : Type} [CommRing Λ] (π : SeedEngine.Points H Λ) {a : Λ} (ha : π.Slot a) (B : Finset H) (v m : Λ) (y : H → Λ) (j : H) :
    π.fill a B (v - m) (fun l => y l - m) j = π.fill a B v y j - m := by
  have one : π.fill a B 1 (fun _ => 1) j = 1 :=
    (SeedEngine.Points.Shares.eq_fill ha (SeedEngine.Points.Shares.const _ _ Set.univ _ 1) (Set.subset_univ _) trivial).symm
  simp only [SeedEngine.Points.fill, one_mul] at one
  simp only [SeedEngine.Points.fill]
  rw [sum_congr rfl fun l _ => sub_mul (y l) m _, sum_sub_distrib, ← mul_sum]
  linear_combination (-m) * one
/-- The points and values of the core: the public term is taken off the value and off each named point. -/
def coreHolds (h : R.Holds) (μ : Vec 6 Fq) : R.Holds := { h with point i := (default, fun l => (h.point i).2 l - R.upLow (μ i)) }
def coreValues (o : R.Values) (μ : Vec 6 Fq) : R.Values := { o with point i := o.point i - R.upLow (μ i) }
/-- The stage term of the model less the share is the term on the points of the core. -/
theorem on_core (hs : ∀ t s, (R.pts t).Slot (R.slot t s)) (C' O : Finset p.Party) (j : p.Party) (h : R.Holds) (o : R.Values) (μ : Vec 6 Fq) (c : Chal)
    (i : Place) : R.prLow ((R.weighted C' O j (inFirst h) o).low c i) - R.prLow ((R.pts .low).weight (R.slot .low default) O j * R.upLow (μ i)) =
      R.prLow ((R.weighted C' O j (coreHolds h μ) (coreValues o μ)).low c i) := by
  rw [← map_sub]
  congr 1
  simp only [Rings.weighted, Rings.Outputs.zip, Rings.Outputs.low, inFirst, coreHolds, coreValues, Rings.pointOf, Pi.sub_apply,
    fill_shift _ (hs .low default)]
  ring
open First First.Built in
/-- The 64 places of a kit sum to the pool's place. -/
theorem kit_form (hs : ∀ t s, (R.pts t).Slot (R.slot t s)) (C' O L : Finset p.Party) (m : Named R) (s : Hidden R) (o : R.Values) {n : ℕ} (hn : n < 64)
    (ho : o.cells = fun c => if c.val = n then 1 else 0) (j : p.Party) (e : p.Party → R.Λ .pass) (t : p.Party → Fin 64 → R.Λ .pass) :
    let d := (products C' O (fit m) s o j).outputs.cells + ∑ l ∈ L, First.Built.cells (e l) (t l)
    d = First.Built.cells ((products C' O (fit m) s o j).one.2 + ∑ l ∈ L, e l) (zeta d) := by
  intro d
  have : ∑ c, d c = (products C' O (fit m) s o j).one.2 + ∑ l ∈ L, e l := by
    simp only [d, Pi.add_apply, Finset.sum_apply, sum_add_distrib]
    rw [sum_comm (f := fun c l => First.Built.cells (e l) (t l) c)]
    simp only [sum_cells, products, Rings.Outputs.zip, ho]
    have := sum_points hs C' j m hn
    show ∑ c : Fin 64, (twinWeight O j default * twinPoint C' j default (m.blind default) s.blind).2 *
      R.pointOf C' j .pass ((fit m).holds.cells c) (if c.val = n then 1 else 0) + _ = _
    rw [← mul_sum, this, mul_one]; rfl
  rw [cells_zeta, this, sub_self, Pi.single_zero, sub_zero]
theorem fill_const {H Λ : Type} [CommRing Λ] (π : SeedEngine.Points H Λ) {a : Λ} (ha : π.Slot a) (B : Finset H) (v : Λ) (j : H) :
    π.fill a B v (fun _ => v) j = v :=
  (SeedEngine.Points.Shares.eq_fill ha (SeedEngine.Points.Shares.const _ _ Set.univ _ v) (Set.subset_univ _) trivial).symm
theorem fill_lin {H Λ ι : Type} [CommRing Λ] (π : SeedEngine.Points H Λ) (a : Λ) (B : Finset H) (S : Finset ι) (w v : ι → Λ) (y : ι → H → Λ) (j : H) :
    π.fill a B (∑ c ∈ S, w c * v c) (fun l => ∑ c ∈ S, w c * y c l) j = ∑ c ∈ S, w c * π.fill a B (v c) (y c) j := by
  rw [← First.Built.fill_sum]
  refine sum_congr rfl fun c _ => ?_
  simp only [SeedEngine.Points.fill, mul_add, mul_sum, mul_assoc]
/-- The points of the cells follow from the points of the 63 products and the constant 1. -/
theorem cells_form (hs : ∀ t s, (R.pts t).Slot (R.slot t s)) (C' : Finset p.Party) (j : p.Party) (m : First.Named R) (n c : Fin 64) :
    R.pointOf C' j .pass ((First.Built.fit m).holds.cells c) (if c = n then 1 else 0) =
      First.Built.cells 1 (fun a => R.pointOf C' j .pass (default, (m.holds.cells a).2) (if a.val &&& n.val = a.val then 1 else 0)) c := by
  rw [← First.Built.cells_true n c]
  simp only [Rings.pointOf, First.Built.fit, First.Built.cells_eq]
  rw [fill_lin]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : a = 0
  · subst h; simp only [update_self]; rw [fill_const _ (hs .pass default)]
  · simp only [update_of_ne h]
/-- The points of Γ follow from the first 128. -/
theorem gamma_form (C' : Finset p.Party) (j : p.Party) (m : First.Named R) (s : Vec 5 ℤ) (i : Fin 256) :
    R.pointOf C' j .mask ((First.Built.fit m).holds.gamma i) (R.upMask (cross s s i)) =
      First.Built.spread (fun i => R.pointOf C' j .mask (default, (m.holds.gamma i).2) (R.upMask (cross s s i))) i := by
  have f := congrFun ((First.Built.Witness.forms (β := ℤ)).2.2 s) i
  simp only [First.Built.spread] at f
  simp only [Rings.pointOf, First.Built.fit, First.Built.spread]
  split_ifs with a b
  · rfl
  · rw [if_neg a, if_pos b] at f
    rw [← f]; simp [SeedEngine.Points.fill]
  · rw [if_neg a, if_neg b] at f
    rw [← f, Int.cast_neg, map_neg]; exact First.Built.fill_neg ..
theorem cell_eq : ∀ r ≤ 13, ∀ r₂ ≤ r, (Common.q - 1) / 2 ^ r * 2 ^ (r - r₂) = (Common.q - 1) / 2 ^ r₂ := by decide +kernel
/-- The term is that of the specification for `r₂ ≤ r ≤ 13`. -/
theorem term_form (h : p.r₂ ≤ p.r) (h' : p.r ≤ 13) (J' : Vec 6 ℕ) (i) :
    p.moved (fun i => 2 ^ (p.r - p.r₂) * J' i) i = (((Common.q - 1) / 2 ^ p.r₂ * J' i : ℕ) : Fq) := by
  rw [Profile.moved, ← mul_assoc, cell_eq _ h' _ h]
open First First.Built in
/-- A pool's places for Gamma follow from the first 128. -/
theorem pool_form (C' O L : Finset p.Party) (m : Named R) (s : Hidden R) (o : R.Values) (w : Vec 5 ℤ)
    (ho : o.gamma = fun i => R.upMask (cross w w i)) (j : p.Party) (t : p.Party → Fin 256 → R.Λ .mask) :
    let d := (products C' O (fit m) s o j).outputs.gamma + ∑ l ∈ L, First.Built.spread (t l)
    d = First.Built.spread d := by
  intro d
  have odd (i : Fin 256) (hi : i ≠ 0) : d (-i) = -d i := by
    simp only [d, Pi.add_apply, Finset.sum_apply, spread_odd _ hi, sum_neg_distrib, products, Rings.Outputs.zip, ho]
    have := gamma_odd C' j m w i hi
    show (twinWeight O j default * twinPoint C' j default (m.blind default) s.blind).1 *
      R.pointOf C' j .mask ((fit m).holds.gamma (-i)) (R.upMask (cross w w (-i))) + _ =
      -((twinWeight O j default * twinPoint C' j default (m.blind default) s.blind).1 *
      R.pointOf C' j .mask ((fit m).holds.gamma i) (R.upMask (cross w w i)) + _)
    rw [this]; ring
  funext i
  rw [First.Built.spread]; split_ifs with a b
  · rfl
  · obtain rfl : i = 128 := Fin.ext b
    have := odd 128 (by decide)
    rw [show (-128 : Fin 256) = 128 by decide] at this
    linear_combination R.upMask 2⁻¹ * this - d 128 * half_two (R := R)
  · rw [odd i (by rintro rfl; simp at a), neg_neg]

end MoulinCores.Wire.BuiltForms
