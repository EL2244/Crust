import Mathlib
/-! exact box rejection, Johnson count -/
namespace RoundingExtraction
open Finset

section box
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def mask (g : ℤ) : Finset (ι → ℤ) := Fintype.piFinset fun _ => Ioc (-g) g
def box (a : ℤ) : Finset (ι → ℤ) := Fintype.piFinset fun _ => Ioo (-a) a

/-- For any shift d = c s1 with |d| ≤ β and any weight W of the reply, the total weight of accepted replies
over uniform masks does not depend on d. -/
theorem box_exact (g β : ℤ) (d : ι → ℤ) (hd : ∀ i, |d i| ≤ β) (W : (ι → ℤ) → ℝ) :
    ∑ y ∈ (mask g).filter (fun y => y + d ∈ box (g - β)), W (y + d) = ∑ z ∈ box (g - β), W z := by
  apply Finset.sum_bij' (fun y _ => y + d) (fun z _ => z - d)
  · intro y hy; exact (mem_filter.1 hy).2
  · intro z hz
    rw [mem_filter, sub_add_cancel]
    refine ⟨?_, hz⟩
    unfold mask; unfold box at hz
    rw [Fintype.mem_piFinset] at *
    intro i
    have h1 := mem_Ioo.1 (hz i)
    have h2 := abs_le.1 (hd i)
    rw [mem_Ioc, Pi.sub_apply]; omega
  · intro y _; simp
  · intro z _; simp
  · intro y _; rfl

theorem box_key_free (g β : ℤ) (d d' : ι → ℤ) (hd : ∀ i, |d i| ≤ β) (hd' : ∀ i, |d' i| ≤ β)
    (W : (ι → ℤ) → ℝ) :
    ∑ y ∈ (mask g).filter (fun y => y + d ∈ box (g - β)), W (y + d)
      = ∑ y ∈ (mask g).filter (fun y => y + d' ∈ box (g - β)), W (y + d') := by
  rw [box_exact g β d hd, box_exact g β d' hd']

theorem box_rate (g β : ℤ) (d : ι → ℤ) (hd : ∀ i, |d i| ≤ β) :
    ((mask g).filter (fun y => y + d ∈ box (g - β))).card = (box (ι := ι) (g - β)).card := by
  have := box_exact g β d hd (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this

/-- whole trial for a fixed challenge: any test or output W that reads z and w - c s2 (w = A y + o) has a
total weight that reads the key only through ct = A (c s1) + c s2 -/
theorem trial_exact {Y : Type*} [AddCommGroup Y] (A : (ι → ℤ) →+ Y) (g β : ℤ) (cs1 : ι → ℤ) (cs2 o ct : Y)
    (hd : ∀ i, |cs1 i| ≤ β) (ht : ct = A cs1 + cs2) (W : (ι → ℤ) → Y → ℝ) :
    ∑ y ∈ (mask g).filter (fun y => y + cs1 ∈ box (g - β)), W (y + cs1) (A y + o - cs2)
      = ∑ z ∈ box (g - β), W z (A z - ct + o) := by
  rw [← box_exact g β cs1 hd (fun z => W z (A z - ct + o))]
  apply sum_congr rfl; intro y _
  congr 1
  rw [ht, map_add]; abel

/-- The margin is needed: a shift one step beyond β changes the number of accepted masks. -/
theorem box_needs_margin :
    ((mask (ι := Fin 1) 4).filter (fun y => y + (fun _ => 2) ∈ box (4 - 1))).card
      ≠ (box (ι := Fin 1) (4 - 1)).card := by
  decide
end box

/-- Halving with rounding up maps ML-DSA's mask range (-2g, 2g] into (-g, g]. -/
theorem halve_range (g y0 : ℤ) (h : y0 ∈ Ioc (-(2 * g)) (2 * g)) : (y0 + 1) / 2 ∈ Ioc (-g) g := by
  rw [mem_Ioc] at *; omega

/-- Each value of the halved range has exactly two preimages. -/
theorem halve_two_to_one (g y : ℤ) (h : y ∈ Ioc (-g) g) :
    ((Ioc (-(2 * g)) (2 * g)).filter (fun y0 => (y0 + 1) / 2 = y)).card = 2 := by
  have : (Ioc (-(2 * g)) (2 * g)).filter (fun y0 => (y0 + 1) / 2 = y) = {2 * y - 1, 2 * y} := by
    ext x; rw [mem_Ioc] at h; simp only [mem_filter, mem_Ioc, mem_insert, mem_singleton]; omega
  rw [this, card_pair (by omega)]

/-- Halving a uniform mask of ML-DSA's range, coefficient by coefficient, gives a uniform mask of the halved range. -/
theorem halve_exact {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ℤ) (W : (ι → ℤ) → ℝ) :
    ∑ y0 ∈ mask (ι := ι) (2 * g), W (fun i => (y0 i + 1) / 2) = 2 ^ Fintype.card ι * ∑ y ∈ mask g, W y := by
  have maps : ∀ y0 ∈ mask (ι := ι) (2 * g), (fun i => (y0 i + 1) / 2) ∈ mask g := fun y0 h =>
    Fintype.mem_piFinset.2 fun i => halve_range g _ (Fintype.mem_piFinset.1 h i)
  rw [← sum_fiberwise_of_maps_to maps, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  have fib : (mask (ι := ι) (2 * g)).filter (fun y0 => (fun i => (y0 i + 1) / 2) = y)
      = Fintype.piFinset fun i => (Ioc (-(2 * g)) (2 * g)).filter (fun a => (a + 1) / 2 = y i) := by
    ext y0; simp only [mask, mem_filter, Fintype.mem_piFinset, funext_iff, forall_and]
  rw [sum_congr rfl fun y0 h => congrArg W (mem_filter.1 h).2, sum_const, fib, Fintype.card_piFinset,
    prod_congr rfl fun i _ => halve_two_to_one g _ (Fintype.mem_piFinset.1 hy i)]
  simp

/-- J.card vectors of square norm m with pairwise inner products ≤ M, each with inner product ≥ θ
with a vector u of square norm m, satisfy J.card (θ^2 - m M) ≤ m (m - M) -/
theorem johnson {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ]
    (J : Finset κ) (hJ : J.Nonempty) (v : κ → E) (u : E) (m M θ : ℝ) (hθ : 0 ≤ θ)
    (hu : inner ℝ u u = m) (hv : ∀ i ∈ J, inner ℝ (v i) (v i) = m)
    (hp : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → inner ℝ (v i) (v j) ≤ M)
    (ha : ∀ i ∈ J, θ ≤ inner ℝ (v i) u) :
    (J.card : ℝ) * (θ ^ 2 - m * M) ≤ m * (m - M) := by
  set s := ∑ i ∈ J, v i with hs
  have hm : 0 ≤ m := hu ▸ real_inner_self_nonneg
  have hj : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  have h1 : (J.card : ℝ) * θ ≤ inner ℝ s u := by
    rw [hs, sum_inner]
    have := card_nsmul_le_sum J (fun i => inner ℝ (v i) u) θ ha
    simpa using this
  have h2 : inner ℝ s s ≤ (J.card : ℝ) * (m + (J.card - 1) * M) := by
    rw [hs, sum_inner]
    have : ∀ i ∈ J, inner ℝ (v i) (∑ j ∈ J, v j) ≤ m + (J.card - 1) * M := by
      intro i hi
      rw [inner_sum, ← add_sum_erase J _ hi, hv i hi]
      have h3 := sum_le_card_nsmul (J.erase i) (fun j => inner ℝ (v i) (v j)) M
        (fun j hj => hp i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm)
      rw [card_erase_of_mem hi, nsmul_eq_mul, Nat.cast_sub hJ.card_pos] at h3
      push_cast at h3
      linarith
    have h4 := sum_le_card_nsmul J _ _ this
    rwa [nsmul_eq_mul] at h4
  have h5 := real_inner_mul_inner_self_le s u
  rw [hu] at h5
  have h6 : ((J.card : ℝ) * θ) * (J.card * θ) ≤ inner ℝ s u * inner ℝ s u :=
    mul_self_le_mul_self (by positivity) h1
  have h7 : inner ℝ s s * m ≤ (J.card : ℝ) * (m + (J.card - 1) * M) * m :=
    mul_le_mul_of_nonneg_right h2 hm
  have h8 : (J.card : ℝ) * (J.card * (θ ^ 2 - m * M)) ≤ J.card * (m * (m - M)) := by nlinarith
  exact le_of_mul_le_mul_left h8 hj
end RoundingExtraction
#print axioms RoundingExtraction.box_exact
#print axioms RoundingExtraction.box_key_free
#print axioms RoundingExtraction.box_rate
#print axioms RoundingExtraction.johnson
#print axioms RoundingExtraction.trial_exact
#print axioms RoundingExtraction.box_needs_margin
#print axioms RoundingExtraction.halve_range
#print axioms RoundingExtraction.halve_two_to_one
#print axioms RoundingExtraction.halve_exact
