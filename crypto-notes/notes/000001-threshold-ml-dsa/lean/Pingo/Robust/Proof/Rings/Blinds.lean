import Pingo.Robust.Proof.Rings.Sound

/-! # Lemma B and honest runs over a ring, at places with unit differences -/
noncomputable section
namespace Pingo.Robust.Proof.Rings
open Finset Function Classical Common Seeds Proof.Owner
open scoped Polynomial ENNReal
variable {R : Type} [CommRing R] {n d : ℕ} (π : Spots n R) {C : Finset (Fin n)} {p : Fin n}

/-- The value of `φ_U` at place `j`. -/
def phi (U : Finset (Fin n)) (j : Fin n) : R := ∏ u ∈ U, (1 - ((π.x u)⁻¹ : Rˣ).val * π.x j)

lemma eval_poly (t : Sets n d → R) (j : Fin n) : (π.poly t).eval (π.x j : R) = ∑ U, t U * phi π U.1 j := by
  simp [Spots.poly, phi, Polynomial.eval_finsetSum, Polynomial.eval_prod]

lemma phi_mem {U : Finset (Fin n)} {j : Fin n} (h : j ∈ U) : phi π U j = 0 := prod_eq_zero h (by simp)

lemma isUnit_phi {U : Finset (Fin n)} {j : Fin n} (h : j ∉ U) : IsUnit (phi π U j) :=
  IsUnit.prod_iff.2 fun u hu => by
    rw [show 1 - ((π.x u)⁻¹ : Rˣ).val * π.x j = ((π.x u)⁻¹ : Rˣ).val * (π.x u - π.x j) by simp [mul_sub]]
    exact (Units.isUnit _).mul (π.apart u j fun e => h (e ▸ hu))

lemma natDegree_poly (t : Sets n d → R) : (π.poly t).natDegree ≤ d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun U _ => (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_prod_le _ _).trans ?_)
  refine (sum_le_card_nsmul _ _ 1 fun u _ => (Polynomial.natDegree_sub_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))).trans (by simp [U.2])

lemma poly_add (t t' : Sets n d → R) : π.poly (t + t') = π.poly t + π.poly t' := by
  simp only [Spots.poly, Pi.add_apply, map_add, add_mul, sum_add_distrib]

lemma sum_coeff {g : R[X]} (h : g.natDegree ≤ d) (z : R) : ∑ k : Fin (d + 1), g.coeff k * z ^ k.val = g.eval z := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le h), sum_range]

lemma eval_congr {t t' : Sets n d → R} {j : Fin n} (h : ∀ U : Sets n d, j ∉ U.1 → t U = t' U) :
    (π.poly t).eval (π.x j : R) = (π.poly t').eval (π.x j : R) := by
  simp only [eval_poly]
  refine sum_congr rfl fun U _ => ?_
  by_cases c : j ∈ U.1
  · simp only [phi_mem π c, mul_zero]
  · rw [h U c]

theorem ringTrue : RingTrue := by
  intro n d R ι _ _ π
  refine ⟨fun p => ⟨Polynomial.degree_le_of_natDegree_le (natDegree_poly π p),
    by simp [Spots.poly, value, Polynomial.eval_finsetSum, Polynomial.eval_prod], fun _ _ => eval_congr π⟩,
    fun Δ Γ χ h h' z j => ?_, fun M r ω c ϑ i => ?_⟩
  · have e := sum_coeff (g := Polynomial.C χ * Δ + Γ) ((Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_le_of_degree_le h)) (Polynomial.natDegree_le_of_degree_le h'))) (π.x j : R)
    rw [Fin.sum_univ_succ] at e
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, z] at e
    linear_combination e
  · simp only [pads, Pi.neg_apply, Finset.sum_apply, Pi.add_apply, sub_add_cancel, sub_self, mul_zero, add_zero, mul_neg, mul_sum,
      sum_neg_distrib]
    rw [sum_comm, neg_add_eq_zero]
    exact sum_congr rfl fun l _ => by split_ifs <;> simp

/-- A point at a corrupt place reads no hidden piece. -/
lemma eval_corrupt (known t : Sets n d → R) {j : Fin n} (hj : j ∈ C) :
    (π.poly (without p (mixSets C known t))).eval (π.x j : R) = (π.poly (without p known)).eval (π.x j : R) :=
  eval_congr π fun U c => by simp only [without, mixSets, if_neg (Seeds.Proof.not_hidden hj c)]

/-- The hidden pieces reach each list of coefficients that is zero at the corrupt places. -/
lemma reach (hp : p ∉ C) (hC : #C ≤ d) (hn : d + 2 ≤ n) (k : Fin (d + 1) → R) (hk : ∀ j ∈ C, ∑ l, k l * (π.x j : R) ^ l.val = 0) :
    ∃ e : Sets n d → R, ∀ l : Fin (d + 1), (π.poly (without p (mixSets C 0 e))).coeff l = k l := by
  obtain ⟨V, a, b, c⟩ := exists_subsuperset_card_eq (s := C) (t := univ.erase p) (n := d + 1)
    (fun j hj => mem_erase.2 ⟨by rintro rfl; exact hp hj, mem_univ _⟩) (by omega) (by simp; omega)
  let y : Fin n → R := fun j => ∑ l, k l * (π.x j : R) ^ l.val
  let e : Sets n d → R := fun U => if U.1 ⊆ V then ∑ v ∈ V \ U.1, y v * Ring.inverse (phi π U.1 v) else 0
  have key : π.poly (without p (mixSets C 0 e)) = ∑ l, Polynomial.monomial l.val (k l) := by
    refine ext_spots π c.ge (natDegree_poly π _) (Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ =>
      (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ l.2)) fun j hj => ?_
    rw [show (∑ l, Polynomial.monomial l.val (k l)).eval (π.x j : R) = y j by simp [y, Polynomial.eval_finsetSum]]
    by_cases m : j ∈ C
    · rw [eval_corrupt π _ _ m, eval_poly]
      simpa [without] using (hk j m).symm
    have sub : C ⊆ V.erase j := fun i hi => mem_erase.2 ⟨by rintro rfl; exact m hi, a hi⟩
    rw [eval_poly, sum_eq_single ⟨V.erase j, by rw [card_erase_of_mem hj, c]; rfl⟩]
    · have : p ∉ V.erase j := fun q => (mem_erase.1 (b (mem_of_mem_erase q))).1 rfl
      simp only [without, mixSets, Hidden, e, if_neg this, sub, erase_subset, if_true, sdiff_erase_self hj, sum_singleton]
      rw [mul_assoc, Ring.inverse_mul_cancel _ (isUnit_phi π (notMem_erase j V)), mul_one]
    · intro U _ ne
      by_cases h : j ∈ U.1
      · rw [phi_mem π h, mul_zero]
      have : ¬ U.1 ⊆ V := fun q => ne (Subtype.ext (eq_of_subset_of_card_le (subset_erase.2 ⟨q, h⟩)
        (by rw [card_erase_of_mem hj, c, U.2]; rfl)))
      simp [without, mixSets, e, this]
    · simp
  refine ⟨e, fun l => ?_⟩
  rw [key, Polynomial.finsetSum_coeff, sum_eq_single l] <;> simp +contextual [Polynomial.coeff_monomial, Fin.ext_iff]

theorem ringBlinds : RingBlinds := by
  intro n d R _ _ π C p known hp hC hn at'
  have mix (t : Sets n d → R) : (at' fun U => if C ⊆ U.1 then t U else known U) = π.poly (without p (mixSets C known t)) :=
    congrArg (fun u => π.poly (without p u)) (funext fun U => by unfold mixSets Hidden; congr)
  simp only [mix, show at' known = π.poly (without p known) from rfl]
  refine eq_given_of_shift (fun x hx j hj => ?_) fun x y hx hy => ?_
  · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    rw [sum_coeff (natDegree_poly π _), eval_corrupt π _ _ hj]
  obtain ⟨e, he⟩ := reach π hp hC hn (y - x) fun j hj => by
    simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, hx j hj, hy j hj, sub_self]
  conv_rhs => rw [← unif_map_equiv (Equiv.addRight e)]
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext u k
  have : without p (mixSets C known (u + e)) = without p (mixSets C known u) + without p (mixSets C 0 e) := funext fun U => by
    simp only [without, mixSets, Pi.add_apply]
    split_ifs <;> simp
  simp only [comp_apply, Equiv.coe_addRight, this, poly_add, Polynomial.coeff_add, Pi.add_apply, he]

end Pingo.Robust.Proof.Rings
