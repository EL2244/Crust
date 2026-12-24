import GyreHelped.Engine.Proof.Shares.Points
import Common.Tools.RingSlots
/-! # The maps between held values

The public value of lanes and the weights of helpers are Lagrange interpolation. So the interpolation through enough helpers
gives back the lanes of a public value, and a residue is zero exactly on points that fit its degree. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial

theorem helperPt_injective' {M : ℕ} (hM : M ≤ q) : Injective (helperPt : Fin M → Fq) := fun a b h => by
  have h' : ((a.val : ℕ) : Fq) = (b.val : ℕ) := by
    simp only [helperPt, Nat.cast_add, Nat.cast_one] at h
    exact add_right_cancel h
  exact Fin.ext (natCast_inj_lt (by omega) (by omega) h')

theorem laneBasis_eq {κ : ℕ} (s : Fin κ) : laneBasis s = Lagrange.basis univ lanePt s := rfl
theorem lanePoly_eq (κ : ℕ) (ℓ : Fin κ → Fq) : lanePoly κ ℓ = Lagrange.interpolate univ lanePt ℓ := by
  simp [lanePoly, laneBasis_eq, Lagrange.interpolate_apply, LinearMap.sum_apply, smul_eq_C_mul]
theorem lanePoly_degree {κ : ℕ} (hκ : κ ≤ q) (ℓ : Fin κ → Fq) : (lanePoly κ ℓ).degree < κ := by
  have := Lagrange.degree_interpolate_lt (s := univ) ℓ (lanePt_injective hκ).injOn
  rwa [card_univ, Fintype.card_fin, ← lanePoly_eq] at this
theorem Maps.lanePoly_eval {κ : ℕ} (hκ : κ ≤ q) (ℓ : Fin κ → Fq) (s : Fin κ) : (lanePoly κ ℓ).eval (lanePt s) = ℓ s := by
  rw [lanePoly_eq]
  exact Lagrange.eval_interpolate_at_node _ (lanePt_injective hκ).injOn (mem_univ s)
theorem Maps.evalAt_apply (x : Fq) (P : Fq[X]) : evalAt x P = P.eval x := rfl
theorem Maps.toLanes_apply (κ : ℕ) (P : Fq[X]) (s : Fin κ) : toLanes κ P s = P.eval (lanePt s) := rfl
theorem toHelpers_apply (M : ℕ) (P : Fq[X]) (j : Fin M) : toHelpers M P j = P.eval (helperPt j) := rfl
theorem At_apply (κ : ℕ) (x : Fq) (ℓ : Fin κ → Fq) : At κ x ℓ = (lanePoly κ ℓ).eval x := rfl
theorem atHelpers_apply (M κ : ℕ) (ℓ : Fin κ → Fq) (j : Fin M) : atHelpers M κ ℓ j = (lanePoly κ ℓ).eval (helperPt j) := rfl
theorem toLanes_lanePoly {κ : ℕ} (hκ : κ ≤ q) : toLanes κ ∘ₗ lanePoly κ = LinearMap.id := by
  ext ℓ s
  exact Maps.lanePoly_eval hκ _ s

variable {M : ℕ}
theorem helperWeight_eq (J : Finset (Fin M)) (a : Fin M) (x : Fq) :
    helperWeight J a x = (Lagrange.basis J helperPt a).eval x := by
  simp [helperWeight, Lagrange.basis, Lagrange.basisDivisor, eval_prod, mul_comm]
/-- The weighted sum of the points of `J` is the value of the polynomial through them. -/
theorem sum_helperWeight (J : Finset (Fin M)) (v : Fin M → Fq) (x : Fq) :
    ∑ a ∈ J, helperWeight J a x * v a = (Lagrange.interpolate J helperPt v).eval x := by
  simp [Lagrange.interpolate_apply, eval_finsetSum, helperWeight_eq, mul_comm]
/-- On points of a polynomial of degree below `|J|`, the weighted sum is the polynomial's value. -/
theorem sum_helperWeight_of_fit (hM : M ≤ q) {J : Finset (Fin M)} {P : Fq[X]} (hP : P.degree < #J) {v : Fin M → Fq}
    (hv : ∀ j ∈ J, P.eval (helperPt j) = v j) (x : Fq) : ∑ a ∈ J, helperWeight J a x * v a = P.eval x := by
  rw [sum_helperWeight, ← Lagrange.eq_interpolate_of_eval_eq v (helperPt_injective' hM).injOn hP hv]
theorem throughLanes_apply (κ : ℕ) (J : Finset (Fin M)) (v : Fin M → Fq) (s : Fin κ) :
    throughLanes κ J v s = ∑ a ∈ J, helperWeight J a (lanePt s) * v a := by
  simp [throughLanes, LinearMap.sum_apply]
/-- Through helpers whose points fit a polynomial of degree below their count, the interpolation gives its lanes. -/
theorem throughLanes_of_fit (hM : M ≤ q) (κ : ℕ) {J : Finset (Fin M)} {P : Fq[X]} (hP : P.degree < #J) {v : Fin M → Fq}
    (hv : ∀ j ∈ J, P.eval (helperPt j) = v j) : throughLanes κ J v = toLanes κ P := by
  funext s
  rw [throughLanes_apply, sum_helperWeight_of_fit hM hP hv, Maps.toLanes_apply]
theorem residue_apply (J : Finset (Fin M)) (d : ℕ) (v : Fin M → Fq) (a : J) :
    residue J d v a = v a - ∑ b ∈ firstOf J d, helperWeight (firstOf J d) b (helperPt a.1) * v b := by
  simp [residue, LinearMap.sum_apply]

theorem firstOf_subset (J : Finset (Fin M)) (d : ℕ) : firstOf J d ⊆ J := filter_subset _ _
theorem card_firstOf {J : Finset (Fin M)} {d : ℕ} (hd : d < #J) : #(firstOf J d) = d + 1 := by
  let rank (a : Fin M) : ℕ := #(J.filter (· < a))
  have mono : ∀ a ∈ J, ∀ b, a < b → rank a < rank b := fun a ha b hab =>
    card_lt_card ⟨fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.trans hab⟩,
      fun h => lt_irrefl a (mem_filter.1 (h (mem_filter.2 ⟨ha, hab⟩))).2⟩
  have inj : Set.InjOn rank J := fun a ha b hb h => by
    rcases lt_trichotomy a b with hab | hab | hab
    · exact absurd h (mono a ha b hab).ne
    · exact hab
    · exact absurd h (mono b hb a hab).ne'
  have lt : ∀ a ∈ J, rank a < #J := fun a ha =>
    card_lt_card ⟨filter_subset _ _, fun h => lt_irrefl a (mem_filter.1 (h ha)).2⟩
  have img : J.image rank = range #J :=
    eq_of_subset_of_card_le (fun x hx => by obtain ⟨a, ha, rfl⟩ := mem_image.1 hx; exact mem_range.2 (lt a ha))
      (by rw [card_image_of_injOn inj, card_range])
  have e : (firstOf J d).image rank = range (d + 1) := by
    ext x
    simp only [firstOf, mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨a, ⟨-, ha⟩, rfl⟩; exact Nat.lt_succ_of_le ha
    · intro hx
      obtain ⟨a, ha, rfl⟩ := mem_image.1 (img ▸ mem_range.2 (by omega : x < #J) : x ∈ J.image rank)
      exact ⟨a, ⟨ha, Nat.le_of_lt_succ hx⟩, rfl⟩
  rw [← card_image_of_injOn (inj.mono (coe_subset.2 (firstOf_subset J d))), e, card_range]
/-- The residue is zero exactly on points that fit its degree. -/
theorem residue_eq_zero_iff (hM : M ≤ q) {J : Finset (Fin M)} {d : ℕ} (hd : d < #J) (v : Fin M → Fq) :
    residue J d v = 0 ↔ FitsOn J d v := by
  constructor
  · intro h
    refine ⟨Lagrange.interpolate (firstOf J d) helperPt v, ?_, fun j hj => ?_⟩
    · have := Lagrange.degree_interpolate_lt (s := firstOf J d) v (helperPt_injective' hM).injOn
      rw [card_firstOf hd] at this
      exact natDegree_le_iff_degree_le.2 (Order.lt_succ_iff.1 (by exact_mod_cast this))
    · have := congrFun h ⟨j, hj⟩
      rw [residue_apply, sum_helperWeight, Pi.zero_apply, sub_eq_zero] at this
      exact this.symm
  · rintro ⟨P, hP, hv⟩
    funext a
    have hdeg : P.degree < #(firstOf J d) := by
      rw [card_firstOf hd]
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hP)
    rw [residue_apply, sum_helperWeight_of_fit hM hdeg fun j hj => hv j (firstOf_subset J d hj), hv a.1 a.2, sub_self]
    rfl

theorem maps : Maps := by
  intro M κ J d h
  have hM : M ≤ q := by omega
  have hκ : κ ≤ q := by omega
  refine ⟨fun hJ => ?_, fun hd v => residue_eq_zero_iff hM hd v, fun hd hκd => ?_⟩
  · refine LinearMap.ext fun ℓ => ?_
    have hP : (lanePoly κ ℓ).degree < #J := (lanePoly_degree hκ ℓ).trans_le (by exact_mod_cast hJ)
    rw [LinearMap.comp_apply, throughLanes_of_fit hM κ hP fun j _ => (atHelpers_apply M κ ℓ j).symm]
    funext s
    exact Maps.lanePoly_eval hκ ℓ s
  · refine LinearMap.ext fun ℓ => ?_
    refine (residue_eq_zero_iff hM hd _).2 ⟨lanePoly κ ℓ, ?_, fun j _ => rfl⟩
    have := (lanePoly_degree hκ ℓ).trans_le (show (κ : WithBot ℕ) ≤ (d + 1 : ℕ) by exact_mod_cast hκd)
    exact natDegree_le_iff_degree_le.2 (Order.lt_succ_iff.1 (by exact_mod_cast this))
end GyreHelped.Engine
