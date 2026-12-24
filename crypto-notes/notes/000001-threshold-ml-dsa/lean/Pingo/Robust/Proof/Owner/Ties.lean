import Pingo.Robust.Statement.Responses
import Pingo.Robust.Proof.Owner.Sound

/-! # Linear forms, and the ties of responses -/
noncomputable section
namespace Pingo.Robust.Proof.Owner
open Finset Function Classical Common Seeds
open scoped ENNReal

theorem tieZero : TieZero := by
  intro V E ι κ _ _ _ T D v ω M i ϑ h h'
  have e : ∑ t, ω.1 t * pads univ M i t = pads univ (fun j l => ∑ t, ω.1 t * M j l t) i := by
    simp only [pads, Finset.sum_apply, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => by split_ifs <;> simp
  have e' : (fun j l => ∑ t, ω.1 t * M j l t - D.sketch v j l) + D.sketch v = fun j l => ∑ t, ω.1 t * M j l t := by
    funext j l
    simp
  simp [Entered.tie, h, h', e', ← e]

/-- A form that moves by `a * c` when the draw moves by `a • e` vanishes no more often than `a * c` takes one value. -/
lemma form_le {R Ω : Type} [CommRing R] [Fintype R] [AddCommGroup Ω] [Fintype Ω] [Module R Ω] (ℓ : Ω → R) (e : Ω) (c : R)
    (h : ∀ ω a, ℓ (ω + a • e) = ℓ ω + a * c) {ε : ℝ≥0∞} (hc : ∀ x, mean (unif R) (fun a => ind (a * c = x)) ≤ ε) :
    mean (unif Ω) (fun ω => ind (ℓ ω = 0)) ≤ ε := by
  rw [← mean_const (unif R) (mean _ _),
    mean_congr _ fun a _ => (mean_unif_equiv (Equiv.addRight (a • e)) fun ω => ind (ℓ ω = 0)).symm, mean_comm]
  refine mean_le _ fun ω _ => le_trans (mean_ind_mono _ fun a _ z => ?_) (hc (-ℓ ω))
  rw [Equiv.coe_addRight, h] at z
  exact eq_neg_of_add_eq_zero_right z

/-- In a finite local ring a multiple of `c ≠ 0` takes a value with chance at most one over the size of the residue field. -/
lemma multiple_le {R : Type} [CommRing R] [IsLocalRing R] [Fintype R] {c : R} (hc : c ≠ 0) (x : R) :
    mean (unif R) (fun a => ind (a * c = x)) ≤ (Nat.card (IsLocalRing.ResidueField R) : ℝ≥0∞)⁻¹ := by
  by_cases ex : ∃ b, b * c = x
  swap
  · simp [ind_neg fun z => ex ⟨_, z⟩]
  obtain ⟨b, rfl⟩ := ex
  have m (a : R) (z : a * c = b * c) : a - b ∈ IsLocalRing.maximalIdeal R := fun u =>
    hc (u.mul_right_eq_zero.1 (by rw [sub_mul, z, sub_self]))
  refine (mean_unif_set {a | a * c = b * c} (Nat.card (IsLocalRing.maximalIdeal R)) ?_).trans (le_of_eq ?_)
  · refine (Set.encard_le_encard_of_injOn (t := (IsLocalRing.maximalIdeal R : Set R)) (f := (· - b)) m
      (sub_left_injective.injOn)).trans ?_
    rw [← Set.Finite.cast_ncard_eq (Set.toFinite _)]
    rfl
  · have k := Submodule.card_eq_card_quotient_mul_card (IsLocalRing.maximalIdeal R)
    have p : (Nat.card (IsLocalRing.maximalIdeal R) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    rw [← Nat.card_eq_fintype_card, k, Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (.inl p) (.inl (by simp)),
      mul_right_comm, ENNReal.inv_mul_cancel p (by simp), one_mul]
    rfl

theorem vanishes : Vanishes := by
  intro R ι _ _ _ _ u hu
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hu
  rw [← mean_ind]
  refine form_le _ (Pi.single t 1) (u t) (fun ω a => ?_) (multiple_le ht)
  simp [add_mul, sum_add_distrib, Pi.single_apply]

section Ties
variable {V E ι κ : Type} [Field E] [Fintype ι] [Fintype κ] {T : ℕ} (D : Entered V E ι κ T)

/-- The linear form in the weights that is left in the sum of all ties. -/
def left (v : V) (ω : Weights E ι κ T) : E := ∑ t, ω.1 t * (∑ i, D.response v i) t + ∑ i, ∑ t, ω.2 i t * D.cell v i t

lemma sum_ties (v : V) (ω : Weights E ι κ T) (ψ : Fin T → Fin T → E) (ϑ : Fin T → E) :
    ∑ i, D.tie v ω ψ i (D.cover v i) (ϑ i) = left D v ω := by
  simp only [Entered.tie, left, sub_self, mul_zero, add_zero, sum_add_distrib, Seeds.Proof.sum_pads, Finset.sum_apply, mul_sum]
  rw [sum_comm]

lemma unif_le [Fintype E] (x : E) : unif E x ≤ (Fintype.card E : ℝ≥0∞)⁻¹ := (unif_apply x).le

lemma left_le [Fintype E] (v : V) : mean (unif (Weights E ι κ T))
    (fun ω => ind (¬ (∑ i, D.response v i = 0 ∧ ∀ i, D.cell v i = 0) ∧ left D v ω = 0)) ≤ (Fintype.card E : ℝ≥0∞)⁻¹ := by
  have one {c : E} (hc : c ≠ 0) (x : E) : mean (unif E) (fun a => ind (a * c = x)) ≤ (Fintype.card E : ℝ≥0∞)⁻¹ :=
    (mean_ind_mono _ fun a _ e => by rw [e, add_neg_cancel]).trans (root_le unif_le hc (-x))
  by_cases a : ∑ i, D.response v i = 0
  · by_cases b : ∀ i, D.cell v i = 0
    · simp [a, b]
    obtain ⟨i, hi⟩ := not_forall.1 b
    obtain ⟨t, ht⟩ := Function.ne_iff.1 hi
    refine (mean_ind_mono _ fun _ _ e => e.2).trans
      (form_le (left D v) (0, Pi.single i (Pi.single t 1)) (D.cell v i t) (fun ω x => ?_) (one ht))
    simp [left, add_mul, sum_add_distrib, Pi.single_apply, ite_apply, add_assoc]
  · obtain ⟨t, ht⟩ := Function.ne_iff.1 a
    refine (mean_ind_mono _ fun _ _ e => e.2).trans
      (form_le (left D v) (Pi.single t 1, 0) ((∑ i, D.response v i) t) (fun ω x => ?_) (one ht))
    simp only [left, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
      Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, Prod.snd_add,
      Prod.smul_snd, smul_zero, Pi.zero_apply, sum_const_zero]
    ring
end Ties

theorem tied : Tied := by
  intro V E ι κ _ _ _ _ T D A q hA
  rw [← Nat.cast_add, ← Nat.cast_succ, div_eq_mul_inv]
  refine pr_le (by positivity) ?_
  rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]
  refine rare_pending _ (β := Weights E ι κ T) (fun | .inl _ => pure 0 | .inr z => call (R := Sealed.Ans) (.inl z.1)) ?_
    (fun | .inl v => fun _ ω => ¬ (∑ i, D.response v i = 0 ∧ ∀ i, D.cell v i = 0) ∧ left D v ω = 0
         | .inr (v, i, g, a) => fun ω ϑ => D.cover v i - g ≠ 0 ∧ ϑ * (D.cover v i - g) + (∑ t, ω.1 t * D.response v i t +
             (a - D.sent v ω i + pads univ (D.sketch v) i) + ∑ t, ω.2 i t * D.cell v i t) = 0) ?_ _
    (Hop.calls_le (m := 1 + (T * 1 + 0)) hA (fun _ => Hop.calls_add (Hop.calls_one _) fun _ =>
      Hop.calls_add (Hop.calls_each fun _ => Hop.calls_one _) fun _ => trivial) (by omega)) fun r hr w => ?_
  · rintro (v | z)
    · trivial
    · exact Hop.calls_call _ (by simp)
  · rintro (v | ⟨v, i, g, a⟩) ω
    · exact left_le D v
    · by_cases c : D.cover v i - g = 0
      · simp [c]
      · exact (mean_ind_mono _ fun _ _ e => e.2).trans (root_le unif_le c _)
  obtain ⟨⟨⟨v, ψ, g⟩, T₀⟩, -, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨ω, hω, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨ϑ, hϑ, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  have read := extends_run hϑ _ _ (read_call hω)
  by_cases c : ∀ i, g i = D.cover v i
  · refine ⟨.inl v, ω.1, 0, read, rfl, w.2, ?_⟩
    rw [← sum_ties D v ω.1 ψ ϑ.1]
    exact sum_eq_zero fun i _ => c i ▸ w.1 i
  · obtain ⟨i, hi⟩ := not_forall.1 c
    refine ⟨.inr (v, i, g i, D.sent v ω.1 i + pads univ ψ i), ϑ.1 i, ω.1,
      read_each (P := fun i (b : E) T' => T' (.inr (v, i, g i, D.sent v ω.1 i + pads univ ψ i)) = some b)
        (fun _ _ _ hr _ e => e _ _ (read_call hr)) ϑ hϑ i _ fun _ _ e => e,
      gives_call read, sub_ne_zero.2 (Ne.symm hi), ?_⟩
    have := w.1 i
    rw [Entered.tie, Seeds.Proof.pads_add] at this
    linear_combination this

end Pingo.Robust.Proof.Owner
