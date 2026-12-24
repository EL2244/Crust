import Sylvanite.Spec.Lemmas.Math.Privacy.Close
import Sylvanite.Proof.Math.Privacy.Defs
/-! # Statistical distance: basic rules, binds and products -/

open scoped ENNReal BigOperators

namespace Sylvanite

namespace Privacy

variable {α β γ : Type*}

open Classical in
theorem Pr_pure (a : α) (E : α → Prop) : Pr (PMF.pure a) E = if E a then 1 else 0 := by
  simp [Pr, PMF.toOuterMeasure_pure_apply]

/-- Union bound over a finite index. -/
theorem Pr_exists_le {ι : Type*} [Fintype ι] (p : PMF α) (E : ι → α → Prop) :
    Pr p (fun a => ∃ i, E i a) ≤ ∑ i, Pr p (E i) := by
  have h : {a | ∃ i, E i a} = ⋃ i, {a | E i a} := by ext; simp
  rw [Pr, h]
  exact MeasureTheory.measure_iUnion_fintype_le _ _

theorem tsum_sub_comm (p q : PMF α) : ∑' x, (p x - q x) = ∑' x, (q x - p x) := by
  have key : ∀ p q : PMF α, ∑' x, (p x - q x) + ∑' x, min (p x) (q x) = 1 := fun p q => by
    rw [← ENNReal.tsum_add, ← p.tsum_coe]
    exact tsum_congr fun x => tsub_add_min
  have h1 := key p q
  have h2 := key q p
  simp only [min_comm (q _)] at h2
  have hm : ∑' x, min (p x) (q x) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (h1 ▸ le_add_self)
  exact (ENNReal.add_left_inj hm).1 (h1.trans h2.symm)

theorem tsum_mul_le_of_sub (p q : PMF α) (f : α → ℝ≥0∞) (hf : ∀ a, f a ≤ 1) :
    ∑' a, p a * f a ≤ ∑' a, q a * f a + ∑' a, (p a - q a) := by
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun a => ?_
  calc p a * f a ≤ (q a + (p a - q a)) * f a := by gcongr; exact le_add_tsub
    _ = q a * f a + (p a - q a) * f a := add_mul ..
    _ ≤ q a * f a + (p a - q a) * 1 := by gcongr; exact hf a
    _ = _ := by rw [mul_one]

theorem Pr_le_add_tsum_sub (p q : PMF α) (E : α → Prop) :
    Pr p E ≤ Pr q E + ∑' a, (p a - q a) := by
  classical
  have h := tsum_mul_le_of_sub p q (fun a => if E a then 1 else 0)
    (fun a => by split_ifs <;> simp)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [Pr_eq_tsum, Pr_eq_tsum]
  convert h

/-- `Close` is total variation distance. -/
theorem close_iff_tsum {ε : ℝ≥0∞} {p q : PMF α} : Close ε p q ↔ ∑' x, (p x - q x) ≤ ε := by
  constructor
  · intro h
    have h1 := (h fun x => q x < p x).1
    have hq : Pr q (fun x => q x < p x) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (Pr_le_one _ _)
    have h2 : Pr p (fun x => q x < p x) = Pr q (fun x => q x < p x) + ∑' x, (p x - q x) := by
      rw [Pr_eq_tsum, Pr_eq_tsum, ← ENNReal.tsum_add]
      refine tsum_congr fun x => ?_
      split_ifs with hx
      · exact (add_tsub_cancel_of_le hx.le).symm
      · simp [tsub_eq_zero_of_le (not_lt.1 hx)]
    rw [h2] at h1
    exact (ENNReal.add_le_add_iff_left hq).1 h1
  · intro h E
    refine ⟨(Pr_le_add_tsum_sub p q E).trans (by gcongr),
      (Pr_le_add_tsum_sub q p E).trans ?_⟩
    rw [← tsum_sub_comm]; gcongr

end Privacy

namespace Close

open Privacy

variable {α β γ : Type*} {ε δ : ℝ≥0∞}

theorem refl (p : PMF α) (ε : ℝ≥0∞ := 0) : Close ε p p :=
  fun _ => ⟨le_self_add, le_self_add⟩

theorem of_eq {p q : PMF α} (h : p = q) : Close ε p q := h ▸ refl p ε

theorem symm {p q : PMF α} (h : Close ε p q) : Close ε q p :=
  fun E => ⟨(h E).2, (h E).1⟩

theorem one (p q : PMF α) : Close 1 p q :=
  fun E => ⟨(Pr_le_one p E).trans le_add_self, (Pr_le_one q E).trans le_add_self⟩

theorem trans {p q r : PMF α} (h₁ : Close ε p q) (h₂ : Close δ q r) : Close (ε + δ) p r := by
  intro E
  constructor
  · calc Pr p E ≤ Pr q E + ε := (h₁ E).1
      _ ≤ Pr r E + δ + ε := by gcongr; exact (h₂ E).1
      _ = _ := by ring
  · calc Pr r E ≤ Pr q E + δ := (h₂ E).2
      _ ≤ Pr p E + ε + δ := by gcongr; exact (h₁ E).2
      _ = _ := by ring

/-- The expectation of a function bounded by 1 under `p` exceeds that under `q` by at most ε. -/
theorem ex_le {p q : PMF α} (h : Close ε p q) (f : α → ℝ≥0∞) (hf : ∀ a, f a ≤ 1) :
    Ex p f ≤ Ex q f + ε :=
  (tsum_mul_le_of_sub p q f hf).trans (by unfold Ex; gcongr; exact close_iff_tsum.1 h)

theorem bind_same {p q : PMF α} (h : Close ε p q) (f : α → PMF β) :
    Close ε (p.bind f) (q.bind f) :=
  of_le fun E => by
    rw [Pr_bind, Pr_bind]
    exact h.ex_le _ fun a => Pr_le_one _ _

theorem bind {p q : PMF α} {f g : α → PMF β} (h : Close ε p q)
    (hfg : ∀ a, Close δ (f a) (g a)) : Close (ε + δ) (p.bind f) (q.bind g) :=
  (h.bind_same f).trans (bind_left fun a _ => hfg a)

theorem bind_of_bad {p : PMF α} {f g : α → PMF β} (bad : α → Prop) (hbad : Pr p bad ≤ δ)
    (h : ∀ a, ¬ bad a → Close ε (f a) (g a)) : Close (ε + δ) (p.bind f) (p.bind g) := by
  classical
  refine (bind_left_ex p (fun a => ε + if bad a then 1 else 0) fun a _ => ?_).mono ?_
  · by_cases ha : bad a
    · exact (one _ _).mono (by simp [ha])
    · simpa [ha] using h a ha
  · simp only [Ex, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, one_mul,
      mul_ite, mul_one, mul_zero]
    gcongr
    rw [Pr_eq_tsum] at hbad
    convert hbad

theorem of_ratio {p q : PMF α} (ρ : ℝ≥0∞) (h : ∀ x, ρ * p x ≤ q x) : Close (1 - ρ) p q := by
  rw [close_iff_tsum]
  calc ∑' x, (p x - q x) ≤ ∑' x, (1 - ρ) * p x := ENNReal.tsum_le_tsum fun x => by
        rw [ENNReal.sub_mul (fun _ _ => p.apply_ne_top x), one_mul]
        exact tsub_le_tsub_left (h x) _
    _ = 1 - ρ := by rw [ENNReal.tsum_mul_left, p.tsum_coe, mul_one]

theorem of_ratio_pow {p q : PMF α} {e : ℝ} {n : ℕ} (h0 : 0 ≤ e) (h1 : e ≤ 1)
    (h : ∀ x, ENNReal.ofReal ((1 - e) ^ n) * p x ≤ ENNReal.ofReal ((1 + e) ^ n) * q x) :
    Close (ENNReal.ofReal (2 * n * e)) p q := by
  have hp : 0 < (1 + e) ^ n := by positivity
  refine (of_ratio (ENNReal.ofReal (((1 - e) / (1 + e)) ^ n)) fun x => ?_).mono ?_
  · have hne : ENNReal.ofReal ((1 + e) ^ n) ≠ 0 := by simpa using hp
    rw [← ENNReal.mul_le_mul_iff_right hne ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul hp.le, div_pow, mul_div_cancel₀ _ hp.ne']
    exact h x
  · have hr : 0 ≤ (1 - e) / (1 + e) := div_nonneg (by linarith) (by linarith)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (pow_nonneg hr n)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : 1 - 2 * e ≤ (1 - e) / (1 + e) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have h3 := one_add_mul_le_pow (a := (1 - e) / (1 + e) - 1) (by linarith) n
    rw [add_sub_cancel] at h3
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith

end Close

namespace Privacy

variable {α β γ : Type*}

/-! ### Reordering binds -/

theorem bind_map_comm (p : PMF α) (q : PMF β) (f : α → β → γ) :
    (p.bind fun a => q.map (f a)) = q.bind fun b => p.map fun a => f a b :=
  PMF.bind_comm p q fun a b => PMF.pure (f a b)

section Pi
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem piPMF_reindex {α : κ → Type*} (e : ι ≃ κ) (P : ∀ i, PMF (α i)) :
    (piPMF fun i => P (e i)).map (Equiv.piCongrLeft α e) = piPMF P := by
  ext y
  rw [map_equiv_apply, piPMF_apply, piPMF_apply, ← e.prod_comp]
  simp

theorem piPMF_option {α : Option ι → Type*} (P : ∀ i, PMF (α i)) :
    piPMF P = (P none).bind fun a => (piPMF fun i => P (some i)).map fun x =>
      Equiv.piOptionEquivProd.symm (a, x) := by
  rw [← map_bind_map (P none) (fun _ => piPMF fun i => P (some i)) Prod.mk
    (Equiv.piOptionEquivProd (β := α)).symm]
  ext y
  rw [map_equiv_apply, Equiv.symm_symm]
  exact (Fintype.prod_option _).trans (bind_map_pair_apply (P none)
    (fun _ => piPMF fun i => P (some i)) (y none) fun i => y (some i)).symm

theorem piPMF_sum {α : ι ⊕ κ → Type*} (P : ∀ i, PMF (α i)) :
    piPMF P = (piPMF fun i => P (.inl i)).bind fun a => (piPMF fun j => P (.inr j)).map fun b =>
      (Equiv.sumPiEquivProdPi α).symm (a, b) := by
  rw [← map_bind_map _ (fun _ => piPMF fun j => P (.inr j)) Prod.mk
    (Equiv.sumPiEquivProdPi α).symm]
  ext y
  rw [map_equiv_apply, Equiv.symm_symm]
  exact (Fintype.prod_sum_type _).trans (bind_map_pair_apply (piPMF fun i => P (.inl i))
    (fun _ => piPMF fun j => P (.inr j)) (fun i => y (.inl i)) fun j => y (.inr j)).symm

end Pi

end Privacy

open Privacy in
/-- Errors add over independent coordinates. -/
theorem Close.piPMF {ι : Type} [Fintype ι] {α : ι → Type*} {ε : ι → ℝ≥0∞}
    {P Q : ∀ i, PMF (α i)} (h : ∀ i, Close (ε i) (P i) (Q i)) :
    Close (∑ i, ε i) (piPMF P) (piPMF Q) := by
  revert α ε
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ {α : ι → Type _} {ε : ι → ℝ≥0∞}
    {P Q : ∀ i, PMF (α i)}, (∀ i, Close (ε i) (P i) (Q i)) →
      Close (∑ i, ε i) (Privacy.piPMF P) (Privacy.piPMF Q)) ?_ ?_ ?_ ι
  · intro ι κ _ e ih α ε P Q h
    let _ : Fintype ι := Fintype.ofEquiv κ e.symm
    rw [← piPMF_reindex e P, ← piPMF_reindex e Q, ← e.sum_comp]
    exact (ih fun i => h (e i)).map _
  · intro α ε P Q _
    exact Close.of_eq (by ext; simp)
  · intro ι _ ih α ε P Q h
    rw [piPMF_option P, piPMF_option Q, Fintype.sum_option]
    exact (h none).bind fun a => (ih fun i => h (some i)).map _

end Sylvanite
