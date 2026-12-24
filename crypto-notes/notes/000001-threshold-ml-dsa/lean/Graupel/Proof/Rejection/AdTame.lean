import Graupel.Proof.Rejection.AdDefs
import Graupel.Proof.Rejection.BlockIdealA
import Graupel.Proof.Rejection.LpMarg
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace TameP

noncomputable def l1 (y : ι → ℝ) : ℝ := ∑ i, |y i|

lemma l1_nonneg (y : ι → ℝ) : 0 ≤ l1 y := sum_nonneg fun _ _ => abs_nonneg _

lemma l1_sub_le (y u : ι → ℝ) : l1 (y - u) ≤ l1 y + l1 u := by
  unfold l1; rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by simp only [Pi.sub_apply]; exact abs_sub _ _

lemma l1_add_le (y u : ι → ℝ) : l1 (y + u) ≤ l1 y + l1 u := by
  unfold l1; rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by simp only [Pi.add_apply]; exact abs_add_le _ _

lemma l1_smul (c : ℝ) (y : ι → ℝ) : l1 (c • y) = |c| * l1 y := by
  simp [l1, abs_mul, mul_sum]

lemma l1_merge_le (T : Finset ι) (y z : ι → ℝ) : l1 (merge T y z) ≤ l1 y + l1 z := by
  unfold l1; rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold merge; split <;> linarith [abs_nonneg (y i), abs_nonneg (z i)]

lemma measurable_merge_left (T : Finset ι) (y : ι → ℝ) : Measurable (merge T y) := by
  refine Measurable.of_eval fun a => ?_
  by_cases h : a ∈ T
  · simp only [merge, h, if_true]; exact measurable_pi_apply a
  · simp only [merge, h, if_false]; exact measurable_const

lemma measurable_merge2 (T : Finset ι) :
    Measurable fun q : (ι → ℝ) × (ι → ℝ) => merge T q.1 q.2 := by
  refine Measurable.of_eval fun a => ?_
  by_cases h : a ∈ T
  · simp only [merge, h, if_true]; exact (measurable_pi_apply a).comp measurable_snd
  · simp only [merge, h, if_false]; exact (measurable_pi_apply a).comp measurable_fst

lemma exp_abs_le (K t : ℝ) : Real.exp (K * |t|) ≤ Real.exp (K * t) + Real.exp (-K * t) := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-K * t)]
  · rw [abs_of_nonpos h]
    have : K * -t = -K * t := by ring
    rw [this]; linarith [Real.exp_pos (K * t)]

lemma integrable_expl1 (K : ℝ) : Integrable (fun z : ι → ℝ => Real.exp (K * l1 z)) (gaussian ι) := by
  have e : (fun z : ι → ℝ => Real.exp (K * l1 z)) = fun z => ∏ i, Real.exp (K * |z i|) := by
    funext z; unfold l1; rw [mul_sum, Real.exp_sum]
  rw [e]
  unfold gaussian
  refine Integrable.fintype_prod (f := fun _ t => Real.exp (K * |t|)) fun _ => ?_
  refine Integrable.mono' ((integrable_exp_mul_gaussianReal K).add
    (integrable_exp_mul_gaussianReal (-K)))
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_abs_le K t

lemma measurable_int {f : (ι → ℝ) → (ι → ℝ) → ℝ}
    (hf : Measurable fun q : (ι → ℝ) × (ι → ℝ) => f q.1 q.2) :
    Measurable fun x => ∫ z, f x z ∂(gaussian ι) :=
  (hf.stronglyMeasurable.integral_prod_right' (ν := gaussian ι)).measurable

end TameP

open Mldsa.LawG.Ad.TameP

namespace Tame

lemma mk {G : (ι → ℝ) → ℝ} (hm : Measurable G) (C K : ℝ) (h : ∀ y, |G y| ≤ C * Real.exp (K * l1 y)) :
    Tame G := ⟨hm, C, K, h⟩

lemma meas {G : (ι → ℝ) → ℝ} (h : Tame G) : Measurable G := h.1

lemma bound {G : (ι → ℝ) → ℝ} (h : Tame G) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ y, |G y| ≤ C * Real.exp (K * l1 y) := by
  obtain ⟨-, C, K, hb⟩ := h
  have hC : 0 ≤ C := by
    by_contra hc; push Not at hc
    have h1 := hb 0
    have h2 : C * Real.exp (K * ∑ i, |(0 : ι → ℝ) i|) < 0 := mul_neg_of_neg_of_pos hc (Real.exp_pos _)
    linarith [abs_nonneg (G 0)]
  refine ⟨C, |K|, hC, abs_nonneg _, fun y => (hb y).trans ?_⟩
  have : K * ∑ i, |y i| ≤ |K| * l1 y := mul_le_mul_of_nonneg_right (le_abs_self K) (l1_nonneg y)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) hC

lemma const (c : ℝ) : Tame fun _ : ι → ℝ => c :=
  mk measurable_const |c| 0 fun y => by simp

lemma add {G H : (ι → ℝ) → ℝ} (hG : Tame G) (hH : Tame H) : Tame fun y => G y + H y := by
  obtain ⟨C1, K1, hC1, hK1, b1⟩ := hG.bound
  obtain ⟨C2, K2, hC2, hK2, b2⟩ := hH.bound
  refine mk (hG.meas.add hH.meas) (C1 + C2) (max K1 K2) fun y => ?_
  have e1 : Real.exp (K1 * l1 y) ≤ Real.exp (max K1 K2 * l1 y) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (l1_nonneg y))
  have e2 : Real.exp (K2 * l1 y) ≤ Real.exp (max K1 K2 * l1 y) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (l1_nonneg y))
  calc |G y + H y| ≤ |G y| + |H y| := abs_add_le _ _
    _ ≤ C1 * Real.exp (K1 * l1 y) + C2 * Real.exp (K2 * l1 y) := add_le_add (b1 y) (b2 y)
    _ ≤ C1 * Real.exp (max K1 K2 * l1 y) + C2 * Real.exp (max K1 K2 * l1 y) := by gcongr
    _ = (C1 + C2) * Real.exp (max K1 K2 * l1 y) := by ring

lemma neg {G : (ι → ℝ) → ℝ} (hG : Tame G) : Tame fun y => -G y := by
  obtain ⟨C, K, -, -, b⟩ := hG.bound
  exact mk hG.meas.neg C K fun y => by rw [abs_neg]; exact b y

lemma sub {G H : (ι → ℝ) → ℝ} (hG : Tame G) (hH : Tame H) : Tame fun y => G y - H y := by
  simpa [sub_eq_add_neg] using hG.add hH.neg

lemma mul {G H : (ι → ℝ) → ℝ} (hG : Tame G) (hH : Tame H) : Tame fun y => G y * H y := by
  obtain ⟨C1, K1, hC1, hK1, b1⟩ := hG.bound
  obtain ⟨C2, K2, hC2, hK2, b2⟩ := hH.bound
  refine mk (hG.meas.mul hH.meas) (C1 * C2) (K1 + K2) fun y => ?_
  rw [abs_mul]
  calc |G y| * |H y| ≤ (C1 * Real.exp (K1 * l1 y)) * (C2 * Real.exp (K2 * l1 y)) :=
        mul_le_mul (b1 y) (b2 y) (abs_nonneg _) (by positivity)
    _ = C1 * C2 * Real.exp ((K1 + K2) * l1 y) := by rw [add_mul, Real.exp_add]; ring

lemma const_mul {G : (ι → ℝ) → ℝ} (c : ℝ) (hG : Tame G) : Tame fun y => c * G y :=
  (const c).mul hG

lemma mul_const {G : (ι → ℝ) → ℝ} (c : ℝ) (hG : Tame G) : Tame fun y => G y * c :=
  hG.mul (const c)

lemma div_const {G : (ι → ℝ) → ℝ} (c : ℝ) (hG : Tame G) : Tame fun y => G y / c := by
  simpa [div_eq_mul_inv] using hG.mul_const c⁻¹

lemma pow {G : (ι → ℝ) → ℝ} (hG : Tame G) (n : ℕ) : Tame fun y => G y ^ n := by
  induction n with
  | zero => simpa using const (ι := ι) 1
  | succ n ih => simpa [pow_succ] using ih.mul hG

lemma sum {κ : Type} (s : Finset κ) {G : κ → (ι → ℝ) → ℝ} (hG : ∀ k ∈ s, Tame (G k)) :
    Tame fun y => ∑ k ∈ s, G k y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (ι := ι) 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hG a (mem_insert_self a s)).add (ih fun k hk => hG k (mem_insert_of_mem hk))

lemma prod {κ : Type} (s : Finset κ) {G : κ → (ι → ℝ) → ℝ} (hG : ∀ k ∈ s, Tame (G k)) :
    Tame fun y => ∏ k ∈ s, G k y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (ι := ι) 1
  | insert a s ha ih =>
    simp only [prod_insert ha]
    exact (hG a (mem_insert_self a s)).mul (ih fun k hk => hG k (mem_insert_of_mem hk))

lemma absT {G : (ι → ℝ) → ℝ} (hG : Tame G) : Tame fun y => |G y| := by
  obtain ⟨C, K, -, -, b⟩ := hG.bound
  exact mk hG.meas.abs C K fun y => by rw [abs_abs]; exact b y

lemma maxT {G H : (ι → ℝ) → ℝ} (hG : Tame G) (hH : Tame H) : Tame fun y => max (G y) (H y) := by
  obtain ⟨C, K, -, -, b⟩ := (hG.absT.add hH.absT).bound
  refine mk (hG.meas.max hH.meas) C K fun y => ?_
  have h1 : |max (G y) (H y)| ≤ |G y| + |H y| := by
    rcases le_total (G y) (H y) with h | h
    · rw [max_eq_right h]; linarith [abs_nonneg (G y)]
    · rw [max_eq_left h]; linarith [abs_nonneg (H y)]
  have h2 := b y
  beta_reduce at h2
  rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at h2
  exact h1.trans h2

lemma comp_sub {G : (ι → ℝ) → ℝ} (hG : Tame G) (u : ι → ℝ) : Tame fun y => G (y - u) := by
  obtain ⟨C, K, hC, hK, b⟩ := hG.bound
  refine mk (hG.meas.comp (measurable_id.sub_const u)) (C * Real.exp (K * l1 u)) K fun y => ?_
  refine (b (y - u)).trans ?_
  have : K * l1 (y - u) ≤ K * l1 u + K * l1 y := by
    have := l1_sub_le y u; nlinarith
  calc C * Real.exp (K * l1 (y - u)) ≤ C * Real.exp (K * l1 u + K * l1 y) := by gcongr
    _ = C * Real.exp (K * l1 u) * Real.exp (K * l1 y) := by rw [Real.exp_add]; ring

lemma merge_left {G : (ι → ℝ) → ℝ} (hG : Tame G) (T : Finset ι) (y : ι → ℝ) :
    Tame fun z => G (merge T y z) := by
  obtain ⟨C, K, hC, hK, b⟩ := hG.bound
  refine mk (hG.meas.comp (measurable_merge_left T y)) (C * Real.exp (K * l1 y)) K fun z => ?_
  refine (b _).trans ?_
  have : K * l1 (merge T y z) ≤ K * l1 y + K * l1 z := by
    have := l1_merge_le T y z; nlinarith
  calc C * Real.exp (K * l1 (merge T y z)) ≤ C * Real.exp (K * l1 y + K * l1 z) := by gcongr
    _ = C * Real.exp (K * l1 y) * Real.exp (K * l1 z) := by rw [Real.exp_add]; ring

lemma integrable {G : (ι → ℝ) → ℝ} (hG : Tame G) : Integrable G (gaussian ι) := by
  obtain ⟨C, K, hC, hK, b⟩ := hG.bound
  exact Integrable.mono' ((integrable_expl1 K).const_mul C) hG.meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact b y)

lemma integrable_merge {G : (ι → ℝ) → ℝ} (hG : Tame G) (T : Finset ι) (y : ι → ℝ) :
    Integrable (fun z => G (merge T y z)) (gaussian ι) := (hG.merge_left T y).integrable

lemma memLp_two {G : (ι → ℝ) → ℝ} (hG : Tame G) : MemLp G 2 (gaussian ι) :=
  (memLp_two_iff_integrable_sq hG.meas.aestronglyMeasurable).2 (hG.pow 2).integrable

lemma meas_merge2 {G : (ι → ℝ) → ℝ} (hG : Tame G) (T : Finset ι) :
    Measurable fun q : (ι → ℝ) × (ι → ℝ) => G (merge T q.1 q.2) :=
  hG.meas.comp (measurable_merge2 T)

lemma mgT {G : (ι → ℝ) → ℝ} (hG : Tame G) (T : Finset ι) : Tame (LawG.mg T G) := by
  obtain ⟨C, K, hC, hK, b⟩ := hG.bound
  have hm : Measurable (LawG.mg T G) := measurable_int (f := fun y z => G (merge T y z)) (hG.meas_merge2 T)
  refine mk hm (C * ∫ z, Real.exp (K * l1 z) ∂(gaussian ι)) K fun y => ?_
  unfold LawG.mg
  rw [← Real.norm_eq_abs]
  have hi := (integrable_expl1 (ι := ι) K).const_mul (C * Real.exp (K * l1 y))
  refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun z => ?_)).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs]
    refine (b _).trans ?_
    have : K * l1 (merge T y z) ≤ K * l1 y + K * l1 z := by
      have := l1_merge_le T y z; nlinarith
    calc C * Real.exp (K * l1 (merge T y z)) ≤ C * Real.exp (K * l1 y + K * l1 z) := by gcongr
      _ = C * Real.exp (K * l1 y) * Real.exp (K * l1 z) := by rw [Real.exp_add]; ring
  · rw [integral_const_mul]; ring

end Tame

lemma tame_wl (u : ι → ℝ) : Tame (wl u) := by
  refine Tame.mk (measurable_wl_fn u) 1 (l1 u) fun y => ?_
  rw [abs_of_pos (wl_pos_fn u y), one_mul]
  unfold wl
  refine Real.exp_le_exp.2 ?_
  have h1 : |y ⬝ᵥ u| ≤ l1 u * l1 y := by
    unfold dotProduct l1
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun i => |u i|) (fun _ _ => abs_nonneg _)
      (mem_univ i)) (abs_nonneg _)
  have h2 : 0 ≤ normSq u := sum_nonneg fun _ _ => sq_nonneg _
  have := neg_abs_le (y ⬝ᵥ u)
  linarith

lemma tame_lr (u : ι → ℝ) : Tame (lr u) := by
  have e : lr u = wl (-u) := by
    funext y
    unfold lr wl
    congr 1
    have h1 : y ⬝ᵥ (-u) = -(u ⬝ᵥ y) := by rw [dotProduct_neg, dotProduct_comm]
    have h2 : normSq (-u) = normSq u := by simp [normSq]
    have h3 : u ⬝ᵥ u = normSq u := by simp [normSq, dotProduct, pow_two]
    rw [h1, h2, h3]; ring
  rw [e]; exact tame_wl _

variable {J : Type} [Fintype J] [DecidableEq J] {V : Type} {Y : Layout ι J}

lemma tame_psi1 (Smax : ℝ) (u : ι → ℝ) : Tame (psi1 Smax u) :=
  ((tame_wl u).sub (Tame.const _)).maxT (Tame.const 0)

lemma tame_ut1 (ρ Smax gb : ℝ) (A : Acts Y V) (j : J) (a : V) : Tame (ut1 ρ Smax gb A j a) :=
  ((Tame.const 1).sub ((tame_wl _).const_mul _)).add ((tame_psi1 Smax _).const_mul gb)

lemma tame_W1 (ρ Smax gb : ℝ) (A : Acts Y V) (j : J) (a : V) : Tame (W1 ρ Smax gb A j a) :=
  (tame_ut1 ρ Smax gb A j a).div_const _

lemma tame_WD (ρ Smax gb : ℝ) (A : Acts Y V) (d : Dst J V) : Tame (WD ρ Smax gb A d) := by
  unfold WD
  refine Tame.prod univ fun j _ => ?_
  match d j with
  | none => exact Tame.const 1
  | some (a, false) => exact tame_W1 ρ Smax gb A j a
  | some (a, true) => exact Tame.const 1

lemma tame_TP (ρ Smax gb : ℝ) (A : Acts Y V) (d : Dst J V) {G : (ι → ℝ) → ℝ} (hG : Tame G) :
    Tame (TP ρ Smax gb A d G) :=
  ((tame_WD ρ Smax gb A d).mul (hG.comp_sub _)).mgT _

lemma tame_TQ (d : Dst J V) {G : (ι → ℝ) → ℝ} (hG : Tame G) : Tame (TQ Y d G) := hG.mgT _

lemma tame_PP (ρ Smax gb : ℝ) (A : Acts Y V) (d : Dst J V) {G : (ι → ℝ) → ℝ} (hG : Tame G) :
    Tame fun y => PP ρ Smax gb A G (d, y) :=
  (tame_TP ρ Smax gb A d hG).mgT (Unt Y d)

lemma tame_QQ (d : Dst J V) {G : (ι → ℝ) → ℝ} (hG : Tame G) :
    Tame fun y => QQ Y G ((d, y) : St ι J V) :=
  (tame_TQ (Y := Y) d hG).mgT (Unt Y d)

lemma tame_NQ (q : ℕ) (d : Dst J V) {G : (ι → ℝ) → ℝ} (hG : Tame G) :
    Tame fun y => NQ Y q G ((d, y) : St ι J V) :=
  ((tame_TQ (Y := Y) d hG).pow (2 * q)).mgT (Unt Y d)

lemma tame_ell (ρ : ℝ) (A : Acts Y V) (d : Dst J V) : Tame fun y => ell ρ A ((d, y) : St ι J V) := by
  have e : (fun y => ell ρ A ((d, y) : St ι J V)) = lr (uD ρ A d) := by
    funext y; unfold ell lr
    congr 1
    have h3 : uD ρ A d ⬝ᵥ uD ρ A d = normSq (uD ρ A d) := by simp [normSq, dotProduct, pow_two]
    rw [dotProduct_comm, h3]
  rw [e]; exact tame_lr _

namespace MgP

lemma merge_univ (y z : ι → ℝ) : merge univ y z = z := by funext a; simp [merge]
lemma merge_empty (y z : ι → ℝ) : merge ∅ y z = y := by funext a; simp [merge]

lemma mg_univ (G : (ι → ℝ) → ℝ) (y : ι → ℝ) : LawG.mg univ G y = ∫ z, G z ∂(gaussian ι) := by
  simp [LawG.mg, merge_univ]

lemma mg_empty (G : (ι → ℝ) → ℝ) : LawG.mg ∅ G = G := by
  funext y; simp [LawG.mg, merge_empty]

lemma merge_merge (S T : Finset ι) (y z z' : ι → ℝ) :
    merge T (merge S y z) z' = merge (S ∪ T) y (merge T z z') := by
  funext a; unfold merge
  by_cases hT : a ∈ T
  · simp [hT]
  · by_cases hS : a ∈ S <;> simp [hS, hT]

lemma mg_mg (S T : Finset ι) {G : (ι → ℝ) → ℝ} (hG : Tame G) :
    LawG.mg S (LawG.mg T G) = LawG.mg (S ∪ T) G := by
  funext y
  unfold LawG.mg
  simp only [merge_merge]
  have hmp := measurePreserving_merge (ι := ι) T
  have hint : Integrable (fun q : (ι → ℝ) × (ι → ℝ) => G (merge (S ∪ T) y (merge T q.1 q.2)))
      ((gaussian ι).prod (gaussian ι)) :=
    hmp.integrable_comp_of_integrable (g := fun w => G (merge (S ∪ T) y w)) (hG.integrable_merge _ y)
  rw [← integral_prod _ hint]
  have := MeasureTheory.integral_map (μ := (gaussian ι).prod (gaussian ι)) hmp.measurable.aemeasurable
    (f := fun w => G (merge (S ∪ T) y w)) (hG.meas.comp (measurable_merge_left _ y)).aestronglyMeasurable
  rw [hmp.map_eq] at this
  exact this.symm

lemma mg_of_dep {T : Finset ι} {f : (ι → ℝ) → ℝ} (hf : Reads T f) (y : ι → ℝ) :
    LawG.mg T f y = ∫ z, f z ∂(gaussian ι) := by
  unfold LawG.mg
  congr 1; funext z
  exact hf _ _ fun a ha => by simp [merge, ha]

lemma mg_mul_left {T : Finset ι} {f : (ι → ℝ) → ℝ} (hf : Reads Tᶜ f) (G : (ι → ℝ) → ℝ) (y : ι → ℝ) :
    LawG.mg T (fun z => f z * G z) y = f y * LawG.mg T G y := by
  unfold LawG.mg
  have : ∀ z, f (merge T y z) = f y := fun z =>
    hf _ _ fun a ha => by simp only [mem_compl] at ha; simp [merge, ha]
  simp only [this]
  exact integral_const_mul _ _

lemma mg_add {T : Finset ι} {f g : (ι → ℝ) → ℝ} (hf : Tame f) (hg : Tame g) (y : ι → ℝ) :
    LawG.mg T (fun z => f z + g z) y = LawG.mg T f y + LawG.mg T g y := by
  unfold LawG.mg
  exact integral_add (hf.integrable_merge T y) (hg.integrable_merge T y)

lemma mg_sub {T : Finset ι} {f g : (ι → ℝ) → ℝ} (hf : Tame f) (hg : Tame g) (y : ι → ℝ) :
    LawG.mg T (fun z => f z - g z) y = LawG.mg T f y - LawG.mg T g y := by
  unfold LawG.mg
  exact integral_sub (hf.integrable_merge T y) (hg.integrable_merge T y)

lemma mg_const_mul (T : Finset ι) (c : ℝ) (f : (ι → ℝ) → ℝ) (y : ι → ℝ) :
    LawG.mg T (fun z => c * f z) y = c * LawG.mg T f y := by
  unfold LawG.mg; exact integral_const_mul _ _

lemma mg_const (T : Finset ι) (c : ℝ) (y : ι → ℝ) : LawG.mg T (fun _ => c) y = c := by
  simp [LawG.mg]

lemma mg_sum {T : Finset ι} {κ : Type} (s : Finset κ) {f : κ → (ι → ℝ) → ℝ}
    (hf : ∀ k ∈ s, Tame (f k)) (y : ι → ℝ) :
    LawG.mg T (fun z => ∑ k ∈ s, f k z) y = ∑ k ∈ s, LawG.mg T (f k) y := by
  unfold LawG.mg
  exact integral_finsetSum s fun k hk => (hf k hk).integrable_merge T y

lemma mg_nonneg (T : Finset ι) {f : (ι → ℝ) → ℝ} (hf : ∀ z, 0 ≤ f z) (y : ι → ℝ) :
    0 ≤ LawG.mg T f y := integral_nonneg fun _ => hf _

lemma mg_mono {T : Finset ι} {f g : (ι → ℝ) → ℝ} (hf : Tame f) (hg : Tame g) (h : ∀ z, f z ≤ g z)
    (y : ι → ℝ) : LawG.mg T f y ≤ LawG.mg T g y :=
  integral_mono (hf.integrable_merge T y) (hg.integrable_merge T y) fun z => h _

end MgP

end Mldsa.LawG.Ad
