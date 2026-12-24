import Graupel.Proof.Rejection.AdIdealA
import Graupel.Proof.Rejection.AdLik
import Graupel.Proof.Rejection.BlockIdeal
import Graupel.Proof.Rejection.BlockIdealA
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset

namespace Mldsa.LawG.Ad.IdealP

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
variable {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

lemma mem_AccC {d : Dst J V} {i : ι} : i ∈ AccC Y d ↔ ∃ j, isAcc (d j) = true ∧ i ∈ Y.I j := by
  simp [AccC, mem_biUnion]

lemma mem_RejC {d : Dst J V} {i : ι} : i ∈ RejC Y d ↔ ∃ j, isRej (d j) = true ∧ i ∈ Y.I j := by
  simp [RejC, mem_biUnion]

lemma isAcc_iff {o : Option (V × Bool)} : isAcc o = true ↔ ∃ b, o = some (b, true) := by
  rcases o with _ | ⟨b, _ | _⟩ <;> simp [isAcc]

lemma not_AccC {d : Dst J V} {j : J} (hj : isAcc (d j) = false) {i : ι} (hi : i ∈ Y.I j) :
    i ∉ AccC Y d := by
  rw [mem_AccC]
  rintro ⟨j', hj', hi'⟩
  by_cases e : j' = j
  · subst e; rw [hj] at hj'; exact Bool.false_ne_true hj'
  · exact disjoint_left.1 (Y.disj j' j e) hi' hi

lemma not_RejC {d : Dst J V} {j : J} (hj : isRej (d j) = false) {i : ι} (hi : i ∈ Y.I j) :
    i ∉ RejC Y d := by
  rw [mem_RejC]
  rintro ⟨j', hj', hi'⟩
  by_cases e : j' = j
  · subst e; rw [hj] at hj'; exact Bool.false_ne_true hj'
  · exact disjoint_left.1 (Y.disj j' j e) hi' hi

lemma AccC_RejC_disj (d : Dst J V) : Disjoint (AccC Y d) (RejC Y d) := by
  rw [disjoint_left]
  intro i hi hr
  obtain ⟨j, hj, hij⟩ := mem_AccC.1 hi
  obtain ⟨b, hb⟩ := isAcc_iff.1 hj
  have : isRej (d j) = false := by rw [hb]; rfl
  exact not_RejC this hij hr

lemma Unt_union (d : Dst J V) : Unt Y d ∪ RejC Y d = (AccC Y d)ᶜ := by
  ext i
  simp only [Unt, mem_union, mem_compl]
  constructor
  · rintro (h | h)
    · exact fun h' => h (Or.inl h')
    · exact fun h' => disjoint_left.1 (AccC_RejC_disj d) h' h
  · intro h
    by_cases hr : i ∈ RejC Y d
    · exact Or.inr hr
    · exact Or.inl fun h' => h'.elim h hr

noncomputable def vA (A : Acts Y V) (d : Dst J V) : ι → ℝ :=
  ∑ j, match d j with
    | some (a, true) => A.v j a
    | _ => 0

lemma uD_eq (ρ : ℝ) (A : Acts Y V) (d : Dst J V) : uD ρ A d = (ρ ^ 2)⁻¹ • vA A d := by
  unfold uD vA
  rw [smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rcases d j with _ | ⟨a, _ | _⟩ <;> simp [Acts.vt]

lemma vA_off (A : Acts Y V) (d : Dst J V) {i : ι} (hi : i ∉ AccC Y d) : vA A d i = 0 := by
  unfold vA
  rw [Finset.sum_apply]
  refine sum_eq_zero fun j _ => ?_
  rcases h : d j with _ | ⟨a, _ | _⟩
  · simp
  · simp
  · simp only
    refine A.supp j a i fun hij => hi (mem_AccC.2 ⟨j, by rw [h]; rfl, hij⟩)

lemma vA_on (A : Acts Y V) (d : Dst J V) {j : J} {b : V} (hj : d j = some (b, true)) {i : ι}
    (hi : i ∈ Y.I j) : vA A d i = A.v j b i := by
  unfold vA
  rw [Finset.sum_apply, sum_eq_single j (fun j' _ hne => ?_) (by simp)]
  · rw [hj]
  · rcases h : d j' with _ | ⟨a, _ | _⟩
    · simp
    · simp
    · simp only
      exact A.supp j' a i fun h' => disjoint_left.1 (Y.disj j j' hne.symm) hi h'

lemma Sst_zero (α : ℝ) (x : ι → ℝ) : logRatio α 0 x = 0 := by simp [logRatio, normSq]

lemma Sst_sum (α : ℝ) (w : J → ι → ℝ) (hw : ∀ j i, i ∉ Y.I j → w j i = 0) (x : ι → ℝ) :
    logRatio α (∑ j, w j) x = ∑ j, logRatio α (w j) x := by
  have hsq : normSq (∑ j, w j) = ∑ j, normSq (w j) := by
    unfold normSq
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_apply, pow_two, sum_mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single j (fun j' _ hne => by
      by_cases hi : i ∈ Y.I j
      · rw [hw j' i (disjoint_left.1 (Y.disj j j' hne.symm) hi), mul_zero]
      · rw [hw j i hi, zero_mul]) (by simp), pow_two]
  simp only [logRatio, hsq, dotProduct_sum, sum_sub_distrib, ← sum_div, sum_neg_distrib]

lemma Sst_vA (ρ : ℝ) (A : Acts Y V) (d : Dst J V) (x : ι → ℝ) :
    logRatio (ρ ^ 2) (vA A d) x = ∑ j, match d j with
      | some (a, true) => A.S ρ j a x
      | _ => 0 := by
  unfold vA
  rw [Sst_sum (Y := Y) (ρ ^ 2) _ (fun j i hi => ?_) x]
  · refine sum_congr rfl fun j _ => ?_
    rcases d j with _ | ⟨a, _ | _⟩ <;> simp [Acts.S, Sst_zero]
  · rcases d j with _ | ⟨a, _ | _⟩
    · simp
    · simp
    · simp only; exact A.supp j a i hi

noncomputable def accF (ρ : ℝ) (A : Acts Y V) (y x : ι → ℝ) (j : J) (b : V) : ℝ :=
  Real.exp (A.S ρ j b x) * ∏ i ∈ Y.I j, k1 (1 - ρ ^ 2) ((A.v j b + x) i) (y i)

lemma accF_pos {ρ : ℝ} (hρ : ρ ^ 2 < 1) (A : Acts Y V) (y x : ι → ℝ) (j : J) (b : V) :
    0 < accF ρ A y x j b := by
  have hφ : 0 < 1 - ρ ^ 2 := by linarith
  unfold accF; exact mul_pos (Real.exp_pos _) (prod_pos fun i _ => k1_pos hφ _ _)

noncomputable def cf (ρ : ℝ) (A : Acts Y V) (Ψ : J → (ι → ℝ) → ℝ) (y x : ι → ℝ) (j : J) :
    Option (V × Bool) → ℝ
  | some (b, true) => accF ρ A y x j b
  | _ => smooth ρ (Ψ j) x

noncomputable def pf (Ψ : J → (ι → ℝ) → ℝ) (z : ι → ℝ) (j : J) : Option (V × Bool) → ℝ
  | some (_, true) => 1
  | _ => Ψ j z

noncomputable def af (ρ : ℝ) (A : Acts Y V) (y x : ι → ℝ) (j : J) : Option (V × Bool) → ℝ
  | some (b, true) => accF ρ A y x j b
  | _ => 1

lemma pf_merge (Ψ : J → (ι → ℝ) → ℝ) (hd : ∀ j, Reads (Y.I j) (Ψ j)) (d : Dst J V) (y z : ι → ℝ)
    (j : J) : pf Ψ (merge (AccC Y d)ᶜ y z) j (d j) = pf Ψ z j (d j) := by
  rcases h : d j with _ | ⟨b, _ | _⟩
  · simp only [pf]
    exact hd j _ _ fun i hi => by
      rw [LikP.merge_mem (mem_compl.2 (not_AccC (by rw [h]; rfl) hi))]
  · simp only [pf]
    exact hd j _ _ fun i hi => by
      rw [LikP.merge_mem (mem_compl.2 (not_AccC (by rw [h]; rfl) hi))]
  · rfl

lemma dep_pf (Ψ : J → (ι → ℝ) → ℝ) (hd : ∀ j, Reads (Y.I j) (Ψ j)) (d : Dst J V) (j : J) :
    Reads (Y.I j) fun z => pf Ψ z j (d j) := by
  intro z z' h
  rcases d j with _ | ⟨b, _ | _⟩
  · exact hd j z z' h
  · exact hd j z z' h
  · rfl

lemma tame_pf (Ψ : J → (ι → ℝ) → ℝ) (hΨ : ∀ j, Tame (Ψ j)) (d : Dst J V) (j : J) :
    Tame fun z => pf Ψ z j (d j) := by
  rcases d j with _ | ⟨b, _ | _⟩
  · exact hΨ j
  · exact hΨ j
  · exact tame_one

lemma dep_prod_pf (Ψ : J → (ι → ℝ) → ℝ) (hd : ∀ j, Reads (Y.I j) (Ψ j)) (d : Dst J V) :
    Reads (AccC Y d)ᶜ fun z => ∏ j, pf Ψ z j (d j) := by
  intro z z' h
  refine prod_congr rfl fun j _ => ?_
  rcases hj : d j with _ | ⟨b, _ | _⟩
  · simp only [pf]
    exact hd j z z' fun i hi => h i (mem_compl.2 (not_AccC (by rw [hj]; rfl) hi))
  · simp only [pf]
    exact hd j z z' fun i hi => h i (mem_compl.2 (not_AccC (by rw [hj]; rfl) hi))
  · rfl

lemma acc_part (ρ : ℝ) (A : Acts Y V) (d : Dst J V) (y x : ι → ℝ) :
    Real.exp (logRatio (ρ ^ 2) (vA A d) x) *
        ∏ a ∈ AccC Y d, k1 (1 - ρ ^ 2) ((vA A d + x) a) (y a) = ∏ j, af ρ A y x j (d j) := by
  rw [Sst_vA, Real.exp_sum, AccC, prod_biUnion (fun j _ j' _ hne => Y.disj j j' hne),
    prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rcases h : d j with _ | ⟨b, _ | _⟩
  · simp [isAcc, af]
  · simp [isAcc, af]
  · simp only [isAcc, if_true, af, accF]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    rw [Pi.add_apply, Pi.add_apply, vA_on A d h hi]

theorem core (S : Source Ξ ι) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (A : Acts Y V) (d : Dst J V)
    (Ψ : J → (ι → ℝ) → ℝ) (hΨ : ∀ j, Tame (Ψ j)) (hd : ∀ j, Reads (Y.I j) (Ψ j)) (y : ι → ℝ) :
    Integrable (fun z => (fun w => (∏ j, pf Ψ w j (d j)) * S.F ρ (w - uD ρ A d))
      (merge (AccC Y d)ᶜ y z)) (gaussian ι) ∧
    S.Ex (fun x => ∏ j, cf ρ A Ψ y x j (d j)) =
      mg (AccC Y d)ᶜ (fun w => (∏ j, pf Ψ w j (d j)) * S.F ρ (w - uD ρ A d)) y := by
  have hρ : ρ ^ 2 < 1 := by nlinarith
  have hφ : 0 < 1 - ρ ^ 2 := by linarith
  have mP : Measurable fun z => ∏ j, pf Ψ z j (d j) :=
    Finset.measurable_prod _ fun j _ => (tame_pf Ψ hΨ d j).1
  have HP : ∀ x : ι → ℝ, Integrable (fun g => ∏ j, pf Ψ (x + √(1 - ρ ^ 2) • g) j (d j)) (gaussian ι) ∧
      ∫ g, ∏ j, pf Ψ (x + √(1 - ρ ^ 2) • g) j (d j) ∂(gaussian ι) =
        ∏ j, cf ρ A Ψ y x j (d j) / af ρ A y x j (d j) := by
    intro x
    have H := indep_prod Y.disj (Ψ := fun j g => pf Ψ (x + √(1 - ρ ^ 2) • g) j (d j))
      (fun j => (tame_pf Ψ hΨ d j).1.comp (by fun_prop))
      (fun j => dep_shift (dep_pf Ψ hd d j) x _)
      (fun j => tame_shift (tame_pf Ψ hΨ d j) x _) univ
    refine ⟨H.1, H.2.trans (prod_congr rfl fun j _ => ?_)⟩
    rcases h : d j with _ | ⟨b, _ | _⟩
    · simp [pf, cf, af, smooth]
    · simp [pf, cf, af, smooth]
    · simp [pf, cf, af, (accF_pos hρ A y x j b).ne']
  have HI : ∀ x : ι → ℝ,
      Integrable (fun z => (∏ a ∈ (AccC Y d)ᶜ, k1 (1 - ρ ^ 2) (x a) (z a)) *
        ∏ j, pf Ψ z j (d j)) (gaussian ι) ∧
      ∫ z, (∏ a ∈ (AccC Y d)ᶜ, k1 (1 - ρ ^ 2) (x a) (z a)) * ∏ j, pf Ψ z j (d j) ∂(gaussian ι) =
        ∏ j, cf ρ A Ψ y x j (d j) / af ρ A y x j (d j) := fun x => by
    have := int_on hφ (AccC Y d)ᶜ x mP (dep_prod_pf Ψ hd d) (HP x).1
    exact ⟨this.1, this.2.trans (HP x).2⟩
  have pw : ∀ z, (∏ j, pf Ψ (merge (AccC Y d)ᶜ y z) j (d j)) *
      S.F ρ (merge (AccC Y d)ᶜ y z - uD ρ A d) =
      S.Ex fun x => (∏ j, af ρ A y x j (d j)) *
        ((∏ a ∈ (AccC Y d)ᶜ, k1 (1 - ρ ^ 2) (x a) (z a)) * ∏ j, pf Ψ z j (d j)) := fun z => by
    rw [prod_congr rfl fun j _ => pf_merge Ψ hd d y z j, uD_eq, F_tilt S h0 h1, ← Ex_mul]
    refine Ex_congr S fun x => ?_
    rw [← acc_part, ← prod_mul_prod_compl (AccC Y d)]
    have e1 : ∏ a ∈ AccC Y d, k1 (1 - ρ ^ 2) ((vA A d + x) a) (merge (AccC Y d)ᶜ y z a) =
        ∏ a ∈ AccC Y d, k1 (1 - ρ ^ 2) ((vA A d + x) a) (y a) :=
      prod_congr rfl fun a ha => by
        rw [LikP.merge_not_mem (fun h => (mem_compl.1 h) ha)]
    have e2 : ∏ a ∈ (AccC Y d)ᶜ, k1 (1 - ρ ^ 2) ((vA A d + x) a) (merge (AccC Y d)ᶜ y z a) =
        ∏ a ∈ (AccC Y d)ᶜ, k1 (1 - ρ ^ 2) (x a) (z a) :=
      prod_congr rfl fun a ha => by
        rw [LikP.merge_mem ha, Pi.add_apply, vA_off A d (mem_compl.1 ha), zero_add]
    rw [e1, e2]; ring
  have hint : ∀ x : ι → ℝ, Integrable (fun z => (∏ j, af ρ A y x j (d j)) *
      ((∏ a ∈ (AccC Y d)ᶜ, k1 (1 - ρ ^ 2) (x a) (z a)) * ∏ j, pf Ψ z j (d j))) (gaussian ι) :=
    fun x => (HI x).1.const_mul _
  refine ⟨(integrable_Ex S hint).congr (Filter.Eventually.of_forall fun z => (pw z).symm), ?_⟩
  unfold mg
  rw [integral_congr_ae (Filter.Eventually.of_forall pw), integral_Ex S hint]
  refine Ex_congr S fun x => ?_
  rw [integral_const_mul, (HI x).2, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rcases h : d j with _ | ⟨b, _ | _⟩
  · simp [af]
  · simp [af]
  · simp only [af, cf]
    rw [mul_div_cancel₀ _ (accF_pos hρ A y x j b).ne']

lemma wl_le (u y : ι → ℝ) : wl u y ≤ Real.exp ((∑ i, |u i|) * ∑ i, |y i|) := by
  unfold wl
  refine Real.exp_le_exp.2 ?_
  have h1 : -(y ⬝ᵥ u) ≤ ∑ i, |y i| * |u i| := by
    have := neg_abs_le (y ⬝ᵥ u)
    have h2 : |y ⬝ᵥ u| ≤ ∑ i, |y i * u i| := abs_sum_le_sum_abs _ _
    simp only [abs_mul] at h2
    linarith
  have h3 : ∑ i, |y i| * |u i| ≤ (∑ i, |u i|) * ∑ i, |y i| := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (single_le_sum (fun k _ => abs_nonneg (u k)) (mem_univ i))
      (abs_nonneg _)
  have h4 : 0 ≤ normSq u / 2 := by unfold normSq; positivity
  linarith

lemma psi1_nonneg (Smax : ℝ) (u y : ι → ℝ) : 0 ≤ psi1 Smax u y := le_max_right _ _

lemma psi1_le (Smax : ℝ) (u y : ι → ℝ) : psi1 Smax u y ≤ wl u y :=
  max_le (by linarith [Real.exp_pos Smax]) (wl_pos_fn u y).le

lemma measurable_psi1 (Smax : ℝ) (u : ι → ℝ) : Measurable (psi1 Smax u) :=
  ((measurable_wl_fn u).sub_const _).max measurable_const

lemma tame_W1 (ρ Smax gb : ℝ) (A : Acts Y V) (j : J) (b : V) : Tame (W1 ρ Smax gb A j b) := by
  set u := A.vt ρ j b
  set M := ∑ i, |u i|
  refine ⟨((measurable_const.sub ((measurable_wl_fn u).const_mul _)).add
    ((measurable_psi1 Smax u).const_mul _)).div_const _,
    (1 + |A.g j b| + |gb|) / |1 - A.g j b|, M, fun y => ?_⟩
  have hM : 0 ≤ M := sum_nonneg fun i _ => abs_nonneg _
  have hE : 1 ≤ Real.exp (M * ∑ i, |y i|) :=
    Real.one_le_exp (mul_nonneg hM (sum_nonneg fun i _ => abs_nonneg _))
  have hw := wl_le u y
  have hw0 := (wl_pos_fn u y).le
  have hp0 := psi1_nonneg Smax u y
  have hp1 := psi1_le Smax u y
  have hut : |ut1 ρ Smax gb A j b y| ≤ (1 + |A.g j b| + |gb|) * Real.exp (M * ∑ i, |y i|) := by
    unfold ut1
    calc |1 - A.g j b * wl u y + gb * psi1 Smax u y|
        ≤ 1 + |A.g j b| * wl u y + |gb| * psi1 Smax u y := by
          have := abs_add_le (1 - A.g j b * wl u y) (gb * psi1 Smax u y)
          have h2 := abs_sub (1 : ℝ) (A.g j b * wl u y)
          rw [abs_mul, abs_of_nonneg hw0] at h2
          rw [abs_mul (gb), abs_of_nonneg hp0] at this
          simp at h2; linarith
      _ ≤ 1 * Real.exp (M * ∑ i, |y i|) + |A.g j b| * Real.exp (M * ∑ i, |y i|) +
            |gb| * Real.exp (M * ∑ i, |y i|) := by
          gcongr
          · linarith
          · linarith
      _ = _ := by ring
  unfold W1
  rw [abs_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hut (abs_nonneg _)

lemma dep_vt (ρ : ℝ) (A : Acts Y V) (j : J) (b : V) {y y' : ι → ℝ}
    (h : ∀ i ∈ Y.I j, y i = y' i) : y ⬝ᵥ A.vt ρ j b = y' ⬝ᵥ A.vt ρ j b := by
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ Y.I j
  · rw [h i hi]
  · simp [Acts.vt, A.supp j b i hi]

lemma dep_W1 (ρ Smax gb : ℝ) (A : Acts Y V) (j : J) (b : V) : Reads (Y.I j) (W1 ρ Smax gb A j b) := by
  intro y y' h
  simp only [W1, ut1, psi1, wl, dep_vt ρ A j b h]

lemma sm_wl {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (A : Acts Y V) (j : J) (b : V) (x : ι → ℝ) :
    smooth ρ (wl (A.vt ρ j b)) x = Real.exp (A.S ρ j b x) := by
  have hα : 0 < ρ ^ 2 := by positivity
  have hρ : ρ ^ 2 < 1 := by nlinarith
  unfold smooth
  rw [integral_wl_shift, Real.sq_sqrt (by linarith), Acts.S, logRatio, Acts.vt]
  congr 1
  have : normSq ((ρ ^ 2)⁻¹ • A.v j b) = (ρ ^ 2)⁻¹ ^ 2 * normSq (A.v j b) := by
    simp only [normSq, mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [this, dotProduct_smul, smul_eq_mul]
  have := hα.ne'
  generalize ρ ^ 2 = α at *
  field_simp; ring

lemma int_wl_shift (u x : ι → ℝ) (s : ℝ) : Integrable (fun z => wl u (x + s • z)) (gaussian ι) :=
  integrable_wl_shift u x s

lemma int_psi1_shift (Smax : ℝ) (u x : ι → ℝ) (s : ℝ) :
    Integrable (fun z => psi1 Smax u (x + s • z)) (gaussian ι) :=
  (integrable_wl_shift u x s).mono' ((measurable_psi1 Smax u).comp (by fun_prop)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (psi1_nonneg _ _ _)]; exact psi1_le _ _ _)

end Mldsa.LawG.Ad.IdealP
