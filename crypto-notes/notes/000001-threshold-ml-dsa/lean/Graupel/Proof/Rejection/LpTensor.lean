import Graupel.Proof.Rejection.LpBase
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Nat

namespace Mldsa.LawG

lemma AllMom.comp_mp {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {f : β → ℝ} (hf : AllMom ν f) {Φ : α → β} (hΦ : MeasurePreserving Φ μ ν) :
    AllMom μ fun x => f (Φ x) :=
  fun p hp => (hf p hp).comp_measurePreserving hΦ

lemma AllMom.prod {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {κ : Type*}
    (s : Finset κ) {F : κ → α → ℝ} (hF : ∀ i ∈ s, AllMom μ (F i)) :
    AllMom μ fun x => ∏ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AllMom.const (μ := μ) 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hF i (mem_insert_self _ _)).mul (ih fun j hj => hF j (mem_insert_of_mem hj))

lemma allMom_coord {ι : Type} [Fintype ι] (i : ι) {f : ℝ → ℝ} (hf : AllMom gaussian₁ f) :
    AllMom (gaussian ι) fun x => f (x i) :=
  hf.comp_mp (measurePreserving_eval (fun _ : ι => gaussian₁) i)

lemma allMom_prod {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ} (hf : ∀ i, AllMom gaussian₁ (f i)) :
    AllMom (gaussian ι) fun x => ∏ i, f i (x i) :=
  AllMom.prod _ fun i _ => allMom_coord i (hf i)

lemma measurable_prod_coord {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable fun x : ι → ℝ => ∏ i, f i (x i) :=
  Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)

lemma allMom_Hm {ι : Type} [Fintype ι] (m : ι → ℕ) : AllMom (gaussian ι) (Hm m) :=
  allMom_prod fun i => allMom_h (m i)

namespace LpTensor

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

lemma nrm_rpow {μ : Measure α} {p : ℝ} (hp : 0 < p) (g : α → ℝ) :
    nrm μ p g ^ p = ∫ x, |g x| ^ p ∂μ := by
  unfold nrm
  rw [← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hp.ne', Real.rpow_one]

lemma nrm_sq {μ : Measure α} {p : ℝ} (hp : 0 < p) (g : α → ℝ) :
    nrm μ p g ^ 2 = (∫ x, |g x| ^ p ∂μ) ^ (1 / (p / 2)) := by
  unfold nrm
  rw [← Real.rpow_natCast,
    ← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
  congr 1
  field_simp
  norm_num

lemma nrm_half_sq {μ : Measure α} {p : ℝ} (hp : 0 < p) (g : α → ℝ) :
    nrm μ (p / 2) (fun x => g x ^ 2) = nrm μ p g ^ 2 := by
  rw [nrm_sq hp]
  unfold nrm
  congr 2
  funext x
  rw [abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  congr 1
  push_cast
  ring

lemma integrable_abs_rpow {μ : Measure α} {p : ℝ} (hp : 0 < p) {g : α → ℝ} (hg : AllMom μ g) :
    Integrable (fun x => |g x| ^ p) μ := by
  have := (hg.memLp p).integrable_norm_rpow (by simpa using hp) ENNReal.ofReal_ne_top
  simpa [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using this

lemma nrm_comp {μ : Measure α} {ν : Measure β} (Φ : α ≃ᵐ β) (hΦ : MeasurePreserving Φ μ ν) (p : ℝ)
    (g : β → ℝ) : nrm μ p (fun x => g (Φ x)) = nrm ν p g := by
  unfold nrm
  rw [hΦ.integral_comp' (fun y => |g y| ^ p)]

lemma oneVar_fin {p : ℝ} {M : ℕ} {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} (h1 : OneVar p M ψ κ)
    (a : Fin (M + 1) → ℝ) :
    nrm gaussian₁ p (fun y => ∑ k, a k * ψ k y) ^ 2 ≤ ∑ k : Fin (M + 1), κ k ^ 2 * a k ^ 2 := by
  have := h1 fun m => if hm : m < M + 1 then a ⟨m, hm⟩ else 0
  simp only [Finset.sum_range, Fin.is_lt, dite_true, Fin.eta] at this
  exact this

lemma step (ν : Measure β) [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 ≤ p) {M : ℕ}
    {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} (hψ : ∀ m, AllMom gaussian₁ (ψ m)) (h1 : OneVar p M ψ κ)
    (g : Fin (M + 1) → β → ℝ) (hg : ∀ k, AllMom ν (g k)) :
    nrm (gaussian₁.prod ν) p (fun z => ∑ k, g k z.2 * ψ k z.1) ^ 2 ≤
      ∑ k : Fin (M + 1), κ k ^ 2 * nrm ν p (g k) ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hF : AllMom (gaussian₁.prod ν) (fun z => ∑ k, g k z.2 * ψ k z.1) :=
    AllMom.sum _ fun k _ =>
      ((hg k).comp_mp measurePreserving_snd).mul ((hψ k).comp_mp measurePreserving_fst)
  set G : β → ℝ := fun y => ∑ k : Fin (M + 1), κ k ^ 2 * g k y ^ 2 with hG
  have hGm : AllMom ν G := AllMom.sum _ fun k _ => ((hg k).pow 2).const_mul _
  have hI := integrable_abs_rpow hp0 hF
  have key : ∫ z, |∑ k, g k z.2 * ψ k z.1| ^ p ∂(gaussian₁.prod ν) ≤ ∫ y, |G y| ^ (p / 2) ∂ν := by
    rw [integral_prod_symm _ hI]
    refine integral_mono hI.integral_prod_right (integrable_abs_rpow (by linarith) hGm) fun y => ?_
    have h2 := oneVar_fin h1 fun k => g k y
    show ∫ x, |∑ k, g k y * ψ k x| ^ p ∂gaussian₁ ≤ |G y| ^ (p / 2)
    rw [← nrm_rpow hp0]
    have h3 : nrm gaussian₁ p (fun x => ∑ k, g k y * ψ k x) ^ p
        = (nrm gaussian₁ p (fun x => ∑ k, g k y * ψ k x) ^ 2) ^ (p / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (nrm_nonneg _ _)]
      congr 1
      push_cast
      ring
    rw [h3]
    exact Real.rpow_le_rpow (sq_nonneg _) (h2.trans (le_abs_self _)) (by linarith)
  calc nrm (gaussian₁.prod ν) p (fun z => ∑ k, g k z.2 * ψ k z.1) ^ 2
      ≤ nrm ν (p / 2) G := by
        rw [nrm_sq hp0]
        exact Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) key
          (by positivity)
    _ ≤ ∑ k : Fin (M + 1), nrm ν (p / 2) (fun y => κ k ^ 2 * g k y ^ 2) :=
        nrm_sum_le (by linarith) _ fun k _ => (((hg k).pow 2).const_mul _).memLp _
    _ = _ := Finset.sum_congr rfl fun k _ => by
        rw [nrm_const_mul (by linarith) _ ((hg k).pow 2).aesm, nrm_half_sq hp0, abs_of_nonneg (sq_nonneg _)]

lemma fin_case {p : ℝ} (hp : 2 ≤ p) (M : ℕ) : ∀ (n : ℕ) (ψ : Fin n → ℕ → ℝ → ℝ) (κ : Fin n → ℕ → ℝ),
    (∀ i m, AllMom gaussian₁ (ψ i m)) → (∀ i, OneVar p M (ψ i) (κ i)) →
    ∀ a : (Fin n → Fin (M + 1)) → ℝ,
      nrm (gaussian (Fin n)) p (fun x => ∑ m, a m * ∏ i, ψ i (m i) (x i)) ^ 2 ≤
        ∑ m, a m ^ 2 * ∏ i, κ i (m i) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro ψ κ _ _ a
    simp only [univ_unique, univ_eq_empty, prod_empty, mul_one, sum_singleton]
    rw [nrm_const (by linarith), sq_abs]
  | succ n ih =>
    intro ψ κ hψ h1 a
    let g : Fin (M + 1) → (Fin n → ℝ) → ℝ := fun k x =>
      ∑ m : Fin n → Fin (M + 1), a (Fin.cons k m) * ∏ i, ψ i.succ (m i) (x i)
    have hg : ∀ k, AllMom (gaussian (Fin n)) (g k) := fun k =>
      AllMom.sum _ fun m _ => (allMom_prod fun i => hψ i.succ (m i)).const_mul _
    have hsum : ∀ F : (Fin (n + 1) → Fin (M + 1)) → ℝ,
        ∑ m, F m = ∑ k : Fin (M + 1), ∑ m : Fin n → Fin (M + 1), F (Fin.cons k m) := by
      intro F
      rw [← Fintype.sum_prod_type', ← (Fin.consEquiv fun _ : Fin (n + 1) => Fin (M + 1)).sum_comp]
      rfl
    have hΦ := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussian₁) 0
    have hs := step (gaussian (Fin n)) hp (hψ 0) (h1 0) g hg
    have he := nrm_comp _ hΦ p (fun z => ∑ k, g k z.2 * ψ 0 k z.1)
    have hfun : (fun x : Fin (n + 1) → ℝ => ∑ m, a m * ∏ i, ψ i (m i) (x i)) = fun x =>
        ∑ k, g k ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0) x).2 *
          ψ 0 k ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0) x).1 := by
      funext x
      rw [hsum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [g, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Fin.prod_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove, Fin.tail]
      ring
    rw [hfun]
    refine (le_of_eq (congrArg (· ^ 2) he)).trans (hs.trans ?_)
    rw [hsum]
    refine Finset.sum_le_sum fun k _ => ?_
    have := ih (fun i => ψ i.succ) (fun i => κ i.succ) (fun i => hψ i.succ) (fun i => h1 i.succ)
      fun m => a (Fin.cons k m)
    refine (mul_le_mul_of_nonneg_left this (sq_nonneg _)).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

lemma box_case {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp : 2 ≤ p) (M : ℕ)
    (ψ : ι → ℕ → ℝ → ℝ) (κ : ι → ℕ → ℝ) (hψ : ∀ i m, AllMom gaussian₁ (ψ i m))
    (h1 : ∀ i, OneVar p M (ψ i) (κ i)) (a : (ι → Fin (M + 1)) → ℝ) :
    nrm (gaussian ι) p (fun x => ∑ m, a m * ∏ i, ψ i (m i) (x i)) ^ 2 ≤
      ∑ m, a m ^ 2 * ∏ i, κ i (m i) ^ 2 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let E : (Fin (Fintype.card ι) → Fin (M + 1)) ≃ (ι → Fin (M + 1)) := e.arrowCongr (Equiv.refl _)
  have hE : ∀ m i, E m (e i) = m i := fun m i => by simp [E]
  have hΦ := measurePreserving_piCongrLeft (fun _ : ι => gaussian₁) e
  have he := nrm_comp _ hΦ p (fun x : ι → ℝ => ∑ m, a m * ∏ i, ψ i (m i) (x i))
  have hf := fin_case hp M _ (fun i => ψ (e i)) (fun i => κ (e i)) (fun i => hψ _) (fun i => h1 _)
    fun m => a (E m)
  have h2 : ∑ m, a m ^ 2 * ∏ i, κ i (m i) ^ 2
      = ∑ m, a (E m) ^ 2 * ∏ i, κ (e i) (m i) ^ 2 := by
    rw [← E.sum_comp]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← e.prod_comp]
    simp only [hE]
  rw [h2]
  refine le_trans (le_of_eq ?_) hf
  congr 1
  refine he.symm.trans ?_
  congr 1
  funext x
  rw [← E.sum_comp]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← e.prod_comp]
  simp only [hE, MeasurableEquiv.piCongrLeft_apply_apply]

lemma sum_box {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} (T : Finset (ι → ℕ))
    (hT : ∀ m ∈ T, ∀ i, m i ≤ M) (F : (ι → ℕ) → ℝ) :
    ∑ m ∈ T, F m = ∑ m : ι → Fin (M + 1), if (fun i => (m i : ℕ)) ∈ T then F (fun i => m i) else 0 := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun m _ => fun i => (m i : ℕ)) (fun m hm => (mem_filter.1 hm).2) ?_ ?_
    fun _ _ => rfl
  · intro m _ m' _ hh
    funext i
    exact Fin.ext (congrFun hh i)
  · intro m hm
    exact ⟨fun i => ⟨m i, Nat.lt_succ_of_le (hT m hm i)⟩, by simpa using hm, rfl⟩

end LpTensor

theorem tensor : TensorSpec := by
  intro ι _ _ p hp M ψ κ hψ _ h1 T hT a
  have := LpTensor.box_case hp M ψ κ hψ h1
    fun m => if (fun i => (m i : ℕ)) ∈ T then a (fun i => m i) else 0
  rw [LpTensor.sum_box T hT]
  simp only [LpTensor.sum_box T hT]
  convert this using 5 with x m _ m _
  all_goals (try split_ifs) <;> simp

end Mldsa.LawG
