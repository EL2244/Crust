import MomentMatching.Proof.Steps
/-! # Pairwise masks -/

section
open scoped BigOperators ComplexConjugate
open Finset
namespace MomentMatching.Proof
variable {m : ℕ} [NeZero m]
noncomputable def ee (x : ZMod m) : ℂ := ((ZMod.toCircle x : Circle) : ℂ)

theorem ee_add (x y : ZMod m) : ee (x + y) = ee x * ee y := by
  simp [ee, AddChar.map_add_eq_mul]
theorem ee_zero : ee (0 : ZMod m) = 1 := by simp [ee]
theorem norm_ee (x : ZMod m) : ‖ee x‖ = 1 := by simp [ee, Circle.norm_coe]

theorem ee_neg (x : ZMod m) : ee (-x) = conj (ee x) := by
  simp only [ee, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem ee_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod m) : ee (∑ i ∈ s, f i) = ∏ i ∈ s, ee (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ee_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, ee_add, ih]

theorem sum_ee (k : ZMod m) : ∑ x : ZMod m, ee (k * x) = if k = 0 then (m : ℂ) else 0 := by
  split_ifs with hk
  · simp [hk, ee_zero, ZMod.card]
  · have h1 : ee k ≠ 1 := by
      intro h
      have : ZMod.toCircle k = ZMod.toCircle (0 : ZMod m) := by
        apply Subtype.ext
        simpa [ee] using h
      exact hk (ZMod.injective_toCircle this)
    have hs : ∑ x : ZMod m, ee (k * x) = ee k * ∑ x : ZMod m, ee (k * x) := by
      have e := Fintype.sum_equiv (Equiv.addRight (1 : ZMod m)) (fun x => ee (k * (x + 1)))
        (fun x => ee (k * x)) (fun x => by simp only [Equiv.coe_addRight])
      calc ∑ x : ZMod m, ee (k * x) = ∑ x : ZMod m, ee (k * (x + 1)) := e.symm
        _ = ee k * ∑ x : ZMod m, ee (k * x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [mul_add, mul_one, ee_add]
          ring
    have : (1 - ee k) * ∑ x : ZMod m, ee (k * x) = 0 := by rw [sub_mul, one_mul, ← hs, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h).symm h1
    · exact h

variable {h : ℕ}

omit [NeZero m] in
def dot (χ o : Fin h → ZMod m) : ZMod m := ∑ i, χ i * o i

theorem sum_ee_dot (η : Fin h → ZMod m) :
    ∑ o : Fin h → ZMod m, ee (dot η o) = if η = 0 then (m : ℂ) ^ h else 0 := by
  have : ∀ o : Fin h → ZMod m, ee (dot η o) = ∏ i, ee (η i * o i) := fun o => by rw [dot, ee_sum]
  simp only [this]
  rw [← Fintype.prod_sum (fun i x => ee (η i * x))]
  simp only [sum_ee]
  split_ifs with hη
  · simp [hη]
  · obtain ⟨i, hi⟩ : ∃ i, η i ≠ 0 := by
      by_contra hc; push Not at hc; exact hη (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

noncomputable def fhatV (p : (Fin h → ZMod m) → ℝ) (χ : Fin h → ZMod m) : ℂ :=
  ∑ o, (p o : ℂ) * ee (dot χ o)

omit [NeZero m] in
theorem dot_sub (χ o o' : Fin h → ZMod m) : dot χ (o' - o) = dot χ o' - dot χ o := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

omit [NeZero m] in
theorem dot_comm (χ o : Fin h → ZMod m) : dot χ o = dot o χ := by
  simp [dot, mul_comm]

theorem inversion (p : (Fin h → ZMod m) → ℝ) (o : Fin h → ZMod m) :
    (p o : ℂ) = ((m : ℂ) ^ h)⁻¹ * ∑ χ, fhatV p χ * ee (-dot χ o) := by
  have hm : (m : ℂ) ^ h ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne m))
  have e : ∑ χ, fhatV p χ * ee (-dot χ o) = ∑ o', (p o' : ℂ) * ∑ χ, ee (dot (o' - o) χ) := by
    simp only [fhatV, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o' _ => Finset.sum_congr rfl fun χ _ => ?_
    rw [dot_comm (o' - o) χ, dot_sub, sub_eq_add_neg, ee_add]; ring
  rw [e]
  simp only [sum_ee_dot, sub_eq_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ o]
  simp only [Finset.mem_univ, if_true]
  field_simp

theorem parseval (p : (Fin h → ZMod m) → ℝ) :
    ∑ o, p o ^ 2 = ((m : ℝ) ^ h)⁻¹ * ∑ χ, ‖fhatV p χ‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have e1 : ∀ χ, ((‖fhatV p χ‖ : ℂ)) ^ 2 = fhatV p χ * conj (fhatV p χ) := fun χ => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have e2 : ∀ χ, conj (fhatV p χ) = ∑ o, (p o : ℂ) * ee (-dot χ o) := fun χ => by
    simp [fhatV, map_sum, ee_neg]
  simp only [e1, e2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [sq]
  nth_rewrite 2 [inversion p o]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ _ => by ring

end MomentMatching.Proof
end

section
open scoped BigOperators ComplexConjugate
open Finset
namespace MomentMatching.Proof
variable {m : ℕ} [NeZero m] {h : ℕ}

omit [NeZero m] in
theorem dot_oSum (χ : Fin h → ZMod m) (u : Pairs h → ZMod m) :
    dot χ (oSum u) = ∑ p : Pairs h, (χ p.1.1 - χ p.1.2) * u p := by
  simp only [dot, oSum, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, sub_mul]
  congr 1 <;> rw [Finset.sum_comm] <;> refine Finset.sum_congr rfl fun p _ => ?_ <;>
    simp

theorem sum_map_toReal {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (μ : PMF α) (f : α → β)
    (g : β → ℂ) : ∑ b, ((μ.map f b).toReal : ℂ) * g b = ∑ a, ((μ a).toReal : ℂ) * g (f a) := by
  have e : ∀ b, (μ.map f b).toReal = ∑ a, if b = f a then (μ a).toReal else 0 := fun b => by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun a _ => by split_ifs <;> simp [PMF.apply_ne_top]]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  simp only [e]
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a) (fun b _ hb => by simp [hb]) (by simp)]
  simp
noncomputable def Pm (ν : PMF (ZMod m)) (o : Fin h → ZMod m) : ℝ := (maskDist (h := h) ν o).toReal
noncomputable def nh (ν : PMF (ZMod m)) (k : ZMod m) : ℂ := ∑ x, ((ν x).toReal : ℂ) * ee (k * x)
theorem fhat_eq (ν : PMF (ZMod m)) (k : ZMod m) : fhat ν k = ‖nh ν k‖ := rfl

theorem nh_zero (ν : PMF (ZMod m)) : nh ν 0 = 1 := by
  have : ∑ x, (ν x).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun a _ => PMF.apply_ne_top ν a,
      ← tsum_fintype (L := SummationFilter.unconditional _), PMF.tsum_coe, ENNReal.toReal_one]
  simp only [nh, zero_mul, ee_zero, mul_one]
  exact_mod_cast this

theorem norm_nh_le (ν : PMF (ZMod m)) (k : ZMod m) : ‖nh ν k‖ ≤ 1 := by
  have h1 : ∑ x, (ν x).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun a _ => PMF.apply_ne_top ν a,
      ← tsum_fintype (L := SummationFilter.unconditional _), PMF.tsum_coe, ENNReal.toReal_one]
  calc ‖nh ν k‖ ≤ ∑ x, ‖((ν x).toReal : ℂ) * ee (k * x)‖ := norm_sum_le _ _
    _ = ∑ x, (ν x).toReal := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    _ = 1 := h1

theorem fhatV_mask (ν : PMF (ZMod m)) (χ : Fin h → ZMod m) :
    fhatV (Pm (h := h) ν) χ = ∏ p : Pairs h, nh ν (χ p.1.1 - χ p.1.2) := by
  unfold fhatV Pm maskDist
  rw [sum_map_toReal (Means.indep fun _ : Pairs h => ν) oSum fun o => ee (dot χ o)]
  simp only [dot_oSum, ee_sum, Means.indep_apply, ENNReal.toReal_prod, Complex.ofReal_prod,
    ← Finset.prod_mul_distrib]
  unfold nh
  rw [Fintype.prod_sum]

omit [NeZero m] in
theorem cut (χ : Fin h → ZMod m) (hχ : ¬ ∀ i j, χ i = χ j) :
    h - 1 ≤ (univ.filter fun p : Pairs h => χ p.1.1 ≠ χ p.1.2).card := by
  obtain ⟨i0, j0, hij⟩ : ∃ i j, χ i ≠ χ j := by
    by_contra hc; push Not at hc; exact hχ hc
  set A := univ.filter fun i => χ i = χ i0
  set B := univ.filter fun i => χ i ≠ χ i0
  have hA : 1 ≤ A.card := Finset.card_pos.2 ⟨i0, by simp [A]⟩
  have hB : 1 ≤ B.card := Finset.card_pos.2 ⟨j0, by simp [B, Ne.symm hij]⟩
  have hAB : A.card + B.card = h := by
    rw [Finset.card_filter_add_card_filter_not]; simp
  have hne : i0 ≠ j0 := fun e => hij (e ▸ rfl)
  let p0 : Pairs h := if hl : i0 < j0 then ⟨(i0, j0), hl⟩ else
    ⟨(j0, i0), lt_of_le_of_ne (not_lt.1 hl) (Ne.symm hne)⟩
  let f : Fin h × Fin h → Pairs h := fun ab =>
    if hl : ab.1 < ab.2 then ⟨ab, hl⟩ else if hr : ab.2 < ab.1 then ⟨(ab.2, ab.1), hr⟩ else p0
  have memA : ∀ a, a ∈ A ↔ χ a = χ i0 := fun a => by simp [A]
  have memB : ∀ b, b ∈ B ↔ χ b ≠ χ i0 := fun b => by simp [B]
  have hle : (A ×ˢ B).card ≤ (univ.filter fun p : Pairs h => χ p.1.1 ≠ χ p.1.2).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro ab hab
      rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe, memA, memB] at hab
      have hd : ab.1 ≠ ab.2 := fun e => hab.2 (e ▸ hab.1)
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, f]
      split_ifs with hl hr
      · simp only; rw [hab.1]; exact Ne.symm hab.2
      · simp only; rw [hab.1]; exact hab.2
      · exact absurd (le_antisymm (not_lt.1 hr) (not_lt.1 hl)) hd
    · let g : Pairs h → Fin h × Fin h := fun p =>
        if χ p.1.1 = χ i0 then (p.1.1, p.1.2) else (p.1.2, p.1.1)
      have hg : ∀ ab : Fin h × Fin h, χ ab.1 = χ i0 → χ ab.2 ≠ χ i0 → g (f ab) = ab := by
        intro ab h1 h2
        have hd : ab.1 ≠ ab.2 := fun e => h2 (e ▸ h1)
        simp only [f]
        split_ifs with hl hr
        · simp [g, h1]
        · simp [g, h2]
        · exact absurd (le_antisymm (not_lt.1 hr) (not_lt.1 hl)) hd
      intro ab hab cd hcd heq
      rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe, memA, memB] at hab hcd
      rw [← hg ab hab.1 hab.2, ← hg cd hcd.1 hcd.2, heq]
  rw [Finset.card_product] at hle
  obtain ⟨a', ha'⟩ : ∃ a', A.card = a' + 1 := ⟨A.card - 1, by omega⟩
  obtain ⟨b', hb'⟩ : ∃ b', B.card = b' + 1 := ⟨B.card - 1, by omega⟩
  rw [ha', hb'] at hle
  rw [ha', hb'] at hAB
  have : a' + b' + 1 ≤ (a' + 1) * (b' + 1) := by nlinarith
  omega

theorem prod_le_pow_filter {ι : Type*} [Fintype ι] (a : ι → ℝ) (q : ι → Prop) [DecidablePred q] (e : ℝ)
    (he : 0 ≤ e) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) (hq : ∀ i, q i → a i ≤ e) :
    ∏ i, a i ≤ e ^ (univ.filter q).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not univ q]
  calc (∏ i ∈ univ.filter q, a i) * ∏ i ∈ univ.filter (fun i => ¬ q i), a i
      ≤ (∏ i ∈ univ.filter q, e) * 1 := by
        refine mul_le_mul (Finset.prod_le_prod₀ (fun i _ => h0 i) fun i hi => hq i (Finset.mem_filter.1 hi).2)
          (Finset.prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i) (Finset.prod_nonneg fun i _ => h0 i)
          (Finset.prod_nonneg fun _ _ => he)
    _ = e ^ (univ.filter q).card := by rw [Finset.prod_const, mul_one]

theorem norm_fhatV_nc (ν : PMF (ZMod m)) (εm : ℝ) (hε : 0 ≤ εm) (hν : ∀ k : ZMod m, k ≠ 0 → fhat ν k ≤ εm)
    (χ : Fin h → ZMod m) (hχ : ¬ ∀ i j, χ i = χ j) : ‖fhatV (Pm (h := h) ν) χ‖ ≤ εm ^ (h - 1) := by
  rw [fhatV_mask, norm_prod]
  have hcut := cut χ hχ
  have hle1 : ∀ p : Pairs h, ‖nh ν (χ p.1.1 - χ p.1.2)‖ ≤ 1 := fun p => norm_nh_le ν _
  rcases le_or_gt εm 1 with h1 | h1
  · refine (prod_le_pow_filter (fun p : Pairs h => ‖nh ν (χ p.1.1 - χ p.1.2)‖)
      (fun p : Pairs h => χ p.1.1 ≠ χ p.1.2) εm hε (fun _ => norm_nonneg _) hle1 ?_).trans
      (pow_le_pow_of_le_one hε h1 hcut)
    intro p hp
    rw [← fhat_eq]
    exact hν _ (sub_ne_zero.2 hp)
  · exact (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun p _ => hle1 p).trans (one_le_pow₀ h1.le)

theorem fhatV_const (ν : PMF (ZMod m)) (χ : Fin h → ZMod m) (hχ : ∀ i j, χ i = χ j) :
    fhatV (Pm (h := h) ν) χ = 1 := by
  rw [fhatV_mask]
  refine Finset.prod_eq_one fun p _ => ?_
  rw [hχ p.1.1 p.1.2, sub_self, nh_zero]

omit [NeZero m] in
theorem sum_oSum (u : Pairs h → ZMod m) : ∑ i, oSum u i = 0 := by
  simp only [oSum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i p => if (p : Pairs h).1.2 = i then u p else 0)]
  simp

theorem Pm_off (ν : PMF (ZMod m)) (o : Fin h → ZMod m) (ho : ∑ i, o i ≠ 0) : Pm (h := h) ν o = 0 := by
  unfold Pm maskDist
  rw [PMF.map_apply]
  rw [tsum_fintype (L := SummationFilter.unconditional _)]
  refine (ENNReal.toReal_eq_zero_iff _).2 (Or.inl ?_)
  refine Finset.sum_eq_zero fun u _ => ?_
  split_ifs with hu
  · exact absurd (hu ▸ sum_oSum u) ho
  · rfl

theorem Pm_sum (ν : PMF (ZMod m)) : ∑ o, Pm (h := h) ν o = 1 := by
  unfold Pm
  rw [← ENNReal.toReal_sum fun a _ => PMF.apply_ne_top _ a,
    ← tsum_fintype (L := SummationFilter.unconditional _), PMF.tsum_coe, ENNReal.toReal_one]

theorem card_const (hh : 1 ≤ h) :
    (univ.filter fun χ : Fin h → ZMod m => ∀ i j, χ i = χ j).card = m := by
  have e : (univ.filter fun χ : Fin h → ZMod m => ∀ i j, χ i = χ j) =
      univ.image fun c : ZMod m => fun _ : Fin h => c := by
    ext χ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hχ; exact ⟨χ ⟨0, hh⟩, funext fun i => hχ _ _⟩
    · rintro ⟨c, rfl⟩ i j; rfl
  rw [e, Finset.card_image_of_injective _ (fun c d hcd => congrFun hcd ⟨0, hh⟩), Finset.card_univ, ZMod.card]
theorem m_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))

theorem card_H (hh : 1 ≤ h) :
    ((univ.filter fun o : Fin h → ZMod m => ∑ i, o i = 0).card : ℂ) = (m : ℂ) ^ (h - 1) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have e1 : ∀ o : Fin h → ZMod m, ((if ∑ i, o i = 0 then 1 else 0 : ℕ) : ℂ) =
      (m : ℂ)⁻¹ * ∑ c : ZMod m, ee (dot (fun _ => c) o) := by
    intro o
    have : ∀ c : ZMod m, dot (fun _ : Fin h => c) o = (∑ i, o i) * c := fun c => by
      simp only [dot]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp only [this, sum_ee]
    split_ifs <;> simp [hm]
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [e1, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [sum_ee_dot]
  have e2 : ∀ c : ZMod m, ((fun _ : Fin h => c) = 0) ↔ c = 0 := fun c =>
    ⟨fun hc => congrFun hc ⟨0, hh⟩, fun hc => by rw [hc]; rfl⟩
  simp only [e2]
  rw [Finset.sum_ite_eq' univ (0 : ZMod m)]
  simp only [Finset.mem_univ, if_true]
  rw [← pow_sub_one_mul (by omega : h ≠ 0), mul_comm ((m : ℂ) ^ (h - 1)), ← mul_assoc, inv_mul_cancel₀ hm,
    one_mul]

theorem sum_split (g : (Fin h → ZMod m) → ℂ) :
    ∑ χ, g χ = ∑ χ ∈ univ.filter (fun χ : Fin h → ZMod m => ∀ i j, χ i = χ j), g χ +
      ∑ χ ∈ univ.filter (fun χ : Fin h → ZMod m => ¬ ∀ i j, χ i = χ j), g χ :=
  (Finset.sum_filter_add_sum_filter_not univ _ g).symm

theorem masks_holds : MasksForm := by
  intro m h _ ν εm hh hε hν
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hmr : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hh1 : 1 ≤ h := by omega
  set P := Pm (h := h) ν
  set NC := univ.filter (fun χ : Fin h → ZMod m => ¬ ∀ i j, χ i = χ j)
  have hNC : (NC.card : ℝ) ≤ (m : ℝ) ^ h := by
    have : NC.card ≤ Fintype.card (Fin h → ZMod m) := Finset.card_le_univ _
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at this
    exact_mod_cast this
  have hconst : ∀ χ ∈ univ.filter (fun χ : Fin h → ZMod m => ∀ i j, χ i = χ j), fhatV P χ = 1 :=
    fun χ hχ => fhatV_const ν χ (Finset.mem_filter.1 hχ).2
  constructor
  · intro o ho
    have hinv := inversion P o
    rw [sum_split] at hinv
    have hc : ∑ χ ∈ univ.filter (fun χ : Fin h → ZMod m => ∀ i j, χ i = χ j), fhatV P χ * ee (-dot χ o) =
        (m : ℂ) := by
      rw [Finset.sum_congr rfl fun χ hχ => ?_, Finset.sum_const, card_const hh1, nsmul_eq_mul, mul_one]
      have hχ' := (Finset.mem_filter.1 hχ).2
      rw [hconst χ hχ, one_mul]
      have : dot χ o = χ ⟨0, by omega⟩ * ∑ i, o i := by
        simp only [dot, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hχ' i ⟨0, by omega⟩]
      rw [this, ho, mul_zero, neg_zero, ee_zero]
    rw [hc] at hinv
    have key : (((m : ℝ) ^ (h - 1) * P o - 1 : ℝ) : ℂ) =
        (m : ℂ)⁻¹ * ∑ χ ∈ NC, fhatV P χ * ee (-dot χ o) := by
      push_cast
      rw [hinv, ← pow_sub_one_mul (by omega : h ≠ 0) (m : ℂ)]
      have hp : (m : ℂ) ^ (h - 1) ≠ 0 := pow_ne_zero _ hm
      field_simp
      ring
    have hb : ‖(m : ℂ)⁻¹ * ∑ χ ∈ NC, fhatV P χ * ee (-dot χ o)‖ ≤ ((m : ℝ) * εm) ^ (h - 1) := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (m : ℝ)⁻¹ * ‖∑ χ ∈ NC, fhatV P χ * ee (-dot χ o)‖
          ≤ (m : ℝ)⁻¹ * ∑ χ ∈ NC, εm ^ (h - 1) := by
            gcongr
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ hχ => ?_)
            rw [norm_mul, norm_ee, mul_one]
            exact norm_fhatV_nc ν εm hε hν χ (Finset.mem_filter.1 hχ).2
        _ = (m : ℝ)⁻¹ * NC.card * εm ^ (h - 1) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (m : ℝ)⁻¹ * (m : ℝ) ^ h * εm ^ (h - 1) := by gcongr
        _ = ((m : ℝ) * εm) ^ (h - 1) := by
            rw [mul_pow, ← pow_sub_one_mul (by omega : h ≠ 0)]; field_simp
    rw [← key, Complex.norm_real, Real.norm_eq_abs] at hb
    exact hb
  · have hmR : (0 : ℝ) < m := m_pos
    have hHc : ((univ.filter fun o : Fin h → ZMod m => ∑ i, o i = 0).card : ℝ) = (m : ℝ) ^ (h - 1) := by
      have := card_H (m := m) hh1; exact_mod_cast this
    have hterm : ∀ o : Fin h → ZMod m, (if ∑ i, o i = 0 then
        ((m : ℝ) ^ (h - 1))⁻¹ * ((m : ℝ) ^ (h - 1) * (maskDist (h := h) ν o).toReal - 1) ^ 2 else 0) =
        (m : ℝ) ^ (h - 1) * P o ^ 2 - 2 * P o + if ∑ i, o i = 0 then ((m : ℝ) ^ (h - 1))⁻¹ else 0 := by
      intro o
      have hp : (m : ℝ) ^ (h - 1) ≠ 0 := pow_ne_zero _ hmr
      split_ifs with ho
      · show _ = (m : ℝ) ^ (h - 1) * (maskDist (h := h) ν o).toReal ^ 2 - 2 * (maskDist (h := h) ν o).toReal + _
        field_simp; ring
      · have : P o = 0 := Pm_off ν o ho
        rw [this]; ring
    simp only [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Pm_sum,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hHc]
    have hpar := parseval P
    have hsplit : ∑ χ, ‖fhatV P χ‖ ^ 2 = (m : ℝ) + ∑ χ ∈ NC, ‖fhatV P χ‖ ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun χ : Fin h → ZMod m => ∀ i j, χ i = χ j)]
      congr 1
      rw [Finset.sum_congr rfl fun χ hχ => by rw [hconst χ hχ, norm_one, one_pow], Finset.sum_const,
        card_const hh1, nsmul_eq_mul, mul_one]
    have hNCb : ∑ χ ∈ NC, ‖fhatV P χ‖ ^ 2 ≤ (m : ℝ) ^ h * (εm ^ (h - 1)) ^ 2 := by
      calc ∑ χ ∈ NC, ‖fhatV P χ‖ ^ 2 ≤ ∑ χ ∈ NC, (εm ^ (h - 1)) ^ 2 := by
            refine Finset.sum_le_sum fun χ hχ => ?_
            have := norm_fhatV_nc ν εm hε hν χ (Finset.mem_filter.1 hχ).2
            gcongr
        _ = NC.card * (εm ^ (h - 1)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) ^ h * (εm ^ (h - 1)) ^ 2 := by gcongr
    rw [hpar, hsplit]
    have hmh : (m : ℝ) ^ h = (m : ℝ) ^ (h - 1) * m := by rw [← pow_sub_one_mul (by omega : h ≠ 0)]
    have hp : (m : ℝ) ^ (h - 1) ≠ 0 := pow_ne_zero _ hmr
    have e : (m : ℝ) ^ (h - 1) * (((m : ℝ) ^ h)⁻¹ * ((m : ℝ) + ∑ χ ∈ NC, ‖fhatV P χ‖ ^ 2)) - 2 * 1 +
        (m : ℝ) ^ (h - 1) * ((m : ℝ) ^ (h - 1))⁻¹ = (m : ℝ)⁻¹ * ∑ χ ∈ NC, ‖fhatV P χ‖ ^ 2 := by
      rw [hmh]; field_simp; ring
    rw [e]
    calc (m : ℝ)⁻¹ * ∑ χ ∈ NC, ‖fhatV P χ‖ ^ 2 ≤ (m : ℝ)⁻¹ * ((m : ℝ) ^ h * (εm ^ (h - 1)) ^ 2) := by
          gcongr
      _ = ((m : ℝ) * εm ^ 2) ^ (h - 1) := by
          rw [hmh, mul_pow, ← pow_mul, ← pow_mul]; field_simp; ring

end MomentMatching.Proof
end
