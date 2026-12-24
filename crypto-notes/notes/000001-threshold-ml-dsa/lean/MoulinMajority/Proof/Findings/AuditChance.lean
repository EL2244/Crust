import Moulin.Proof.Links.Base.EachLaw
import MoulinMajority.Proof.Findings.Plan
import MoulinMajority.Proof.Findings.TailChern
import MoulinMajority.Proof.Findings.TailRow
open Common Moulin Moulin.Engine
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof
open scoped ENNReal
variable {ι : Type} [Fintype ι]

theorem sum_exp_sub (S : Finset ι) (l : ℝ) :
    ∑ e : ι → Fp, Real.exp (l * ∑ j ∈ S, cv (e j)) =
      (∑ a : Fp, Real.exp (l * cv a)) ^ #S * (Moulin.P : ℝ) ^ (Fintype.card ι - #S) := by
  have h : ∀ e : ι → Fp, Real.exp (l * ∑ j ∈ S, cv (e j)) =
      ∏ j, (fun j (a : Fp) => if j ∈ S then Real.exp (l * cv a) else 1) j (e j) := by
    intro e
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_filter_mul_prod_filter_not univ (· ∈ S)]
    simp only [Finset.filter_mem_eq_inter, univ_inter]
    rw [Finset.prod_congr rfl (fun j hj => if_pos hj), Finset.prod_congr rfl (fun j hj => if_neg (Finset.mem_filter.1 hj).2)]
    simp
  simp_rw [h]
  rw [(Fintype.prod_sum (fun j (a : Fp) => if j ∈ S then Real.exp (l * cv a) else 1)).symm]
  have e : ∀ j, (∑ a : Fp, if j ∈ S then Real.exp (l * cv a) else 1) =
      if j ∈ S then ∑ a : Fp, Real.exp (l * cv a) else (Moulin.P : ℝ) := by
    intro j; split_ifs <;> simp
  simp_rw [e]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter, univ_inter, Finset.filter_not]
  congr 2
  have : #(univ \ filter (· ∈ S) univ) = Fintype.card ι - #S := by
    rw [Finset.card_univ_sdiff, Finset.filter_mem_eq_inter, univ_inter]
  simpa using this

theorem count_sub_le (S : Finset ι) (T l : ℝ) (hl : 0 ≤ l) :
    ((univ.filter fun e : ι → Fp => T < |∑ j ∈ S, cv (e j)|).card : ℝ) ≤ Real.exp (-(l * T)) *
      (((∑ a : Fp, Real.exp (l * cv a)) ^ #S + (∑ a : Fp, Real.exp (-l * cv a)) ^ #S) * (Moulin.P : ℝ) ^ (Fintype.card ι - #S)) := by
  rw [add_mul, ← sum_exp_sub, ← sum_exp_sub, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  set X := ∑ j ∈ S, cv (e j)
  have pos : 0 ≤ Real.exp (-(l * T)) * (Real.exp (l * X) + Real.exp (-l * X)) := by positivity
  split_ifs with h
  · push_cast
    rw [mul_add]
    rcases le_or_gt 0 X with hX | hX
    · rw [abs_of_nonneg hX] at h
      have : 1 ≤ Real.exp (-(l * T)) * Real.exp (l * X) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      have : 0 ≤ Real.exp (-(l * T)) * Real.exp (-l * X) := by positivity
      linarith
    · rw [abs_of_neg hX] at h
      have : 1 ≤ Real.exp (-(l * T)) * Real.exp (-l * X) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      have : 0 ≤ Real.exp (-(l * T)) * Real.exp (l * X) := by positivity
      linarith
  · simpa using pos

theorem tail_sub (S : Finset ι) (T c : ℝ) (hc : 0 < c) (hS : 0 < #S) (hT : 0 ≤ T)
    (mgf : ∀ l : ℝ, ∑ a : Fp, Real.exp (l * cv a) ≤ Moulin.P * Real.exp (c * l ^ 2 * Moulin.P ^ 2)) :
    ((univ.filter fun e : ι → Fp => T < |∑ j ∈ S, cv (e j)|).card : ℝ) / (Moulin.P : ℝ) ^ Fintype.card ι ≤
      2 * Real.exp (-(T ^ 2 / (4 * c * #S * Moulin.P ^ 2))) := by
  have hP : (0 : ℝ) < Moulin.P := by norm_num
  have hMr : (0 : ℝ) < #S := by exact_mod_cast hS
  have hSι : #S ≤ Fintype.card ι := Finset.card_le_univ S
  set l := T / (2 * c * #S * Moulin.P ^ 2) with hl
  have l0 : 0 ≤ l := by positivity
  have base : ∀ l' : ℝ, l' ^ 2 = l ^ 2 → (∑ a : Fp, Real.exp (l' * cv a)) ^ #S ≤ (Moulin.P * Real.exp (c * l ^ 2 * Moulin.P ^ 2)) ^ #S := by
    intro l' e
    refine pow_le_pow_left₀ (by positivity) ?_ #S
    have := mgf l'; rwa [e] at this
  have c1 := count_sub_le S T l l0
  have b1 := base l rfl
  have b2 := base (-l) (by ring)
  have hPc : (Moulin.P : ℝ) ^ Fintype.card ι = (Moulin.P : ℝ) ^ #S * (Moulin.P : ℝ) ^ (Fintype.card ι - #S) := by
    rw [← pow_add, Nat.add_sub_cancel' hSι]
  have key : Real.exp (-(l * T)) * (((∑ a : Fp, Real.exp (l * cv a)) ^ #S + (∑ a : Fp, Real.exp (-l * cv a)) ^ #S) *
      (Moulin.P : ℝ) ^ (Fintype.card ι - #S)) ≤
      Real.exp (-(l * T)) * (2 * (Moulin.P * Real.exp (c * l ^ 2 * Moulin.P ^ 2)) ^ #S * (Moulin.P : ℝ) ^ (Fintype.card ι - #S)) := by
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have expo : Real.exp (-(l * T)) * (2 * (Moulin.P * Real.exp (c * l ^ 2 * Moulin.P ^ 2)) ^ #S * (Moulin.P : ℝ) ^ (Fintype.card ι - #S)) =
      2 * Real.exp (-(T ^ 2 / (4 * c * #S * Moulin.P ^ 2))) * (Moulin.P : ℝ) ^ Fintype.card ι := by
    rw [hPc, mul_pow, ← Real.exp_nat_mul]
    have : -(l * T) + ↑(#S) * (c * l ^ 2 * Moulin.P ^ 2) = -(T ^ 2 / (4 * c * #S * Moulin.P ^ 2)) := by
      rw [hl]; field_simp; ring
    calc Real.exp (-(l * T)) * (2 * ((Moulin.P : ℝ) ^ #S * Real.exp (↑(#S) * (c * l ^ 2 * Moulin.P ^ 2))) * (Moulin.P : ℝ) ^ (Fintype.card ι - #S))
        = 2 * Real.exp (-(l * T) + ↑(#S) * (c * l ^ 2 * Moulin.P ^ 2)) * ((Moulin.P : ℝ) ^ #S * (Moulin.P : ℝ) ^ (Fintype.card ι - #S)) := by
          rw [Real.exp_add]; ring
      _ = _ := by rw [this]
  rw [div_le_iff₀ (by positivity)]
  exact (c1.trans key).trans_eq expo

theorem rowTail_sub (S : Finset ι) (N : ℕ) (hSN : #S ≤ N) :
    mean (unif (ι → Fp)) (fun e => if 8027 * N * (Moulin.P : ℤ) ^ 2 < 500 * (∑ j ∈ S, (e j).valMinAbs) ^ 2 then 1 else 0) ≤
      .ofReal (2 * Real.exp (-(2 * 8027 / 500))) := by
  rw [mean_unif_ite]
  apply ENNReal.ofReal_le_ofReal
  have hP : (0 : ℝ) < Moulin.P := by norm_num
  rcases Nat.eq_zero_or_pos #S with hS | hS
  · have e0 : S = ∅ := Finset.card_eq_zero.1 hS
    subst e0
    have : (univ.filter fun e : ι → Fp => 8027 * N * (Moulin.P : ℤ) ^ 2 < 500 * (∑ j ∈ (∅ : Finset ι), (e j).valMinAbs) ^ 2) = ∅ := by
      apply Finset.filter_false_of_mem; intro e _; simp
    rw [this]; simp; positivity
  set T := Real.sqrt (8027 * N * Moulin.P ^ 2 / 500) with hT
  have T0 : 0 ≤ T := Real.sqrt_nonneg _
  have same : (univ.filter fun e : ι → Fp => 8027 * N * (Moulin.P : ℤ) ^ 2 < 500 * (∑ j ∈ S, (e j).valMinAbs) ^ 2) =
      univ.filter fun e : ι → Fp => T < |∑ j ∈ S, cv (e j)| := by
    apply Finset.filter_congr; intro e _
    have hs : (∑ j ∈ S, cv (e j)) = ((∑ j ∈ S, (e j).valMinAbs : ℤ) : ℝ) := by push_cast; rfl
    rw [hs, hT, ← Real.sqrt_sq_eq_abs, Real.sqrt_lt_sqrt_iff (by positivity)]
    set X : ℤ := ∑ j ∈ S, (e j).valMinAbs
    constructor
    · intro h
      have h' := (Int.cast_lt (R := ℝ)).2 h
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] at h'
      rw [div_lt_iff₀ (by norm_num)]; linarith
    · intro h
      rw [div_lt_iff₀ (by norm_num)] at h
      have h' : ((8027 * N * (Moulin.P : ℤ) ^ 2 : ℤ) : ℝ) < ((500 * X ^ 2 : ℤ) : ℝ) := by
        simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]; linarith
      exact_mod_cast h'
  rw [same, Fintype.card_fun, card_fp, Nat.cast_pow]
  refine (tail_sub S T (1 / 8) (by norm_num) hS T0 mgf_weak).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.2
  rw [hT, Real.sq_sqrt (by positivity), neg_le_neg_iff]
  have hMr : (0 : ℝ) < #S := by exact_mod_cast hS
  have hN : ((#S : ℕ) : ℝ) ≤ N := by exact_mod_cast hSN
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (Moulin.P : ℝ), mul_pos hMr (pow_pos hP 2)]

def flatEquiv : Both Fp ≃ (Fin 2816 → Fp) where
  toFun v c := flat v c
  invFun w := (fun i => w ⟨i.val, by omega⟩, fun i => w ⟨1280 + i.val, by omega⟩)
  left_inv v := by
    ext i
    · simp [flat, nth, show i.val < 1280 by omega]
    · simp [flat, nth, show i.val < 1536 by omega]
  right_inv w := by
    funext c
    by_cases h : c.val < 1280
    · simp [flat, nth, h]
    · have hc : c.val - 1280 < 6 * 256 := by omega
      simp only [flat, if_neg h, nth, dif_pos hc]
      exact congrArg w (Fin.ext (show 1280 + (c.val - 1280) = c.val by omega))

theorem flat_centred (v : Both Fp) (c : Fin 2816) : flat (centred v) c = (flatEquiv v c).valMinAbs := by
  show flat (centred v) c = (flat v c).valMinAbs
  by_cases h : c.val < 1280
  · simp [flat, centred, nth, h]
  · simp [flat, centred, nth, h, show c.val - 1280 < 1536 by omega]

theorem each_unif (X : Type) [Fintype X] [Nonempty X] (n : ℕ) : (each n fun _ => unif X) = unif (Fin n → X) :=
  PMF.ext fun v => by
    rw [Base.Engine.Base.each_apply, PMF.uniformOfFintype_apply]
    simp only [PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
      Nat.cast_pow, ENNReal.inv_pow]

theorem mean_unif_equiv {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (e : X ≃ Y) (F : X → ℝ≥0∞) :
    mean (unif X) F = mean (unif Y) (fun y => F (e.symm y)) := by
  simp only [mean, unif, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_congr e]
  exact (Fintype.sum_equiv e _ _ fun x => by simp).trans rfl

def AuditChance : Prop := ∀ (ρ : Row), Thin ρ → ∀ (m N : ℕ) (x : Fin m → Both Fp) (sel : Fin 40 → Finset (Fin m × Fin 2816)),
  (∀ g, #(sel g) ≤ N) →
  mean (each m fun _ => dither ρ) (fun d => if ∃ g, 8027 * N * (Moulin.P : ℤ) ^ 2 <
      500 * (∑ p ∈ sel g, flat (residue ρ (x p.1) (d p.1)) p.2) ^ 2 then 1 else 0) ≤
    .ofReal Chain.dithered ^ m * 40 * .ofReal (2 * Real.exp (-(2 * 8027 / 500)))

def placesEquiv (m : ℕ) : (Fin m → Both Fp) ≃ (Fin m × Fin 2816 → Fp) :=
  (Equiv.arrowCongr (Equiv.refl (Fin m)) flatEquiv).trans (Equiv.curry (Fin m) (Fin 2816) Fp).symm

theorem placesEquiv_symm (m : ℕ) (y : Fin m × Fin 2816 → Fp) (p : Fin m × Fin 2816) :
    flatEquiv ((placesEquiv m).symm y p.1) p.2 = y p := by
  simp [placesEquiv, Equiv.arrowCongr, Equiv.curry]

theorem mean_fin_sum {X : Type} [Fintype X] (P : PMF X) {n : ℕ} (f : Fin n → X → ℝ≥0∞) :
    mean P (fun x => ∑ g, f g x) = ∑ g, mean P (f g) := by
  simp only [mean, tsum_fintype, Finset.mul_sum]
  exact Finset.sum_comm

theorem auditChance (law : ResidueLaw) : AuditChance := by
  intro ρ hρ m N x sel hsel
  let F : (Fin m → Pair) → ℝ≥0∞ := fun r =>
    if ∃ g, 8027 * N * (Moulin.P : ℤ) ^ 2 < 500 * (∑ p ∈ sel g, flat (r p.1) p.2) ^ 2 then 1 else 0
  refine (law ρ hρ m x F).trans ?_
  rw [mul_assoc]
  gcongr
  rw [each_unif, mean_unif_equiv (placesEquiv m)]
  have hF : ∀ y, F (fun k => centred ((placesEquiv m).symm y k)) =
      if ∃ g, 8027 * N * (Moulin.P : ℤ) ^ 2 < 500 * (∑ p ∈ sel g, (y p).valMinAbs) ^ 2 then 1 else 0 := by
    intro y
    have e : ∀ p : Fin m × Fin 2816, flat (centred ((placesEquiv m).symm y p.1)) p.2 = (y p).valMinAbs := fun p => by
      rw [flat_centred, placesEquiv_symm]
    simp only [F, e]
  simp_rw [hF]
  calc mean (unif (Fin m × Fin 2816 → Fp))
        (fun y => if ∃ g, 8027 * N * (Moulin.P : ℤ) ^ 2 < 500 * (∑ p ∈ sel g, (y p).valMinAbs) ^ 2 then 1 else 0)
      ≤ mean (unif (Fin m × Fin 2816 → Fp)) (fun y => ∑ g : Fin 40,
          if 8027 * N * (Moulin.P : ℤ) ^ 2 < 500 * (∑ p ∈ sel g, (y p).valMinAbs) ^ 2 then 1 else 0) := by
        refine mean_mono _ fun y _ => ?_
        split_ifs with h
        · obtain ⟨g, hg⟩ := h
          exact (le_of_eq (if_pos hg).symm).trans (Finset.single_le_sum (f := fun g : Fin 40 =>
            if 8027 * N * (Moulin.P : ℤ) ^ 2 < 500 * (∑ p ∈ sel g, (y p).valMinAbs) ^ 2 then (1 : ℝ≥0∞) else 0)
            (fun _ _ => by positivity) (Finset.mem_univ g))
        · exact zero_le
    _ = ∑ g : Fin 40, mean (unif (Fin m × Fin 2816 → Fp))
          (fun y => if 8027 * N * (Moulin.P : ℤ) ^ 2 < 500 * (∑ p ∈ sel g, (y p).valMinAbs) ^ 2 then 1 else 0) :=
        mean_fin_sum _ _
    _ ≤ ∑ _g : Fin 40, .ofReal (2 * Real.exp (-(2 * 8027 / 500))) :=
        Finset.sum_le_sum fun g _ => by
          convert rowTail_sub (ι := Fin m × Fin 2816) (sel g) N (hsel g) using 3
    _ = 40 * .ofReal (2 * Real.exp (-(2 * 8027 / 500))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

end MoulinMajority.Find
