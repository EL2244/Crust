import Ml87.Glaze.Centred.Game.Proof.Premises.Defs
import Ml87.Glaze.Common.HintMlwe.Proof.Kernel
-- A copy of `Glaze.Centred.Game.Proof.Premises.Sums` at the constants of ML-DSA-87.
/-! # Sums of scores, the coin and the terms of the comb -/
noncomputable section
namespace Glaze.Game.Prem
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real
open Finset hiding image
open scoped ENNReal

variable {ι : Type} [Fintype ι] {k k' a b c d : ℝ≥0∞}
theorem Within.refl (a : ℝ≥0∞) : Within 1 a a := ⟨(one_mul a).ge, (one_mul a).ge⟩
theorem Within.symm (h : Within k a b) : Within k b a := ⟨h.2, h.1⟩
theorem Within.mono (h : Within k a b) (l : k ≤ k') : Within k' a b := ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩
theorem Within.trans (h : Within k a b) (h' : Within k' b c) : Within (k * k') a c :=
  ⟨h.1.trans (by rw [mul_assoc]; gcongr; exact h'.1), h'.2.trans (by rw [mul_comm k, mul_assoc]; gcongr; exact h.2)⟩
theorem Within.mul (h : Within k a b) (h' : Within k' c d) : Within (k * k') (a * c) (b * d) :=
  ⟨(mul_le_mul' h.1 h'.1).trans_eq (by ring), (mul_le_mul' h.2 h'.2).trans_eq (by ring)⟩
theorem Within.prod {f g : ι → ℝ≥0∞} (h : ∀ i, Within k (f i) (g i)) : Within (k ^ Fintype.card ι) (∏ i, f i) (∏ i, g i) :=
  ⟨(prod_le_prod' fun i _ => (h i).1).trans_eq (by rw [prod_mul_distrib, prod_const, card_univ]),
    (prod_le_prod' fun i _ => (h i).2).trans_eq (by rw [prod_mul_distrib, prod_const, card_univ])⟩
theorem Within.tsum {β : Type} {f g : β → ℝ≥0∞} (h : ∀ x, Within k (f x) (g x)) : Within k (∑' x, f x) (∑' x, g x) :=
  ⟨(ENNReal.tsum_le_tsum fun x => (h x).1).trans_eq ENNReal.tsum_mul_left,
    (ENNReal.tsum_le_tsum fun x => (h x).2).trans_eq ENNReal.tsum_mul_left⟩

theorem sumMass_le {f g : ι → ℤ → ℝ≥0∞} {c : ι → ℝ≥0∞} (h : ∀ i n, f i n ≤ c i * g i n) (v : ℤ) :
    sumMass f v ≤ (∏ i, c i) * sumMass g v := by
  rw [sumMass, sumMass, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  split_ifs
  · rw [← prod_mul_distrib]; exact prod_le_prod' fun i _ => h i _
  · exact zero_le
theorem sumMass_mul (f : ι → ℤ → ℝ≥0∞) (c : ι → ℝ≥0∞) (v : ℤ) : sumMass (fun i n => c i * f i n) v = (∏ i, c i) * sumMass f v := by
  rw [sumMass, sumMass, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  split_ifs
  · rw [← prod_mul_distrib]
  · rw [mul_zero]
theorem Within.sumMass {f g : ι → ℤ → ℝ≥0∞} (h : ∀ i n, Within k (f i n) (g i n)) (v : ℤ) :
    Within (k ^ Fintype.card ι) (sumMass f v) (sumMass g v) :=
  ⟨(sumMass_le (c := fun _ => k) (fun i n => (h i n).1) v).trans_eq (by rw [prod_const, card_univ]),
    (sumMass_le (c := fun _ => k) (fun i n => (h i n).2) v).trans_eq (by rw [prod_const, card_univ])⟩
/-- A sum over nonces passes through the product. -/
theorem tsum_sumMass {Y : Type} (f : ι → Y → ℤ → ℝ≥0∞) (v : ℤ) :
    ∑' y : ι → Y, sumMass (fun i => f i (y i)) v = sumMass (fun i n => ∑' y, f i y n) v := by
  unfold sumMass
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun n => ?_
  split_ifs
  · exact Subgaussian.tsum_pi (B := fun _ => Y) fun i y => f i y (n i)
  · exact tsum_zero
theorem sumMass_equiv {κ : Type} [Fintype κ] (e : κ ≃ ι) (f : ι → ℤ → ℝ≥0∞) : sumMass (fun j => f (e j)) = sumMass f := by
  funext v
  rw [sumMass, sumMass, ← (e.symm.arrowCongr (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  have h (j : κ) : (e.symm.arrowCongr (Equiv.refl ℤ)) n j = n (e j) := rfl
  simp only [h]
  rw [e.sum_comp n, e.prod_comp fun i => f i (n i)]
/-- A mean over the sum is a mean over the terms. -/
theorem tsum_sumMass_mul (f : ι → ℤ → ℝ≥0∞) (G : ℤ → ℝ≥0∞) :
    ∑' v, sumMass f v * G v = ∑' n : ι → ℤ, (∏ i, f i (n i)) * G (∑ i, n i) := by
  simp only [sumMass, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun n => ?_
  rw [tsum_eq_single (∑ i, n i) fun v hv => by rw [if_neg hv.symm, zero_mul], if_pos rfl]
/-- One term taken out of the sum. -/
theorem sumMass_erase [DecidableEq ι] (f : ι → ℤ → ℝ≥0∞) (i : ι) (v : ℤ) :
    sumMass f v = ∑' n, sumMass (fun j : {j // j ≠ i} => f j) n * f i (v - n) := by
  rw [tsum_sumMass_mul _ fun n => f i (v - n), sumMass, ← (Equiv.funSplitAt i ℤ).symm.tsum_eq, ENNReal.tsum_prod',
    ENNReal.tsum_comm]
  refine tsum_congr fun z => ?_
  have h1 (b : ℤ) : (Equiv.funSplitAt i ℤ).symm (b, z) i = b := by simp
  have h2 (b : ℤ) (j : {j // j ≠ i}) : (Equiv.funSplitAt i ℤ).symm (b, z) j = z j := by simp [j.2]
  simp only [Fintype.prod_eq_mul_prod_subtype_ne _ i, Fintype.sum_eq_add_sum_subtype_ne _ i, h1, h2]
  rw [tsum_eq_single (v - ∑ j, z j) fun b hb => if_neg fun h => hb (by rw [← h]; ring), if_pos (by ring), mul_comm]
omit [Fintype ι] in
theorem prod_add_le [DecidableEq ι] {u x : ι → ℝ≥0∞} {τ : ℝ≥0∞} (h : ∀ i, x i ≤ τ * u i) (s : Finset ι) :
    ∏ i ∈ s, (u i + x i) ≤ ∏ i ∈ s, u i + (1 + τ) ^ #s * ∑ i ∈ s, x i * ∏ j ∈ s.erase i, u j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : ∏ i ∈ s, (u i + x i) ≤ (1 + τ) ^ #s * ∏ i ∈ s, u i := by
      rw [← prod_const, ← prod_mul_distrib]
      exact prod_le_prod' fun i _ => by rw [add_mul, one_mul]; gcongr; exact h i
    have h2 : ∑ i ∈ s, x i * ∏ j ∈ (insert a s).erase i, u j = u a * ∑ i ∈ s, x i * ∏ j ∈ s.erase i, u j := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [erase_insert_of_ne fun e : a = i => ha (e ▸ hi), prod_insert fun e => ha (mem_of_mem_erase e), mul_left_comm]
    have h3 : (1 + τ) ^ #s ≤ (1 + τ) ^ (#s + 1) := pow_le_pow_right' le_self_add (Nat.le_succ _)
    rw [prod_insert ha, prod_insert ha, sum_insert ha, card_insert_of_notMem ha, erase_insert ha, h2, add_mul]
    calc u a * ∏ i ∈ s, (u i + x i) + x a * ∏ i ∈ s, (u i + x i)
        ≤ u a * (∏ i ∈ s, u i + (1 + τ) ^ (#s + 1) * ∑ i ∈ s, x i * ∏ j ∈ s.erase i, u j) +
          x a * ((1 + τ) ^ (#s + 1) * ∏ i ∈ s, u i) :=
          add_le_add (mul_le_mul' le_rfl (ih.trans (by gcongr))) (mul_le_mul' le_rfl (h1.trans (by gcongr)))
      _ = _ := by ring
/-- A product of sums `u + x` with `x ≤ τ u` exceeds the product of the `u` by at most the terms with one `x`. -/
theorem sumMass_add_le [DecidableEq ι] {u x : ι → ℤ → ℝ≥0∞} {τ : ℝ≥0∞} (h : ∀ i n, x i n ≤ τ * u i n) (v : ℤ) :
    sumMass (fun i n => u i n + x i n) v ≤
      sumMass u v + (1 + τ) ^ Fintype.card ι * ∑ i, sumMass (Function.update u i (x i)) v := by
  unfold sumMass
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  split_ifs
  · refine (prod_add_le (fun i => h i (n i)) univ).trans_eq ?_
    rw [card_univ]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  · exact zero_le

theorem terms_le {I : Set ℤ} {μ μ' : ℤ → ℝ≥0∞} (h : ∀ n, μ n ≤ k * μ' n) (v : ℤ) : terms I μ v ≤ k * terms I μ' v := by
  rw [terms, terms, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun K => ?_
  rw [mul_sum]
  exact sum_le_sum fun J _ => (mul_le_mul' le_rfl (h _)).trans_eq (mul_left_comm ..)
theorem terms_mul (I : Set ℤ) (μ : ℤ → ℝ≥0∞) (c : ℝ≥0∞) (v : ℤ) : terms I (fun n => c * μ n) v = c * terms I μ v := by
  rw [terms, terms, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun K => ?_
  rw [mul_sum]
  exact sum_congr rfl fun J _ => mul_left_comm ..
theorem terms_add (I : Set ℤ) (μ μ' : ℤ → ℝ≥0∞) (v : ℤ) : terms I (fun n => μ n + μ' n) v = terms I μ v + terms I μ' v := by
  simp only [terms, mul_add, sum_add_distrib, ENNReal.tsum_add]
theorem terms_tsum {β : Type} (I : Set ℤ) (μ : β → ℤ → ℝ≥0∞) (v : ℤ) : terms I (fun n => ∑' b, μ b n) v = ∑' b, terms I (μ b) v := by
  simp only [terms, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun K => (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
/-- The terms with one value of `K`. -/
def termAt (μ : ℤ → ℝ≥0∞) (v K : ℤ) : ℝ≥0∞ := ∑ J : Fin 128, 2 ^ (-(K + 1)) / 128 * μ (v - K * (3 * 2 ^ 37) - combIntegers.getD J 0)
theorem terms_eq (I : Set ℤ) (μ : ℤ → ℝ≥0∞) (v : ℤ) : terms I μ v = ∑' K, I.indicator (termAt μ v) K := tsum_subtype I (termAt μ v)
theorem terms_subset {I I' : Set ℤ} (h : I ⊆ I') (μ : ℤ → ℝ≥0∞) (v : ℤ) : terms I μ v ≤ terms I' μ v := by
  rw [terms_eq, terms_eq]
  exact ENNReal.tsum_le_tsum fun K => Set.indicator_le_indicator_of_subset h (fun _ => zero_le) K
theorem terms_split (n : ℕ) (μ : ℤ → ℝ≥0∞) (v : ℤ) :
    terms Set.univ μ v = terms (Set.Iio 0) μ v + terms (Set.Ico 0 n) μ v + terms (Set.Ici n) μ v := by
  simp only [terms_eq, ← ENNReal.tsum_add]
  refine tsum_congr fun K => ?_
  simp only [Set.indicator_apply, Set.mem_univ, Set.mem_Iio, Set.mem_Ico, Set.mem_Ici, if_true]
  split_ifs <;> first | omega | simp
/-- The count of leading ones among `n` fair bits is `K < n` with the chance `2⁻¹ ^ (K + 1)`. -/
theorem mean_leading (n : ℕ) (G : ℕ → ℝ≥0∞) :
    mean (Common.unif (Fin n → Bool)) (fun bits => G ((List.ofFn bits).takeWhile id).length) =
      ∑ K ∈ range n, 2⁻¹ ^ (K + 1) * G K + 2⁻¹ ^ n * G n := by
  induction n generalizing G with
  | zero => simp
  | succ n ih =>
    rw [← mean_unif_congr (Fin.consEquiv fun _ : Fin (n + 1) => Bool), mean_unif_prod, mean_unif, Fintype.sum_bool]
    have h (b : Bool) (bits : Fin n → Bool) :
        List.ofFn ((Fin.consEquiv fun _ : Fin (n + 1) => Bool) (b, bits)) = b :: List.ofFn bits := by
      simp [List.ofFn_succ, Fin.consEquiv]
    simp only [h, List.takeWhile_cons, id, if_true, List.length_cons, Bool.false_eq_true, if_false, List.length_nil, mean_const]
    rw [ih fun K => G (K + 1), sum_range_succ', Fintype.card_bool, Nat.cast_ofNat, div_eq_mul_inv, add_mul, add_mul, sum_mul]
    have e (K : ℕ) : (2 : ℝ≥0∞)⁻¹ ^ (K + 1) * G (K + 1) * 2⁻¹ = 2⁻¹ ^ (K + 1 + 1) * G (K + 1) := by ring
    simp only [e]
    ring
theorem mul_ind (a : ℝ≥0∞) (p : Prop) [Decidable p] : a * ind p = if p then a else 0 := by
  split_ifs with h
  · rw [ind_pos h, mul_one]
  · rw [ind_neg h, mul_zero]
theorem mean_ind_snd {α β : Type} (p : PMF (α × β)) (b : β) (g : α → ℝ≥0∞) :
    mean p (fun E => ind (E.2 = b) * g E.1) = ∑' e, p (e, b) * g e := by
  rw [mean, ENNReal.tsum_prod']
  refine tsum_congr fun e => ?_
  rw [tsum_eq_single b fun b' hb => by rw [ind_neg hb, zero_mul, mul_zero], ind_pos rfl, one_mul]
/-- Off its last case the coin has the terms `0 ≤ K < n`. -/
theorem coin_terms (ρ : Row) (μ : ℤ → ℝ≥0∞) (v : ℤ) : ∑' e, ρ.coin (e, true) * μ (v - e) = terms (Set.Ico 0 ρ.chain) μ v := by
  rw [← mean_ind_snd ρ.coin true fun e => μ (v - e), Row.coin]
  simp only [mean_bind', mean_pure']
  rw [mean_leading ρ.chain fun K => mean (Common.unif (Fin 128)) fun J => ind (decide (K < ρ.chain) = true) *
    μ (v - ((if K < ρ.chain then (K : ℤ) * (3 * 2 ^ 37) else ρ.far) + combIntegers.getD J 0))]
  have h0 : ind (decide (ρ.chain < ρ.chain) = true) = 0 := ind_neg (by simp)
  simp only [h0, zero_mul, mean_const, mul_zero, add_zero]
  rw [terms, ← coe_Ico]
  refine .trans ?_ (Finset.tsum_subtype' (Finset.Ico (0 : ℤ) ρ.chain) (termAt μ v)).symm
  refine sum_bij' (fun K _ => (K : ℤ)) (fun K _ => K.toNat) (fun K hK => ?_) (fun K hK => ?_) (fun K _ => ?_) (fun K hK => ?_)
    fun K hK => ?_
  · rw [mem_range] at hK; rw [mem_Ico]; omega
  · rw [mem_Ico] at hK; rw [mem_range]; omega
  · exact Int.toNat_natCast K
  · exact Int.toNat_of_nonneg (mem_Ico.1 hK).1
  · rw [mem_range] at hK
    have e : (2 : ℝ≥0∞) ^ (-((K : ℤ) + 1)) = 2⁻¹ ^ (K + 1) := by
      rw [ENNReal.zpow_neg, ← ENNReal.inv_pow, ← zpow_natCast, Nat.cast_succ]
    rw [mean_unif, termAt, e, if_pos hK, ind_pos (decide_eq_true hK), Fintype.card_fin]
    simp only [one_mul, sub_add_eq_sub_sub, div_eq_mul_inv, Nat.cast_ofNat, ← mul_sum]
    rw [mul_assoc, mul_comm (128 : ℝ≥0∞)⁻¹]
/-- A mean over independent pairs, by first and second parts. -/
theorem tsum_pi_prod {Y Z : Type} (G : (ι → Y × Z) → ℝ≥0∞) : ∑' d, G d = ∑' y : ι → Y, ∑' n : ι → Z, G fun i => (y i, n i) := by
  rw [← (Equiv.arrowProdEquivProdArrow ι (fun _ => Y) fun _ => Z).symm.tsum_eq, ENNReal.tsum_prod']
  rfl
/-- The masses of independent pairs, of the sum of their second parts and of a coin. -/
theorem joint_apply {Y : Type} (p : ι → PMF (Y × ℤ)) (coin : PMF (ℤ × Bool)) (y : ι → Y) (v : ℤ) (b : Bool) :
    (do let d ← indep p; let E ← coin; pure (fun i => (d i).1, E.1 + ∑ i, (d i).2, E.2) : PMF _) (y, v, b) =
      ∑' e, coin (e, b) * sumMass (fun i n => p i (y i, n)) (v - e) := by
  rw [← mean_ind_eq, ← mean_ind_snd coin b fun e => sumMass (fun i n => p i (y i, n)) (v - e)]
  simp only [mean_bind', mean_pure']
  rw [mean_comm]
  refine congrArg _ (funext fun E => ?_)
  rw [mean, tsum_pi_prod, tsum_eq_single y fun y' hy => ENNReal.tsum_eq_zero.2 fun n => by
    rw [ind_neg fun h => hy (congrArg Prod.fst h), mul_zero], sumMass, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  have h : ((fun i => y i, E.1 + ∑ i, n i, E.2) : (ι → Y) × ℤ × Bool) = (y, v, b) ↔ E.2 = b ∧ ∑ i, n i = v - E.1 := by
    simp only [Prod.mk.injEq, true_and, and_comm, eq_sub_iff_add_eq']
  rw [indep_apply, ind_congr h, ind_and, mul_left_comm, mul_ind (∏ i, _)]

theorem measurable_dither (n : ℤ) : Measurable fun θ => dithered θ n :=
  (HintMlwe.measurable_gauss _ n).comp (by fun_prop)
theorem map_pair_apply {α β : Type} (q : PMF α) (t : β) (x : α × β) : ((·, t) <$> q) x = ind (t = x.2) * q x.1 := by
  rw [← mean_ind_eq, mean_map', ← mean_ind_eq, ← mean_mul]
  exact congrArg _ (funext fun a => by rw [← ind_and, Prod.ext_iff, and_comm])
theorem map_fst_bool {α : Type} (q : PMF (α × Bool)) (n : α) : q.map (·.1) n = q (n, false) + q (n, true) := by
  rw [← mean_ind_eq, mean_map, mean, ENNReal.tsum_prod', tsum_eq_single n fun a ha => by simp [ind_neg ha], tsum_bool]
  simp

variable (ρ : Row)
theorem measurable_free (n : ℤ) : Measurable fun p : ℝ × Vec 257 => dithered (-(p.1 * ρ.B * p.2 0) - ρ.B ^ 2 / 2) n :=
  (measurable_dither n).comp (by fun_prop)
/-- The radii between the outer ends, and the radii beyond them. -/
def radii (b : Bool) : Set ℝ := {r | decide (r ∉ Set.Ico (endAt 0) (endAt 63)) = b}
theorem radii_false : radii false = Set.Ico (endAt 0) (endAt 63) :=
  Set.ext fun r => by simp only [radii, Set.mem_setOf_eq, decide_eq_false_iff_not, not_not]
theorem radii_true : radii true = (Set.Ico (endAt 0) (endAt 63))ᶜ :=
  Set.ext fun r => by simp only [radii, Set.mem_setOf_eq, decide_eq_true_eq, Set.mem_compl_iff]
theorem freeScore_apply (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℤ) (b : Bool) :
    freeScore ρ ν (n, b) = freeMass ρ.B (ν.restrict (radii b)) n := by
  have := sphereLaw_prob (n := 257) (by norm_num)
  have hS (b : Bool) : MeasurableSet (radii b ×ˢ (Set.univ : Set (Vec 257))) := by
    refine .prod ?_ .univ
    cases b
    · exact radii_false ▸ measurableSet_Ico
    · exact radii_true ▸ measurableSet_Ico.compl
  have e (x : ℤ × Bool) : (fun p : ℝ × Vec 257 => ((·, decide (p.1 ∉ Set.Ico (endAt 0) (endAt 63))) <$>
      dithered (-(p.1 * ρ.B * p.2 0) - ρ.B ^ 2 / 2)) x) = (radii x.2 ×ˢ Set.univ).indicator
        fun p : ℝ × Vec 257 => dithered (-(p.1 * ρ.B * p.2 0) - ρ.B ^ 2 / 2) x.1 := funext fun p => by
    rw [map_pair_apply, Set.indicator_apply, mul_comm, mul_ind]
    simp only [radii, Set.mem_prod, Set.mem_setOf_eq, Set.mem_univ, and_true]
  rw [freeScore, mix_apply _ fun x => e x ▸ (measurable_free ρ x.1).indicator (hS _), e,
    lintegral_indicator (hS _), freeMass, Measure.restrict_prod_eq_prod_univ]
theorem freeMass_add (B : ℝ) (ν ν' : Measure ℝ) [SFinite ν] [SFinite ν'] (n : ℤ) : freeMass B (ν + ν') n = freeMass B ν n + freeMass B ν' n := by
  have := sphereLaw_prob (n := 257) (by norm_num)
  rw [freeMass, Measure.add_prod, lintegral_add_measure]; rfl
theorem freeScore_fst (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℤ) : (freeScore ρ ν).map (·.1) n = freeMass ρ.B ν n := by
  rw [map_fst_bool, freeScore_apply, freeScore_apply, ← freeMass_add, radii_false, radii_true,
    Measure.restrict_add_restrict_compl measurableSet_Ico]
theorem freeScore_false (n : ℤ) : freeScore ρ (chiLaw 257) (n, false) = freeMass ρ.B inner n := by
  have := chiLaw_prob (n := 257) (by norm_num)
  rw [freeScore_apply, radii_false, inner]
theorem freeSum_fst (ν : Measure ℝ) [IsProbabilityMeasure ν] (v : ℤ) :
    (freeSum ρ ν (Fintype.card ι)).map (·.1) v = sumMass (fun _ : ι => freeMass ρ.B ν) v := by
  rw [← sumMass_equiv (Fintype.equivFin ι).symm, ← mean_ind_eq, mean_map, freeSum, mean_map, mean, tsum_pi_prod, sumMass]
  refine tsum_congr fun n => ?_
  simp only [each_apply, ← freeScore_fst, map_fst_bool, ENNReal.tsum_mul_right]
  rw [Subgaussian.tsum_pi (B := fun _ => Bool) fun i b => freeScore ρ ν (n i, b), mul_ind]
  simp only [tsum_bool]
theorem uncut_eq : uncut ρ (Fintype.card ι) = sumMass fun _ : ι => freeMass ρ.B (chiLaw 257) :=
  have := chiLaw_prob (n := 257) (by norm_num)
  funext (freeSum_fst ρ _)
theorem uncut_split (v : ℤ) :
    uncut ρ (Fintype.card ι) v = sumMass (fun _ : ι => freeMass ρ.B inner) v + beyond ρ (Fintype.card ι) v := by
  rw [uncut, map_fst_bool, beyond]
  congr 1
  rw [← sumMass_equiv (Fintype.equivFin ι).symm, ← mean_ind_eq, freeSum, mean_map, mean, tsum_pi_prod, sumMass]
  refine tsum_congr fun n => ?_
  rw [tsum_eq_single (fun _ => false) fun t ht => by
    rw [ind_neg fun h => ht (funext (by simpa using congrArg Prod.snd h)), mul_zero]]
  simp only [each_apply, freeScore_false]
  simp [ind]

end Glaze.Game.Prem
