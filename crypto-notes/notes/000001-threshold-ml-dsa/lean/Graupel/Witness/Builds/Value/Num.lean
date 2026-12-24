import Graupel.Proof.RangeWitBase
import Graupel.Proof.RoundLemma
import Graupel.Proof.Top.RowOpening
import Graupel.Proof.TwoRealRing
import Graupel.Witness.Builds.Num
import Graupel.Witness.Builds.Value.Spec
/-! # Graupel: the arithmetic of the reading on v, and the chance of a guess -/
noncomputable section
namespace Graupel.Builds.Value
open Classical Finset Function Common Graupel.Live Graupel.Proof
open scoped ENNReal
variable {E : Evaluator}

/-! ## The reading -/
theorem scan_le (v) : |tableScan v| ≤ 155 := by
  have : ∀ p : ℕ → Prop, ∀ _ : DecidablePred p, #{k ∈ Icc 1 155 | p k} ≤ 155 := fun _ _ => (card_filter_le ..).trans (by simp)
  unfold tableScan
  dsimp only
  split_ifs <;> simp only [abs_neg, Nat.abs_cast] <;> exact_mod_cast this _ _
/-- The noise on v and the rounding add at most 29, for all bytes. -/
theorem added_le (m x u) : |added E .flood m x u| ≤ 29 := by
  have most : |Noise.flood.value u| ≤ 57 * 2 ^ 54 := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun j _ => (abs_mul ..).trans_le
      (mul_le_mul_of_nonneg_left (scan_le _) (abs_nonneg _))).trans ?_)
    decide +kernel
  have most' : |(Noise.flood.value u : ℝ)| ≤ 57 * 2 ^ 54 := by exact_mod_cast most
  rw [added, smudge, Round.out_eq, show Noise.flood.bits = 55 from rfl]
  generalize E.scaled 55 m x = C
  generalize Noise.flood.value u = d at most'
  have lo := Int.floor_le (((C : ℝ) + d + 2 ^ 55 / 2) / 2 ^ 55)
  have hi := Int.lt_floor_add_one (((C : ℝ) + d + 2 ^ 55 / 2) / 2 ^ 55)
  rw [abs_le] at most' ⊢
  constructor <;> linarith [most'.1, most'.2]
theorem q_odd : Q % 2 = 1 := by decide +kernel
/-- Two noisy shares whose sum is v / P ^ 4 + X up to a small error, where X + u is minus a half of y. -/
theorem half_eq {x₀ x₁ X u : ZQ} {n₀ n₁ : NoiseBytes} {e : ℝ} {y : ℤ} {v : ℕ} (aim : EqModOne (x₀ + x₁ - X) (v / P4 + e))
    (small : |e| ≤ 1 / 2 ^ 50) (twice : 2 * (X + u) = -y) (short : |y| ≤ 2 ^ 20) :
    half ((smudge E .flood (2 ^ 8 * P4) x₀ n₀ : ValueShare) + smudge E .flood (2 ^ 8 * P4) x₁ n₁ +
      (2 ^ 8 * P4 * u.val / Q : ℕ)) = y := by
  obtain ⟨k₀, h₀⟩ := smudge_near (E := E) .flood (2 ^ 8 * P4) x₀ n₀
  obtain ⟨k₁, h₁⟩ := smudge_near (E := E) .flood (2 ^ 8 * P4) x₁ n₁
  have a₀ := added_le (E := E) (2 ^ 8 * P4) x₀ n₀
  have a₁ := added_le (E := E) (2 ^ 8 * P4) x₁ n₁
  have one := ((Up.aims_val x₀).add (Up.aims_val x₁)).add (Up.aims_val u)
  have two := aim.add (Up.aims_val (X + u))
  rw [show x₀ + x₁ - X + (X + u) = x₀ + x₁ + u by ring] at two
  obtain ⟨z, hz⟩ := one.differ two
  rw [← q6] at hz
  obtain ⟨k, hk⟩ : (Q : ℤ) ∣ 2 * ((X + u).val : ℤ) + y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val, twice, neg_add_cancel]
  have pos : (0 : ℝ) < (Q : ℕ) := lt_of_lt_of_le (by positivity) big
  have hk' : 2 * (((X + u).val : ℝ) / (Q : ℕ)) = k - y / (Q : ℕ) := by
    have : 2 * ((X + u).val : ℝ) + y = (Q : ℕ) * k := by exact_mod_cast hk
    field_simp; linarith
  have tiny : |(y : ℝ) / (Q : ℕ)| ≤ 1 / 2 ^ 100 := by
    rw [abs_div, abs_of_pos pos, div_le_iff₀ pos]
    have : |(y : ℝ)| ≤ 2 ^ 20 := by exact_mod_cast short
    linarith [big]
  have floor : ((2 ^ 8 * P4 * u.val / Q : ℕ) : ℝ) ≤ (2 ^ 8 * P4 : ℕ) * (u.val / (Q : ℕ)) ∧
      (2 ^ 8 * P4 : ℕ) * (u.val / (Q : ℕ) : ℝ) < (2 ^ 8 * P4 * u.val / Q : ℕ) + 1 := by
    generalize 2 ^ 8 * P4 = m
    have a := Nat.cast_div_le (α := ℝ) (m := m * u.val) (n := Q)
    have b : m * u.val < Q * (m * u.val / Q + 1) := Nat.lt_mul_div_succ _ (by exact_mod_cast pos)
    have b' : (m : ℝ) * u.val < (Q : ℕ) * ((m * u.val / Q : ℕ) + 1) := by exact_mod_cast b
    refine ⟨a.trans_eq (by push_cast; ring), ?_⟩
    rw [← mul_div_assoc, div_lt_iff₀ pos]; linarith
  generalize (2 ^ 8 * P4 * u.val / Q : ℕ) = c at *
  generalize added E .flood (2 ^ 8 * P4) x₀ n₀ = d₀ at *
  generalize added E .flood (2 ^ 8 * P4) x₁ n₁ = d₁ at *
  generalize smudge E .flood (2 ^ 8 * P4) x₀ n₀ = s₀ at *
  generalize smudge E .flood (2 ^ 8 * P4) x₁ n₁ = s₁ at *
  have m : ((2 ^ 8 * P4 : ℕ) : ℝ) = 256 * 349707832321 := by norm_num
  have p : ((P4 : ℕ) : ℝ) = 349707832321 := by norm_num
  rw [m] at h₀ h₁ floor
  rw [p] at hz
  have near : |s₀ + s₁ + c - 256 * v - 128 * 349707832321 * k - 256 * 349707832321 * (z + k₀ + k₁)| < (64 : ℤ) := by
    rw [← Int.cast_lt (R := ℝ)]
    push_cast
    rw [abs_le] at h₀ h₁ a₀ a₁ small tiny
    rw [abs_lt]
    constructor <;> linarith [h₀.1, h₀.2, h₁.1, h₁.2, a₀.1, a₀.2, a₁.1, a₁.2, small.1, small.2, tiny.1, tiny.2, floor.1, floor.2]
  have ky : (y : ZMod 2) = k := by
    have := congrArg (Int.cast : ℤ → ZMod 2) hk
    push_cast at this
    rwa [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add, ← ZMod.natCast_mod Q 2, q_odd, Nat.cast_one, one_mul] at this
  have val : (((s₀ : ValueShare) + s₁ + (c : ℕ)).val : ℤ) = (s₀ + s₁ + c) % (256 * 349707832321) := by
    rw [show (s₀ : ValueShare) + s₁ + (c : ℕ) = ((s₀ + s₁ + c : ℤ) : ValueShare) by push_cast; rfl, ZMod.val_intCast]
    norm_num
  rw [half, ky, ← Int.cast_natCast, ZMod.intCast_eq_intCast_iff]
  generalize ((s₀ : ValueShare) + s₁ + (c : ℕ)).val = w at val
  rw [abs_lt] at near
  have quotient : ((w : ℤ) + 64) / 128 =
      2 * v + 349707832321 * k + 2 * 349707832321 * (z + k₀ + k₁ - (s₀ + s₁ + c) / (256 * 349707832321)) := by omega
  unfold Int.ModEq
  push_cast
  rw [quotient]
  omega
/-- A phase that holds a constant shows it at coefficient 0. -/
theorem holds_at {y : RQ} {r cap B : ℝ} (h : HoldsConstant y r cap B) (c : 0 ≤ cap) (b : 0 ≤ B) :
    ∃ e : ℝ, |e| ≤ cap + B ∧ EqModOne (coefficients y 0) (r + e) := by
  obtain ⟨v, J, e, rfl, ⟨d, hd, aim⟩, size⟩ := h
  have Q : 0 ≤ B * realQ := mul_nonneg b (by norm_num [realQ])
  rw [finsum_eq_sum_of_fintype, ← Two.Rows.wide_sq] at size
  have size := le_of_pow_le_pow_left₀ two_ne_zero Q size
  obtain ⟨d', hd', aim'⟩ := Two.Actual.within_first (Two.Actual.within_red (u := e) (b := B)
    (by linarith [Two.Rows.le_wide e, Bind.norm_nonneg' e]))
  have none := Two.Actual.junk_misses (D := Bind.ones) (fun k h => if_neg (by omega)) J 0 (by decide)
  rw [ringElement, Bind.elt_ones, map_one, one_mul] at none
  rw [Fin.sum_univ_one] at hd hd'
  refine ⟨d 0 + d' 0, (abs_add_le ..).trans (add_le_add (abs_le_of_sq_le_sq hd c) (abs_le_of_sq_le_sq hd' b)), ?_⟩
  have := (aim 0).add (aim' 0)
  rw [map_add, map_add, Pi.add_apply, Pi.add_apply, none, Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply,
    Actual.coef_one, smul_eq_mul, mul_one, add_zero]
  simpa only [Pi.zero_apply, zero_add, add_assoc] using this

/-! ## The challenge times the opening key -/
variable {c : Challenge} {ok : Coefficients}
theorem scale_short (hc : ∀ k, |c k| ≤ 1) (h : ∀ i, |ok i| ≤ 1) (i) : |scale (n := 60) c ok i| ≤ 256 := by
  unfold scale ringMul
  refine (abs_sum_le_sum_abs _ univ).trans ((sum_le_card_nsmul _ _ (1 : ℤ) fun e _ => ?_).trans (by simp))
  rw [abs_mul]
  refine mul_le_one₀ ?_ (abs_nonneg _) (h _)
  split_ifs
  exacts [hc _, (abs_neg _).trans_le (hc _)]
theorem form_eq (hc : ∀ k, |c k| ≤ 1) (h : ∀ i, |ok i| ≤ 1) : form c (ringElement ok) = scale (n := 60) c ok 0 := by
  have := abs_le.1 (scale_short hc h 0)
  have wide : 1000 ≤ Q := by decide +kernel
  rw [form, Actual.turn_red, Actual.coef_red]
  refine congrArg _ ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩) <;> omega
theorem coef_challenge (c : Challenge) (k : Fin 256) : coefficients (challengeElement c) (k.castLE (by decide)) = c k := by
  have := Actual.turn_red c Bind.ones
  rw [ringElement, Bind.elt_ones, map_one, mul_one] at this
  rw [this, Actual.coef_red]
  refine congrArg _ ?_
  have a : (k.castLE (by decide) : Fin (60 * 256)).divNat = 0 := Fin.ext (Nat.div_eq_of_lt k.2)
  have b : (k.castLE (by decide) : Fin (60 * 256)).modNat = k := Fin.ext (Nat.mod_eq_of_lt k.2)
  rw [scale, a, b, ringMul, sum_eq_single 0 (fun e _ ne => ?_) (by simp)]
  · rw [if_pos (Fin.zero_le _), sub_zero]; exact mul_one _
  · refine mul_eq_zero_of_right _ (if_neg ?_)
    have := e.2
    have : e.val ≠ 0 := fun u => ne (Fin.ext u)
    simp only [finProdFinEquiv_apply_val, Fin.val_zero]
    omega
theorem good_short (h : GoodChallenge c) (k) : |c k| ≤ 1 := by
  obtain ⟨⟨o, rfl⟩, -⟩ := h; exact sampleInBall_abs o k
theorem good_unit (h : GoodChallenge c) : ∃ k, c k = 1 ∨ c k = -1 := by
  obtain ⟨k, m⟩ := card_pos.1 (h.2.2.2.2.symm ▸ (by decide : 0 < 49))
  have := abs_le.1 (good_short h k)
  have := (mem_filter.1 m).2
  exact ⟨k, by omega⟩
theorem good_ne (h : GoodChallenge c) : challengeElement c ≠ 0 := fun e => by
  obtain ⟨k, u⟩ := good_unit h
  have := coef_challenge c k
  rw [e, map_zero, Pi.zero_apply] at this
  rcases u with u | u <;> rw [u] at this <;> exact absurd this (by decide +kernel)

/-! ## A guess -/
theorem half_shift (x : ValueShare) : half (x + 128) = half x + 1 := by
  have lt := x.val_lt
  have one : (128 : ValueShare).val = 128 := ZMod.val_ofNat_of_lt (by norm_num)
  rw [half, half, ZMod.val_add, one, ← Nat.cast_succ, ZMod.natCast_eq_natCast_iff']
  generalize x.val = w at lt
  rw [show 2 ^ 8 * P4 = 256 * 349707832321 by norm_num] at lt ⊢
  omega
theorem half_fair (b : ValueShare) (k : ZMod 2) : mean (unif ValueShare) (fun x => ind (half (b + x) = k)) = 1 / 2 := by
  have same : mean (unif ValueShare) (fun x => ind (half (b + x) = k)) =
      mean (unif ValueShare) fun x => ind (¬ half (b + x) = k) := by
    rw [← mean_unif_equiv (Equiv.addRight 128)]
    refine congrArg _ (funext fun x => congrArg ind (propext ?_))
    rw [Equiv.coe_addRight, ← add_assoc, half_shift]
    generalize half (b + x) = t
    revert t k; decide
  have both : mean (unif ValueShare) (fun x => ind (half (b + x) = k)) +
      mean (unif ValueShare) (fun x => ind (¬ half (b + x) = k)) = 1 := by
    rw [← mean_add, ← mean_const (unif ValueShare) 1]
    exact congrArg _ (funext fun x => by by_cases h : half (b + x) = k <;> simp [ind, h])
  rw [← same, ← two_mul] at both
  exact (ENNReal.eq_div_iff (by norm_num) (by norm_num)).2 both
/-- Pads under two different names on each attempt make each reading a fair bit. -/
theorem guess_eq (view : Digest) {h h' : Attempt → Digest} (ne : ∀ a, h a ≠ h' a) (L : Finset Attempt)
    (b : Attempt → ValueShare) (k : Attempt → ZMod 2) : mean (unif (Digest × Attempt × Digest → ValueShare))
      (fun u => ind (∀ a ∈ L, half (b a + (u (view, a, h a) - u (view, a, h' a))) = k a)) = 1 / 2 ^ #L := by
  let f : (Digest × Attempt × Digest → ValueShare) →+ (Attempt → ValueShare) :=
    .mk' (fun u a => u (view, a, h a) - u (view, a, h' a)) fun u v => funext fun a => add_sub_add_comm ..
  have onto : Surjective f := fun t => ⟨fun x => if x.2.2 = h x.2.1 then t x.2.1 else 0, funext fun a => by
    simp [f, (ne a).symm]⟩
  have law := mean_map (unif _) f fun t => ind (∀ a ∈ L, half (b a + t a) = k a)
  rw [map_unif_onto f onto, ← Weights.each_unif] at law
  refine law.symm.trans ?_
  rw [← Reshare.Range.chance_eq, Reshare.Range.chance_each 56 (fun _ => unif ValueShare) fun a x => a ∈ L → half (b a + x) = k a,
    prod_congr rfl (g := fun a => if a ∈ L then (1 / 2 : ℝ≥0∞) else 1) fun a _ => ?_, prod_ite_mem, univ_inter, prod_const,
    one_div, one_div, ENNReal.inv_pow]
  split_ifs with m
  · simpa only [Reshare.Range.chance_eq, m, true_imp_iff] using half_fair (b a) (k a)
  · exact Reshare.Range.chance_eq_one _ fun _ _ u => (m u).elim

/-! ## The values are fair bits -/
theorem ternary_odd : ternary.map (Int.cast : ℤ → ZMod 2) = unif (ZMod 2) := by
  let f : ZMod 2 × ZMod 2 →+ ZMod 2 := AddMonoidHom.fst _ _ - AddMonoidHom.snd _ _
  let e : Bool ≃ ZMod 2 := finTwoEquiv.symm
  rw [ternary, PMF.map_comp, ← map_unif_onto f fun x => ⟨(x, 0), sub_zero x⟩, ← unif_map_equiv (e.prodCongr e), PMF.map_comp]
  exact congrArg (PMF.map · _) (funext (by decide))
theorem fair : Fair := fun n c b short free => by
  let f : (Fin 15360 → ZMod 2) →+ (Fin n → ZMod 2) := .mk' (fun v i => scale (n := 60) (c i) v 0) fun v w => funext fun i => by
    simp only [scale, ringMul, Pi.add_apply, mul_add, sum_add_distrib]
  have onto : Surjective f := fun t => by
    let A : Matrix (Fin n) (Fin 256) (ZMod 2) := .of fun i k => c i k
    have top : LinearMap.range A.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq
      ((LinearIndependent.rank_matrix (M := A) free).trans (Module.finrank_fintype_fun_eq_card _).symm)
    obtain ⟨w, rfl⟩ := LinearMap.range_eq_top.1 top t
    refine ⟨fun p : Fin (60 * 256) => w (0 - p.modNat), funext fun i => ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ← (Equiv.subLeft (0 : Fin 256)).sum_comp]
    simp only [f, AddMonoidHom.mk'_apply, scale, ringMul]
    refine sum_congr rfl fun e _ => ?_
    have back : (finProdFinEquiv (Fin.divNat (0 : Fin (60 * 256)), e)).modNat = e :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply _)
    rw [CharTwo.neg_eq, ite_self]
    exact congrArg₂ (· * ·) rfl (congrArg (fun k => w (0 - k)) back)
  have law : (rowsOk.secret.map fun v k => (v k : ZMod 2)).map f = unif (Fin n → ZMod 2) := by
    rw [← map_unif_onto f onto, ← Weights.each_unif 15360, ← ternary_odd]
    exact congrArg _ (Weights.each_push (fun _ => ternary) _).symm
  have one : (unif (Fin n → ZMod 2)).toOuterMeasure {b} = 1 / 2 ^ n := by
    simp
  rw [← one, ← law, PMF.map_comp, PMF.toOuterMeasure_map_apply]
  refine PMF.toOuterMeasure_apply_eq_of_inter_support_eq _ (Set.ext fun ok => and_congr_left fun m => ?_)
  have trit i : |ok i| ≤ 1 := Up.Sums.Wit.trit_small (Up.Sums.Wit.of_each m i)
  refine (forall_congr' fun i => ?_).trans funext_iff.symm
  rw [form_eq (short i) trit]
  refine Eq.congr_left ?_
  simp only [f, scale, ringMul, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_neg, Int.cast_id, comp_def,
    AddMonoidHom.mk'_apply]
end Graupel.Builds.Value
