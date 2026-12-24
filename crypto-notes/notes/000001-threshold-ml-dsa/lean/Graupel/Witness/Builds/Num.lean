import Common.Tools.Mean
import Graupel.Proof.Top.LiveSumsNum
import Graupel.Proof.TwoUpFitSum
import Graupel.Proof.RealRing
import Graupel.Witness.Builds.Spec
/-! # Graupel: the arithmetic of the reading, and the chance of a guess -/
noncomputable section
namespace Graupel.Builds
open Classical Finset Function Common Graupel.Live
open scoped ENNReal
variable {E : Evaluator}

/-! ## The reading -/
theorem smudge_near (d : Noise) (m : ℕ) (x : ZQ) (u : NoiseBytes) :
    ∃ k : ℤ, |(smudge E d m x u : ℝ) - added E d m x u - m * (x.val / Q + k)| ≤ 1 / 512 := by
  obtain ⟨k, hk⟩ := E.scaled_near d.bits m x
  have two : (1024 : ℝ) ≤ 2 ^ d.bits := by cases d <;> norm_num [Noise.bits]
  have pos : (0 : ℝ) < 2 ^ d.bits := by positivity
  refine ⟨k, ?_⟩
  rw [added, sub_sub_cancel, div_sub' pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos]
  linarith
theorem big : (2 : ℝ) ^ 166 ≤ (Q : ℕ) := by norm_num [Graupel.Q, primes, Fin.prod_univ_succ]
theorem q_mod : Q % 3 = 1 := by decide +kernel
/-- Two noisy shares whose sum is X up to a small error, where X + u is minus a third of y. -/
theorem third_eq {x₀ x₁ X u : ZQ} {n₀ n₁ : NoiseBytes} {e : ℝ} {y : ℤ} {t : ℕ} (aim : EqModOne (x₀ + x₁ - X) (0 + e))
    (small : |(2 ^ 11 : ℕ) * e| ≤ 1 / 4) (thrice : 3 * (X + u) = -y) (short : |y| ≤ 2 ^ 20)
    (calm : |added E .lock (2 ^ 11) x₀ n₀ + added E .lock (2 ^ 11) x₁ n₁| ≤ 20) :
    third ((smudge E .lock (2 ^ 11) x₀ n₀ : ZMod (2 ^ 11)) + smudge E .lock (2 ^ 11) x₁ n₁ + (128 * t : ℕ) +
      (2 ^ 11 * u.val / Q : ℕ)) = y := by
  obtain ⟨k₀, h₀⟩ := smudge_near (E := E) .lock (2 ^ 11) x₀ n₀
  obtain ⟨k₁, h₁⟩ := smudge_near (E := E) .lock (2 ^ 11) x₁ n₁
  have one := ((Proof.Up.aims_val x₀).add (Proof.Up.aims_val x₁)).add (Proof.Up.aims_val u)
  have two := aim.add (Proof.Up.aims_val (X + u))
  rw [show x₀ + x₁ - X + (X + u) = x₀ + x₁ + u by ring] at two
  obtain ⟨z, hz⟩ := one.differ two
  rw [← q6] at hz
  obtain ⟨k, hk⟩ : (Q : ℤ) ∣ 3 * ((X + u).val : ℤ) + y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val, thrice, neg_add_cancel]
  have pos : (0 : ℝ) < (Q : ℕ) := lt_of_lt_of_le (by positivity) big
  have hk' : 3 * (((X + u).val : ℝ) / (Q : ℕ)) = k - y / (Q : ℕ) := by
    have : 3 * ((X + u).val : ℝ) + y = (Q : ℕ) * k := by exact_mod_cast hk
    field_simp; linarith
  have tiny : |(y : ℝ) / (Q : ℕ)| ≤ 1 / 2 ^ 100 := by
    rw [abs_div, abs_of_pos pos, div_le_iff₀ pos]
    have : |(y : ℝ)| ≤ 2 ^ 20 := by exact_mod_cast short
    linarith [big]
  have floor : ((2 ^ 11 * u.val / Q : ℕ) : ℝ) ≤ 2 ^ 11 * (u.val / (Q : ℕ)) ∧
      2 ^ 11 * (u.val / (Q : ℕ) : ℝ) < (2 ^ 11 * u.val / Q : ℕ) + 1 := by
    have a := Nat.cast_div_le (α := ℝ) (m := 2 ^ 11 * u.val) (n := Q)
    have b : 2 ^ 11 * u.val < Q * (2 ^ 11 * u.val / Q + 1) := Nat.lt_mul_div_succ _ (by exact_mod_cast pos)
    have b' : (2 : ℝ) ^ 11 * u.val < (Q : ℕ) * ((2 ^ 11 * u.val / Q : ℕ) + 1) := by exact_mod_cast b
    refine ⟨a.trans_eq (by push_cast; ring), ?_⟩
    rw [← mul_div_assoc, div_lt_iff₀ pos]; linarith
  generalize (2 ^ 11 * u.val / Q : ℕ) = c at *
  generalize smudge E .lock (2 ^ 11) x₀ n₀ = s₀ at *
  generalize smudge E .lock (2 ^ 11) x₁ n₁ = s₁ at *
  have near : |3 * (s₀ + s₁ + c) - 2048 * k - 6144 * (z + k₀ + k₁)| < (64 : ℤ) := by
    rw [← Int.cast_lt (R := ℝ)]
    push_cast at *
    rw [abs_le] at h₀ h₁ small calm tiny
    rw [abs_lt]
    constructor <;> nlinarith [h₀.1, h₀.2, h₁.1, h₁.2, small.1, small.2, calm.1, calm.2, tiny.1, tiny.2, floor.1, floor.2]
  have ky : (y : ZMod 3) = k := by
    have := congrArg (Int.cast : ℤ → ZMod 3) hk
    push_cast at this
    rwa [show (3 : ZMod 3) = 0 from rfl, zero_mul, zero_add, ← ZMod.natCast_mod Q 3, q_mod, Nat.cast_one, one_mul] at this
  have val : (((s₀ : ZMod (2 ^ 11)) + s₁ + (128 * t : ℕ) + (c : ℕ)).val : ℤ) = (s₀ + s₁ + 128 * t + c) % 2048 := by
    rw [show (s₀ : ZMod (2 ^ 11)) + s₁ + (128 * t : ℕ) + (c : ℕ) = ((s₀ + s₁ + 128 * t + c : ℤ) : ZMod (2 ^ 11)) by push_cast; rfl,
      ZMod.val_intCast]
    rfl
  rw [third, ky, ← Int.cast_natCast, ZMod.intCast_eq_intCast_iff]
  generalize ((s₀ : ZMod (2 ^ 11)) + s₁ + (128 * t : ℕ) + (c : ℕ)).val = w at val
  rw [abs_lt] at near
  have quotient : (3 * (w : ℤ) + 64) / 128 = 16 * k + 48 * (z + k₀ + k₁ - (s₀ + s₁ + 128 * t + c) / 2048) + 3 * t := by omega
  unfold Int.ModEq
  push_cast
  rw [quotient]
  omega

/-! ## The product -/
theorem dot_add {S : Type} [CommRing S] (a : LockRow S) (v w : Vec 4 S) (i) : lockDot a (v + w) i = lockDot a v i + lockDot a w i := by
  simp only [lockDot, ringMul, Pi.add_apply, mul_add, sum_add_distrib]
theorem dot_smul (a : LockRow ZQ) (c : ZQ) (v : Vec 4 ZQ) (i) : lockDot a (c • v) i = c * lockDot a v i := by
  simp only [lockDot, ringMul, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]
/-- The product of a matrix with the lock's coefficients of a ring element, as a linear map. -/
def along (B : LockMatrix) (π : LockPlace) : RQ →ₗ[ZQ] ZQ where
  toFun x := lockProduct B (lockColumns (coefficients x)) π
  map_add' x y := by rw [map_add, Proof.Two.Up.columns_add]; exact dot_add ..
  map_smul' c x := by rw [map_smul, Proof.Two.Up.columns_smul]; exact dot_smul ..
theorem along_element (B π) (ok : Coefficients) : along B π (ringElement ok) = product B ok π := by
  show lockProduct B (lockColumns (coefficients _)) π = _
  rw [Proof.Actual.coef_red]
  simp only [lockProduct, product, lockDot, ringMul, lockColumns]
  push_cast
  refine sum_congr rfl fun c _ => sum_congr rfl fun e _ => ?_
  split_ifs <;> simp
theorem product_short (B π) {ok : Coefficients} (h : ∀ i, |ok i| ≤ 1) : |product B ok π| ≤ 2 ^ 20 := by
  have entry (x : ZP) : |x.valMinAbs| ≤ 1024 := by
    have := ZMod.natAbs_valMinAbs_le x
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this.trans (by decide)
  have col (i) : |lockColumns ok i| ≤ 1 := by unfold lockColumns; split_ifs; exacts [h _, by simp]
  unfold product lockDot ringMul
  refine (abs_sum_le_sum_abs _ univ).trans ((sum_le_card_nsmul _ _ (256 * 1024 : ℤ) fun c _ => (abs_sum_le_sum_abs _ univ).trans
    ((sum_le_card_nsmul _ _ (1024 : ℤ) fun e _ => ?_).trans (by simp))).trans (by simp))
  rw [abs_mul]
  refine (mul_le_mul (b := 1024) ?_ (col _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  split_ifs
  exacts [entry _, (abs_neg _).trans_le (entry _)]
theorem encode_pair (j uk π) : ∃ t, encodeString pair.signers j uk π = 128 * t := by
  have two : #pair.signers = 2 := by decide
  simp only [encodeString, two]
  split_ifs
  all_goals first | omega | exact ⟨_, mul_comm ..⟩ | exact ⟨0, rfl⟩

/-! ## A guess -/
theorem third_few (k : ZMod 3) : #{x | third x = k} ≤ 688 := by revert k; decide +kernel
theorem places : #{π : LockPlace | π.val < 128} = 128 ∧ #{π : LockPlace | ¬ π.val < 128} = 16384 - 128 := by
  have one : #{π : LockPlace | π.val < 128} = 128 := by rw [Fin.card_filter_val_lt]; rfl
  have := card_filter_add_card_filter_not (s := (univ : Finset LockPlace)) fun π => π.val < 128
  rw [one, card_univ, Fintype.card_fin] at this
  exact ⟨one, by omega⟩
theorem guess_le {X : Type} [Fintype X] [DecidableEq X] {x₀ x₁ : X} (ne : x₀ ≠ x₁) (c : LockShare) (k : LockPlace → ZMod 3) :
    (unif (X → LockShare)).map (fun u => ∀ π : LockPlace, π.val < 128 → third (c π + u x₀ π - u x₁ π) = k π) True ≤
      (688 / 2048) ^ 128 := by
  let e : (X → LockShare) ≃ (X → LockShare) :=
    ⟨fun u => update u x₀ (c + u x₀ - u x₁), fun u => update u x₀ (u x₀ + u x₁ - c),
      fun u => by simp [update_of_ne ne.symm], fun u => by simp [update_of_ne ne.symm]⟩
  let A (π : LockPlace) : Finset (ZMod (2 ^ 11)) := if π.val < 128 then univ.filter (third · = k π) else univ
  have law : ((unif (X → LockShare)).map e).map (· x₀) = unif LockShare := by
    rw [unif_map_equiv, ← unif_map_equiv (Equiv.funSplitAt x₀ LockShare).symm, unif_prod, PMF.map_comp, PMF.map_bind]
    simp only [PMF.map_comp, comp_def, Equiv.funSplitAt_symm_apply, dif_pos]
    exact (congrArg _ (funext fun a => PMF.map_const ..)).trans (PMF.bind_pure _)
  have same : (unif (X → LockShare)).map (fun u => ∀ π : LockPlace, π.val < 128 → third (c π + u x₀ π - u x₁ π) = k π) =
      (unif LockShare).map (· ∈ Fintype.piFinset A) := by
    rw [← law, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun u => propext ?_)
    simp only [comp_def, e, Equiv.coe_fn_mk, update_self, Fintype.mem_piFinset, A]
    refine forall_congr' fun π => ?_
    split_ifs with h <;> simp [h]
  rw [same, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_apply]
  have count : Fintype.card ((· ∈ Fintype.piFinset A) ⁻¹' {True} : Set LockShare) ≤ 688 ^ 128 * 2048 ^ (16384 - 128) := by
    rw [Fintype.card_of_subtype (Fintype.piFinset A) (by simp), Fintype.card_piFinset]
    refine (prod_le_prod' (g := fun π : LockPlace => if π.val < 128 then 688 else 2048) fun π _ => ?_).trans_eq ?_
    · simp only [A]; split_ifs; exacts [third_few _, by simp]
    · rw [prod_ite, prod_const, prod_const, places.1, places.2]
  have all : Fintype.card LockShare = 2048 ^ 128 * 2048 ^ (16384 - 128) := by
    rw [← pow_add, Fintype.card_fun, ZMod.card, Fintype.card_fin, show 2 ^ 11 = 2048 from rfl, show 64 * 256 = 128 + (16384 - 128) from rfl]
  generalize 2048 ^ (16384 - 128) = n at count all
  have pos : n ≠ 0 := by
    rintro rfl
    exact Fintype.card_ne_zero (all.trans (mul_zero _))
  rw [all]
  refine (ENNReal.div_le_div_right (Nat.cast_le.2 count) _).trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
    ENNReal.mul_div_mul_right _ _ (Nat.cast_ne_zero.2 pos) (ENNReal.natCast_ne_top _), div_eq_mul_inv, div_eq_mul_inv, mul_pow,
    ENNReal.inv_pow]
theorem guess_small : (688 / 2048 : ℝ≥0∞) ^ 128 ≤ .ofReal (2 ^ (-201 : ℝ)) := by
  rw [show (688 / 2048 : ℝ≥0∞) = .ofReal (688 / 2048) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat], ← ENNReal.ofReal_pow (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_neg zero_le_two, show (201 : ℝ) = (201 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num
end Graupel.Builds
