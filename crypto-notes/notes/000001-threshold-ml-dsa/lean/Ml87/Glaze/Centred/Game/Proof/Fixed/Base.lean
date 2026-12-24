import Ml87.Glaze.Rime.Mldsa87.Proof.Figures.Samp
import Ml87.Glaze.Rime.Mldsa87.Proof.Figures.Spec
import Ml87.Glaze.Centred.Game.Proof.Fixed.Variance
import Ml87.Glaze.Centred.Game.Proof.Fixed.One
import Ml87.Glaze.Centred.Game.Proof.Fixed.UnderA
import Ml87.Glaze.Centred.Game.Proof.Fixed.UnderB
import Ml87.Glaze.Centred.Game.Proof.Fixed.UnderC
import Ml87.Glaze.Centred.Game.Proof.Fixed.UnderD
import Ml87.Glaze.Pingo.Scores.Proof.Product
import Ml87.Glaze.JointTest.Proof.NonceMatrix
-- A copy of `Glaze.Centred.Game.Proof.Fixed.Base` at the constants of ML-DSA-87.
/-! # The price of the integer draw at three variances -/
noncomputable section
namespace Glaze.Game.Fixed
open Finset Classical Real JointTest JointTest.Proof Third
open Common Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S Rime.Lemmas.Sampler.S.Cert Rime.Constants Rime.Mldsa87.Constants
open scoped ENNReal
set_option exponentiation.threshold 900

theorem close_under {a b n : ℕ} (b0 : 0 < b) (lo : 496 * b < a) (hi : a ≤ 496 * 4 ^ 12 * b) (h : Under ((a, b), n)) :
    SampClose a b (16384 : ℕ) (n / 2 ^ 131) (2 ^ (-23 : ℝ)) := by
  obtain ⟨r, hr, hm, h1, h2⟩ := cover a b b0 lo hi
  have b1 : (0 : ℝ) < b := Nat.cast_pos.2 b0
  obtain ⟨par, chi, db, -⟩ := cert_all r hr ((a : ℝ) / b) (by rw [le_div_iff₀ b1]; exact_mod_cast h1)
    (by rw [div_le_iff₀ b1]; exact_mod_cast h2)
  obtain ⟨g, hg, hgr⟩ := List.any_eq_true.1 (List.all_eq_true.1 cover_bool r hr)
  rw [Bool.and_eq_true, beq_iff_eq] at hgr
  have ok := groups_ok g hg
  rw [full, Bool.and_eq_true, hgr.1, ← hm] at ok
  rw [← hm] at par chi db
  have c := chiR_le _ _ _ (K.heavy_sound_of K.partB _ ok.1) (a / b) (Nat.div_pos (by omega) b0) ((a : ℝ) / b) Nat.cast_div_le
  refine Asm.asm_of Fix.sNear ladEx a b b0 par (WAll.weightsOK_all a b b0 (by omega) hi) (Fix.fixErr a b b0 par) _ _
    (S.core _ _ par) chi db (a / b + 1) ((Nat.lt_mul_div_succ a b0).le.trans_eq (mul_comm ..)) 16384 (by norm_num) le_rfl _ ?_
  have k := (Nat.cast_le (α := ℝ)).2 h
  simp only [boundAt] at k
  generalize chiU _ (a / b) = U at c k
  generalize linOf _ (a / b + 1) = L at k ⊢
  generalize chiR _ _ = x at c ⊢
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at k ⊢
  calc _ ≤ 16384 / 2 * 1.007 * (1.001 * (U / 2 ^ 264) + 1 / 2 ^ 118) + 16384 / 2 ^ 114 + 1.001 * (L : ℝ) / 2 ^ 104 := by linarith
    _ = (16384 * 1007 * (1001 * U + 1000 * 2 ^ 146) + 2000000 * 16384 * 2 ^ 150 + 2002000 * L * 2 ^ 160) / (2000000 * 2 ^ 264) := by
      ring
    _ ≤ n * (2000000 * 2 ^ 133) / (2000000 * 2 ^ 264) := div_le_div_of_nonneg_right k (by norm_num)
    _ = _ := by ring

namespace Third
def InRange (v : ℕ × ℕ) : Prop := 0 < v.2 ∧ v.2 ≤ 4 * v.1 ∧ v.1 ≤ 496 * 4 ^ 12 * v.2
instance : DecidablePred InRange := fun v => by unfold InRange; infer_instance
theorem InRange.pos {v : ℕ × ℕ} (h : InRange v) : 0 < (v.1 : ℝ) / v.2 :=
  div_pos (by exact_mod_cast (by have := h.1; have := h.2.1; omega : 0 < v.1)) (by exact_mod_cast h.1)
/-- The moment of one value at the variance `v`. -/
def moment (v : ℕ × ℕ) : ℝ≥0∞ := ∑' y : ℤ, ENNReal.ofReal (PV (blk v.1 v.2) y) ^ (16384 : ℝ) * gauss √(v.1 / v.2) 0 y ^ (1 - 16384 : ℝ)
def bounds : List ((ℕ × ℕ) × ℕ) := (groupsA ++ groupsB ++ groupsC ++ groupsD).flatMap (·.2)
theorem moment_le {v : ℕ × ℕ} {n : ℕ} (h : (v, n) ∈ bounds) (ok : InRange v) (lo : 496 * v.2 < v.1) :
    moment v ≤ .ofReal (exp (16383 * (n / 2 ^ 131))) := by
  obtain ⟨g, hg, hp⟩ := List.mem_flatMap.1 h
  have u : under g = true := by
    simp only [List.mem_append] at hg
    rcases hg with ((h | h) | h) | h
    exacts [underA g h, underB g h, underC g h, underD g h]
  have := (close_under ok.1 lo ok.2.2 (under_of u _ hp)).1
  rw [Nat.cast_ofNat, show (16384 - 1 : ℝ) = 16383 by norm_num] at this
  refine le_trans (le_of_eq (tsum_congr fun y => ?_)) this
  rw [gauss_DV ok.pos, div_eq_mul_inv, ← ENNReal.rpow_neg, neg_sub]

/-- The factor that the condition on a kept try costs. -/
def gain : ℝ≥0∞ := .ofReal (1 / (1 - voidCap))
theorem renyi_le {ι : Type} [Fintype ι] {p : PMF (ι → ℤ)} (v : ι → ℕ × ℕ) (e : ι → ℝ)
    (h : ∀ y, p y ≤ gain ^ 2 * ∏ i, ENNReal.ofReal (PV (blk (v i).1 (v i).2) (y i))) (m : ∀ i, moment (v i) ≤ .ofReal (exp (16383 * e i))) :
    renyi 16384 p (gaussVec fun i => √((v i).1 / (v i).2)) ≤ .ofReal (exp (16383 * (∑ i, e i + (2 : ℕ) * 2 ^ (-118.1 : ℝ)))) := by
  have c0 : 0 ≤ 1 / (1 - voidCap) := by unfold voidCap; norm_num
  have g : (gain ^ 2) ^ (16384 : ℝ) ≤ .ofReal (exp (16383 * ((2 : ℕ) * 2 ^ (-118.1 : ℝ)))) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm ((2 : ℕ) : ℝ), ENNReal.rpow_mul, ENNReal.rpow_natCast, gain,
      ENNReal.ofReal_rpow_of_nonneg c0 (by norm_num), mul_left_comm, exp_nat_mul, ENNReal.ofReal_pow (exp_pos _).le]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal void_pow) _
  rw [renyi_eq_sum]
  refine (ENNReal.tsum_le_tsum (g := fun y => (gain ^ 2) ^ (16384 : ℝ) * ∏ i, ENNReal.ofReal (PV (blk (v i).1 (v i).2) (y i)) ^ (16384 : ℝ) *
    gauss √((v i).1 / (v i).2) 0 (y i) ^ (1 - 16384 : ℝ)) fun y => ?_).trans ?_
  · refine (mul_le_mul_left (ENNReal.rpow_le_rpow (h y) (by norm_num)) _).trans (le_of_eq ?_)
    rw [gaussVec, indep_apply, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), prod_mul_distrib, mul_assoc,
      ENNReal.prod_rpow_of_nonneg (show (0 : ℝ) ≤ 16384 by norm_num), ENNReal.prod_rpow_of_ne_top fun _ _ => PMF.apply_ne_top _ _]
  rw [ENNReal.tsum_mul_left, Pingo.Scores.Proof.tsum_pi_prod fun i (y : ℤ) => ENNReal.ofReal (PV (blk (v i).1 (v i).2) y) ^ (16384 : ℝ) *
    gauss √((v i).1 / (v i).2) 0 y ^ (1 - 16384 : ℝ)]
  refine (mul_le_mul' g (prod_le_prod' fun i _ => m i)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← mul_sum]
  congr 2; ring

theorem kept_le {α : Type} {μ : PMF (Option α)} (h : μ none ≤ .ofReal voidCap) (d x : α) :
    (given μ (·.isSome)).map (·.getD d) x ≤ gain * μ (some x) := by
  have hv : μ.toOuterMeasure {y | ¬ (y.isSome = true)} ≤ .ofReal voidCap := by
    rwa [show {y : Option α | ¬ (y.isSome = true)} = {none} by ext y; cases y <;> simp, PMF.toOuterMeasure_apply_singleton]
  have h1 : voidCap < 1 := by unfold voidCap; norm_num
  have h0 : 0 ≤ voidCap := by unfold voidCap; positivity
  rw [PMF.map_apply, tsum_eq_single (some x) fun y hy => ?_]
  · simpa [gain] using Shared.GamesRime.given_le hv h0 h1 (some x)
  · cases y with
    | none =>
      have : given μ (·.isSome) none = 0 := by
        by_contra h; simpa using Shared.GamesRime.given_support hv h1 none h
      rw [this, ite_self]
    | some y => exact if_neg fun h => hy (by rw [h]; rfl)
theorem mass_le (B : Blk) : ∑' y, ENNReal.ofReal (PV B y) ≤ 1 := by
  obtain ⟨W, z, s⟩ := S.PV_fin B
  rw [tsum_eq_sum (s := W) fun y hy => by rw [z y hy, ENNReal.ofReal_zero], ← ENNReal.ofReal_sum_of_nonneg fun _ _ => Hop.PV_nonneg _ _, s,
    ENNReal.ofReal_one]

theorem map_le {α β : Type} (p : PMF α) {f : α → β} {b c} (h : ∀ a, f a = b → a = c) : p.map f b ≤ p c := by
  rw [PMF.map_apply, tsum_eq_single c fun a ha => if_neg fun e => ha (h a e.symm)]
  split_ifs
  exacts [le_rfl, zero_le]

/-- A draw whose polynomial 7 is replaced. -/
theorem put_le {p : PMF Nonce} {q : PMF (Fin 256 → ℤ)} {B B' : Fin 15 → Blk} (hB : ∀ j, j.val ≠ 7 → B j = B' j)
    (hp : ∀ n, p n ≤ gain * ∏ i, ENNReal.ofReal (PV (B i.divNat) (n i))) (hq : ∀ y, q y ≤ gain * ∏ c, ENNReal.ofReal (PV (B' 7) (y c))) (z : Nonce) :
    (p.bind fun n => q.map fun y i => if i.divNat.val = 7 then y i.modNat else n i) z ≤ gain ^ 2 * ∏ i, ENNReal.ofReal (PV (B' i.divNat) (z i)) := by
  let at' (c : Fin 256) : Fin (15 * 256) := finProdFinEquiv (7, c)
  have a1 (c) : (at' c).divNat = 7 := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (7, c))
  have a2 (c) : (at' c).modNat = c := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (7, c))
  let w (i : Fin (15 * 256)) (x : ℤ) : ℝ≥0∞ := if i.divNat.val = 7 ∨ x = z i then .ofReal (PV (B i.divNat) x) else 0
  have step (n) : p n * q.map (fun y (i : Fin (15 * 256)) => if i.divNat.val = 7 then y i.modNat else n i) z ≤ gain * q (z ∘ at') * ∏ i, w i (n i) := by
    by_cases c : ∀ i : Fin (15 * 256), i.divNat.val = 7 ∨ n i = z i
    · rw [mul_right_comm]
      refine mul_le_mul' ((hp n).trans_eq (congrArg _ (prod_congr rfl fun i _ => (if_pos (c i)).symm))) ?_
      refine map_le q fun y e => funext fun c => ?_
      rw [Function.comp_apply, ← e]
      simp only [a1, a2]; exact (if_pos rfl).symm
    · rw [show q.map _ z = 0 from by_contra fun u => c fun i => by
        obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 u
        by_cases a : i.divNat.val = 7
        exacts [.inl a, .inr (if_neg a).symm], mul_zero]
      exact zero_le
  rw [PMF.bind_apply]
  refine (ENNReal.tsum_le_tsum step).trans ?_
  rw [ENNReal.tsum_mul_left, Pingo.Scores.Proof.tsum_pi_prod w, pow_two, mul_assoc, mul_assoc]
  refine mul_le_mul_right ((mul_le_mul_left (hq _) _).trans ?_) _
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin (15 * 256) => i.divNat.val = 7) fun i => ∑' x, w i x,
    ← prod_filter_mul_prod_filter_not univ fun i : Fin (15 * 256) => i.divNat.val = 7, ← mul_assoc]
  refine mul_le_mul' (mul_le_of_le_of_le_one (le_of_eq ?_) (prod_le_one' fun i hi => ?_)) (prod_le_prod' fun i hi => le_of_eq ?_)
  · refine prod_bij (fun c _ => at' c) (fun c _ => mem_filter.2 ⟨mem_univ _, congrArg Fin.val (a1 c)⟩) (fun a _ b _ e => by rw [← a2 a, e, a2]) (fun i hi => ?_) fun c _ => by rw [a1]; rfl
    refine ⟨i.modNat, mem_univ _, ?_⟩
    rw [show at' i.modNat = finProdFinEquiv (i.divNat, i.modNat) from congrArg (fun j => finProdFinEquiv (j, i.modNat)) (Fin.ext (mem_filter.1 hi).2.symm)]
    exact finProdFinEquiv.apply_symm_apply i
  · simp only [w, (mem_filter.1 hi).2, true_or, if_true]
    exact mass_le _
  · have a := (mem_filter.1 hi).2
    simp only [w, a, false_or, hB _ a]
    rw [tsum_eq_single (z i) fun x hx => if_neg hx, if_pos rfl]

variable {ρ : Row}
theorem sampled_le (fit : Rime.Mldsa87.Constants.Fits (Spec.variance ρ 0) (Spec.variance ρ 2)) (z : Nonce) : Spec.sampled ρ z ≤
    gain ^ 2 * ∏ i, let v := Spec.variance ρ (Spec.part ρ i.divNat); ENNReal.ofReal (PV (blk v.1 v.2) (z i)) := by
  let B (b) := blk (Spec.variance ρ b).1 (Spec.variance ρ b).2
  let p := (Rime.Mldsa87.sampLaw (Spec.variance ρ 0) (Spec.variance ρ 2)).map (partsEquiv ℤ).symm
  have hp (n) : p n ≤ gain * ∏ i : Fin (15 * 256), ENNReal.ofReal (PV (B (if i.divNat.val < 7 then 0 else 2)) (n i)) := by
    rw [JointTest.Proof.map_equiv_apply, Equiv.symm_symm]
    refine (sampLaw_le fit.1 _).trans (mul_le_mul_right ((some_le fit.1 _).trans_eq ?_) _)
    rw [ENNReal.ofReal_mul (prod_nonneg fun _ _ => Hop.PV_nonneg _ _), ENNReal.ofReal_prod_of_nonneg fun _ _ => Hop.PV_nonneg _ _,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => Hop.PV_nonneg _ _, prod_split (a := 7 * 256) (b := 8 * 256) rfl]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i _ => by rw [if_pos (by have := i.2; simp only [Fin.coe_divNat]; omega)]; rfl)
      (prod_congr rfl fun i _ => by rw [if_neg (by simp only [Fin.coe_divNat]; omega)]; rfl)
  by_cases c : ρ.dev₀ = 0
  · have e : Spec.sampled ρ = p := by
      simp only [Spec.sampled, c, if_true, p, Rime.Mldsa87.sampLaw, PMF.map_comp]; rfl
    have g1 : 1 ≤ gain := ENNReal.one_le_ofReal.2 (by unfold voidCap; norm_num)
    rw [e]
    refine (hp z).trans (mul_le_mul' (le_self_pow g1 two_ne_zero) (le_of_eq (prod_congr rfl fun i _ => ?_)))
    simp only [Spec.part, c, B, ne_eq, not_true, and_false, if_false]
  refine le_trans (le_of_eq ?_) (put_le (B := fun j => B (if j.val < 7 then 0 else 2)) (B' := fun j => B (Spec.part ρ j)) (q := (given ((Common.unif _).map (Spec.tryOne (Spec.variance ρ 1))) (·.isSome)).map (·.getD 0))
    (fun j hj => by simp [Spec.part, hj]) hp (fun y => (kept_le (one_law _ ▸ one_none _) 0 y).trans (mul_le_mul_right ?_ _)) z)
  · refine congrFun (congrArg DFunLike.coe ?_) z
    simp only [Spec.sampled, c, if_false, p, Rime.Mldsa87.sampLaw, PMF.map_comp, PMF.bind_map]; rfl
  · rw [one_law, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => Hop.PV_nonneg _ _, show Spec.part ρ 7 = 1 by simp [Spec.part, c]]
    exact one_some _ y

theorem small : ∀ ρ ∈ rows, Rime.Mldsa87.Constants.Fits (Spec.variance ρ 0) (Spec.variance ρ 2) ∧ (∀ b, InRange (Spec.variance ρ b) ∧ 496 * (Spec.variance ρ b).2 < (Spec.variance ρ b).1) ∧
    ∃ a ∈ bounds, a.1 = Spec.variance ρ 0 ∧ ∃ b ∈ bounds, b.1 = Spec.variance ρ 1 ∧ ∃ c ∈ bounds, c.1 = Spec.variance ρ 2 ∧
      256 * ∑ p, ![a.2, b.2, c.2] (Spec.part ρ p) + 2 ^ 14 ≤ 690000000000000 := by
  unfold Rime.Mldsa87.Constants.Fits; decide +kernel
end Third

theorem baseProgram : BaseProgram := by
  intro ρ hρ
  obtain ⟨fit, ok, ⟨_, a⟩, ha, rfl, ⟨_, b⟩, hb, rfl, ⟨_, c⟩, hc, rfl, sum⟩ := small ρ hρ
  have m (j : Fin 3) : moment (Spec.variance ρ j) ≤ .ofReal (exp (16383 * ((![a, b, c] j : ℕ) / 2 ^ 131))) :=
    moment_le (by fin_cases j; exacts [ha, hb, hc]) (ok j).1 (ok j).2
  have fig : (690000000000000 : ℝ) / 2 ^ 131 ≤ 2 ^ (-81.7 : ℝ) := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) (by
    rw [← rpow_natCast ((2 : ℝ) ^ (-81.7 : ℝ)), ← rpow_mul zero_le_two, show (-81.7 * (10 : ℕ) : ℝ) = -(817 : ℕ) by norm_num,
      rpow_neg zero_le_two, rpow_natCast]; norm_num)
  rw [show ρ.devs = _ from funext fun i => dev_root hρ i.divNat]
  refine (renyi_le _ _ (sampled_le fit) fun i => m _).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2
    (mul_le_mul_of_nonneg_left (le_trans ?_ fig) (by norm_num))))
  have u : (2 : ℝ) ^ (-118.1 : ℝ) ≤ 2⁻¹ ^ 118 := by
    rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two]; exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have s := (Nat.cast_le (α := ℝ)).2 sum
  have e : ∑ i : Fin (15 * 256), ((![a, b, c] (Spec.part ρ i.divNat) : ℕ) : ℝ) = 256 * ∑ p, (![a, b, c] (Spec.part ρ p) : ℕ) := by
    refine (finProdFinEquiv.symm.sum_comp fun y : Fin 15 × Fin 256 => ((![a, b, c] (Spec.part ρ y.1) : ℕ) : ℝ)).trans ?_
    simp [Fintype.sum_prod_type, mul_sum]
  rw [← sum_div, e]
  push_cast at s ⊢
  linarith

end Glaze.Game.Fixed
