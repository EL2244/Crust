import Fips204.Statement.Derived
import Fips204.Proof.SamplersTable
import Fips204.Proof.SamplersBall
import Fips204.Proof.SamplersRates
import Fips204.Proof.Derived.Congr
/-! # The samplers' terms of the loss at the least bounds -/
noncomputable section
namespace Fips204
open Finset Common Fips204.Count
open scoped ENNReal

theorem toOuter_eq_pr {β : Type} [Fintype β] [Nonempty β] (P : β → Prop) :
    (unif β).toOuterMeasure {o | P o} = pr P := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype, pr, div_eq_mul_inv]
  simp only [Set.indicator, unif, PMF.uniformOfFintype_apply]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

/-- RejBoundedPoly reads H at its input alone. -/
theorem rejBoundedPoly_at (p : Params) {X X' : Xof} (b : Bound) {y y' : Bytes} (e : X.H y = X'.H y') :
    rejBoundedPoly p X b y = rejBoundedPoly p X' b y' := by simp only [rejBoundedPoly, Xof.h, e]

theorem ballFails_eq (b : Bound) : ballFails b = (ballOn ml65 b 1024 [] none).toReal := by
  rw [ballFails, toOuter_eq_pr, ballOn, onBytes, map_pr]
  simp only [Option.map_eq_none_iff]
  rfl

/-- The input of ExpandS's polynomial r at rho' = 0. -/
def zeroPoint (r : ℕ) : Bytes := List.replicate 64 0 ++ integerToBytes r 2
theorem zeroPoint_byte (r : ℕ) (hr : r < 256) : ((zeroPoint r).getD 64 0).val = r := by
  have l : (List.replicate 64 (0 : Fin 256)).length = 64 := by simp
  rw [zeroPoint, List.getD_append_right _ _ _ _ (by omega), l, Nat.sub_self, integerToBytes_two]
  simp only [List.getD_cons_zero, Fin.val_ofNat]; omega

theorem keyFails_le (b : Bound) : ENNReal.ofReal (keyFails b) ≤ 11 * boundedOn ml65 b 1024 [] none := by
  rw [keyFails, toOuter_eq_pr, ENNReal.ofReal_toReal (by
    rw [pr]; exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by exact_mod_cast Fintype.card_ne_zero))]
  let X (T : Fin 11 → Long) : Xof :=
    ⟨fun x i => if h : i < 1024 then T (Fin.ofNat 11 (x.getD 64 0).val) ⟨i, h⟩ else 0, fun _ _ => 0⟩
  have each (r : Fin 11) : pr (fun T : Fin 11 → Long => rejBoundedPoly ml65 (X T) b (zeroPoint r) = none) =
      boundedOn ml65 b 1024 [] none := by
    have e := pr_points (fun _ : Unit => r) (fun _ _ _ => rfl)
      fun _ (o : Long) => rejBoundedPoly ml65 ⟨fun _ => stream o, fun _ => stream o⟩ b [] = none
    simp only [forall_const, Fintype.prod_unique] at e
    rw [boundedOn, onBytes, map_pr]
    simp only [Option.map_eq_none_iff]
    rw [← e]
    congr 1; funext T
    rw [rejBoundedPoly_at ml65 b (X' := ⟨fun _ => stream (T r), fun _ => stream (T r)⟩) (y' := []) ?_]
    funext i
    simp only [X, stream, zeroPoint_byte r (by omega)]
    rw [show (Fin.ofNat 11 r.val : Fin 11) = r from Fin.ext (Nat.mod_eq_of_lt r.isLt)]
  calc pr (fun T : Fin 11 → Long => expandS ml65 (X T) b (List.replicate 64 0) = none)
      ≤ ∑ r : Fin 11, pr (fun T : Fin 11 → Long => rejBoundedPoly ml65 (X T) b (zeroPoint r) = none) := by
        refine pr_le fun T h => ?_
        cases h1 : every fun r : Fin ml65.l => rejBoundedPoly ml65 (X T) b (List.replicate 64 0 ++ integerToBytes r 2) with
        | none =>
          obtain ⟨r, hr⟩ := every_none h1
          exact ⟨⟨r, r.isLt.trans_le (by decide)⟩, hr⟩
        | some s1 =>
          cases h2 : every fun r : Fin ml65.k => rejBoundedPoly ml65 (X T) b
              (List.replicate 64 0 ++ integerToBytes (r + ml65.l) 2) with
          | none =>
            obtain ⟨r, hr⟩ := every_none h2
            exact ⟨⟨r + 5, by have := r.isLt; simp only [ml65] at this; omega⟩, hr⟩
          | some s2 =>
            simp only [expandS, h1, h2] at h
            cases h
    _ = 11 * boundedOn ml65 b 1024 [] none := by
        simp only [each, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

theorem keyFails_least : keyFails Bound.least ≤ 11 / 2 ^ 256 := by
  have h := keyFails_le Bound.least
  have e := (Count.boundedExact ml65 (.inr (.inl rfl)) Bound.least 1024 [] (by decide)).1
  have r := ((Count.rare.2.2.2 481 le_rfl).1)
  have e' : boundedOn ml65 Bound.least 1024 [] none ≤ 1 / 2 ^ 256 := by
    rw [e]; convert r using 2
    · funext _; rfl
    · rfl
  have t : ENNReal.ofReal (keyFails Bound.least) ≤ ENNReal.ofReal (11 / 2 ^ 256) := by
    refine h.trans ((show 11 * boundedOn ml65 Bound.least 1024 [] none ≤ 11 * (1 / 2 ^ 256) by gcongr).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    simp [div_eq_mul_inv]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 t

theorem ballFails_least : ballFails Bound.least ≤ 1 / 2 ^ 340 := by
  rw [ballFails_eq]
  have e := (Count.ballExact ml65 (.inr (.inl rfl)) Bound.least 1024 [] (by decide) (by decide)).1
  have r := (Count.rare.1 221 le_rfl).2.1
  have e' : ballOn ml65 Bound.least 1024 [] none ≤ 1 / 2 ^ 340 := by rw [e]; exact r
  calc (ballOn ml65 Bound.least 1024 [] none).toReal ≤ ((1 : ℝ≥0∞) / 2 ^ 340).toReal :=
        ENNReal.toReal_mono (by simp) e'
    _ = 1 / 2 ^ 340 := by simp

set_option exponentiation.threshold 600 in
theorem lossSize : LossSize := by
  intro G qH qS hH hS
  have hk := keyFails_least
  have hb := ballFails_least
  have b0 : 0 ≤ ballFails Bound.least := ENNReal.toReal_nonneg
  have H : (qH : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hH
  have S : (qS : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hS
  have tries : Bound.least.tries = 814 := rfl
  simp only [loss, tries]
  push_cast
  have t : (11 : ℝ) / 2 ^ 256 + (2 ^ 64) ^ 2 / 2 ^ 256 + ((2 ^ 64) * 814 + 2 ^ 128 + 1) * (1 / 2 ^ 340) +
      (2 ^ 128 + 2 ^ 64 + 1) * (2 / 2 ^ 256 + (11 + 2 ^ 64) / 2 ^ 512) ≤ 1 / 2 ^ 126 := by norm_num
  calc _ ≤ matrixFails G Bound.least + 11 / 2 ^ 256 + (2 ^ 64) ^ 2 / 2 ^ 256 +
        ((2 ^ 64) * 814 + 2 ^ 128 + 1) * (1 / 2 ^ 340) +
        (2 ^ 128 + 2 ^ 64 + 1) * (2 / 2 ^ 256 + (11 + 2 ^ 64) / 2 ^ 512) := by gcongr
    _ ≤ _ := by linarith

end Fips204
