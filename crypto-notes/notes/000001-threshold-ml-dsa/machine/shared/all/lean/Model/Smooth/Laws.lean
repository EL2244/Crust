import Model.Smooth.PoissonR
import Model.Smooth.Laws1
import Model.Smooth.PD
import Model.Iface
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 1000
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo Skel.prodF List.range

open Skel (Dist)
open Sig.Real (ofRat)

/-- The part of the coefficient at place n. -/
def partOf (n : Nat) : Nat := if n < 1280 then 0 else 1
/-- The nominal variance of the sum of f + 1 dithers of specs/moulin-majority.md, section 7.2: 13.2² (f + 1) ‖weights‖². -/
def tEq (f n : Nat) : Rat := 17424 / 100 * ((f + 1 : Nat) : Rat) * ((Gauss.sq (Gauss.dith f (partOf n)) : Nat) : Rat)
noncomputable def tE (f n : Nat) : ℝ := ofRat (tEq f n)
/-- σ_W², the nominal variance of Chain(13). -/
def tWq : Rat := 17424 / 100 * ((Gauss.sq (Gauss.plain 13) : Nat) : Rat)
noncomputable def tW : ℝ := ofRat tWq
def FE : Rat := 1 + 2 / (3 * 2 ^ 81)
def FW : Rat := 1 + 2 / (3 * 2 ^ 99)

theorem partOf_lt (n : Nat) : partOf n < 2 := by unfold partOf; split <;> omega

theorem ditherPar_eq {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 63) (n : Nat) : E2E.ditherPar f n =
    ((Gauss.entry f (partOf n)).1, (Gauss.entry f (partOf n)).2.1 * 2 ^ (Gauss.entry f (partOf n)).2.2) := by
  obtain ⟨j, rfl⟩ : ∃ j, f = j + 1 := ⟨f - 1, by omega⟩
  have := rule_eq j (by omega)
  unfold E2E.ditherPar partOf
  split
  · exact this.1
  · exact this.2

theorem pm_ditherLaw {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 63) (n : Nat) (y : Int) :
    pm (E2E.ditherLaw f n) y = Gauss.law (Gauss.dith f (partOf n)) y := by
  have hm : 1 ≤ (Gauss.entry f (partOf n)).1 := by
    obtain ⟨j, rfl⟩ : ∃ j, f = j + 1 := ⟨f - 1, by omega⟩
    exact (Gauss.dithers_ok j (by omega) _ (partOf_lt n)).1.1
  have h := pm_chain (E2E.ditherPar f n).1 (E2E.ditherPar f n).2 (by rw [ditherPar_eq h1 h2]; exact hm) y
  refine Eq.trans h ?_
  rw [ditherPar_eq h1 h2]; rfl

theorem pm_sumDither {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 63) (n : Nat) (y : Int) :
    pm (E2E.sumDither f n) y = Gauss.sumLaw (Gauss.dith f (partOf n)) f y :=
  pm_sum _ _ (pm_ditherLaw h1 h2 n) f y

theorem pm_wideLaw (y : Int) : pm E2E.wideLaw y = Gauss.law (Gauss.plain 13) y := by
  have e : E2E.wideLaw = wl E2E.gaussLaw (fun i => chainA (i + 1)) (12 + 1) := by
    unfold E2E.wideLaw wl; congr 1; funext G
    unfold chainVal; rw [Int.zero_mul, Int.add_zero]
  rw [e]; exact pm_plain 12 y

theorem s2_eq : ofRat (17424 / 100) = (Gauss.s2 : ℝ) := by
  rw [Real.ofRat_div]; rfl

theorem tE_eq (f n : Nat) : tE f n = ((f + 1 : Nat) : ℝ) * Gauss.var (Gauss.dith f (partOf n)) := by
  unfold tE tEq Gauss.var
  rw [Real.ofRat_mul, Real.ofRat_mul, s2_eq, Real.ofRat_natCast, Real.ofRat_natCast]
  grind

theorem tW_eq : tW = Gauss.var (Gauss.plain 13) := by
  unfold tW tWq Gauss.var
  rw [Real.ofRat_mul, s2_eq, Real.ofRat_natCast]

theorem tE_pos (f n : Nat) : 0 < tE f n := by
  rw [tE_eq]; exact Noise.mul_pos' (Noise.cast_pos (by omega)) (Gauss.var_pos _)
theorem tW_pos : 0 < tW := by rw [tW_eq]; exact Gauss.var_pos _

theorem tE_range {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 63) (n : Nat) :
    17424 / 100 * ((Gauss.sq (Gauss.setDither (partOf n)) : Nat) : Rat) ≤ tEq f n ∧
    tEq f n ≤ 2 * (17424 / 100 * ((Gauss.sq (Gauss.setDither (partOf n)) : Nat) : Rat)) := by
  obtain ⟨j, rfl⟩ : ∃ j, f = j + 1 := ⟨f - 1, by omega⟩
  obtain ⟨-, -, -, -, -, a, b⟩ := Gauss.dithers_ok j (by omega) _ (partOf_lt n)
  unfold tEq
  generalize Gauss.sq (Gauss.setDither (partOf n)) = S at *
  generalize Gauss.sq (Gauss.dith (j + 1) (partOf n)) = T at *
  have a1 : S ≤ (j + 1 + 1) * T := by rw [show j + 1 + 1 = j + 2 from rfl]; omega
  have b1 : (j + 1 + 1) * T ≤ 2 * S :=
    Nat.le_trans (Nat.mul_le_mul_right T (by omega)) (Nat.le_of_lt b)
  have a2 := Noise.cast_le (K := Rat) a1
  have b2 := Noise.cast_le (K := Rat) b1
  rw [Noise.cast_mul] at a2
  rw [Noise.cast_mul, Noise.cast_mul, Noise.cast_lit 2] at b2
  rw [Semiring.mul_assoc]
  generalize ((j + 1 + 1 : Nat) : Rat) * (T : Rat) = X at *
  generalize (S : Rat) = Y at *
  constructor <;> grind

def xAtt (f : Nat) : Nat := 1280 * Gauss.xs (Gauss.dith f 0) f + 1536 * Gauss.xs (Gauss.dith f 1) f

theorem xAtt_ok : ∀ f, f < 63 → xAtt (f + 1) < 2 ^ 300 ∧
    3 * 2 ^ 81 * 2 ^ 300 ≤ (3 * 2 ^ 81 + 2) * (2 ^ 300 - xAtt (f + 1)) := by decide +kernel
theorem xW_ok : Gauss.xc (Gauss.plain 13) < 2 ^ 300 ∧
    3 * 2 ^ 99 * 2 ^ 300 ≤ (3 * 2 ^ 99 + 2) * (2 ^ 300 - Gauss.xc (Gauss.plain 13)) := by decide +kernel

theorem le_ofRat_of_mul {x : ℝ} {F : Rat} {A B : Nat} (hB : 0 < B) (hF : F * (B : Rat) = (A : Rat))
    (h : x * (B : ℝ) ≤ (A : ℝ)) : x ≤ ofRat F := by
  have e := congrArg ofRat hF
  rw [Real.ofRat_mul, Real.ofRat_natCast, Real.ofRat_natCast] at e
  apply Noise.le_of_mul_le (Noise.cast_pos (K := ℝ) hB)
  grind

theorem exp_xAtt {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 63) : exp ((xAtt f : ℝ) * Gauss.u) ≤ ofRat FE := by
  obtain ⟨j, rfl⟩ : ∃ j, f = j + 1 := ⟨f - 1, by omega⟩
  have a := xAtt_ok j (by omega)
  exact le_ofRat_of_mul (B := 3 * 2 ^ 81) (by decide) (by decide +kernel) (exp_le_ratio _ _ _ a.1 a.2)

theorem exp_xW : exp ((Gauss.xc (Gauss.plain 13) : ℝ) * Gauss.u) ≤ ofRat FW :=
  le_ofRat_of_mul (B := 3 * 2 ^ 99) (by decide) (by decide +kernel) (exp_le_ratio _ _ _ xW_ok.1 xW_ok.2)

theorem sumDither_le {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 63) (n : Nat) (y : Int) :
    pm (E2E.sumDither f n) y ≤ exp ((Gauss.xs (Gauss.dith f (partOf n)) f : ℝ) * Gauss.u) * DG (tE f n) 0 y := by
  rw [pm_sumDither h1 h2, ← D_eq_DG (tE_pos f n), tE_eq]
  exact Gauss.honest_dithers_le isExp poisson_real f (partOf n) h1 h2 (partOf_lt n) y

theorem sum_xs (f : Nat) :
    sumTo 2816 (fun n => (Gauss.xs (Gauss.dith f (partOf n)) f : ℝ) * Gauss.u) = (xAtt f : ℝ) * Gauss.u := by
  have h := sumTo_split 1280 1536 (fun n => (Gauss.xs (Gauss.dith f (partOf n)) f : ℝ) * Gauss.u)
  rw [sumTo_congr (n := 1280) (g := fun _ => (Gauss.xs (Gauss.dith f 0) f : ℝ) * Gauss.u)
      (fun i hi => by unfold partOf; rw [if_pos hi]),
    sumTo_congr (n := 1536) (g := fun _ => (Gauss.xs (Gauss.dith f 1) f : ℝ) * Gauss.u)
      (fun i _ => by unfold partOf; rw [if_neg (by omega)]), sumTo_const, sumTo_const] at h
  refine Eq.trans h ?_
  unfold xAtt
  rw [Noise.cast_add, Noise.cast_mul, Noise.cast_mul]
  generalize ((1280 : Nat) : ℝ) = a
  generalize ((1536 : Nat) : ℝ) = b
  grind

theorem eLaw_le {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 63) (e : Nat → Int) :
    pm (E2E.eLaw f) e ≤ ofRat FE * prodTo 2816 (fun n => DG (tE f n) 0 (e n)) := by
  have p0 : 0 ≤ prodTo 2816 (fun n => DG (tE f n) 0 (e n)) :=
    prodTo_nonneg (fun n _ => Std.le_of_lt (DG_pos (tE_pos f n) 0 _))
  have x1 := exp_xAtt h1 h2
  unfold E2E.eLaw
  by_cases hy : ∀ i, 2816 ≤ i → e i = 0
  · rw [pm_prodF _ _ _ hy]
    refine Std.le_trans (prodTo_le (fun n _ => pm_nonneg _ _) (fun n _ => sumDither_le h1 h2 n (e n))) ?_
    rw [prodTo_mul, prodTo_exp, sum_xs]
    exact Noise.mul_le_right p0 x1
  · rw [pm_prodF_zero _ _ _ hy]
    exact Noise.mul_nonneg' (Std.le_trans (Std.le_of_lt (exp_pos _)) x1) p0

theorem supp_le_of_law {d : Dist Int} {ws : List Nat} (hd : ∀ y, pm d y = Gauss.law ws y) {y : Int} (h : d.Supp y) :
    y.natAbs ≤ Gauss.supp ws := by
  apply Nat.le_of_not_lt; intro hl
  have := pm_pos h
  rw [hd, Gauss.law_support ws y hl] at this
  grind

theorem eLaw_supp {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 63) {e : Nat → Int} (h : (E2E.eLaw f).Supp e) :
    Supp 2816 e ∧ ∀ n, (e n).natAbs ≤ 2 ^ 24 * 𝐏ₙ := by
  unfold E2E.eLaw at h
  have off : Supp 2816 e := fun i hi => prodF_range_off (k := E2E.sumDither f) (a₀ := 0) (n := 2816) h i hi
  refine ⟨off, fun n => ?_⟩
  rcases Nat.lt_or_ge n 2816 with hn | hn
  · obtain ⟨G, hG, e1⟩ := Dist.supp_map (Skel.prodF_supp (u := List.range 2816) h n (List.mem_range.2 hn))
    have hs : Gauss.supp (Gauss.dith f (partOf n)) < 2 ^ 18 * 16476570255361 := by
      obtain ⟨j, rfl⟩ : ∃ j, f = j + 1 := ⟨f - 1, by omega⟩
      exact (Gauss.dithers_ok j (by omega) _ (partOf_lt n)).2.2.1
    have b := sumTo_abs_le (n := f + 1) (f := G) (b := 262144 * 16476570255361) (fun i hi => by
      have := supp_le_of_law (pm_ditherLaw h1 h2 n) (Skel.prodF_supp hG i (List.mem_range.2 hi))
      omega)
    rw [e1]; omega
  · rw [off n hn]; exact Nat.zero_le _

theorem wideLaw_le (y : Int) : pm E2E.wideLaw y ≤ ofRat FW * DG tW 0 y := by
  have a := Gauss.chain_le isExp poisson_real (Gauss.plain 13) y
  have b := Gauss.fac_le isExp poisson_real (Gauss.plain 13) Convert.convert_worst.2.1
  rw [← tW_eq, D_eq_DG tW_pos] at a
  rw [pm_wideLaw]
  exact Std.le_trans a (Noise.mul_le_right (Std.le_of_lt (DG_pos tW_pos 0 y)) (Std.le_trans b exp_xW))

theorem wideLaw_supp {y : Int} (h : E2E.wideLaw.Supp y) : y.natAbs ≤ 1702482805115 := by
  have e : Gauss.supp (Gauss.plain 13) = 1702482805115 := by decide +kernel
  rw [← e]; exact supp_le_of_law pm_wideLaw h

end Sm
