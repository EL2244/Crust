import Model.Lighter.Noise
import Model.Lighter.BrWideChk
/-! From the check to the bounds on the rounding noise. -/
set_option exponentiation.threshold 1000
namespace Lighter.Br
open Lean.Grind Sig Sig.Exp Sm Skel
open Sig.Real (ofRat)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo Sm.prodTo Skel.prodF List.range
variable {R : Row} {f : Nat}

def rep (R : Row) (n : Nat) : Nat := if n < R.d1 then 0 else R.d1
theorem part_rep (n : Nat) : R.part (rep R n) = R.part n := by
  unfold rep Row.part
  by_cases h : n < R.d1
  · rw [if_pos h, if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg h, if_neg (Nat.lt_irrefl _)]
theorem sq_rep (n : Nat) : R.sq f (rep R n) = R.sq f n := by unfold Row.sq; rw [part_rep]
theorem ws_rep (n : Nat) : ws R f (rep R n) = ws R f n := by unfold ws; rw [sq_rep]
theorem tEq_rep (n : Nat) : R.tEq f (rep R n) = R.tEq f n := by unfold Row.tEq; rw [sq_rep]
theorem ok_rep (n : Nat) : okAt R f (rep R n) = okAt R f n := by unfold okAt; rw [ws_rep, tEq_rep, sq_rep, part_rep]
theorem ok_all (h : wideOk R f = true) (n : Nat) : okAt R f n = true := by
  unfold wideOk at h
  simp only [Bool.and_eq_true] at h
  rw [← ok_rep]; unfold rep; split
  · exact h.1.1.1
  · exact h.1.1.2
theorem ok_spec {n : Nat} (h : okAt R f n = true) : 1 ≤ (rule (R.sq f n)).1 ∧ Gauss.okc (ws R f n) = true ∧
    Gauss.supp (ws R f n) ≤ 2 ^ 56 ∧ Gauss.sq (ws R f n) = sqSum (rule (R.sq f n)).1 + (rule (R.sq f n)).2 ^ 2 ∧
    (R.part n).al * R.L * 𝐩ₙ ^ 2 ≤ R.tEq f n * (R.part n).G ∧ R.tEq f n ≤ 2 ^ 110 := by
  unfold okAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem pm_dither {n : Nat} (h : okAt R f n = true) (y : Int) : pm (R.dither f n) y = Gauss.law (ws R f n) y :=
  pm_chain _ _ (ok_spec h).1 y
theorem tE_eq {n : Nat} (h : okAt R f n = true) : ofRat (R.tEq f n) = ((f + 1 : Nat) : ℝ) * Gauss.var (ws R f n) := by
  unfold Row.tEq Gauss.var
  rw [← (ok_spec h).2.2.2.1, Real.ofRat_mul, Real.ofRat_mul, s2_eq, Real.ofRat_natCast, Real.ofRat_natCast]
  grind
theorem tE_pos {n : Nat} (h : okAt R f n = true) : 0 < ofRat (R.tEq f n) := by
  rw [tE_eq h]; exact Noise.mul_pos' (Noise.cast_pos (by omega)) (Gauss.var_pos _)
theorem sum_le {n : Nat} (h : okAt R f n = true) (y : Int) :
    pm ((E2E.draws (R.dither f n) 0 (f + 1)).map (sumTo (f + 1))) y
      ≤ exp ((Gauss.xs (ws R f n) f : ℝ) * Gauss.u) * DG (ofRat (R.tEq f n)) 0 y := by
  rw [pm_sum _ _ (pm_dither h) f y, ← D_eq_DG (tE_pos h), tE_eq h]
  exact Std.le_trans (Gauss.sum_le isExp poisson_real _ f y).2 (Noise.mul_le_right
    (Std.le_of_lt (Gauss.D_pos isExp poisson_real (by rw [← tE_eq h]; exact tE_pos h) y))
    (Gauss.facSum_le isExp poisson_real _ (ok_spec h).2.1 f))
theorem sum_xs : sumTo R.d (fun n => (Gauss.xs (ws R f n) f : ℝ) * Gauss.u) = (xAtt R f : ℝ) * Gauss.u := by
  have h := sumTo_split R.d1 R.d2 (fun n => (Gauss.xs (ws R f n) f : ℝ) * Gauss.u)
  rw [sumTo_congr (n := R.d1) (g := fun _ => (Gauss.xs (ws R f 0) f : ℝ) * Gauss.u)
      (fun i hi => by rw [← ws_rep]; unfold rep; rw [if_pos hi]),
    sumTo_congr (n := R.d2) (g := fun _ => (Gauss.xs (ws R f R.d1) f : ℝ) * Gauss.u)
      (fun i _ => by rw [← ws_rep]; unfold rep; rw [if_neg (by omega)]), sumTo_const, sumTo_const] at h
  refine Eq.trans h ?_
  unfold xAtt
  rw [Noise.cast_add, Noise.cast_mul, Noise.cast_mul]
  grind
theorem exp_xAtt (h : wideOk R f = true) : exp ((xAtt R f : ℝ) * Gauss.u) ≤ ofRat (1 + 3 / 2 ^ 83) := by
  unfold wideOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact le_ofRat_of_mul (B := 2 ^ 83) (by decide) (by decide +kernel) (exp_le_ratio _ _ _ h.1.2 h.2)

theorem eLaw_le (h : wideOk R f = true) (e : Nat → Int) :
    pm (R.eLaw f) e ≤ ofRat (1 + 3 / 2 ^ 83) * prodTo R.d fun n => DG (ofRat (R.tEq f n)) 0 (e n) := by
  have p0 : 0 ≤ prodTo R.d (fun n => DG (ofRat (R.tEq f n)) 0 (e n)) :=
    prodTo_nonneg (fun n _ => Std.le_of_lt (DG_pos (tE_pos (ok_all h n)) 0 _))
  have x1 := exp_xAtt h
  unfold Row.eLaw
  by_cases hy : ∀ i, R.d ≤ i → e i = 0
  · rw [pm_prodF _ _ _ hy]
    refine Std.le_trans (prodTo_le (fun n _ => pm_nonneg _ _) (fun n _ => sum_le (ok_all h n) (e n))) ?_
    rw [prodTo_mul, prodTo_exp, sum_xs]
    exact Noise.mul_le_right p0 x1
  · rw [pm_prodF_zero _ _ _ hy]
    exact Noise.mul_nonneg' (Std.le_trans (Std.le_of_lt (exp_pos _)) x1) p0
theorem eLaw_supp (h : wideOk R f = true) (h2 : f ≤ 63) {e : Nat → Int} (he : (R.eLaw f).Supp e) :
    Supp R.d e ∧ ∀ n, (e n).natAbs ≤ 2 ^ 62 := by
  unfold Row.eLaw at he
  have off : Supp R.d e := fun i hi => prodF_range_off he i hi
  refine ⟨off, fun n => ?_⟩
  rcases Nat.lt_or_ge n R.d with hn | hn
  · obtain ⟨G, hG, e1⟩ := Dist.supp_map (Skel.prodF_supp (u := List.range R.d) he n (List.mem_range.2 hn))
    have hs := (ok_spec (ok_all h n)).2.2.1
    have b := sumTo_abs_le (n := f + 1) (f := G) (b := 72057594037927936) (fun i hi => by
      have := supp_le_of_law (pm_dither (ok_all h n)) (Skel.prodF_supp hG i (List.mem_range.2 hi))
      omega)
    rw [e1]; omega
  · rw [off n hn]; exact Nat.zero_le _

theorem wide_of (h : ∀ f, f < 63 → wideOk R (f + 1) = true) : R.Wide (1 + 3 / 2 ^ 83) := by
  have k : ∀ f, 1 ≤ f → f ≤ 63 → wideOk R f = true := fun f h1 h2 => by
    obtain ⟨j, rfl⟩ : ∃ j, f = j + 1 := ⟨f - 1, by omega⟩
    exact h j (by omega)
  exact ⟨fun f h1 h2 e => eLaw_le (k f h1 h2) e, fun f h1 h2 e he => eLaw_supp (k f h1 h2) h2 he,
    fun f n h1 h2 => (ok_spec (ok_all (k f h1 h2) n)).2.2.2.2⟩
end Lighter.Br
