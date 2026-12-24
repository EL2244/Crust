import Graupel.Proof.BindLists
import Graupel.Proof.TwoBindCount
open Graupel.Proof.Bind
noncomputable section
namespace Graupel.Reshare.ZeroRows
open Classical Finset Polynomial Graupel.Reshare.Range Graupel.Proof.Bind
open scoped ENNReal

theorem joined_at (x : Fin 3 → RQ) (r : Fin 3) (k : Fin 15360) : joined x ⟨15360 * r + k, by omega⟩ = coefs (x r) k := by
  have a : (⟨(15360 * r.val + k.val) / 15360, by omega⟩ : Fin 3) = r := Fin.ext (by simp only; omega)
  have b : (⟨(15360 * r.val + k.val) % 15360, by omega⟩ : Fin 15360) = k := Fin.ext (by simp only; omega)
  rw [joined]; simp only [a, b]
theorem zero_of_joined {x : Fin 3 → RQ} (h : joined x = 0) (r : Fin 3) : x r = 0 :=
  coefs_injective (funext fun k => by rw [← joined_at, h, coefs_zero]; rfl)
theorem inner_mixed (rho : Fin 46080 → ℤ) (T : Finset ℕ) (f : ℕ → Fin 3 → RQ) (z : ℕ) :
    Range.inner rho (joined fun r => mix T (f · r) z) =
      ∑ j ∈ T, (node (ZMod Q) T j).eval (z : ZMod Q) * Range.inner rho (joined (f j)) := by
  simp only [Range.inner, joined, coefs_mix, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem inner_less (rho : Fin 46080 → ℤ) (x y : Fin 3 → RQ) :
    Range.inner rho (joined fun r => x r - y r) = Range.inner rho (joined x) - Range.inner rho (joined y) := by
  simp only [Range.inner, ← sum_sub_distrib, ← mul_sub]
  exact sum_congr rfl fun k _ => congrArg _ (map_sub (coefAt _) _ _)
theorem Fits.shift_zero {t H c1 e} (h : Fits t H c1 e) {x : RQ} (short : NearlyShort (joined fun r => ringElement (e r) + c1 r * x)) :
    x = 0 := by
  obtain ⟨d, h1, h2, h3⟩ := short
  have small (r) : Proof.Bind.Small (2 ^ 92 + 2 ^ 22) (c1 r * (d * x)) := by
    obtain ⟨w, hw, hwe⟩ := Proof.Bind.small_iff.1 (show Proof.Bind.Small (2 ^ 92) (d * (ringElement (e r) + c1 r * x)) from fun k => by
      rw [coefs_mul, ← joined_at (fun r => ringElement (e r) + c1 r * x) r k]; exact h3 _)
    refine Proof.Bind.small_iff.2 ⟨w - (d : ℤ) • e r, fun k => ?_, by rw [red_sub, red_smul, hwe]; push_cast; ring⟩
    have ek : |e r k| ≤ 42200 := by exact_mod_cast (abs_le_norm _ k).trans (h.short r)
    have b : |(d : ℤ) * e r k| ≤ 64 * 42200 := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
      exact mul_le_mul (by exact_mod_cast h2) ek (abs_nonneg _) (by norm_num)
    have := hw k
    refine lt_of_le_of_lt (abs_sub (w k) (d * e r k)) ?_
    push_cast at this ⊢; linarith
  refine (isUnit_nat h1 h2).mul_right_eq_zero.1 (further c1 _ h.spread fun r => by_contra fun n => h.good ⟨_, small, r, n⟩)
theorem sum_le {s : ℕ} (hs : s ≤ 128) : (65 / 4096 : ℝ≥0∞) ^ 40 + s * 2 ^ (-320 : ℝ) ≤ 2 ^ (-233.5 : ℝ) := by
  have a : (s : ℝ≥0∞) * 2 ^ (-320 : ℝ) ≤ 2 ^ (-239 : ℝ) := (mul_le_mul_left (Nat.cast_le.2 hs) _).trans ((seats_eq 128).le.trans
    (div_le_rpow _ _ 239 1 (by norm_num) (by norm_num) (by positivity) (by decide +kernel)))
  refine (add_le_add forty_le a).trans ?_
  rw [← two_mul]
  exact (mul_le_rpow (a := 1) (by simp) le_rfl).trans (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))

theorem listsAt : BindsAt (Under (2 ^ 85)) := by
  intro t H S2 c1 e F b hF
  obtain ⟨T, hT, rfl⟩ := exists_subset_card_eq hF.parties.2
  have hu : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → IsUnit ((i : ZMod Q) - j) := fun i hi j hj hij => by
    have a := mem_Icc.1 (hF.parties.1 (hT hi))
    have b := mem_Icc.1 (hF.parties.1 (hT hj))
    simpa using rough_Q6.isUnit (u := (i : ℤ) - j) (by omega) (by rw [abs_le]; omega)
  set c0 : Fin 3 → RQ := fun r => -c1 r * S2 + ringElement (e r)
  let m (z : ℕ) (l) : ZMod Q := ∑ j ∈ T, (node (ZMod Q) T j).eval (z : ZMod Q) * b j l
  let w := joined fun r => ringElement (e r) + c1 r * (mix T F 0 - S2)
  let y (j : H) := joined fun r => c1 r * (F j - mix T F j)
  refine le_trans (chance_mono _ (E' := fun rho => (¬ NearlyShort w ∧ PassesAll w (fun l _ => m 0 l) rho) ∨
    ∃ j : H, y j ≠ 0 ∧ VanishesAll (y j) (fun l _ => b j l - m j l) rho) fun rho _ ⟨h1, h2⟩ => ?_) ((chance_or ..).trans
      ((add_le_add (chance_guard _ _ _ _ (forty_sharp Q6_ge w _ fun _ _ _ _ => rfl)) (chance_exists_le _ _ _ fun j =>
        chance_guard _ _ _ _ fun hy => exact_forty rough_Q6 _ hy _ fun _ _ _ _ => rfl)).trans
        (sum_le (by rw [Fintype.card_coe]; exact (card_le_card hF.parties.1).trans (by simp)))))
  have h0 : 0 < #T := by obtain ⟨_, -, p, hp, -⟩ := h1 0; omega
  have one (z : ℕ) : ∑ j ∈ T, scalar ((node (ZMod Q) T j).eval (z : ZMod Q)) = 1 := by
    simpa [← map_sum] using congrArg scalar (interpolate T hu 1 (by rwa [natDegree_one]) z)
  have lin (z l) : Range.inner (rho l) (joined fun r => c0 r + c1 r * mix T F z) =
      ∑ j ∈ T, (node (ZMod Q) T j).eval (z : ZMod Q) * Range.inner (rho l) (joined fun r => c0 r + c1 r * F j) := by
    refine Eq.trans (congrArg (fun x => Range.inner (rho l) (joined x)) (funext fun r => ?_))
      (inner_mixed _ T (fun j r => c0 r + c1 r * F j) z)
    simp only [mix, mul_add, sum_add_distrib, ← sum_mul, one, one_mul, mul_sum, mul_left_comm]
  have val (l) : ∃ p : (ZMod Q)[X], Under (2 ^ 85) (p.eval 0) ∧
      (∀ i ∈ H, p.eval (i : ZMod Q) = Range.inner (rho l) (joined fun r => c0 r + c1 r * F i) + b i l) ∧
      ∀ z : ℕ, p.eval (z : ZMod Q) = Range.inner (rho l) (joined fun r => c0 r + c1 r * mix T F z) + m z l := by
    obtain ⟨a, ha, p, hp, rfl, hv⟩ := h1 l
    refine ⟨p, ha, hv, fun z => ?_⟩
    rw [← interpolate T hu p hp, lin, ← sum_add_distrib]
    exact sum_congr rfl fun j hj => by rw [hv j (hT hj), mul_add]
  have passes : PassesAll w (fun l _ => m 0 l) rho := fun l => by
    obtain ⟨p, ha, -, hz⟩ := val l
    have same : w = joined fun r => c0 r + c1 r * mix T F 0 := congrArg joined (funext fun r => by simp only [c0]; ring)
    rw [Passes, same, ← hz 0, Nat.cast_zero]; exact ha
  have vanishes (j : H) : VanishesAll (y j) (fun l _ => b j l - m j l) rho := fun l => by
    obtain ⟨p, -, hv, hz⟩ := val l
    have := (hv _ j.2).symm.trans (hz j)
    have same : y j = joined fun r => (c0 r + c1 r * F j) - (c0 r + c1 r * mix T F j) := congrArg joined (funext fun r => by ring)
    rw [Vanishes, same, inner_less]
    linear_combination this
  by_contra none
  rw [not_or, not_and', not_exists] at none
  refine h2 (sub_eq_zero.1 (hF.shift_zero (not_not.1 (none.1 passes))) ▸ shares_mix h0 _ fun i hi => ?_)
  exact sub_eq_zero.1 (further c1 _ hF.spread (zero_of_joined (by_contra fun n => none.2 ⟨i, hi⟩ ⟨n, vanishes _⟩)))
theorem lists : Binds := ⟨listsAt, bound_le⟩
end Graupel.Reshare.ZeroRows
