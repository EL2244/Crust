import Pingo.Game.Inner.Masking.Prove

/-! # Pingo: from stage 11 to stage 12

The kept piece of each integer mask is read once, so it is a fresh draw that hides the entry. Each masked `κ` and each proof costs a
factor, and the chance in stage 12 enters with the power `1 - 1/α`. -/
noncomputable section
namespace Pingo.Game.Masking
open Classical Finset Function Real
open Common Common.Threshold Relation
open Coin (Row rows Score)
open scoped ENNReal
variable {Γ : Family}
variable {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {a : ℝ}

theorem mean_lay (φ : Hid Γ → ℝ≥0∞) :
    mean (unif (Hid Γ)) φ = mean (unif (Hid Γ)) fun H => mean (unif (Rows Γ)) fun Z => φ (lay H Z) := by
  have := mean_swap (fun y : Hid Γ × Rows Γ => (lay y.1 y.2, rowsOf y.1))
    (fun y => Prod.ext ((lay_lay y.1 y.2 _).trans (lay_rowsOf _)) rfl) fun y => φ y.1
  simpa only [mean_const] using this.symm

theorem mix_empty (W Z : Rows Γ) : mix ∅ W Z = Z := funext fun x => mix_notMem (Set.notMem_empty x) W Z
/-- The first states. -/
def Sides.first (C : Finset (Party Γ)) (part : Parts Γ) (T : Tapes Γ) (E : Fair Γ) (H : Hid Γ) : Sides C part where
  l := []
  f := False
  s := { tapes := T, fair := E, hid := H }
  t _ := none
  U := ∅
  Z₁ := rowsOf H
  Z₂ := rowsOf H
  v₁ _ _ := none
  v₂ _ _ := none
  P := False
  legal := .nil
  late _ _ _ _ m := absurd m Ledger.has_nil
  was _ := nofun
  kappa _ _ _ _ := nofun

theorem masking_at (f : Facts Γ C part) (a2 : 2 ≤ a) (a12 : a ≤ 2 ^ 12) {D : Outer Γ (Bytes × Sig)} {N : Budget} {g : ℕ}
    (c : Counts D g (N.n * Γ.row.active) N.s N.r N.a) :
    runAt 11 C key part D ≤ .ofReal (exp (N.masks Γ.row a)) * runAt 12 C key part D ^ (1 - 1 / a) := by
  have hJ := J_nonneg
  have one {B n : ℝ} (hB : 0 ≤ B) (hn : 0 ≤ n) :
      1 ≤ ENNReal.ofReal (exp (a * (0.51 * Masks.J * (B / 4 ^ 43)) + n * 2 ^ (-86.9 : ℝ))) :=
    ENNReal.one_le_ofReal.2 (one_le_exp (by positivity))
  have k₁ := one (B := Bound.kappaSum Γ.row) (n := 128) (by unfold Bound.kappaSum; positivity) (by norm_num)
  have k₂ := one (B := 305) (n := 311) (by norm_num) (by norm_num)
  refine mean_pow _ (power_pos a2) (power_le a2) fun T _ => mean_pow _ (power_pos a2) (power_le a2) fun E _ => ?_
  rw [mean_lay, mean_lay fun H => mean (lawWith (hostAt 12 C key part) D (first T E H)) _]
  refine mean_pow _ (power_pos a2) (power_le a2) fun H _ => ?_
  refine le_trans (le_of_eq ?_) ((run_power (h := hostAt 11 C key part) (h' := hostAt 12 C key part) Sides.one Sides.two k₁ k₂
    (power_pos a2) (power_le a2) lost_stays (fun x i => ?_) verdict_lost (verdict_sides (key := key) a2) c.2.1 c.2.2.1
    (Sides.first C part T E H)).trans (le_of_eq ?_))
  · simp only [Sides.one, mean_map, Sides.first, mix_empty]; rfl
  swap
  · simp only [Sides.two, mean_map, Sides.first, mix_empty]
    rw [← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
    congr 3
    simp only [Budget.masks]; push_cast; ring
  show Costs key a x i _
  rcases x with y | x
  · exact (costs_hash a2 y i).mono (by simp)
  by_cases h : i.l.Allows C i.s.tapes i.s.pick x
  · by_cases hx : Hides x
    · cases x <;> try exact hx.elim
      · exact (costs_kappa f a2 a12 i h).mono (by simp)
      · exact (costs_prove f a2 a12 i h).mono (by simp)
    · exact (costs_plain a2 hx i h).mono (one_le_mul (one_le_pow₀ k₁) (one_le_pow₀ k₂))
  · exact (costs_refused i h).mono (one_le_mul (one_le_pow₀ k₁) (one_le_pow₀ k₂))

theorem _root_.Pingo.Game.masking : Masking := fun Γ C h deal D N g p c α a2 a12 => by
  rw [winsAt_eq, winsAt_eq, ENNReal.toReal_rpow, ← ENNReal.toReal_ofReal (exp_pos (N.masks Γ.row α)).le, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (power_pos a2).le
    (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_le_one _ fun _ => runAt_le ..)))) ?_
  exact mean_pow _ (power_pos a2) (power_le a2) fun _ _ => mean_pow _ (power_pos a2) (power_le a2) fun d hd =>
    masking_at (facts p hd) a2 a12 (c _ _)
end Pingo.Game.Masking
