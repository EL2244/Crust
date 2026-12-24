import Ogive.Proof.Plan.CoreParts
import RimeCapped.Proof.Basics
import Common.Tools.Ring
/-! # Values and points of a grid, and a draw split by the value of its image -/
noncomputable section
namespace Ogive
open Classical Function Common
open Finset hiding image
open scoped ENNReal
open Rime.Constants (wide onCoset RealPair)
namespace Row
variable {ρ : Row}
theorem step_mul (d : ρ.L ∣ 523776) : ρ.step * ρ.L = 523776 := Nat.div_mul_cancel d
theorem val_point (d : ρ.L = 0 ∨ ρ.L ∣ 523776) (v : ρ.Value) (p) :
    (ρ.point v p).val = if ρ.L = 0 then (v p).val else (v p).val * ρ.step := by
  have lt := ZMod.val_lt (v p)
  refine ZMod.val_cast_of_lt ?_
  split_ifs with h
  · exact lt.trans_eq (if_pos h)
  · have s := step_mul (d.resolve_left h)
    have : (v p).val + 1 ≤ 16 * ρ.L := lt.trans_eq (if_neg h)
    have := Nat.mul_le_mul_right ρ.step this
    have : 0 < ρ.step := Nat.pos_of_ne_zero fun z => by simp [z] at s
    unfold q; nlinarith
theorem value_point (d : ρ.L = 0 ∨ ρ.L ∣ 523776) (v : ρ.Value) : ρ.value (ρ.point v) = v := by
  funext p
  simp only [value, val_point d]
  split_ifs with h
  · exact ZMod.natCast_zmod_val _
  · have s := step_mul (d.resolve_left h)
    rw [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero fun z => by simp [z] at s)]; exact ZMod.natCast_zmod_val _
theorem onGrid_point (d : ρ.L = 0 ∨ ρ.L ∣ 523776) (v : ρ.Value) : ρ.OnGrid (ρ.point v) := by
  by_cases h : ρ.L = 0
  · exact .inl h
  refine .inr fun p => ?_
  have s := step_mul (d.resolve_left h)
  have lt : (v p).val + 1 ≤ 16 * ρ.L := (ZMod.val_lt (v p)).trans_eq (if_neg h)
  have := Nat.mul_le_mul_right ρ.step lt
  have : 0 < ρ.step := Nat.pos_of_ne_zero fun z => by simp [z] at s
  rw [RimeCapped.OnGrid, val_point d, if_neg h]
  exact ⟨Dvd.intro_left _ rfl, by unfold q; nlinarith⟩
theorem point_value (d : ρ.L = 0 ∨ ρ.L ∣ 523776) {w : Vec 6 Fq} (o : ρ.OnGrid w) : ρ.point (ρ.value w) = w := by
  funext p
  have lt := ZMod.val_lt (w p)
  by_cases h : ρ.L = 0
  · simp only [point, value, if_pos h]
    have l : (w p).val < ρ.span := by rw [span, if_pos h]; exact lt
    rw [ZMod.val_cast_of_lt l]; exact ZMod.natCast_zmod_val _
  · obtain ⟨a, b⟩ := o.resolve_left h p
    have s := step_mul (d.resolve_left h)
    have pos : 0 < ρ.step := Nat.pos_of_ne_zero fun z => by simp [z] at s
    have l : (w p).val / ρ.step < ρ.span := by
      rw [span, if_neg h, Nat.div_lt_iff_lt_mul pos]; unfold q at b; nlinarith
    simp only [point, value, if_neg h]
    rw [ZMod.val_cast_of_lt l, Nat.div_mul_cancel a]; exact ZMod.natCast_zmod_val _
theorem grid_iff (d : ρ.L = 0 ∨ ρ.L ∣ 523776) (w t : Vec 6 Fq) (v : ρ.Value) :
    ρ.OnGrid (w - t) ∧ ρ.value (w - t) = v ↔ w = t + ρ.point v := by
  refine ⟨fun ⟨a, b⟩ => by rw [← b, point_value d a]; abel, fun h => ?_⟩
  rw [h, add_sub_cancel_left]; exact ⟨onGrid_point d v, value_point d v⟩
end Row
theorem wide_ne_zero {h V : ℕ} (h1 : 1 ≤ h) (hV : 0 < V) (m : RealPair) (z : Pair) : wide h V m z ≠ 0 := by
  refine (Gauss.indep₂_apply _ _ z).trans_ne (mul_ne_zero ?_ ?_) <;>
    exact prod_ne_zero_iff.2 fun i _ => (Gauss.gauss_pos (by positivity) _ _).ne'

variable {ρ : Row} {A : Mat} {D : PMF Pair} {t : Vec 6 Fq} {e : ℝ}
/-- A draw on the grid is its value, and then a draw on the coset of this value. -/
theorem mean_grid (d : ρ.L = 0 ∨ ρ.L ∣ 523776) (full : ∀ z, D z ≠ 0) (χ : ρ.Value → Pair → ℝ≥0∞) :
    let law := given D fun z => ρ.OnGrid (image A z - t)
    mean law (fun z => χ (ρ.value (image A z - t)) z) =
      mean ((fun z => ρ.value (image A z - t)) <$> law) fun v => mean (onCoset A D (t + ρ.point v)) (χ v) := by
  intro law
  have W0 : D.toOuterMeasure {z | ρ.OnGrid (image A z - t)} ≠ 0 := by
    obtain ⟨z, hz⟩ := image_surjective A (t + ρ.point 0)
    exact event_ne_zero_iff.2 ⟨z, ((Row.grid_iff d _ t 0).2 hz).1, full z⟩
  have one (v : ρ.Value) : ((fun z => ρ.value (image A z - t)) <$> law) v * mean (onCoset A D (t + ρ.point v)) (χ v) =
      mean law fun z => if ρ.value (image A z - t) = v then χ v z else 0 := by
    refine (ENNReal.mul_right_inj W0 (event_ne_top _ _)).1 ?_
    rw [← mul_assoc, RimeCapped.map_apply', mul_mean_given, mul_mean_given]
    have a : (mean D fun z => if ρ.OnGrid (image A z - t) then ind (ρ.value (image A z - t) = v) else 0) =
        D.toOuterMeasure {z | image A z = t + ρ.point v} := by
      rw [← mean_ind]
      refine congrArg _ (funext fun z => ?_)
      rw [← ind_congr (Row.grid_iff d _ t v), ind_and]
      split_ifs with c
      · rw [ind_pos c, one_mul]
      · rw [ind_neg c, zero_mul]
    rw [a, onCoset, mul_mean_given]
    refine congrArg _ (funext fun z => ?_)
    by_cases c : image A z = t + ρ.point v
    · rw [if_pos c, if_pos ((Row.grid_iff d _ t v).2 c).1, if_pos ((Row.grid_iff d _ t v).2 c).2]
    · rw [if_neg c]
      split_ifs with c1 c2
      exacts [absurd ((Row.grid_iff d _ t v).1 ⟨c1, c2⟩) c, rfl, rfl]
  symm
  rw [mean, tsum_congr one]
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun z => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (ρ.value (image A z - t)) fun v hv => if_neg hv.symm, if_pos rfl]
theorem mean_coset (d : ρ.L = 0 ∨ ρ.L ∣ 523776) (full : ∀ z, D z ≠ 0)
    (h : RimeCapped.Within e ((fun z => ρ.value (image A z - t)) <$> given D fun z => ρ.OnGrid (image A z - t)) (unif _))
    (χ : ρ.Value → Pair → ℝ≥0∞) :
    let l := mean (given D fun z => ρ.OnGrid (image A z - t)) fun z => χ (ρ.value (image A z - t)) z
    let r := mean (unif ρ.Value) fun v => mean (onCoset A D (t + ρ.point v)) (χ v)
    l ≤ .ofReal e * r ∧ r ≤ .ofReal e * l := by
  intro l r
  have e1 : l = _ := mean_grid d full χ
  rw [e1]
  exact ⟨mean_law_le h.1 _, mean_law_le h.2 _⟩
/-- A draw that may fail, against its law given that it does not. -/
theorem mean_sure_le {β : Type} [Inhabited β] (p : PMF (Option β)) {ψ : β → ℝ≥0∞} (h : ∀ b, ψ b ≤ 1) :
    mean (RimeCapped.sure p) ψ ≤ mean p (·.elim 0 ψ) + p none := by
  have s : (Option.isSome <$> p) true + p none = 1 := by rw [RimeCapped.isSome_true, add_comm]; exact RimeCapped.none_add_tsum p
  calc _ = ((Option.isSome <$> p) true + p none) * mean (RimeCapped.sure p) ψ := by rw [s, one_mul]
    _ ≤ _ := by
      rw [add_mul, RimeCapped.mul_mean_sure, RimeCapped.mean_option]
      exact add_le_add le_add_self (mul_le_of_le_one_right' (mean_le_one _ h))
theorem mean_each_swap {α : Type} {n : ℕ} (p : Fin n → PMF α) (i : Fin n) (κ : PMF α) (φ : (Fin n → α) → ℝ≥0∞) :
    mean (each n (update p i κ)) φ = mean κ fun a => mean (each n p) fun v => φ (update v i a) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have he (p : Fin (n + 1) → PMF α) (h : (Fin (n + 1) → α) → ℝ≥0∞) : mean (each (n + 1) p) h =
        mean (p 0) fun a => mean (each n fun j => p j.succ) fun w => h (Fin.cons a w) := by
      show mean ((p 0).bind fun a => (each n fun j => p j.succ).bind fun w => PMF.pure (Fin.cons a w)) h = _
      simp
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [he, update_self, Fin.update_cons_zero, mean_const, update_of_ne (Fin.succ_ne_zero _)]
    · have e : (fun l : Fin n => update p j.succ κ l.succ) = update (fun l : Fin n => p l.succ) j κ := by
        funext l
        by_cases c : l = j
        · rw [c, update_self, update_self]
        · rw [update_of_ne c, update_of_ne fun z => c (Fin.succ_injective _ z)]
      simp only [he, e, update_of_ne (Fin.succ_ne_zero j).symm, ih]
      rw [mean_comm κ (p 0)]
      simp only [Fin.cons_update]
end Ogive
