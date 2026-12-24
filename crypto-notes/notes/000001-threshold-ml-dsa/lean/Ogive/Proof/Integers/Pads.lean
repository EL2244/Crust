import Ogive.Statement.Rows
import Ogive.Proof.Integers.Shift
/-! # The law of a pad on uniform bytes -/
noncomputable section
namespace Ogive.Ints
open Classical Finset Common Digits
open scoped ENNReal
namespace Pad
variable {ρ : Row}

theorem noPad_eq (ρ : Row) : ρ.draws.noPad = Option.isNone <$> ρ.padLaw := by unfold Row.draws; split <;> rfl

/-! ## The moduli 1,024 and 512 -/
theorem mean_plain {w : ℕ} (h : 2 ^ w = ρ.m) (g : ρ.Half → ℝ≥0∞) : mean (unif _) (fun b => g (ρ.plainPad w b)) = mean (unif _) g := by
  have e : 256 ^ (96 * w) = (2 ^ w) ^ 768 := by rw [show 256 = 2 ^ 8 from rfl, ← pow_mul, ← pow_mul]; congr 1; ring
  rw [← mean_cast h g, ← mean_places e]
  exact mean_congr _ fun b _ => congrArg g (funext fun p => by rw [Row.plainPad, pow_mul]; rfl)
theorem plain {w : ℕ} (h : 2 ^ w = ρ.m) (e : ρ.padLaw = (some ∘ ρ.plainPad w) <$> unif _) : ρ.Pads := by
  rw [Row.Pads, noPad_eq, e]
  refine ⟨eq_unless (c := 1) fun g => by rw [mean_map', one_mul, ← mean_plain h]; rfl, ?_⟩
  rw [← mean_ind_eq, mean_map', mean_map', (mean_ind_eq_zero _ _).2 fun b _ => nofun]
  exact zero_le

/-! ## The moduli 352 and 384 -/
variable [NeZero ρ.L]
theorem digitPad_eq (b : Rime.B 384 × Rime.B 1100) : ρ.digitPad b = (kept ρ.L (256 / ρ.L * ρ.L) (.ofFn fun i => (b.2 i).val) 768).map
    fun d p => ((ρ.L * (Rime.le b.1 / 16 ^ p.val % 16) + (d p).val : ℕ) : ZMod ρ.m) := by
  rw [Row.digitPad, kept, show (List.ofFn fun i => (b.2 i).val) = (List.ofFn b.2).map Fin.val from List.map_ofFn.symm]
  generalize List.ofFn b.2 = l
  rw [List.filter_map, List.length_map]
  rw [apply_ite (Option.map _)]
  refine ite_congr rfl (fun _ => rfl) fun _ => congrArg some (funext fun p => ?_)
  dsimp only
  rw [Fin.val_ofNat, show 0 = Fin.val (0 : Fin 256) from rfl, List.getD_map]
  rfl
omit [NeZero ρ.L] in
theorem mean_join {a L l : ℕ} [NeZero a] [NeZero L] (g : (Fin l → ℕ) → ℝ≥0∞) :
    (mean (unif (Fin l → Fin a)) fun x => mean (unif (Fin l → Fin L)) fun d => g fun p => L * (x p).val + (d p).val) =
      mean (unif (Fin l → Fin (a * L))) fun v => g fun p => (v p).val := by
  rw [← mean_unif_prod fun z : (Fin l → Fin a) × (Fin l → Fin L) => g fun p => L * (z.1 p).val + (z.2 p).val,
    ← mean_unif_congr ((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ => finProdFinEquiv))]
  exact mean_congr _ fun z _ => congrArg g (funext fun p => add_comm _ _)
theorem digits {j u w : ℕ} (h : 16 * ρ.L = ρ.m) (e : ρ.padLaw = ρ.digitPad <$> unif _) (hj : 256 = 256 / ρ.L * ρ.L + j) (w0 : 0 < w) (wu : w ≤ u)
    (t : (256 / ρ.L * ρ.L * w + j * u) ^ 1100 * u ^ 768 * (2 ^ 430 * w) ≤ u * ((256 * u) ^ 1100 * w ^ 768)) : ρ.Pads := by
  obtain ⟨c, hc⟩ := mean_kept hj 1100 768
  have f := fails_le_pow hj w0 wu t
  simp only [letters, mean_map'] at hc f
  rw [Row.Pads, noPad_eq, e]
  refine ⟨eq_unless (c := c) fun g => ?_, ?_⟩
  · rw [← mean_cast h g, ← mean_join fun v => g fun p => (v p : ZMod ρ.m), ← mean_places (n := 384) (by decide +kernel), ← mean_mul, mean_map', mean_unif_prod]
    refine mean_congr _ fun x _ => ?_
    rw [← hc]
    refine mean_congr _ fun y _ => ?_
    rw [digitPad_eq]
    cases kept ρ.L (256 / ρ.L * ρ.L) (.ofFn fun i => (y i).val) 768 <;> rfl
  · rw [← mean_ind_eq, mean_map', mean_map', mean_unif_prod]
    refine mean_le _ fun x _ => (mean_congr _ fun y _ => ind_congr ?_).trans_le f
    rw [digitPad_eq]
    exact Option.isNone_iff_eq_none.trans Option.map_eq_none_iff
omit [NeZero ρ.L]
theorem kinds : ∀ ρ ∈ rows, ρ.L = 0 ∨ ρ.L = 32 ∨ ρ.L = 22 ∨ ρ.L = 24 := by decide +kernel
end Pad
open Pad

theorem padded : Padded := fun ρ h => ⟨by
  rcases kinds ρ h with e | e | e | e
  · exact plain (w := 10) (by rw [Row.m, if_pos e]; rfl) (by rw [Row.padLaw, if_pos e])
  · exact plain (w := 9) (by rw [Row.m, e]; rfl) (by rw [Row.padLaw, if_neg (by omega), if_pos e])
  all_goals have : NeZero ρ.L := ⟨by omega⟩
  · exact digits (j := 14) (u := 80586) (w := 10738) (by rw [Row.m, if_neg (by omega)]) (by rw [Row.padLaw, if_neg (by omega), if_neg (by omega)])
      (by rw [e]) (by decide) (by decide) (by rw [e]; decide +kernel)
  · exact digits (j := 16) (u := 79920) (w := 12272) (by rw [Row.m, if_neg (by omega)]) (by rw [Row.padLaw, if_neg (by omega), if_neg (by omega)])
      (by rw [e]) (by decide) (by decide) (by rw [e]; decide +kernel), shifts ρ⟩
end Ogive.Ints
