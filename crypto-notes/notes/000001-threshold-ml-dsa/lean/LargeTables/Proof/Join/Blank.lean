import LargeTables.Proof.Join.Blank.Top
import LargeTables.Proof.Join.Blank.Numbers
import LargeTables.Proof.Join.Blank.Simple
import LargeTables.Proof.Join.Blank.Lists
import LargeTables.Proof.Join.Blank.Pass
import LargeTables.Proof.Join.Keeps.Good

/-! # The lists show masks alone -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over Blank
open MoulinTables (KeyTest)
open scoped ENNReal

theorem Blank.Case.facts (c : Case) : c.Facts :=
  ⟨one_le_rate _ _, one_le_rateSums, c.masks_split, c.widened_split, c.masks_coupled, c.sums_coupled, fun J ψ h => by convert redraw J ψ h,
    fun hx _ _ _ _ h => c.src_simple hx h, c.src_start, c.joins, c.plain_collect, c.plain_take, c.src_pass, c.src_items⟩

theorem stepBlank_of (short : KeysShort) : StepBlank := fun p F X C C' N ν dealer P ok => by
  have : ∀ z, Countable (ZV F z) := fun
    | .inl (.inl (.inl (.inl (.name _)))) | .inl (.inl (.inl (.inl (.chain ..)))) | .inl (.inl (.inl (.inl (.form _)))) | .inl (.inl (.inl (.inr _)))
    | .inl (.inl (.inr (.mac ..))) | .inl (.inl (.inr (.weights _))) => Finite.to_countable
    | .inl (.inr z) | .inr z => by
      rcases z with (_ | _ | _) | (_ | _ | _ | _) | _ | _ <;> exact Finite.to_countable
  refine lazy_le_mul law _ _ ENNReal.ofReal_ne_top _ fun g => ?_
  simp only [gameR, KeyOnly.fixed_bind _ (sample _), KeyOnly.fixed_sample, ← mean_ind_true, mean_bind]
  simp only [mean_ind_true]
  set w : ℝ≥0∞ := if dealer then 1 else rateSums * ∏ j, rate F C' j with hw
  have one : ∀ key ∈ (keyLaw F dealer).support, fixed g (gameS C C' N X ν key dealer P) True ≤
      w * fixed g (runR C C' N X ν key dealer (blank C' dealer (shownKey key)) P >>= fun r => winsR key r.1 r.2.2) True := fun key hk => by
    by_cases t : KeyTest key.2
    · let c : Case := ⟨p, F, C, C', N, X, ν, key, dealer, g, ok, short p F dealer ok.frame key hk, t⟩
      exact c.one_key c.facts P
    · refine le_of_eq_of_le ?_ zero_le
      rw [← mean_ind_true]
      refine (mean_ind_eq_zero _ fun a => a).2 fun r hr => ?_
      rw [fixed_eq_lawWith, PMF.mem_support_map_iff] at hr
      obtain ⟨a, ha, rfl⟩ := hr; exact (fails t dealer P).mem _ _ a ha
  refine (mean_mono _ one).trans ?_
  rw [mean_mul]
  cases dealer
  · refine (mul_le_mul_right ((key_ratio ok.frame).mean_le _) w).trans ?_
    rw [← mul_assoc, mul_comm w]
    exact mul_le_mul_left (rates_le F C') _
  · simp [hw, factor, keyLaw]
theorem stepBlank : StepBlank := stepBlank_of keysShort

end LargeTables.Run
