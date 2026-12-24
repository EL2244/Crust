import Graupel.Proof.Top.LiveTop
import Graupel.Witness.Correct
import Graupel.Witness.RareSpec
/-! # Graupel: evaluators that almost never pass a block meet the hypothesis -/
open Common Common.Hop Graupel.Proof
noncomputable section
namespace Graupel.Live
open Classical Finset Function Common Common.Threshold Graupel.Control
set_option maxRecDepth 100000

/-- The evaluator that the proof of Delivered uses passes a block only if ρ = 0. -/
theorem example_rare : OnlyAtZero inClear := fun _ _ p => p.1
theorem rho_zero : keyGenDist.toOuterMeasure ((fun κ : Keys => κ.table.ρ) ⁻¹' {0}) ≤ .ofReal (2 ^ (-256 : ℝ)) := by
  rw [← PMF.toOuterMeasure_map_apply, rho_law, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
    Real.rpow_neg zero_le_two, ENNReal.ofReal_inv_of_pos (by positivity), show (256 : ℝ) = (256 : ℕ) by norm_num, Real.rpow_natCast,
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    show 256 ^ 32 = 2 ^ 256 by decide +kernel, Nat.cast_pow, Nat.cast_ofNat]
theorem anyMeets : AnyMeets := fun E h =>
  le_trans (MeasureTheory.measure_mono (t := (fun κ : Keys => κ.table.ρ) ⁻¹' {0}) fun κ bad => by_contra fun ne =>
    bad ⟨fun _ _ p => (ne (h _ _ p)).elim, fun _ _ _ _ p => (ne (h _ _ p)).elim, fun _ _ _ _ _ _ p => (ne (h _ _ p)).elim⟩) rho_zero
theorem noLuck : NoLuck :=
  fun E F T N C t I msg few many good any has only => by
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  let bad (κ : Keys) : Prop := κ.table.ρ = 0
  have one : luck F T N C t I msg ≤ (Env.random Oracle.dist).Pr (opening F T N C t I msg >>= fun _ => pure False) +
      (Env.random Oracle.dist).Pr (opening F T N C t I msg >>= fun y => pure (bad y.1)) := by
    rw [luck_eq]
    refine random_le _ fun g => fixed_le ((sure_opening few many good any has).mono ?_)
    rintro ⟨κ, r, w⟩ ⟨key, a, K, h⟩
    by_cases luck : ∃ a, Lucky F g κ t r w a
    swap
    · rw [fixed_zero ((sure_some κ r w).mono fun _ u v => luck (u.1 v))]; exact zero_le
    refine (PMF.coe_le_one ..).trans ?_
    by_cases exact : bad κ
    · rw [fixed_one (p := pure (bad κ)) exact]; exact le_add_self
    obtain ⟨b, luck⟩ := luck
    rcases h with failed | ⟨view, kept, told⟩
    · obtain ⟨_, -, _, -, _, _, _, live, -⟩ := luck
      obtain ⟨_, run, -⟩ := (live j₀ m₀).2
      cases run.symm.trans (failed.2 j₀ m₀).2.1
    · obtain ⟨b, mb⟩ := any
      obtain ⟨_, _, ok, ⟨id, eb⟩, -⟩ := told.made b mb
      exact (exact (only κ.table _ (eb ▸ ok))).elim
  have two : (Env.random Oracle.dist).Pr (opening F T N C t I msg >>= fun y => pure (bad y.1)) ≤
      (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (bad κ)) + (Env.random Oracle.dist).Pr (keyGen >>= fun _ => pure False) := by
    refine random_le _ fun g => ?_
    rw [opening, LawfulMonad.bind_assoc]
    refine fixed_le (sure_all _ fun κ => ?_)
    by_cases e : bad κ
    · rw [fixed_one (p := pure (bad κ)) e]; exact (PMF.coe_le_one ..).trans le_self_add
    · refine (fixed_zero ?_).trans_le zero_le
      exact sure_bind.2 fun _ _ _ _ => sure_map.2 (sure_all _ fun _ => e)
  rw [chance_zero (p := keyGen >>= fun _ => pure False) _ fun g => sure_skip fun _ => id, add_zero] at two
  rw [chance_zero (p := opening F T N C t I msg >>= fun _ => pure False) _ fun g => sure_skip fun _ => id, zero_add] at one
  have three : (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (bad κ)) ≤ 2 ^ (-256 : ℝ) := by
    rw [Env.Pr, Out.law_random, bind_pure_comp, lazy_map]
    refine ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg zero_le_two _) (le_trans (le_of_eq ?_) rho_zero)
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1
    ext κ; simp [bad]
  linarith
/-- E, cut down to one value of the streams for each table. -/
def single (E : Evaluator) (h : E.Passes) : Evaluator where
  Block := E.Block × Prop
  eval T α := (E.eval T α, α = (h T).choose)
  passes b := E.passes b.1 ∧ b.2
  ctNonce b := E.ctNonce b.1
  ctValue T b := E.ctValue T b.1
  ctReject T b := E.ctReject T b.1
  scaled := E.scaled
  scaled_near := E.scaled_near
theorem oneBlock : OneBlock := by
  obtain ⟨E, -, alike, p, c⟩ := Evaluator.witnesses.2.1
  refine ⟨single E p, ?_, fun T => ⟨(p T).choose, ⟨(p T).choose_spec, rfl⟩, fun α h => h.2⟩⟩
  refine le_trans (MeasureTheory.measure_mono fun κ bad (good : E.Right κ) => bad ?_) c
  constructor
  · intro α k h; exact good.nonce α k h.1
  · intro α k c i h; have := good.test α k c i h.1; rw [alike.value, alike.reject] at this; exact this
  · exact (show (single E p).Alike from ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩).products κ
theorem rare : Rare := ⟨anyMeets, noLuck, oneBlock⟩
end Graupel.Live
