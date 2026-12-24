import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Privacy.Embed
import Sylvanite.Proof.Math.Sampler.Reduce
/-! The largest norm of a lift, and the tag hash's failure in terms of one try. -/
open ENNReal PMF
namespace Sylvanite.Live
open Consts Privacy
variable (P : Params)

/-- The centred residues of `μ t'` modulo `p`. -/
noncomputable def resid (μ : P.F) : P.Rd :=
  Neg.ofCoeff fun i => μ.val * Neg.coeff P.t' i - P.p * round ((μ.val * Neg.coeff P.t' i : ℚ) / P.p)

theorem p_mul_short (μ : P.F) : (P.p : P.Rd) * P.short μ = P.t * resid P μ := by
  have : resid P μ = (μ.val : P.Rd) * P.t' -
      P.p * Neg.ofCoeff fun i => round ((μ.val * Neg.coeff P.t' i : ℚ) / P.p) := by
    ext i; simp only [resid, map_sub, Pi.sub_apply, Neg.coeff_natCast_mul, Neg.coeff_ofCoeff]
  rw [this, Params.short]; linear_combination (-(μ.val : P.Rd)) * P.htt

theorem resid_mem (μ : P.F) (i) : -(P.p : ℤ) ≤ 2 * Neg.coeff (resid P μ) i ∧
    2 * Neg.coeff (resid P μ) i ≤ P.p := by
  have hp : (0 : ℚ) < P.p := by exact_mod_cast P.primep.out.pos
  have h := abs_le.1 (abs_sub_round ((μ.val * Neg.coeff P.t' i : ℚ) / P.p))
  rw [resid, Neg.coeff_ofCoeff]
  set r := round ((μ.val * Neg.coeff P.t' i : ℚ) / P.p)
  have e := mul_div_cancel₀ (μ.val * Neg.coeff P.t' i : ℚ) hp.ne'
  constructor <;> qify <;> nlinarith [h.1, h.2]

/-- No lift has squared norm above `τ2 · d / 4`, where `τ2` bounds `|t(ω)|²` at every root `ω`. -/
theorem nsq_short_le {τ2 : ℝ} (hτ : ∀ ω hω, ‖Neg.emb ω hω P.tz‖ ^ 2 ≤ τ2) (μ : P.F) :
    (Neg.nsq (P.short μ) : ℝ) ≤ τ2 * P.d / 4 := by
  have hp : (0 : ℝ) < P.p := by exact_mod_cast P.primep.out.pos
  have h := nsqV_smul_le hτ fun _ : Unit => P.incl (resid P μ)
  have hτ0 : 0 ≤ τ2 := (sq_nonneg _).trans (hτ _ (root_pow 0))
  simp only [Neg.nsqV, Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul,
    Params.tz, ← map_mul, P.nsq_incl, ← p_mul_short, Neg.nsq_natCast_mul] at h
  have h2 : 4 * Neg.nsq (resid P μ) ≤ P.d * P.p ^ 2 := by
    rw [Neg.nsq, Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ ((P.p : ℤ) ^ 2) fun i _ => ?_).trans (by simp)
    have := resid_mem P μ i
    nlinarith [this.1, this.2]
  have h2 : 4 * (Neg.nsq (resid P μ) : ℝ) ≤ P.d * P.p ^ 2 := by exact_mod_cast h2
  push_cast at h
  refine le_of_mul_le_mul_left ?_ (pow_pos hp 2)
  nlinarith [mul_le_mul_of_nonneg_left h2 hτ0]

/-- The same for `τ2 = τn / 2^20` and an integer bound. -/
theorem nsq_short_le_nat {τn F : ℕ} (hτ : ∀ ω hω, ‖Neg.emb ω hω P.tz‖ ^ 2 ≤ τn / 2 ^ 20)
    (hF : τn * P.d < 2 ^ 22 * (F + 1)) (μ : P.F) : Neg.nsq (P.short μ) ≤ F := by
  have h := nsq_short_le P hτ μ
  have hF : (τn * P.d : ℝ) < 2 ^ 22 * (F + 1) := by exact_mod_cast hF
  have : (Neg.nsq (P.short μ) : ℝ) < F + 1 := by linarith
  exact Int.lt_add_one_iff.1 (by exact_mod_cast this)

/-- The tag hash fails only if all 64 tries of some block give a long lift. -/
theorem Pr_toH_none {f : ℝ≥0∞}
    (hf : Pr (uniformOfFintype _) (fun r => (P.Fh2 : ℤ) < Neg.nsq (P.short (wideP P r))) ≤ f) :
    Pr (uniformOfFintype _) (fun r => toH P r = none) ≤ P.e * f ^ 64 := by
  classical
  calc _ ≤ Pr (uniformOfFintype (Fin P.e → Fin 64 → Fin 12 → Word)) fun r =>
          ∃ b, ∀ c, (P.Fh2 : ℤ) < Neg.nsq (P.short (wideP P (r b c))) := by
        refine Pr_mono _ fun r _ h => ?_
        unfold toH at h
        split_ifs at h with hs
        obtain ⟨b, hb⟩ := not_forall.1 hs
        refine ⟨b, fun c => ?_⟩
        have := List.find?_eq_none.1 (Option.not_isSome_iff_eq_none.1 hb) _
          ((List.mem_ofFn' _ _).2 ⟨c, rfl⟩)
        simpa using this
    _ ≤ ∑ _b : Fin P.e, f ^ 64 := (Pr_exists_le _ _).trans (Finset.sum_le_sum fun b _ =>
        Pr_uniform_coord b _ fun r => by
          simp only [Function.update_self]
          rw [Pr_forall fun r => (P.Fh2 : ℤ) < Neg.nsq (P.short (wideP P r)), Fintype.card_fin]
          gcongr)
    _ = _ := by simp

/-- With the worst-case bound the tag hash never fails. -/
theorem toH_ne_none (h : ∀ μ, Neg.nsq (P.short μ) ≤ P.Fh2) (r) : toH P r ≠ none := by
  unfold toH
  rw [if_pos fun b => ?_]
  · simp
  · rw [firstShort, List.find?_isSome]
    exact ⟨_, (List.mem_ofFn' _ _).2 ⟨0, rfl⟩, by simpa using h _⟩

end Sylvanite.Live
