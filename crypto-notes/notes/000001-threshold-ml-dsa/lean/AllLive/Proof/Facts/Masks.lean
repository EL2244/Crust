import AllLive.Proof.Plan.Facts
import Rime.Proof.Figures.SampMask
import Common.Tools.Product
/-! # The moment of a mask: 1,280 values of ten uniform bytes each, modulo q -/
noncomputable section
namespace AllLive.Proof
open Common Common.Hop Real Rime.Lemmas.Sampler
open Finset hiding image
open Rime (B le)
open scoped ENNReal

theorem unif_pi_eq {n : ℕ} {β : Type} [Fintype β] [Nonempty β] : unif (Fin n → β) = Subgaussian.pi fun _ => unif β := by
  rw [Subgaussian.pi_eq_each, unif_pi]
/-- One value of a mask. -/
theorem value_law (r : Fq) : (unif (B 10)).map (fun b => ((le b : ℕ) : Fq)) r = .ofReal (Rime.Lemmas.Sampler.maskLaw qM 80 r.val) := by
  rw [Rime.Constants.map_eq_count _ r (fun b : B 10 => le b % q = r.val) fun b => ?_]
  · refine congrArg ENNReal.ofReal ?_
    have hc : (Fintype.card (B 10) : ℝ) = 2 ^ 80 := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
    have hw := window_count 10 q r.val
    have h256 : (256 : ℕ) ^ 10 = 2 ^ 80 := by norm_num
    rw [h256] at hw
    unfold Rime.Lemmas.Sampler.maskLaw
    rw [hc, show qM = q from rfl, ← hw]
    rfl
  · constructor
    · intro h; rw [← h, ZMod.val_natCast]
    · intro h; rw [← ZMod.natCast_mod, h, ZMod.natCast_zmod_val]
theorem mask_apply (v : Vec 5 Fq) : maskLaw v = ∏ p, .ofReal (Rime.Lemmas.Sampler.maskLaw qM 80 (v p).val) := by
  unfold AllLive.Proof.maskLaw maskOf
  have h : (Subgaussian.pi fun _ : Fin (5 * 256) => unif (B 10)).map (fun X p => ((le (X p) : ℕ) : Fq)) =
      Subgaussian.pi fun _ => (unif (B 10)).map fun b => ((le b : ℕ) : Fq) := by rw [Subgaussian.pi_map]
  rw [unif_pi_eq, h, Subgaussian.pi_apply]
  exact prod_congr rfl fun p _ => value_law (v p)

theorem masks : Masks := by
  unfold Masks
  have e : moment 16384 AllLive.Proof.maskLaw (unif _) 1 = Rime.Constants.moment 16384 AllLive.Proof.maskLaw (unif _) := by
    unfold moment Rime.Constants.moment; simp only [Pi.one_apply, mul_one]
  rw [e, Rime.Constants.moment_of_prod (by norm_num) _ (fun r : Fq => .ofReal (Rime.Lemmas.Sampler.maskLaw qM 80 r.val)) mask_apply,
    ZMod.card, Rime.Constants.moment_one' q rfl 80 16384 (by norm_num)]
  refine (pow_le_pow_left' (ENNReal.ofReal_le_ofReal Rime.Constants.maskS_le) _).trans ?_
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
  have : (0 : ℝ) ≤ 2 ^ (-105.1 : ℝ) := by positivity
  push_cast; nlinarith
end AllLive.Proof
