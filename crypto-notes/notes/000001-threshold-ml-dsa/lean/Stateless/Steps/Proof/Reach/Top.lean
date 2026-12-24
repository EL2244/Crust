import Stateless.Steps.Proof.Reach.Cookies
import Stateless.Steps.Proof.Realizes.Top
/-! # `StaysInReach`, from the claim on fixed values

Outside `loss`, each started session follows the rules on lists and has an honest evaluator whose facts hold in the book of the game
of sessions. Outside `q^-9` for each check of tags, the cookies of that book are true. Then the count is at most the count within reach. -/
noncomputable section
namespace Stateless.Steps.Reach
open Classical Finset Function Common Ops
open scoped ENNReal

set_option synthInstance.maxSize 2048 in
/-- In the game of sessions the book is sound, except with chance `q^-9` for each check of tags. -/
theorem unsound_le (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (B : Sessions.Forger) {m : ℕ} (hB : B.Requests m) :
    sessionsMean H expandA J B (fun a s F _ b => ind (¬ Sound H a.2 s J (PK.of a (image a.2 s)) F b)) ≤
      m * ((q : ℝ≥0∞) ^ 9)⁻¹ :=
  mean_le _ fun rho _ => mean_le _ fun s _ => mean_le _ fun nx _ => mean_le _ fun own _ =>
    cookies_le H expandA J B (rho, expandA rho) s nx.1 nx.2 own (hB nx.2)

/-- **`StaysInReach`**, from the code over operations, the claim on fixed values and the count of checks. -/
theorem staysInReach_of (hs : SameCode) (hf : OnFixed) (ha : AsksFew) : StaysInReach := by
  intro P H expandA J c n B hB
  have h := realMean_le H expandA J hs hf hB
    (φ := fun a s F o z => onVerdict H expandA (PK.of a (image a.2 s)) o fun ok =>
      (Ops.outcome H J a s F o z ok).reach < (Ops.outcome H J a s F o z ok).count)
    (ψ := fun a s F _ b => ind (¬ Sound H a.2 s J (PK.of a (image a.2 s)) F b))
    (fun _ _ _ _ _ => onVerdict_le_one ..) fun a s F o z b ⟨_, _, _, h4⟩ => by
      rw [← onVerdict_const H expandA (PK.of a (image a.2 s)) o]
      refine onVerdict_mono _ _ _ _ fun ok hlt hb => not_le.2 hlt (count_le_reach fun S hS => ?_)
      obtain ⟨hv, e, he, heJ, hF⟩ := h4 S hS
      exact ⟨hv, factsTrue_of_holds hv.1 hb.1 he heJ hF⟩
  rw [← Ops.law_gameOn H expandA J hs (fun o => o.reach < o.count)] at h
  have h := h.trans (add_le_add_left (unsound_le H expandA J _ (ha P H J c n B hB).1) _)
  have e : (((3 * n : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) ^ 9)⁻¹).toReal = (3 * n : ℕ) / (q : ℝ) ^ 9 := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]
  rw [← e]
  exact toReal_le_add_ofReal (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.2 (by simp)))
    (loss_nonneg P c n) h
end Stateless.Steps.Reach
