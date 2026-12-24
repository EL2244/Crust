import HelpedWhiteout.Proof.PlanSessions
import ShortLived.Proof.Mass
import Common.Tools.Encoding
/-! # The point of a last binder has small mass on most matrices -/
noncomputable section
namespace HelpedWhiteout.Sessions.Points
open Common Common.Entropy Classical Finset Function
open scoped ENNReal
variable {G : Setting}

/-- A bound on the mass of a value of the high bits at one shift, which reads the matrix alone. -/
def mass (G : Setting) (A : Mat) : ℝ≥0∞ := eps + eps⁻¹ * clash (gauss G.σ1) (fun x : ℤ => (x : Fq)) A
def Good (G : Setting) (A : Mat) : Prop := mass G A < 2⁻¹ ^ 500
theorem mean_mass (h : 64 ≤ G.σ1) : mean (unif Mat) (mass G) ≤ 2⁻¹ ^ 1000 := by
  refine le_trans ?_ numbers
  unfold mass
  rw [mean_add, mean_const, mean_mul]
  gcongr
  exact mean_clash _ _ fun c => (residue h c).trans (ENNReal.div_le_div_left (by norm_num) _)
theorem bad_rare (h : 64 ≤ G.σ1) : mean (unif Mat) (fun A => ind (¬ Good G A)) ≤ 2⁻¹ ^ 500 := by
  have m := (markov (unif Mat) (mass G) (2⁻¹ ^ 500)).trans (mean_mass h)
  rw [show (1000 : ℕ) = 500 + 500 from rfl, pow_add, ENNReal.mul_le_mul_iff_right (by simp) (by simp)] at m
  simpa only [Good, not_lt] using m
/-- The point of the last binder `i`, whose body is `body` and whose nonce is `y`. -/
def spot (A : Mat) (S : Finset (Party G)) (rq : Request G) (pad : Party G → Pad G.b) (i : Party G) (body : Pad G.b) (y : Pair) : Bytes :=
  rq.rest.1 ++ w1Encode (w1Of A S rq (update pad i (body - enc G.b (image A y))))
theorem spot_long (A S) (rq : Request G) (pad i body y) : 768 ≤ (spot A S rq pad i body y).length := by
  rw [spot, List.length_append, length_w1Encode]; omega
theorem spot_mass (hb : 7 ≤ G.b) {A : Mat} (good : Good G A) {S : Finset (Party G)} {i : Party G} (hi : i ∈ S) (rq : Request G)
    (pad body) (x : Bytes) : mean (Setting.gauss G) (fun y => ind (x = spot A S rq pad i body y)) ≤ .ofReal (1 / 2 ^ 487) := by
  set o := rq.rest.2 - ∑ j ∈ S.erase i, pad j - body
  have hx (y : Pair) : spot A S rq pad i body y =
      rq.rest.1 ++ w1Encode (G.steer A (dec (o + enc G.b (image A (ShortLived.rotP 0 y))))) := by
    have e : rq.rest.2 - ∑ j ∈ S, update pad i (body - enc G.b (image A y)) j = o + enc G.b (image A y) := by
      rw [← Finset.sum_erase_add _ _ hi, update_self, Finset.sum_congr rfl fun j hj => by
        rw [update_of_ne (Finset.ne_of_mem_erase hj)]]
      simp only [o]; abel
    rw [spot, w1Of, e, ShortLived.rotP, rot_zero, rot_zero]
  obtain ⟨U, all, card⟩ : ∃ U : Finset (ZMod 512 × Fin 16), (∀ κ, κ ∈ U) ∧ #U = 512 * 16 :=
    ⟨univ, Finset.mem_univ, by rw [card_univ, Fintype.card_prod, ZMod.card, Fintype.card_fin]⟩
  calc _ ≤ mean (Setting.gauss G) fun y => ind (∃ κ ∈ U, rq.rest.1 ++ w1Encode (highBits
          (dec (o + enc G.b (image A (ShortLived.rotP 0 y))) + shift A κ)) = x) :=
        mean_mono _ fun y _ => ind_mono fun h => ⟨_, all _, (h.trans (hx y)).symm⟩
    _ ≤ ∑ _κ ∈ U, (2⁻¹ : ℝ≥0∞) ^ 500 := by
        refine (mean_ind_exists_le _ _ _).trans (sum_le_sum fun κ _ => ?_)
        by_cases hw : ∃ w, rq.rest.1 ++ w1Encode w = x
        · obtain ⟨w, rfl⟩ := hw
          exact le_trans (mean_mono _ fun y _ => ind_mono fun h => w1Encode_injective (List.append_cancel_left h))
            ((ShortLived.Mass.one_shift (gauss G.σ1) (each _ fun _ => gauss G.σ2) hb A o _ 0 w).trans good.le)
        · exact (mean_le _ fun y _ => (if_neg fun h => hw ⟨_, h⟩).le).trans zero_le
    _ = _ := by
        rw [sum_const, card, nsmul_eq_mul,
          ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
          one_div, ENNReal.inv_pow, show (500 : ℕ) = 13 + 487 from rfl, pow_add, ← mul_assoc,
          show ((512 * 16 : ℕ) : ℝ≥0∞) = 2 ^ 13 by norm_num, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, one_mul]
end HelpedWhiteout.Sessions.Points
