import Rime.Proof.Figures.Samp
import Rime.Proof.OpenSessions.Plan
import Rime.Proof.Sessions.Plan
open Common Common.Hop Rime.Constants
noncomputable section
namespace Rime.Bound
open Classical Finset Shared.Games Shared.GamesRime Rime.Lemmas.Sampler Real
theorem maskS_le {b : ℕ} (h : 2 ≤ b) (h' : b ≤ 2 ^ 40) : maskS qM 80 b ≤ exp (b ^ 2 / 2 ^ 116) := by
  have hb : (b : ℝ) ≤ 2 ^ 40 := by exact_mod_cast h'
  have h0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  refine (Lemmas.Sampler.maskS_le qM 80 b (by norm_num [qM]) (by omega) (by norm_num [qM]) ?_).trans (le_trans ?_ (add_one_le_exp _))
  · rw [div_le_one (by positivity)]; unfold qM; push_cast; nlinarith
  · have e : 2 ^ 80 % qM = 489402 := by norm_num [qM]
    rw [e]; unfold qM
    have c : (b : ℝ) ^ 3 ≤ 2 ^ 40 * b ^ 2 := by rw [pow_succ, mul_comm]; gcongr
    have s : (0 : ℝ) ≤ (b : ℝ) ^ 2 := by positivity
    norm_num at c ⊢
    linarith
theorem mask_le {b : ℕ} (h : 2 ≤ b) (h' : b ≤ 2 ^ 40) (m : ℕ) : Share.maskMoment b ^ (m / b : ℝ) ≤ exp (1280 * m * b / 2 ^ 116) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have e : Share.maskMoment b = maskS qM 80 b ^ 1280 := by
    have : Hop.moment b Share.maskLaw (unif _) 1 = Constants.moment b ((unif (Fin 99 → Block)).map maskOf) (unif _) := by
      simp only [Hop.moment, Constants.moment, Share.maskLaw, Pi.one_apply, mul_one]
    rw [Share.maskMoment, this, moment_of_prod hb.le _ (fun r : Fq => .ofReal (maskLaw qM 80 r.val)) mask_apply, ZMod.card,
      moment_one' q rfl 80 b hb.le, ENNReal.toReal_pow, ENNReal.toReal_ofReal (maskS_nonneg _ _ _)]
  rw [e]
  refine (rpow_le_rpow (pow_nonneg (maskS_nonneg _ _ _) _) (pow_le_pow_left₀ (maskS_nonneg _ _ _) (maskS_le h h') _)
    (by positivity)).trans (le_of_eq ?_)
  rw [← exp_nat_mul, ← exp_mul]; congr 1; field_simp; push_cast; ring
theorem void_le {ℓ : Line} (h : ℓ ∈ lines) : 0 ≤ Sess.void ℓ ∧ Sess.void ℓ ≤ void := by
  have v : 0 ≤ void := by unfold void; positivity
  refine ⟨Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg, Real.iSup_le (fun j => ?_) v⟩
  have m : ℓ.place j ∈ ℓ.places := by
    have n : ℓ.places ≠ [] := by revert ℓ; simp [lines]
    unfold Line.place
    rcases hl : ℓ.places with _ | ⟨P, l⟩
    · exact (n hl).elim
    · rw [List.getD_eq_getElem?_getD]
      cases e : (P :: l)[j]? with
      | none => simp
      | some y => exact List.mem_of_getElem? e
  exact ENNReal.toReal_le_of_le_ofReal v (samples.1 _ _ (.inr (.inl ⟨ℓ, h, .inl ⟨_, m, rfl⟩⟩))).1
end Rime.Bound
