import LateApproval.Proof.Two.Ruled

/-! # Two rounds: the step to the signer with rules counts no call of the hash -/
noncomputable section
namespace LateApproval.Two
open Common Common.KeyOnly Function Classical
open MoulinTables (Counts Spread KeyTest mostSpread)
open MoulinTables.Two MoulinTables.Two.Ruled
open MoulinCores (bits Good)
open scoped ENNReal

theorem ruled_le (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (m : ℕ) (ok : p.Ok) (hC : C ⊆ C') (hf : C'.card ≤ p.f)
    (asks : Law.Calls (!Sum.isLeft ·) (around C C' Q A) (16 * m)) : let N : Counts := ⟨Q, 32 * m + 1⟩
    Pr (but C C' Q Released A) ≤ bits 217 + bits 300 + 32 * m * bits 512 +
      Pr (strictAll (ruled p N) N.caps excused (Prod.fst <$> around C C' Q A)) := by
  intro N
  have bad : mean (ideal Stock.key) (fun key => ind (¬ Good key.1.2 ∨ ¬ Spread key.1.2)) ≤ 1 / 2 ^ 217 + .ofReal (bits 300) := by
    refine (mean_ind_or_le ..).trans (add_le_add (MoulinCores.Hash.bad_matrices MoulinCores.goodMatrices) ?_)
    simp only [ideal, mean_bind', mean_pure', mean_const, mean_unif_prod]
    rw [mean_ind]; exact mostSpread
  have := Whole.lift (fun _ : Bytes => unif Out) (but C C' Q Released A) (strictAll (ruled p N) N.caps excused (Prod.fst <$> around C C' Q A))
    (pure False) (pure False) 1 (((32 * m : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) + (1 / 2 ^ 217 + .ofReal (bits 300))) fun g => by
      rw [fixed_false, add_zero, add_zero, one_mul, fixed_but, fixed_strictAll, ← add_assoc, ← mean_add_const]
      refine le_trans (mean_le_add_bad _ (fun _ => mean_ind_le_one ..) fun key hk good => ?_) (add_le_add_right bad _)
      have short : size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 := by
        simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
        obtain ⟨a, -, s, hs, rfl⟩ := hk
        exact Stock.key_short hs
      rw [not_or, not_not, not_not] at good
      by_cases t : KeyTest key.2
      · refine (good_le (N := N) C C' A ok hC hf ⟨good.1, good.2, short.1, short.2, t⟩ asks (by show _ < 32 * m + 1; omega)).trans ?_
        exact add_le_add_right (mul_le_mul_left (Nat.cast_le.2 (by omega)) _) _
      · exact (mean_le _ fun r hr => (ind_neg fun w => w.2.1 (never_stored C C' Q A t r hr)).le).trans zero_le
  rw [one_mul, show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, ← law_eq_lazy,
    ← law_eq_lazy] at this
  have b := MoulinCores.Join.bits_pos 300
  have e : ((32 * m : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) + (1 / 2 ^ 217 + .ofReal (bits 300)) = .ofReal (bits 217 + bits 300 + 32 * m * bits 512) := by
    rw [MoulinCores.Join.bits_ofNat 217, MoulinCores.Join.bits_ofNat 512, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) b.le, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), add_comm]
    simp only [one_div, ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < 2 ^ 512 by positivity), ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < 2 ^ 217 by positivity),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, Nat.cast_mul, Nat.cast_ofNat]
  rw [e] at this
  rw [add_comm]
  have b' := MoulinCores.Join.bits_pos 217; have b'' := MoulinCores.Join.bits_pos 512
  exact toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by positivity) this

end LateApproval.Two
