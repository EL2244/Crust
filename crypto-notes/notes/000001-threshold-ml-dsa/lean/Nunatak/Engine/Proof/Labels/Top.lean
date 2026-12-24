import Nunatak.Engine.Proof.Labels.Bytes
/-! # The PRF term of the engine from the PRF term of the streams -/
noncomputable section
namespace Nunatak.Engine.Labels
open Classical Finset Function Common Nunatak.Protocol Common.Channels
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

theorem loss_le (N : ℕ) (k : ℝ≥0∞) (hk : k ≤ 197) : (N : ℝ≥0∞) * (k * (260 * Rd.eps)) ≤ .ofReal (N / 2 ^ 304) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
    div_eq_mul_inv, ENNReal.inv_pow]
  refine mul_le_mul_right ?_ _
  have h : (2 : ℝ≥0∞) ^ 16 * 2⁻¹ ^ 16 = 1 := by rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  calc k * (260 * Rd.eps) = (k * 260) * (2⁻¹ ^ 16 * 2⁻¹ ^ 304) := by rw [Rd.eps, ← pow_add, mul_assoc]
    _ ≤ (197 * 260) * (2⁻¹ ^ 16 * 2⁻¹ ^ 304) := by gcongr
    _ ≤ 2 ^ 16 * (2⁻¹ ^ 16 * 2⁻¹ ^ 304) := by gcongr; norm_num
    _ = 2⁻¹ ^ 304 := by rw [← mul_assoc, h, one_mul]

theorem labelled : Labelled := by
  intro _ W F M e e' G strong c B N hB D
  have keyed : W.env.Pr (Prod.fst <$> D.serve (underKeys (design e e' G)) fun _ => none) ≤
      W.env.Pr (Prod.fst <$> (toStreams e e' D).serve (underKeys G) fun _ => none) := by
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [Env.law_true, Env.law_true]
    refine mean_mono _ fun w _ => ?_
    simp only [toStreams, mean_lawWith_map, mean_lawWith_serve]
    simpa using keyed_le e e' W.env.answer G D w (fun r => ind r.1) (fun r => ind (r.1 ∨ r.2.1)) (fun _ => ind_le_one _)
      fun r r' h => h.elim (fun h => (ind_le_one _).trans (ind_pos (.inr h)).ge) fun h => ind_mono fun a => .inl (h ▸ a)
  have random : W.env.Pr (aside (fun _ => unif (Fin 256)) (toStreams e e' D)) ≤
      W.env.Pr (aside (fun _ => unif (Seed F M)) D) + N / 2 ^ 304 := by
    refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by positivity) ?_
    rw [Env.law_true, Env.law_true, ← mean_add_const]
    refine mean_mono _ fun w _ => ?_
    simp only [aside, toStreams, mean_lawWith_map, mean_lawWith_serve]
    have := (random_hosts e e' W).game c (design e e' G) strong hB (u₁ := (False, fun _ => none, w)) (u₂ := (fun _ => none, w))
      ⟨rfl, id, fun _ => rfl, fun _ => ⟨fun _ _ => rfl, fun _ _ h => absurd h (by simp)⟩⟩
      (fun r => ind (r.1 ∨ r.2.1)) (fun r => ind r.1) (fun _ => ind_le_one _) fun r r' h =>
        h.elim (fun h => (ind_le_one _).trans (ind_pos h).ge) fun ⟨h, T, t⟩ => ind_mono fun a => h ▸ a.resolve_right t.2.1
    rw [one_mul] at this
    exact this.trans (add_le_add le_rfl (loss_le N 195 (by norm_num)))
  unfold prfMany
  linarith

theorem realizesKmac_of (h : Realizes) : RealizesKmac := by
  intro _ H expandA F M e e' strong c B N hB W Fpr
  have a := h H expandA F M Fpr strong c B
  have b := labelled W F M e e' kmac strong c B N hB
  dsimp only at a b
  linarith
end Nunatak.Engine.Labels
