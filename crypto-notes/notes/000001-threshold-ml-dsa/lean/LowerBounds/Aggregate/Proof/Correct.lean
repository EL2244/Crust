import LowerBounds.Aggregate.Statement.Signer65
import Common.Tools.Rounding
import Common.Tools.Challenge
/-! # The verifier recomputes the signer's value -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Common Common.Negacyclic

theorem size_s1 (k : Key) : size k.s.1 ≤ 4 := size_le_iff_abs.2 fun i => by
  have := (k.s1 i).isLt; simp only [Key.s]; rw [abs_le]; omega
theorem size_s2 (k : Key) : size k.s.2 ≤ 4 := size_le_iff_abs.2 fun i => by
  have := (k.s2 i).isLt; simp only [Key.s]; rw [abs_le]; omega

theorem correct (k : Key) (y : Nonce) (ct : Seed) (σ : Signature) (h : respond k y ct = some σ) :
    point k.pub σ = commit k y ∧ σ.ct = ct := by
  unfold respond at h
  simp only at h
  split_ifs at h with hp
  obtain rfl := Option.some.inj h
  refine ⟨?_, rfl⟩
  obtain ⟨-, h2, h3, -⟩ := hp
  set c := sampleInBall (k.ball ct)
  have e : k.A.app (y.val + scale c (modq k.s.1)) - scale c (scaleUp (high k.t)) =
      k.A.app y.val - scale c (modq k.s.2) + scale c (modq (low k.t)) := by
    rw [← sub_scaleUp_high, scale_sub, app_add, app_scale, Key.t, image, scale_add]; abel
  have hs : size (centred (scale c (modq k.s.2))) ≤ 49 * 4 :=
    size_scale_challenge _ ((size_centred_modq _).trans (size_s2 k))
  show (fun i => useHint _ ((k.A.app _ - scale c (scaleUp (high k.t))) i)) = _
  have h3' : size (centred (-scale c (modq (low k.t)))) < 261888 := (size_neg _).trans_lt h3
  have h4 : size (lowBits (k.A.app y.val - scale c (modq k.s.2))) + size (centred (scale c (modq k.s.2))) < 261888 := by
    omega
  rw [e, useHint_makeHint_vec h3', add_neg_cancel_right, commit, ← highBits_stable h4, sub_add_cancel]
end LowerBounds.Aggregate.MLDSA
