import MoulinCores.Witness.Signs

/-! # The tests of an honest run pass together -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.KeyOnly Finset Function Classical Honest

/-- On the row 13 of 25, all six tests of `SignsWhen` pass together at some end of the run. The point has `y = 0`, `y' = c s₂` and `w₁ = 0`. -/
theorem six_tests_met (H : Bytes → Out) (key : Key) (N : Counts) (v : Choices alone) (msg : Bytes) (h : Runs key N v)
    (hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0)))) :
    ∃ r ∈ (honestRun H key N v msg).support, let t := r.2.tries (2, 0)
      let ct := commitment H key.pub.pk msg t.arc; let c := sampleInBall (H ct)
      let σ := signature key.pub ct c t.arc (modq (t.noise.1 + scale c key.2.1))
      Admitted c ∧ (∀ i, alone.Inside i (r.2.low key (2, 0) c i)) ∧
      (r.2.kits (0, 0)).Passes alone.k (r.2.masked key (2, 0) { msg, chal := c, kit := (0, 0) }) ∧ size (centred σ.z) < 524288 - 196 ∧
      2 * size (scale c (low key.pub.2) - t.noise.2) + alone.cellError < 2 * 261888 ∧ weight σ.h ≤ 55 := by
  obtain ⟨tail, e, ht⟩ := run_law h H msg
  obtain ⟨ok, -, -, -, h1, h2, hk⟩ := h
  have xv : (4583040 : Fq).val = 4583040 := by decide +kernel
  let x : Vec 6 Fq := fun _ => 4583040
  have hx : ∀ i, alone.Inside i (x i) := fun i => by simp only [x, Profile.Inside, xv]; norm_num
  have fit := fit_sampleInBall _ hc
  generalize hcd : sampleInBall (H (commitment H key.pub.pk msg 0)) = c at hc fit
  obtain ⟨E, hE, hb⟩ := coin_passes (verdict coinTail) ok.scale fit (shifts _ c h1 hk fit)
    ⟨⟨v.cover, (fun i => (cross 0 key.2.1 i : Short)) - ∑ U, v.cover U - 0⟩, 0, 0⟩ rfl rfl v.pool
  let d : List (Vec 6 Fq) := List.replicate alone.T 0
  have hd : d.sum - alone.moved (alone.total d) = fun _ => -286440 := by
    funext i
    simp only [d, List.sum_replicate, smul_zero, Pi.sub_apply, Pi.zero_apply, Profile.moved, Profile.total, List.map_replicate,
      ZMod.val_zero, Nat.zero_div, zero_sub]
    decide +kernel
  obtain ⟨y, hy, a1, a2, a3, -, a5, a6⟩ := prepare_reaches (v := v) (key := key) ok (crew_nonempty ok) hE 0 (scale c key.2.2)
  rw [show #(crew v) = alone.T from v.crew.2] at a1
  have a4 := congrArg (·.nonce) (prepare_ends ok (crew_nonempty ok) (crew_card ok).le y hy).2
  have hR := prepare_rounded ok y hy
  have low : y.2.low key (2, 0) c = x := by
    rw [low_eq hR, a1, a5, a6, Common.image, modq_zero, app_zero, modq_scale, hd]
    funext i
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.ofNat_apply, Pi.zero_apply, x, Dither.modq, ZMod.val_zero, Nat.cast_zero]
    ring
  have arc : (y.2.tries (2, 0)).arc = 0 := funext fun i => by
    rw [hR.arc fit h2 (low ▸ hx i), low, a5]; simp only [x, xv, Pi.zero_apply]; decide +kernel
  have valid := zero_signs h1 h2 H msg
  obtain ⟨r, hr⟩ := (tail y.2).support_nonempty
  obtain ⟨e₁, -, -⟩ := ht _ r hr
  refine ⟨r, by rw [e, PMF.mem_support_bind_iff]; exact ⟨y, hy, hr⟩, ?_⟩
  simp only [e₁, arc, hcd, a6, low]
  simp only [hcd, Valid, accepts, verify_fixed, pure_bind] at valid
  have w := of_eq_true (Prog.ret.inj valid)
  refine ⟨hc, hx, ?_, w.1.1, ?_, w.2⟩
  · rw [Vault.masked, a4]
    show (y.2.kits (0, 0)).Passes alone.k (statistic alone.k key.2.1 (y.2.nonces (1, 0)) c + (y.2.kits (0, 0)).mask)
    rw [a2, a3]; exact hb
  · have b1 : size (scale c (Common.low key.pub.2)) ≤ 49 * 4096 := hcd ▸ size_scale_challenge_int _ (size_low_le _)
    have b2 : size (scale c key.2.2) ≤ 49 * 4 := hcd ▸ size_scale_challenge_int _ h2
    have b3 : size (scale c (Common.low key.pub.2) - scale c key.2.2) ≤ size (scale c (Common.low key.pub.2)) + size (scale c key.2.2) :=
      size_le_iff.2 fun i => (Int.natAbs_sub_le _ _).trans (add_le_add (size_le_iff.1 le_rfl i) (size_le_iff.1 le_rfl i))
    have b4 := (room alone (by simp)).2.2.2
    omega

end MoulinCores.Witness
