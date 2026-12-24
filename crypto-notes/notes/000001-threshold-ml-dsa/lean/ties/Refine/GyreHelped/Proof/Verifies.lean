import Refine.GyreHelped.Proof.Finish
/-! # Each signature of the coordinator verifies -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open Refine.Mldsa (Poly SignedPoly Red AllRed AllUnder Under rq ri si r2 vq vi v2 centre1 norm1 IsMatrix)
open Fips204.Ntt (ntt intt elt)

theorem signature_accepted {P : Setting} {msg b : Bytes} {v : Gyre.Online.View} {m : Vec 5 Fq}
    (h : P.signature (take 48 (H (P.mu msg ++ w1Encode v.1))) v m = .ok b) :
    ∃ σ : Sig, b = Fips204.sigEncode Fips204.ml65 σ.ct (rows (centred σ.z)) (rows σ.h) ∧
      (size (centred σ.z) < 524288 - 196 ∧ σ.ct = take 48 (H (P.mu msg ++ w1Encode fun i => useHint (σ.h i)
        ((P.a.2.app σ.z - scale (sampleInBall (H σ.ct)) (scaleUp (high P.t))) i)))) ∧ weight σ.h ≤ 55 := by
  rw [Setting.signature] at h
  split_ifs at h with g
  exact ⟨_, (Except.ok.inj h).symm, ⟨g.1, congrArg (fun w => take 48 (H (P.mu msg ++ w1Encode w))) (funext g.2.1).symm⟩, g.2.2⟩

theorem accepts_fixed (k : PK) (M : Bytes) (s : Sig) : accepts (LowerBounds.Exact.fixedHash H) 55 k M s =
    pure ((size (centred s.z) < 524288 - 196 ∧ s.ct = take 48 (H (take 64 (H (take 64 (H k.encode) ++ M)) ++ w1Encode
      fun i => useHint (s.h i) ((k.A.app s.z - scale (sampleInBall (H s.ct)) (scaleUp k.t1)) i)))) ∧ weight s.h ≤ 55) := by
  simp only [accepts, verify, recompute, digest, LowerBounds.Exact.fixedHash, pure_bind]
  rfl

theorem verifies [Wide] : Verifies := by
  intro X O P p x s msg replies sig hX hp hs hm sm e
  have h := ((leads O P p hX hp).2 x s hs).2.2.2.2.2.2 replies sm
  have h := h.2.2.2.2.2.2
  rw [e, spec_ok, Session.finish, hm] at h
  cases hu : s.unlock O (owned replies.val) with
  | error _ => rw [hu] at h; exact h.elim
  | ok m =>
    simp only [hu, Bind.bind, Except.bind] at h
    cases hb : P.signature (take 48 (H (P.mu (bytes msg.val) ++ w1Encode (Layer.highOfPacked s.a.d (s.e.getD 0)))))
      (Layer.highOfPacked s.a.d (s.e.getD 0), s.psi.getD 0) m with
    | error _ => rw [hb] at h; exact h.elim
    | ok b =>
      rw [hb] at h
      obtain ⟨σ, g1, g2⟩ := signature_accepted (v := (_, _)) hb
      refine ⟨σ, h.trans g1, (accepts_fixed _ _ _).trans (congrArg pure (eq_true g2)), fun whole => ?_⟩
      obtain ⟨A, a1, _, a3⟩ := hp.matrix
      have lc : σ.ct.length = 48 := by rw [g2.1.2, take, List.length_take, List.length_ofFn]; rfl
      have trip := Fips204.sig_trip (p := Fips204.ml65) (.inr (.inl rfl)) σ.ct (rows (centred σ.z)) (rows σ.h) lc
        (by rw [Fips204.norm_eq_size, ← Fips204.toVec_eq, toVec_rows]; exact g2.1.1.trans (by decide))
        (by change Fips204.weight _ ≤ 55; rw [← Fips204.weight_toVec, toVec_rows]; exact g2.2)
      rw [← g1] at trip
      obtain ⟨l, d⟩ := decode_of P.a P.t
      have := (Fips204.agrees Fips204.real Mldsa.used P.pk.encode (bytes msg.val) b A le_rfl l
        (by rw [Setting.pk, d]; exact a1) (by rw [trip.2]; exact whole)).2 ⟨trip.1, _, _, _, trip.2, by
          rw [Setting.pk, toPK_of P.a P.t a3, Fips204.toSig, toVec_rows, toVec_rows, Common.modq_centred, Fips204.fixed_accepts,
            Fips204.pure_eq_true]
          exact g2⟩
      obtain ⟨r, e, hr⟩ := spec_imp_exists (Mldsa.verify_internal_spec .MlDsa65 p.pk.deref msg sig.deref)
      rw [e, hr.2 (by rw [deref_val, deref_val, hp.pk, show bytes sig.val = b from h]; exact this)]
end Refine.GyreHelped
