import Refine.NilasRoot.Refused.Statement
import Refine.NilasRoot.Witness.Faces
import Common.Threshold.Refused.Proof.Bearing
/-! # Faces of the roots whose key counts from its birth -/
noncomputable section
namespace Refine.NilasRoot.Code
open Common Common.Threshold Refine.Nilas.Code Classical
open _root_.NilasRoot (Root sharedH graupelHash moulinHash majorityHash gyreHash)

theorem born_face {Y : Setting} {O : _root_.NilasRoot.Oracles} (ι : sharedH.Among O) {τ : Types} {X : Scheme τ O.Z O.V} (M : Model X)
    (C level) (enc : τ.Msg → Bytes) (msg : Bytes → τ.Msg) (sig : Sig → τ.Sig) (h1 : ∀ m, enc (msg m) = m) (h2 : ∀ m, msg (enc m) = m)
    (h3 : Function.Surjective sig) (pk : Tables Y ι.rest → τ.Key → PK)
    (hv : ∀ t pub k m σ, Common.fixed (named ι t) (X.verify pub k (msg m) (sig σ)) =
      Common.fixed t.nilas (accepts Nilas.hashH 55 (pk t k) m σ)) : HasBornFace Y ι M C enc level pk := fun holds both anchors => by
  have law (t : Tables Y ι.rest) (k m) (w : Forgery τ) (s : Config X) :
      Common.fixed t (ofRoot ((Root.born ι M C enc level).valid k m w s)) =
        (Common.fixed (named ι t) (X.verify s.log.pub w.origin.key w.msg w.sig)).map fun v =>
          (v ∧ M.bearing.Protects s.log (strictAt level) w.origin) ∧ w.origin.key = k ∧ enc w.msg = m := by
    refine (fixed_named ι t _).trans ((fixed_map ..).trans ?_)
    rw [show Common.fixed (named ι t) (M.bearing.valid s.log level w) = _ from fixed_map .., PMF.map_comp]; rfl
  refine ⟨⟨Holding τ, (·.key), fun h m σ => ⟨h, msg m, sig σ⟩, fun t h _ => pk t h.key,
    fun _ h _ s => M.bearing.Protects s.log (strictAt level) h, holds, both, anchors, fun t h m σ s => ?_, fun t k m w s hw => ?_⟩,
    rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => Refused.Proof.protects_bearing⟩
  · rw [law, hv]; simp only [h1, and_true]
  · rw [law] at hw
    obtain ⟨v, -, e⟩ := (PMF.mem_support_map_iff ..).1 hw
    obtain ⟨-, rfl, rfl⟩ := of_eq_true e
    obtain ⟨σ, e⟩ := h3 w.sig
    exact ⟨w.origin, σ, rfl, by rw [h2, e]⟩
theorem bornFaces : BornFaces := by
  refine fun Y => ⟨fun E F T N C => ?_, fun Q C => ?_, fun G level => ?_, fun p E => ?_⟩
  · exact born_face (τ := Graupel.types) _ _ _ _ id id id (fun _ => rfl) (fun _ => rfl) Function.surjective_id (fun _ k => k)
      fun t _ k m σ => accepts_on (named graupelHash t) (fun x => call (Graupel.Oracle.H x)) t.nilas
        (fun y => congrArg PMF.pure (named_point graupelHash t y)) k m σ
  · refine born_face (τ := MoulinUnaided.τ) _ _ _ _ id id id (fun _ => rfl) (fun _ => rfl) Function.surjective_id _ fun t _ k m σ => ?_
    rw [← named_rest moulinHash t]
    exact accepts_on (named moulinHash t) (fun x => call (Moulin.IdealSigner.Oracle.hash x)) t.nilas
      (fun y => congrArg PMF.pure (named_point moulinHash t y)) _ m σ
  · refine born_face (τ := MoulinMajority.Threshold.types G) _ _ _ _ id id id (fun _ => rfl) (fun _ => rfl) Function.surjective_id _
      fun t _ k m σ => ?_
    rw [← named_rest majorityHash t]
    exact accepts_on (named majorityHash t) (fun x => call (Moulin.Proof.Box.Ora.h x)) t.nilas
      (fun y => congrArg PMF.pure (named_point majorityHash t y)) _ m σ
  · exact born_face (τ := Gyre.Engine.Scheme.types p) _ _ _ _ id id id (fun _ => rfl) (fun _ => rfl) Function.surjective_id
      (fun _ k => k) fun t _ k m σ => accepts_on (named (gyreHash p) t) (fun x => call (Sum.inl x)) t.nilas
        (fun y => congrArg PMF.pure (named_point (gyreHash p) t y)) k m σ
end Refine.NilasRoot.Code
