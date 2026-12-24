import Sylvanite.Gen.Shipped
import Sylvanite.Gen.Xof
import Sylvanite.Proof.Impl.HashView
import Sylvanite.Spec.Lemmas.Code.ShakeMore
import Sylvanite.Spec.Lemmas.Eqns.Math.Fips202.Incremental
import Sylvanite.Proof.Defs.Lemmas.Eqns.Impl.Shake
/-! The byte interface of `sponge.rs` computes SHAKE256 of FIPS 202. -/
open Aeneas Aeneas.Std sylvanite_core Shipped

namespace Sylvanite.Impl.Shake
open Fips202

theorem shake256_spec (m out : Slice U8) :
    xof.shake256 m out ⦃ out' => bytesV out'.val = shake256 (bytesV m.val) out.length ⦄ := by
  unfold xof.shake256
  step with new_spec as ⟨h, hh⟩
  step with absorb_spec _ _ _ hh as ⟨h1, hh1⟩
  step with finish_spec _ _ hh1 as ⟨r, hr⟩
  step with squeeze_spec _ _ _ _ hr as ⟨r1, o, _, ho⟩
  rw [ho]; simp [shake256Slice, slice, shake256_eq]

end Sylvanite.Impl.Shake
