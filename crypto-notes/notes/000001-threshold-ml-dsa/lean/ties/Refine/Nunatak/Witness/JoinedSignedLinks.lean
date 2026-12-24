import Refine.Nunatak.Statement.JoinedSigned
import Refine.Mldsa.Main
/-! # The scheme of the crate's tests meets the premise on the verifier

No run of the game is shown at this scheme: neither that its signer answers, which ML-DSA's need not, nor a distinct list of keys. -/
noncomputable section
namespace Refine.Nunatak.Joined.Signed.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust
open _root_.Nunatak.Engine.Keygen.Signed (Scheme)

/-- ML-DSA-87 of FIPS 204 at the bounds of the crate mldsa, under the context nunatak/links and with deterministic signing. -/
def links : Scheme where
  PK := Bytes
  SK := Bytes
  Sig := Bytes
  keygen := (fun xi => (Fips204.keyGen Fips204.ml87 Fips204.real Mldsa.used (List.ofFn xi)).getD ([], [])) <$>
    sample (unif (Fin 32 → Fin 256))
  sign sk m := pure (Fips204.sign Fips204.ml87 Fips204.real Mldsa.used sk m (ascii "nunatak/links") (List.replicate 32 0)).join
  verify pk m σ := pure (Fips204.verify Fips204.ml87 Fips204.real Mldsa.used pk m σ (ascii "nunatak/links") = some (some true))
/-- **Its verifier draws nothing**, and is the call of the crate mldsa that tests/common/links.rs makes. -/
def Linked : Prop := Nonempty links.Sig ∧ (∀ pk m σ, NoDraw (links.verify pk m σ)) ∧
  ∀ pk ctx M sig : Slice U8, bytes ctx.val = ascii "nunatak/links" →
    mldsa.verify.verify .MlDsa87 pk ctx M sig ⦃ r => links.verify (bytes pk.val) (bytes M.val) (bytes sig.val) = pure (r = true) ⦄
theorem linked : Linked := ⟨⟨([] : Bytes)⟩, fun _ _ _ => trivial, fun pk ctx M sig h => by
  refine spec_mono (Mldsa.verifies .MlDsa87 pk ctx M sig default).1 fun r e => ?_
  rw [h] at e
  exact congrArg Prog.ret (propext e.symm)⟩

end Refine.Nunatak.Joined.Signed.Witness
