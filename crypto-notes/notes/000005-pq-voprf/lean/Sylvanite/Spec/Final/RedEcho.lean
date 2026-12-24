import Sylvanite.Spec.Final.Sylvanite
import Sylvanite.Spec.Final.RedForger
/-! The server's answers to simulated requests, computed without the secret key. -/
namespace Sylvanite.Final
open Function (partialInv)
open Suite
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)

/-- The response to the slot values of a simulated request. -/
noncomputable def reply : Option (Dummy P) → (C.seeding N).M Bytes
  | some (kid, t, ct, z) => W.resp <$> (C.seeding N).lift ((C.suite N).respond kid t ct z)
  | none => pure []

/-- Verifies a request under the public key and, if it is accepted, returns `resp`. -/
noncomputable def again (pk tag req resp : Bytes) : (C.seeding N).M (Option Bytes) :=
  match partialInv W.tag tag, partialInv W.req (cut req) with
  | some t, some r => do
    let some ck ← (C.seeding N).wValidate W (cut pk) | pure none
    (C.seeding N).lift do
      let some h := (C.suite N).H.toH (← hash (.ht ck.kid t)) | pure none
      (fun ok => if ok then some resp else none) <$>
        liftCl ((C.suite N).cl.verify ⟨ck.kid, t, h, r.ct⟩ ck.K r.π)
  | _, _ => pure none

noncomputable def echo (Good : P.PkWit → Prop) :
    (typed W (attempts W) Good).Echo (clientSim W Good) where
  reply st := liftR (reply W st)
  again pk t req resp := (0, ·) <$> liftR (again W pk t req resp)

end Sylvanite.Final
