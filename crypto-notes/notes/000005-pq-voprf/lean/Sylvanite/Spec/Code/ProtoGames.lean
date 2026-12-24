import Sylvanite.Spec.Code.ProtoMain
import Sylvanite.Spec.Math.Protocol.Bytes.WireOmu
/-!
The encodings of SPEC 9, and `Plays`: the statement that the code computes the honest parties of the games of
Spec/WireGames.lean.
-/
open Aeneas Aeneas.Std sylvanite_core Function
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Hash

namespace Env
variable (E : Env)

/-- The encodings of SPEC 9. -/
noncomputable def codec : E.S.Codec := E.C.codec E.N E.nz.encCl E.nz.encPk

/-- On all byte strings, and on keys and states that represent those of the specification, each function returns what
the party on byte strings returns when `run` gives the values of its programs. -/
structure Plays {Q : Type} {R : Q → Type} (H : ∀ q, R q) (run : ∀ {α}, E.Z.M α → Comp Q R α) :
    Prop where
  generate : ∀ seed, keygen.generate E.cx seed ⦃ r =>
    Computes H (run (E.Z.keyGen (digestV seed))) (fun b k =>
      bytesV b.1.val = E.codec.pk (k.2.pk, k.2.π) ∧
      ∃ srv, server.load_sk E.cx b.2.deref = .ok (.Ok srv) ∧ E.ServerRep srv k.2) r ⦄
  validate : ∀ b : Slice U8, keygen.validate E.cx b ⦃ r =>
    Computes H (run (E.Z.wValidate E.codec (bytesV b.val))) E.KeyRep r ⦄
  blind : ∀ key ck (info : Slice U8) (inputs : alloc.vec.Vec _) rnd, E.KeyRep key ck →
    client.blind E.cx key info inputs rnd ⦃ r =>
      Computes H (run (Prod.snd <$> E.Z.wBlind E.codec ck (bytesV info.val)
        (inputs.val.map fun v => bytesV v.val) (digestV rnd)))
        (fun a b => bytesV a.1.val = b.1 ∧ E.StateRep a.2 b.2) r ⦄
  blindEvaluate : ∀ srv k (info req : Slice U8), E.ServerRep srv k →
    server.blind_evaluate E.cx srv info req ⦃ r =>
      Computes H (run (E.Z.wEvaluate E.codec k (bytesV info.val) (bytesV req.val)))
        (fun a b => bytesV a.val = b) r ⦄
  finalize : ∀ st cs (resp : Slice U8), E.StateRep st cs →
    client.finalize E.cx st resp ⦃ r =>
      Computes H (run (E.Z.wFinalize E.codec cs (bytesV resp.val)))
        (fun a b => a.val.map digestV = List.ofFn b) r ⦄
  evaluate : ∀ ek kid k (info input : Slice U8), E.EkRep ek kid k →
    server.evaluate E.cx ek info input ⦃ r =>
      Computes H (run (E.Z.wPrf E.codec kid k (bytesV info.val) (bytesV input.val)))
        (fun a b => digestV a = b) r ⦄

end Env
end Sylvanite.Impl
