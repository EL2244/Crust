import Sylvanite.Proof.Impl.ReduceExtRun
import Sylvanite.Proof.Impl.ReduceExtBasis
import Sylvanite.Proof.Impl.ReduceExtGather
import Sylvanite.Proof.Impl.ReduceExtNote
import Sylvanite.Proof.Impl.ReduceServeDefs
/-! The index and the extractor, as the handlers use them. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Hash Consts
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {e : ℕ} [NeZero e] {β : ZMod P.q}
  [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C β))] [Fintype (Kx e β)]
  {c : ClientCfg P (Kx e β)} {k : KeyCfg P} {wf : Ctx.WF cx C} {h : C.Fits} {f : ProofFits c k}

def extLink (ha : ClAgrees cx.s c) (L : Link wf h f) (hM : L.MxOk) (nZ zS) :
    L.env.ExtLink (C.extractor c k)
      (Cost.view (Z := C.seeded c k) (bridge h (proofBytes h f)) (C.parts c k nZ zS)) where
  Ix := Ix C c k
  empty := Ix.empty
  det _ _ _ _ _ := rfl
  note ix Λ b v hi := note_spec h f wf ha nZ zS ix Λ b v hi
  witness s ck Λ info req tw u v tag hv rq a1 a2 a3 a4 a5 a6 a7 a8 := by
    obtain ⟨w, e, hw⟩ := witness_spec Sylvanite.Impl.ext_gather_spec basis_spec ha L hM s ck Λ info req u v tw tag rq hv
      a1 a2 a3 a5 a4 a7 a8 a6
    exact WP.spec_mono hw fun _ ⟨sl, e1, e2⟩ => ⟨sl, w, e1, e, e2⟩

end Sylvanite.Impl
