import Sylvanite.Proof.Impl.ProtoDefs
import Sylvanite.Proof.Math.Protocol.Bytes.Proofs
/-! The key-proof fields of `NizkLink`, for the encodings of the suite. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Hash Nizk Consts
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K]
  [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}

def KeyVerifyOk (h : Ctx.WF cx C) (hF : C.Fits) (f : ProofFits c k) : Prop :=
  ∀ st (pk : PubKey C.hashes) A (pf : Slice U64) h0,
    PkStmt.Rep h st ⟨pk.mat, A⟩ → digestV h0 = C.h0Pk hashFn pk →
    (do let p ← nizk.params_pk cx.s cx.rg.zq suites.COS_T
        nizk_pk.verify_pk cx.rg.zq cx.rg.ntt p st h0 pf) ⦃ b =>
      b = true ↔ ∃ π, wordsV pf.val = (proofBytes hF f).w π ∧ ((proofs C.hashes c k).pk.verify pk A π).val
        ((proofBytes hF f).pk.typedFn hashFn) = some true ⦄

open Classical in
def KeyProveOk (h : Ctx.WF cx C) (hF : C.Fits) (f : ProofFits c k) : Prop :=
  ∀ st (pk : PubKey C.hashes) A (w : P.PkWit) (xs : Slice _) (y : Slice U64) h0 σ
    (z : List ℤ), PkStmt.Rep h st ⟨pk.mat, A⟩ → digestV h0 = C.h0Pk hashFn pk → SmallWit w →
    Rows h xs.val (witList w).get → ModList P.q y.val z → z.length = C.Jg →
    (do let p ← nizk.params_pk cx.s cx.rg.zq suites.COS_T
        nizk.pk_prove cx.rg.zq cx.rg.ntt p st h0 xs y σ) ⦃ r =>
      (∀ pf ∈ r, pf.length ≤ 2 ^ 20) ∧
      r.map (fun pf => wordsV pf.val) =
        if (proofs C.hashes c k).cert w then
          (((proofs C.hashes c k).coinsPk.run (C.strm hashFn 0x87 (digestV σ) 0).word).1.bind fun r =>
            (((proofs C.hashes c k).provePk pk A w ((proofs C.hashes c k).pkMask z) r).val
              ((proofBytes hF f).pk.typedFn hashFn)).join).map (proofBytes hF f).w
        else none ⦄

end Sylvanite.Impl
