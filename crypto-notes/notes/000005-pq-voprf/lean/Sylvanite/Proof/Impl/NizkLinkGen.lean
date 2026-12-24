import Sylvanite.Proof.Impl.NizkClient
import Sylvanite.Proof.Impl.NizkLinkDefs
import Sylvanite.Proof.Impl.ProtoTop
/-! The proof-system code refines the two proof systems of a suite. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Hash Nizk Consts
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {e : ℕ} [NeZero e] {β : ZMod P.q}
  [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C β))] [Fintype (Kx e β)] {c : ClientCfg P (Kx e β)}
  {k : KeyCfg P}

noncomputable def nizkLink (h : Ctx.WF cx C) (hF : C.Fits) (f : ProofFits c k) (ha : ClAgrees cx.s c)
    (hW : clWords c ≤ 2 ^ 20) (hC : c.nCoins * 256 ≤ 17 * C.B) (kv : KeyVerifyOk h hF f)
    (kp : KeyProveOk h hF f) : Link h hF f where
  nz :=
    { encCl := (C.clCodec c).words
      encPk := (proofBytes hF f).w
      wfCl := fun _ => True
      wfPk := fun _ => True
      nePk := ⟨⟨default, [], 0, [], []⟩⟩
      Mx := fun mx K => KeyMat C.logN h.rg.root cx.pa.shape mx (keyM K)
      detVerCl := cl_det_verify _
      detVerPk := pk_det_verify _
      detCl := cl_det_prove _
      detPk := pk_det_prove _
      injCl := cl_words_inj hF f
      injPk := (proofBytes hF f).hw
      proveWfCl := fun _ _ _ _ _ _ _ => trivial
      proveWfPk := fun _ _ _ _ _ _ _ => trivial
      key_matrix := key_matrix_spec h (params_a_of_eq ha h.rg.zq h.pa).2.1
      client_verify := fun mx K st hh u v pf h0 x a1 a2 a3 a4 a5 a6 =>
        WP.spec_mono (client_verify_spec h ha hF f mx K st hh u v pf h0 x a1 a2 a3 a4 a5 a6) fun _ hb =>
          hb.trans ⟨fun ⟨π, h⟩ => ⟨π, trivial, h⟩, fun ⟨π, _, h⟩ => ⟨π, h⟩⟩
      client_prove := client_prove_spec h ha hF f hW hC
      verify_pk := fun st pk A pf h0 a1 a2 => WP.spec_mono (kv st pk A pf h0 a1 a2) fun _ hb =>
          hb.trans ⟨fun ⟨π, h⟩ => ⟨π, trivial, h⟩, fun ⟨π, _, h⟩ => ⟨π, h⟩⟩
      pk_prove := kp }
  encCl := rfl
  encPk := rfl
  wfCl := fun _ => trivial
  wfPk := fun _ => trivial

end Sylvanite.Impl
