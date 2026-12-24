import Sylvanite.Spec.Code.ProtoTop
import Sylvanite.Proof.Impl.ProtoGames
import Sylvanite.Proof.Math.Protocol.Bytes.Proofs
import Sylvanite.Proof.Math.Protocol.Bytes.FactsInstance
/-!
The code against the honest parties of the games in Spec/Bytes.lean, with the hash function in place of the
random oracle.
-/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Hash Nizk Consts

variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K]
  [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}

variable {wf : Ctx.WF cx C} {h : C.Fits} {f : ProofFits c k}

/-- What the refinement statements call the value of a program is the value, under the hash, of the
program that the games over strings run. -/
theorem Link.val_env (L : Link wf h f) {α : Type} (p : (C.seeded c k).M α) :
    p.val L.env.H = (p.subst (bridge h (proofBytes h f)).read).val
      (R := Bridge.RB (List Byte) Block) hashFn :=
  (Bridge.val_subst_read _ _ _).symm

/-- The code writes messages as the games on byte strings do. -/
theorem Link.codec_env (L : Link wf h f) : L.env.codec =
    C.codec (proofs C.hashes c k) (C.clCodec c).words (C.pkCodec k).words := by
  rw [← L.encCl, ← L.encPk]; rfl

theorem Link.plays (L : Link wf h f) (R : L.env.Refines) : L.Plays :=
  (R.plays L.wfCl L.wfPk).congr L.val_env

theorem Link.good (L : Link wf h f) {lam a w β : ℕ} (hc : c.Ok) (hk : k.Ok lam a) (hN : P.NoWrap)
    (hB : (C.full c k).Bounded w β) : L.env.Good where
  supported := C.full_supported c k
  noWrap := hN
  bounded := ⟨w, β, hB⟩
  cl := hc.complete
  pk := KeyCfg.sys_complete hk C.hashes
  detCl := (hc.costs (H := C.hashes)).det
  detPk := (KeyCfg.sys_costs hk C.hashes).det

end Sylvanite.Impl
