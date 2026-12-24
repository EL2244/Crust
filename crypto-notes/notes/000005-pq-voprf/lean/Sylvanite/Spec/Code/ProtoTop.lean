import Sylvanite.Spec.Code.ProtoGames
import Sylvanite.Spec.Math.Protocol.Bytes.Proofs
import Sylvanite.Spec.Math.Protocol.Bytes.FactsInstance
/-!
The code against the honest parties on byte strings (Spec/WireGames.lean), with the hash function in place of the
random oracle.
-/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Hash Nizk Consts

variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K]
  [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}

/-- The proof-system code refines the two proof systems, and sends proofs in their encodings. -/
structure Link (wf : Ctx.WF cx C) (h : C.Fits) (f : ProofFits c k) where
  nz : NizkLink wf (proofs C.hashes c k) ((proofBytes h f).cl.typedFn hashFn)
    ((proofBytes h f).pk.typedFn hashFn)
  encCl : nz.encCl = (C.clCodec c).words
  encPk : nz.encPk = (C.pkCodec k).words
  wfCl : ∀ π, nz.wfCl π
  wfPk : ∀ π, nz.wfPk π

variable {wf : Ctx.WF cx C} {h : C.Fits} {f : ProofFits c k}

noncomputable def Link.env (L : Link wf h f) : Env where
  cx := cx
  P := P
  C := C
  N := proofs C.hashes c k
  H := Hs h (proofBytes h f) hashFn
  wf := wf
  nz := L.nz
  eqs := L.encPk ▸ hashEqs h (proofBytes h f) hashFn

/-- The code computes the parties of Spec/WireGames.lean, with the hash as the oracle on strings. -/
def Link.Plays (L : Link wf h f) : Prop :=
  L.env.Plays (R := Bridge.RB (List Byte) Block) hashFn
    fun p => p.subst (bridge h (proofBytes h f)).read

/-- The verdict for one suite: `Ctx::new` returns, and with its result the code is correct, never
panics, and computes the honest parties of the specification with constants `C`, `c`, `k`. -/
def Verified (s : params.Suite) (C : Consts P) (h : C.Fits) (f : ProofFits c k) : Prop :=
  ∃ cx, params_ctx.Ctx.new s = .ok cx ∧ Correct cx ∧ NoPanic cx ∧
    ∃ (wf : Ctx.WF cx C) (L : Link wf h f), L.env.Refines ∧ L.Plays

end Sylvanite.Impl
