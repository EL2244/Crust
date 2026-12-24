import Sylvanite.Spec.Code.ProtoSpec
import Sylvanite.Spec.Lemmas.Math.Protocol.Bytes.FactsCorrectMore
import Sylvanite.Spec.Lemmas.Eqns.Impl.HashView
/-!
The refinement statements gathered in `Refines`, and the statements of correctness (`Correct`) and absence of panics
(`NoPanic`).
-/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Hash

namespace Env
variable (E : Env)

/-- The code refines the specification. -/
structure Refines : Prop where
  generate : E.GenerateSpec
  validate : E.ValidateSpec
  shorten : E.ShortenSpec
  loadShort : E.LoadShortSpec
  shortAgrees : E.ShortAgrees
  errors : ErrorKinds E.cx
  loadSk : E.LoadSkSpec
  putEk : E.PutEkSpec
  loadEk : E.LoadEkSpec
  blind : E.BlindSpec
  blindEvaluate : E.BlindEvaluateSpec
  finalize : E.FinalizeSpec
  evaluate : E.EvaluateSpec

end Env

/-- Whenever Blind under `key` succeeds and direct evaluation with `ek` is defined at every input,
the server answers, the client accepts, and Finalize returns the values of direct evaluation. -/
def Sessions (cx : params_ctx.Ctx) (key : keygen.Key) (srv : server.ServerKey)
    (ek : server.EvalKey) : Prop :=
  ∀ info inputs rnd req st, client.blind cx key info inputs rnd = .ok (.Ok (req, st)) →
    ∀ outs, List.Forall₂ (fun (x : alloc.vec.Vec U8) o =>
        server.evaluate cx ek info x.deref = .ok (.Ok o)) inputs.val outs →
      ∃ resp res, server.blind_evaluate cx srv info req.deref = .ok (.Ok resp) ∧
        client.finalize cx st resp.deref = .ok (.Ok res) ∧ res.val = outs

/-- A generated key validates and loads, its short form and its evaluation key load too, and
sessions are correct for each form of the keys. -/
def Correct (cx : params_ctx.Ctx) : Prop :=
  ∀ seed pk sk, keygen.generate cx seed = .ok (.Ok (pk, sk)) →
    ∃ key srv short key' ekb ek', keygen.validate cx pk.deref = .ok (.Ok key) ∧
      server.load_sk cx sk.deref = .ok (.Ok srv) ∧
      keygen.shorten cx pk.deref = .ok (.Ok short) ∧
      keygen.load_short cx short.deref = .ok (.Ok key') ∧
      server.put_ek cx srv.ek = .ok ekb ∧ server.load_ek cx ekb.deref = .ok (.Ok ek') ∧
      ∀ k ∈ [key, key'], ∀ ek ∈ [srv.ek, ek'], Sessions cx k srv ek

/-- The call returns. -/
def Returns {α} (x : Result α) : Prop := ∃ a, x = .ok a

/-- `key` came from one of the two loaders of public keys. -/
def Loaded (cx : params_ctx.Ctx) (key : keygen.Key) : Prop :=
  (∃ b, keygen.validate cx b = .ok (.Ok key)) ∨ ∃ b, keygen.load_short cx b = .ok (.Ok key)

/-- `ek` came from an encoded evaluation key or secret key. -/
def LoadedEk (cx : params_ctx.Ctx) (ek : server.EvalKey) : Prop :=
  (∃ b, server.load_ek cx b = .ok (.Ok ek)) ∨
    ∃ b srv, server.load_sk cx b = .ok (.Ok srv) ∧ ek = srv.ek

/-- Every entry point returns, whatever bytes it is given, on keys that loaded and states that Blind made: no panic,
overflow, out-of-range access or endless loop. -/
structure NoPanic (cx : params_ctx.Ctx) : Prop where
  generate : ∀ seed, Returns (keygen.generate cx seed)
  validate : ∀ b, Returns (keygen.validate cx b)
  shorten : ∀ b, Returns (keygen.shorten cx b)
  loadShort : ∀ b, Returns (keygen.load_short cx b)
  loadSk : ∀ b, Returns (server.load_sk cx b)
  loadEk : ∀ b, Returns (server.load_ek cx b)
  putEk : ∀ ek, LoadedEk cx ek → Returns (server.put_ek cx ek)
  evaluate : ∀ ek info input, LoadedEk cx ek → Returns (server.evaluate cx ek info input)
  blind : ∀ key info inputs rnd, Loaded cx key → Returns (client.blind cx key info inputs rnd)
  blindEvaluate : ∀ b srv info req, server.load_sk cx b = .ok (.Ok srv) →
    Returns (server.blind_evaluate cx srv info req)
  finalize : ∀ key info inputs rnd req st resp, Loaded cx key →
    client.blind cx key info inputs rnd = .ok (.Ok (req, st)) → Returns (client.finalize cx st resp)

end Sylvanite.Impl
