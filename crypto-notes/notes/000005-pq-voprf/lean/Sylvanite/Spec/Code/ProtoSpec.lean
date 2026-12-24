import Sylvanite.Spec.Code.ProtoDefs
import Sylvanite.Gen.Client
import Sylvanite.Gen.Server
/-!
What the public functions of keygen.rs, client.rs and server.rs compute. A statement `f x ⦃ r => … ⦄` also says that
the call terminates without a panic. The statements hold for all byte strings, and for the keys and states that
represent values of the specification (`KeyRep`, `ServerRep`, `EkRep`, `StateRep`).
-/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Hash

/-- The code and the specification both fail, or both succeed with related results. -/
def Matches {α β : Type} (rel : α → β → Prop) :
    core.result.Result α params_ctx.Error → Option β → Prop
  | .Ok a, some b => rel a b
  | .Err _, none => True
  | _, _ => False

/-- The specification's program has a value under `H` that matches the code's result. -/
def Computes {Q : Type} {R : Q → Type} {α β : Type} (H : ∀ q, R q) (c : Comp Q R (Option β))
    (rel : α → β → Prop) (r : core.result.Result α params_ctx.Error) : Prop :=
  ∃ o, c.val H = some o ∧ Matches rel r o

def IsOk {α : Type} (r : core.result.Result α params_ctx.Error) : Prop := ∃ a, r = .Ok a

/-- The error that each function reports (SPEC 9 and 10). -/
structure ErrorKinds (cx : params_ctx.Ctx) : Prop where
  generate : ∀ s e, keygen.generate cx s = .ok (.Err e) → e = .KeyGen
  validate : ∀ b e, keygen.validate cx b = .ok (.Err e) → e = .InvalidKey
  shorten : ∀ b e, keygen.shorten cx b = .ok (.Err e) → e = .InvalidKey
  loadShort : ∀ b e, keygen.load_short cx b = .ok (.Err e) → e = .InvalidKey
  loadSk : ∀ b e, server.load_sk cx b = .ok (.Err e) → e = .Deserialize
  loadEk : ∀ b e, server.load_ek cx b = .ok (.Err e) → e = .Deserialize
  blind : ∀ key info xs rnd e, client.blind cx key info xs rnd = .ok (.Err e) →
    e = .InvalidInput ∨ e = .Blind
  blindEvaluate : ∀ k info req e, server.blind_evaluate cx k info req = .ok (.Err e) →
    e = .InvalidRequest
  finalize : ∀ st resp e, client.finalize cx st resp = .ok (.Err e) → e = .Verify
  evaluate : ∀ ek info x e, server.evaluate cx ek info x = .ok (.Err e) → e = .InvalidInput

namespace Env
variable (E : Env)

noncomputable def pkBytes (pk : PubKey E.C.hashes) (π : E.N.pk.Proof) : List Byte :=
  E.C.encPk pk (E.nz.encPk π)

def dProof (π : E.N.pk.Proof) : Digest := hash hashFn (tg E.C.id 0 2) (E.nz.encPk π)

noncomputable def skBytes (seed : Digest) (a : ℕ) (k : E.S.ServerKey) : List Byte :=
  E.C.encSk seed a (E.dProof k.π) k.kid

/-- The short form of a public key. -/
noncomputable def shortBytes (pk : PubKey E.C.hashes) (d : Digest) : List Byte :=
  E.C.encPk pk (List.ofFn d)

noncomputable def kidOf (pk : PubKey E.C.hashes) (d : Digest) : Digest :=
  hash hashFn (tg E.C.id 0 0)
    (List.ofFn (hash hashFn (tg E.C.id 0 1) (E.C.bodyWords pk)) ++ List.ofFn d)

noncomputable def reqBytes (r : E.S.Request) : List Byte := Consts.encRequest r.ct (E.nz.encCl r.π)

/-- The matrix that the seed of `pk` expands to. -/
noncomputable def matA (pk : PubKey E.C.hashes) : Option E.P.MatA :=
  E.C.toA (E.H (.inl (.inl (.expA pk.seed))))

def GenerateSpec : Prop := ∀ seed,
  keygen.generate E.cx seed ⦃ r => Computes E.H (E.Z.keyGen (digestV seed)) (fun b k =>
    E.nz.wfPk k.2.π ∧ bytesV b.1.val = E.pkBytes k.2.pk k.2.π ∧
      bytesV b.2.val = E.skBytes (digestV seed) k.1 k.2) r ⦄

def ValidateSpec : Prop := ∀ b : Slice U8,
  keygen.validate E.cx b ⦃ r => (IsOk r → ∃ pk π, E.nz.wfPk π ∧ bytesV b.val = E.pkBytes pk π) ∧
    ∀ pk π, E.nz.wfPk π → bytesV b.val = E.pkBytes pk π →
      Computes E.H (E.Z.lift (E.S.checkKey pk π)) E.KeyRep r ⦄

def ShortenSpec : Prop := ∀ b : Slice U8,
  keygen.shorten E.cx b ⦃ r =>
    (∀ o, r = .Ok o → ∃ pk ws, bytesV b.val = E.C.encPk pk ws ∧ (E.matA pk).isSome ∧
      bytesV o.val = E.shortBytes pk (hash hashFn (tg E.C.id 0 2) ws)) ∧
    ∀ pk ws, bytesV b.val = E.C.encPk pk ws → (E.matA pk).isSome → IsOk r ⦄

def LoadShortSpec : Prop := ∀ b : Slice U8,
  keygen.load_short E.cx b ⦃ r =>
    (∀ key, r = .Ok key → ∃ pk d A, bytesV b.val = E.shortBytes pk d ∧ E.matA pk = some A ∧
      E.KeyRep key ⟨E.kidOf pk d, ⟨pk.mat, A⟩⟩) ∧
    ∀ pk d, bytesV b.val = E.shortBytes pk d → (E.matA pk).isSome → IsOk r ⦄

/-- The short form of a validated key loads to the same key. -/
def ShortAgrees : Prop := ∀ (b : Slice U8) key, keygen.validate E.cx b = .ok (.Ok key) →
  ∃ o key' ck, keygen.shorten E.cx b = .ok (.Ok o) ∧
    keygen.load_short E.cx o.deref = .ok (.Ok key') ∧ E.KeyRep key ck ∧ E.KeyRep key' ck

/-- `b` encodes a seed and an attempt number whose streams give `k`, and the id of `k`. -/
def SkEncodes (b : List Byte) (k : E.S.ServerKey) : Prop :=
  ∃ (seed : Digest) (a : Fin E.S.P.keyTries) (d : Digest), b = E.C.encSk seed a d k.kid ∧
    k.pk.seed = E.Z.rho (E.H (.inr (.ktape (E.H (.inr (.kseed a seed)))))) ∧
    k.coins = E.Z.keyCoins (E.H (.inr (.ktape (E.H (.inr (.kseed a seed)))))) ∧
    E.matA k.pk = some k.A ∧ k.kid = E.kidOf k.pk d

/-- Exactly the encodings of keys with (K2) load, each to its key; the keys of KeyGen are among them. -/
def LoadSkSpec : Prop := ∀ b : Slice U8,
  server.load_sk E.cx b ⦃ r =>
    (∀ srv, r = .Ok srv → ∃ k, E.ServerRep srv k ∧ k.coins.K2 ∧ k.pk.mat = k.coins.pub k.A ∧
      E.SkEncodes (bytesV b.val) k) ∧
    (∀ seed a k, (E.Z.keyGen seed).val E.H = some (some (a, k)) → bytesV b.val = E.skBytes seed a k →
      ∃ srv, r = .Ok srv ∧ E.ServerRep srv k) ∧
    ∀ k, k.coins.K2 → k.pk.mat = k.coins.pub k.A → E.SkEncodes (bytesV b.val) k →
      ∃ srv, r = .Ok srv ∧ E.ServerRep srv k ⦄

def PutEkSpec : Prop := ∀ ek kid k, E.EkRep ek kid k →
  server.put_ek E.cx ek ⦃ r => bytesV r.val = E.C.encEk kid k ⦄

def LoadEkSpec : Prop := ∀ b : Slice U8,
  server.load_ek E.cx b ⦃ r => (IsOk r → ∃ kid k, bytesV b.val = E.C.encEk kid k) ∧
    ∀ kid k, bytesV b.val = E.C.encEk kid k → ∃ ek, r = .Ok ek ∧ E.EkRep ek kid k ⦄

def BlindSpec : Prop := ∀ key ck (info : Slice U8) (inputs : alloc.vec.Vec _) rnd, E.KeyRep key ck →
  client.blind E.cx key info inputs rnd ⦃ r =>
    (IsOk r → ∃ (tag : E.S.H.Tag) (xs : E.S.Inputs),
      bytesV info.val = tag.1.1 ∧ E.InputsRep inputs.val xs) ∧
    ∀ (tag : E.S.H.Tag) xs, bytesV info.val = tag.1.1 → E.InputsRep inputs.val xs →
      Computes E.H (E.Z.blind ck tag xs (digestV rnd))
        (fun a b => E.nz.wfCl b.1.π ∧ bytesV a.1.val = E.reqBytes b.1 ∧ E.StateRep a.2 b.2) r ⦄

def BlindEvaluateSpec : Prop := ∀ srv k (info req : Slice U8), E.ServerRep srv k →
  server.blind_evaluate E.cx srv info req ⦃ r =>
    (IsOk r → ∃ (tag : E.S.H.Tag) (rq : E.S.Request),
      bytesV info.val = tag.1.1 ∧ E.nz.wfCl rq.π ∧ bytesV req.val = E.reqBytes rq) ∧
    ∀ (tag : E.S.H.Tag) (rq : E.S.Request), bytesV info.val = tag.1.1 → E.nz.wfCl rq.π →
      bytesV req.val = E.reqBytes rq →
      Computes E.H (E.Z.lift (E.S.evaluate k tag rq))
        (fun a b => bytesV a.val = E.C.encResponse E.N b) r ⦄

def FinalizeSpec : Prop := ∀ st cs (resp : Slice U8), E.StateRep st cs →
  client.finalize E.cx st resp ⦃ r =>
    (IsOk r → ∃ rs, bytesV resp.val = E.C.encResponse E.N rs) ∧
    ∀ rs, bytesV resp.val = E.C.encResponse E.N rs →
      Computes E.H (E.Z.lift (E.S.finalize cs rs))
        (fun a b => a.val.map digestV = List.ofFn b) r ⦄

def EvaluateSpec : Prop := ∀ ek kid k (info input : Slice U8), E.EkRep ek kid k →
  server.evaluate E.cx ek info input ⦃ r =>
    (IsOk r → ∃ (tag : E.S.H.Tag) (x : Short), bytesV info.val = tag.1.1 ∧ bytesV input.val = x.1) ∧
    ∀ (tag : E.S.H.Tag) (x : Short), bytesV info.val = tag.1.1 → bytesV input.val = x.1 →
      Computes E.H (E.Z.lift (E.S.prf kid k tag x)) (fun a b => digestV a = b) r ⦄

end Env
end Sylvanite.Impl
