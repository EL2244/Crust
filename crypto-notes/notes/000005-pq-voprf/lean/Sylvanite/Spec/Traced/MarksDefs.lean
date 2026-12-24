import Sylvanite.TCB.Traces.Decl
import Sylvanite.Spec.Leak.Protocol
import Sylvanite.Spec.Code.ProtoGames
import Sylvanite.Spec.Ext
import Sylvanite.Spec.Lemmas.Code.Sponge
import Sylvanite.Spec.Math.Nizk.WireOracle
import Sylvanite.Spec.Code.ApiDefs
/-! What each call of api.rs declassifies, read off its trace. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.LeakCode
open Impl Api Leak Classical
open Leak.Of.sylvanite_core hiding api.same_bytes.tr

/-- The hash layer declassifies nothing and nests at most 8 deep. -/
def Quiet {s : HashState} (d : HashTr s) : Prop :=
  Good true 8 d.1 ∧ (∀ h x, Good true 8 (d.2.1 h x)) ∧ (∀ h x, Good true 8 (d.2.2.1 h x)) ∧
  (∀ h, Good true 8 (d.2.2.2.1 h)) ∧ (∀ h, Good true 8 (d.2.2.2.2.1 h)) ∧
  (∀ h x, Good true 8 (d.2.2.2.2.2.1 h x)) ∧ (∀ t a b, Good true 8 (d.2.2.2.2.2.2.1 t a b)) ∧
  (∀ t m, Good true 8 (d.2.2.2.2.2.2.2.1 t m)) ∧ (∀ t s a b, Good true 8 (d.2.2.2.2.2.2.2.2.1 t s a b)) ∧ True

/-- The call returns, and its trace declassifies `w`. -/
def Declassifies {α : Type} (m : Result α) (t : Trace) (w : Sylvanite.Words) : Prop := Returns m ∧ pubs t = w

/-- The bytes of a string as one entry. -/
def entry (b : List U8) : Sylvanite.Words := [b.map (·.val)]

variable (E : Env) (L : E.N.Shows)

/-- The words that a party of Spec/Leak shows under the hash function of `E`. -/
noncomputable def said {α : Type} (c : E.Z.M (Shown × α)) : Sylvanite.Words := (c.val E.H).elim [] (·.1.2)
noncomputable def loading (k : E.S.ServerKey) : Sylvanite.Words := ((E.Z.lift (loadSk k)).val E.H).getD []
/-- `w` and the words of loading the key, if KeyGen succeeds. -/
noncomputable def thenLoad (seed : Digest) (w : Sylvanite.Words) : Sylvanite.Words :=
  ((E.Z.keyGen seed).val E.H).join.elim [] fun k => w ++ loading E k.2

variable (d : HashTr Hasher.toHashState)

/-- Checking `pk` against the reference `r` shows `r` and what the validation of these public strings shows. -/
noncomputable def checking (pk : Slice U8) (r : Ref) : Sylvanite.Words :=
  entry r.val ++ pubs (api.PublicKey.validate.tr d E.cx.s.id pk r)

/-- Calls that declassify nothing, or one verdict, whatever their arguments. -/
structure Silent : Prop where
  deriveSeed : ∀ id m l, pubs (api.derive_seed.tr d id m l) = []
  eraseSession : ∀ s, pubs (api.Session.erase.tr s) = []
  eraseServer : ∀ s, pubs (api.Server.erase.tr s) = []
  eraseEvaluator : ∀ s, pubs (api.Evaluator.erase.tr s) = []
  toBytes : ∀ s, pubs (api.Server.to_bytes.tr s) = []
  keyRef : ∀ s, pubs (api.Server.key_ref.tr s) = []
  evaluatorRef : ∀ s, pubs (api.Evaluator.key_ref.tr s) = []
  skip : ∀ s, pubs (api.Server.skip_fault_check.tr s) = []
  evaluationKey : ∀ s, pubs (api.Server.evaluation_key.tr s) = []
  sameBytes : ∀ a b, Declassifies (api.same_bytes a b) (Of.sylvanite_core.api.same_bytes.tr a b)
    (if a.length = b.length then Words.bit (a = b) else [])

structure Marks : Prop where
  generate : ∀ seed s, Same seed s →
    Declassifies (api.Server.generate E.cx.s.id seed) (api.Server.generate.tr d E.cx.s.id seed)
      (said E (keyGen L (digestV s)) ++ thenLoad E (digestV s) [])
  fromSeed : ∀ seed s, Same seed s →
    Declassifies (api.Server.from_seed E.cx.s.id seed) (api.Server.from_seed.tr d E.cx.s.id seed)
      (said E (keyGen L (digestV s)) ++ said E (keyGen L (digestV s)) ++ thenLoad E (digestV s) [[1]])
  expecting : ∀ seed r, ∃ g, api.Server.generate E.cx.s.id seed = .ok g ∧
    Declassifies (api.Server.from_seed_expecting E.cx.s.id seed r)
      (api.Server.from_seed_expecting.tr d E.cx.s.id seed r)
      (pubs (api.Server.generate.tr d E.cx.s.id seed) ++ match g with
        | .Ok (srv, pk) => if IsRef r E.cx.s.id srv.key.key.kid
          then [[1]] ++ entry pk.val ++ checking E d pk.deref r else [[0]]
        | .Err _ => [])
  load : ∀ (b : Slice U8) seed a k, (E.Z.keyGen seed).val E.H = some (some (a, k)) → bytesV b.val = E.skBytes seed a k →
    Declassifies (api.Server.load E.cx.s.id b) (api.Server.load.tr d E.cx.s.id b) (loading E k)
  loadEk : ∀ (b : Slice U8) kid k, bytesV b.val = E.C.encEk kid k →
    Declassifies (api.Evaluator.load E.cx.s.id b) (api.Evaluator.load.tr E.cx.s.id b) (loadEk E.P)
  checkPublicKey : ∀ srv pk r, IsServer E.cx srv → IsRef r E.cx.s.id srv.key.key.kid →
    Declassifies (srv.check_public_key pk) (api.Server.check_public_key.tr d srv pk) (checking E d pk r)
  publicKey : ∀ seed s srv pk r, Same seed s → api.Server.generate E.cx.s.id seed = good (srv, pk) →
    IsRef r E.cx.s.id srv.key.key.kid →
    Declassifies srv.public_key (api.Server.public_key.tr d srv)
      (said E (keyGen L (digestV s)) ++ [[1]] ++ (entry pk.val ++ checking E d pk.deref r))
  blind : ∀ key ck (xs : alloc.vec.Vec Buf) (info : Slice U8) rnd s, E.KeyRep key ck → Same rnd s →
    Declassifies (api.PublicKey.blind ⟨E.cx, key⟩ xs info rnd) (api.PublicKey.blind.tr d ⟨E.cx, key⟩ xs info rnd)
      (said E (Leak.blind L E.codec ck (bytesV info.val) (xs.val.map (bytesV ·.val)) (digestV s)))
  finalize : ∀ key st cs (resp : Slice U8), E.StateRep st cs →
    let w := finalShown E.codec (bytesV resp.val)
      ((E.Z.wFinalize E.codec cs (bytesV resp.val)).val E.H).join.isSome
    let s : api.Session := ⟨E.cx.s.id, false, st⟩
    Declassifies (api.PublicKey.finalize ⟨E.cx, key⟩ s resp) (api.PublicKey.finalize.tr d ⟨E.cx, key⟩ s resp) w ∧
    Declassifies (api.PublicKey.finalize_one ⟨E.cx, key⟩ s resp)
      (api.PublicKey.finalize_one.tr d ⟨E.cx, key⟩ s resp) w
  spent : ∀ key (s : api.Session) resp, s.used = true ∨ s.id ≠ E.cx.s.id →
    Declassifies (api.PublicKey.finalize ⟨E.cx, key⟩ s resp) (api.PublicKey.finalize.tr d ⟨E.cx, key⟩ s resp) [] ∧
    Declassifies (api.PublicKey.finalize_one ⟨E.cx, key⟩ s resp)
      (api.PublicKey.finalize_one.tr d ⟨E.cx, key⟩ s resp) []
  /-- What the verifier shows of the public key, tag and request, and the verdicts of the fault check. -/
  blindEvaluate : ∀ srv req info (lo hi : Usize), IsServer E.cx srv →
    sizes.min_request E.cx.s = .ok lo → sizes.max_request E.cx.s = .ok hi →
    ∃ r, srv.blind_evaluate req info = .ok r ∧ pubs (api.Server.blind_evaluate.tr d srv req info) =
      if lo.val ≤ req.length ∧ req.length ≤ hi.val then
        (if srv.check then [[0]] else []) ++ pubs (server.verify_request.tr d E.cx srv.key.key info req) ++
          if (∃ y, r = .Ok y) ∧ srv.check then [[0], [1]] else []
      else []
  evaluate : ∀ (srv : api.Server) (k : E.S.ServerKey) (x info : Slice U8), srv.cx = E.cx →
    E.EkRep srv.key.ek k.kid k.coins.k →
    Declassifies (srv.evaluate x info) (api.Server.evaluate.tr d srv x info)
      (said E (Leak.evaluate E.codec k (bytesV info.val) (bytesV x.val)))
  evaluator : ∀ ek (k : E.S.ServerKey) (x info : Slice U8), E.EkRep ek k.kid k.coins.k →
    Declassifies (api.Evaluator.evaluate ⟨E.cx, ek⟩ x info) (api.Evaluator.evaluate.tr d ⟨E.cx, ek⟩ x info)
      (said E (Leak.evaluate E.codec k (bytesV info.val) (bytesV x.val)))
  verify : ∀ ek (k : E.S.ServerKey) (x info out : Slice U8), LoadedEk E.cx ek → E.EkRep ek k.kid k.coins.k →
    Declassifies (api.Evaluator.verify ⟨E.cx, ek⟩ x info out) (api.Evaluator.verify.tr d ⟨E.cx, ek⟩ x info out)
      (said E (Leak.verify E.codec k (bytesV info.val) (bytesV x.val) (bytesV out.val)))

end Sylvanite.LeakCode
