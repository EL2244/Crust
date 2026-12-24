import Meta.Num
import Sylvanite.Spec.Traced.MarksDefs
import Sylvanite.Spec.Traced.Code.KeysDraw
/-!
What api.rs declassifies: `Helpers` for the fault checks, damaged keys and unknown suites, and `MarksAll` for loading
keys, public keys and the request verifier.
-/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.LeakCode
open Impl Api Leak Classical Words
open Leak.Of.sylvanite_core hiding api.same_bytes.tr

/-- If the call returns, its trace declassifies `w`. -/
def Reveals {α : Type} (m : Result α) (t : Trace) (w : Sylvanite.Words) : Prop := Returns m → pubs t = w

/-- The verdict on two key pairs of equal lengths. -/
noncomputable def pairWords (a b : Buf × Buf) : Sylvanite.Words :=
  if a.1.length = b.1.length ∧ a.2.length = b.2.length then bit (a = b) else []

/-- The verdict on the two copies of the decryption key. -/
noncomputable def copyWords (s : api.Server) : Sylvanite.Words :=
  if s.check ∧ s.key.st.length = s.second.length then bit (s.key.st ≠ s.second) else []

variable (E : Env) (L : E.N.Shows) (d : HashTr Hasher.toHashState)

/-- Loading header, seed, attempt, proof digest and key id: the verdicts, rho and the body. -/
noncomputable def loadWords (h : List Byte) (seed : Digest) (n : Byte) (dp kid : Digest) : Sylvanite.Words :=
  let σ := E.sigmaOf seed n.toNat
  bit (h = E.C.header) ++ if h ≠ E.C.header then [] else
    drawShown E σ ++ (expandA E.C (rhoOf E.C σ)).elim [] fun A =>
      let wrong := E.kidOf (E.pkOf σ A) dp ≠ kid
      bit wrong ++ if wrong then [] else bit (¬ (E.coinsOf σ).K2)

/-- The helpers of the fault checks, and unknown suites, on all arguments. -/
structure Helpers : Prop where
  settle : ∀ a b : Buf, Reveals (api.settle a b) (api.settle.tr a b) (if a.length = b.length then bit (a = b) else [])
  damaged : ∀ s : api.Server, Reveals s.damaged (api.Server.damaged.tr s) (copyWords s)
  /-- Copies that differ after the two computations: the verdict, and neither response. -/
  conclude : ∀ (s : api.Server) a b, Reveals (s.conclude a b) (api.Server.conclude.tr s a b)
    (copyWords s ++ if Damaged s then [] else if a.length = b.length then bit (a = b) else [])
  /-- Copies that differ before them: the verdict only. -/
  early : ∀ (s : api.Server) req info lo hi, Damaged s → sizes.min_request s.cx.s = .ok lo → sizes.max_request s.cx.s = .ok hi →
    Reveals (s.blind_evaluate req info) (api.Server.blind_evaluate.tr d s req info)
      (if lo.val ≤ req.length ∧ req.length ≤ hi.val then copyWords s else [])
  agreed : ∀ a b, Reveals (api.agreed a b) (api.agreed.tr a b) (pairWords a b)
  twice : ∀ a b, Reveals (api.twice a b) (api.twice.tr a b) (match a, b with
    | .Ok x, .Ok y => pairWords x y
    | _, _ => [])
  finish : ∀ id pk sk, Reveals (api.finish id pk sk) (api.finish.tr d id pk sk) (pubs (api.Server.load.tr d id sk.deref))
  unknown : ∀ id, suites.suite id = .ok none → ∀ seed r b,
    Reveals (api.Server.generate id seed) (api.Server.generate.tr d id seed) [] ∧
    Reveals (api.Server.from_seed id seed) (api.Server.from_seed.tr d id seed) [] ∧
    Reveals (api.Server.from_seed_expecting id seed r) (api.Server.from_seed_expecting.tr d id seed r) [] ∧
    Reveals (api.Server.load id b) (api.Server.load.tr d id b) [] ∧
    Reveals (api.Evaluator.load id b) (api.Evaluator.load.tr id b) []

structure MarksAll : Prop where
  loadLength : ∀ b : Slice U8, b.length ≠ num(3 * digestBytes + 3) →
    Declassifies (api.Server.load E.cx.s.id b) (api.Server.load.tr d E.cx.s.id b) []
  /-- Every string of this length has this form. -/
  load : ∀ (b : Slice U8) h seed n dp kid, h.length = 2 →
    bytesV b.val = h ++ encD seed ++ [n] ++ encD dp ++ encD kid →
    Declassifies (api.Server.load E.cx.s.id b) (api.Server.load.tr d E.cx.s.id b) (loadWords E h seed n dp kid)
  loadEk : ∀ b : Slice U8, let head := (bytesV b.val).take 2 = E.C.header
    Declassifies (api.Evaluator.load E.cx.s.id b) (api.Evaluator.load.tr E.cx.s.id b)
      (if b.length ≠ num(2 + digestBytes) + num(fpBytes) * (E.P.e + 1) then [] else
        bit head ++ if head then elements E.P (E.P.e + 1) ((bytesV b.val).drop num(digestBytes + 2)) else [])
  /-- Any loaded key, with the fault check on or off. -/
  publicKey : ∀ srv s r, IsServer E.cx srv → IsRef r E.cx.s.id srv.key.key.kid →
    digestBytes s = ((bytesV srv.sk.val).drop 2).take num(digestBytes) →
    ∃ g, keygen.generate E.cx s = .ok g ∧ Declassifies srv.public_key (api.Server.public_key.tr d srv)
      (said E (keyGen L (digestV s)) ++ match g with
        | .Ok (pk, sk) => bit (sk = srv.sk) ++ if sk = srv.sk then entry pk.val ++ checking E d pk.deref r else []
        | .Err _ => [])
  /-- The verifier of `Marks.blindEvaluate` shows what it shows under the key that the public key gives. -/
  request : ∀ seed srv pk, api.Server.generate E.cx.s.id seed = good (srv, pk) →
    ∃ short key, keygen.shorten E.cx pk.deref = .ok (.Ok short) ∧ keygen.load_short E.cx short.deref = .ok (.Ok key) ∧
      ∀ info req, server.verify_request.tr d E.cx srv.key.key info req = server.verify_request.tr d E.cx key info req
  /-- Under any key it reads the key id and the statement matrix only. -/
  requestKey : ∀ (k k' : keygen.Key) info req, k.kid = k'.kid → k.mx = k'.mx →
    server.verify_request.tr d E.cx k info req = server.verify_request.tr d E.cx k' info req

end Sylvanite.LeakCode
