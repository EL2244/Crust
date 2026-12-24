import Sylvanite.TCB.Traces.Decl
import Meta.Decl
import Meta.Instrument
import Sylvanite.Spec.Leak.Protocol
import Sylvanite.Proof.Math.Pack
import Sylvanite.Proof.Impl.ProtoGames
import Sylvanite.Proof.Impl.NizkDecsDefs
import Sylvanite.Spec.Code.ApiDefs
import Sylvanite.Proof.Impl.Erase
/-! What the code declassifies, in terms of Spec/Leak. `Of.f.dec` computes it (TCB/Traces/Decl). -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.LeakCode
open Impl Params Hash Nizk Words Classical
open Leak (Shown)
open Leak.Of.sylvanite_core

/-- Grinding and the query positions after the last message. -/
noncomputable def closeL {St Wit Coins Msg Part Leaf : Type} {B : ℕ} (c : Codec St Msg Leaf Part)
    (I : Iop St Wit Coins Msg Part Leaf (Raw B)) (tried : Raw B → Words) (h : Digest) : Words :=
  let g : Words × Option (ℕ × Raw B) := I.findNonceL (m := Id) (c.oracle B hashFn) h I.maxNonce 0
  g.1 ++ g.2.elim [] fun nx => tried nx.2

/-- The first component of the value of `c`. -/
noncomputable def wordsOf {Q : Type} {R : Q → Type} {α : Type} (H : ∀ q, R q) (c : Comp Q R (Words × α)) : Words :=
  (c.val H).elim [] (·.1)

variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

/-- What the provers show. The hypotheses are those of `NizkLink`. -/
structure NizkShows {h : Ctx.WF cx C} {N : Proofs P C.hashes} {Hcl Hpk} (nz : NizkLink h N Hcl Hpk)
    (L : N.Shows) : Prop where
  client_prove : ∀ (mx : Slice _) K (st : ClSt C.hashes) (hh u v w y : Slice U64) h0 x σ
    (wit : P.ClWit) (wr wb y0 y1 : List U64) (z0 z1 : List ℤ),
    nz.Mx mx.val K → Vals h.rg hh.val (fun _ : Fin 1 => x) →
    (∀ b, x = P.red (P.incl (P.short (st.h b)))) → digestV h0 = C.h0Cl hashFn st →
    Coefs2 P.q P.N u.val st.ct.u → Coefs2 P.q P.N v.val st.ct.v →
    w.val = wr ++ wb → Coefs2 P.q P.N wr wit.r → Coefs2 P.q P.N wb (cols wit.β) →
    y.val = y0 ++ y1 → ModList P.q y0 z0 → ModList P.q y1 z1 → z0.length = C.J0 → z1.length = C.J1 →
    nizk.client_prove.dec cx.rg.zq cx.rg.ntt cx.pa mx cx.th.deref cx.tinv.deref hh h0 u v w y
        cx.s.b_sq cx.s.w_sq σ ⦃ d =>
      let s := (C.strm hashFn 0x47 (digestV σ) 0).word
      d = L.coinsCl s ++ (N.coinsCl.run s).1.elim [] fun c =>
        wordsOf Hcl (L.proveCl st K wit (N.clMask z0 z1) c) ++
          if ((N.proveCl st K wit (N.clMask z0 z1) c).val Hcl).join.isSome
          then bit (wit.Short K st.h st.ct) else [] ⦄
  pk_prove : ∀ st (pk : PubKey C.hashes) A (w : P.PkWit) (xs : Slice _) (y : Slice U64) h0 σ
    (z : List ℤ), PkStmt.Rep h st ⟨pk.mat, A⟩ → digestV h0 = C.h0Pk hashFn pk → SmallWit w →
    Rows h xs.val (witList w).get → ModList P.q y.val z → z.length = C.Jg →
    (do let p ← nizk.params_pk cx.s cx.rg.zq suites.COS_T
        nizk.pk_prove.dec cx.rg.zq cx.rg.ntt p st h0 xs y σ) ⦃ d =>
      let s := (C.strm hashFn 0x87 (digestV σ) 0).word
      d = L.coinsPk s ++ (N.coinsPk.run s).1.elim [] fun c =>
        bit (N.cert w) ++ if N.cert w then wordsOf Hpk (L.provePk pk A w (N.pkMask z) c) else [] ⦄

/-- `dm` returns the words that the party `c` shows under `H`. -/
def ShowsAs {Q : Type} {R : Q → Type} {α : Type} (H : ∀ q, R q) (c : Comp Q R (Shown × α))
    (dm : Result Leak.Pubs) : Prop := dm ⦃ d => ∃ o, c.val H = some o ∧ d = o.1.2 ⦄

variable (E : Env) (L : E.N.Shows)

def GenerateShows : Prop := ∀ seed,
  ShowsAs E.H (Leak.keyGen L (digestV seed)) (keygen.generate.dec E.cx seed)

def LoadSkShows : Prop := ∀ (b : Slice U8) seed a k, (E.Z.keyGen seed).val E.H = some (some (a, k)) →
  bytesV b.val = E.skBytes seed a k →
  server.load_sk.dec E.cx b ⦃ d => (E.Z.lift (Leak.loadSk k)).val E.H = some d ⦄

def LoadEkShows : Prop := ∀ (b : Slice U8) kid k, bytesV b.val = E.C.encEk kid k →
  server.load_ek.dec E.cx b ⦃ d => d = Leak.loadEk E.P ⦄

def BlindShows : Prop := ∀ key ck (info : Slice U8) (inputs : alloc.vec.Vec (alloc.vec.Vec U8)) rnd,
  E.KeyRep key ck →
  ShowsAs E.H (Leak.blind L E.codec ck (bytesV info.val) (inputs.val.map (bytesV ·.val)) (digestV rnd))
    (client.blind.dec E.cx key info inputs rnd)

def FinalizeShows : Prop := ∀ st cs (resp : Slice U8), E.StateRep st cs →
  client.finalize.dec E.cx st resp ⦃ d => ∃ o, (E.Z.wFinalize E.codec cs (bytesV resp.val)).val E.H = some o ∧
    d = Leak.finalShown E.codec (bytesV resp.val) o.isSome ⦄

def EvaluateShows : Prop := ∀ ek (k : E.S.ServerKey) (info input : Slice U8), E.EkRep ek k.kid k.coins.k →
  ShowsAs E.H (Leak.evaluate E.codec k (bytesV info.val) (bytesV input.val))
    (server.evaluate.dec E.cx ek info input)

def VerifyShows : Prop := ∀ ek (k : E.S.ServerKey) (info input out : Slice U8), E.EkRep ek k.kid k.coins.k →
  ShowsAs E.H (Leak.verify E.codec k (bytesV info.val) (bytesV input.val) (bytesV out.val))
    (server_check.verify.dec E.cx ek info input out)

/-- The entry points of the core. -/
structure CoreShows : Prop where
  generate : GenerateShows E L
  loadSk : LoadSkShows E
  loadEk : LoadEkShows E
  blind : BlindShows E L
  finalize : FinalizeShows E
  evaluate : EvaluateShows E
  verify : VerifyShows E

/-- The functions of api.rs show what the entry points show, and constant verdicts. -/
structure ApiShows (cx : params_ctx.Ctx) : Prop where
  load : ∀ sk, api.Server.load.dec cx.s.id sk = server.load_sk.dec cx sk
  loadEk : ∀ b, api.Evaluator.load.dec cx.s.id b = server.load_ek.dec cx b
  generateErr : ∀ seed d e g, Api.Same seed d → keygen.generate cx d = .ok (.Err e) →
    keygen.generate.dec cx d = .ok g →
    api.Server.generate.dec cx.s.id seed = .ok g ∧ api.Server.from_seed.dec cx.s.id seed = .ok (g ++ g)
  generateOk : ∀ seed d k g l, Api.Same seed d → keygen.generate cx d = .ok (.Ok k) →
    keygen.generate.dec cx d = .ok g → server.load_sk.dec cx k.2.deref = .ok l →
    api.Server.generate.dec cx.s.id seed = .ok (g ++ l) ∧
      api.Server.from_seed.dec cx.s.id seed = .ok (g ++ g ++ [[1]] ++ l)
  /-- `v` is what validating the key shows. -/
  expecting : ∀ seed (r : Api.Ref) srv pk a v, api.Server.generate cx.s.id seed = .ok (.Ok (srv, pk)) →
    api.Server.generate.dec cx.s.id seed = .ok a → api.Server.owns.dec srv pk.deref = .ok v →
    api.Server.from_seed_expecting.dec cx.s.id seed r = .ok (a ++
      if Api.IsRef r cx.s.id srv.key.key.kid then [[1]] ++ [pk.val.map (·.val)] ++ v else [[0]])
  publicKey : ∀ (srv : api.Server) d pk g v, srv.cx = cx → num(digestBytes + 2) ≤ srv.sk.length →
    Api.digestBytes d = ((bytesV srv.sk.val).drop 2).take num(digestBytes) →
    keygen.generate cx d = .ok (.Ok (pk, srv.sk)) → keygen.generate.dec cx d = .ok g →
    api.Server.owns.dec srv pk.deref = .ok v →
    api.Server.public_key.dec srv = .ok (g ++ [[1]] ++ ([pk.val.map (·.val)] ++ v))
  blind : ∀ key xs info rnd d, Api.Same rnd d →
    api.PublicKey.blind.dec ⟨cx, key⟩ xs info rnd = client.blind.dec cx key info xs d
  finalize : ∀ key (s : api.Session) resp, api.PublicKey.finalize.dec ⟨cx, key⟩ s resp =
    if s.used = true ∨ s.id ≠ cx.s.id then .ok [] else client.finalize.dec cx s.st resp
  evaluate : ∀ (srv : api.Server) x info, srv.cx = cx →
    api.Server.evaluate.dec srv x info = server.evaluate.dec cx srv.key.ek info x
  evaluator : ∀ ek x info, api.Evaluator.evaluate.dec ⟨cx, ek⟩ x info = server.evaluate.dec cx ek info x
  verify : ∀ ek x info out, api.Evaluator.verify.dec ⟨cx, ek⟩ x info out = server_check.verify.dec cx ek info x out
  /-- On a request of allowed length BlindEvaluate shows what its verifier shows and, with the check on, one verdict
  before and two if it answers. On any other it shows nothing. -/
  blindEvaluate : ∀ srv req info r v, Api.IsServer cx srv → api.Server.blind_evaluate srv req info = .ok r →
    server.verify_request.dec cx srv.key.key info req = .ok v →
    ∀ lo hi : Usize, sizes.min_request cx.s = .ok lo → sizes.max_request cx.s = .ok hi →
    api.Server.blind_evaluate.dec srv req info = .ok
      (if lo.val ≤ req.length ∧ req.length ≤ hi.val then
        (if srv.check then [[0]] else []) ++ v ++ if (∃ y, r = .Ok y) ∧ srv.check then [[0], [1]] else [] else [])

end Sylvanite.LeakCode
