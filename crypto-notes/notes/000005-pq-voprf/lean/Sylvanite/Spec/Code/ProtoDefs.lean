import Meta.Num
import Sylvanite.Spec.Code.Hashing
import Sylvanite.Spec.Encode
import Sylvanite.Spec.Code.RingDefs
import Sylvanite.Spec.Code.Slot
import Sylvanite.Spec.Code.SampleSuites
import Sylvanite.Gen.Nizk
import Sylvanite.Gen.Params
import Sylvanite.Gen.ParamsPrf
import Sylvanite.Gen.Suites
import Sylvanite.Gen.T.Client
import Sylvanite.Gen.T.ParamsCtx
import Sylvanite.Gen.T.Server
/-! How the values of the protocol code are read as values of the specification. -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Spec.Sample Hash

/-- The entries of `v` hold `f`. -/
structure Fps {L : Usize} (p : ℕ) {n : ℕ} (v : List (fp.Fp L)) (f : Fin n → ZMod p) : Prop where
  len : v.length = n
  rep : ∀ (i : Fin n) (h : i.val < v.length), Fp.Rep p v[i.val] (f i)

/-- Coefficients modulo `q` of a family with two indices, the second running faster. -/
structure Coefs2 (q N : ℕ) {a b : ℕ} (l : List U64) (v : Fin a → Fin b → Neg (ZMod q) N) : Prop where
  len : l.length = a * b * N
  red : Bd q l
  eq : ∀ (i : Fin a) (j : Fin b), cf q N l (i * b + j) = v i j

/-- Columns numbered block by block. -/
def cols {P : Params} {ι α : Type} (M : ι → P.Col → α) : ι → Fin ((P.e + 1) * P.m) → α :=
  fun i j => M i (finProdFinEquiv.symm j)

/-- The numbers of a Rust suite are those of `P` and `C`, and they are small enough for the code. -/
structure Agrees (s : params.Suite) {P : Params} (C : Consts P) : Prop where
  id : s.id.val = C.id
  batch : s.mode = params.MODE_BATCH ↔ C.reps ≠ 0
  single : C.reps = 0 → P.nMain = 1
  reps : s.reps.val = C.reps
  deg : s.deg.val = P.N
  n : s.n.val = P.n
  d : s.d.val = P.d
  s' : s.s.val = P.s
  m : s.m.val = P.m
  tau : s.tau.val = P.e + 1
  cts : s.cts.val = P.G
  slots : s.slots.val = P.nMain + P.nChk
  nMain : s.n_main.val = P.nMain
  fold : s.fold.val = P.f
  nGrp : P.nGrp = (P.nChk + P.f - 1) / P.f
  q : s.q.val = P.q
  du : s.du.val = P.du
  dv : s.dv.val = P.dv
  weight : s.weight.val = P.L
  bSq : s.b_sq.val = P.B ^ 2
  wSq : s.w_sq.val = P.W ^ 2
  lcSq : s.lc_sq.val = P.CL ^ 2
  fhSq : s.fh_sq.val = P.Fh2
  pd : digestV s.pd = C.pd
  j1 : s.j1.val = C.J0
  j2 : s.j2.val = C.J1
  jg : s.pk.jg.val = C.Jg
  kappa : s.kappa_beta.val = C.κβ
  ladR : s.lad_r.len.val ≤ 20 ∧ Sample.steps s.lad_r = C.ladR
  ladW : s.lad_w.len.val ≤ 20 ∧ Sample.steps s.lad_w = C.ladW
  ladβ : s.lad_beta.len.val ≤ 20 ∧ Sample.steps s.lad_beta = C.ladβ
  ladY0 : s.lad_y1.len.val ≤ 20 ∧ Sample.steps s.lad_y1 = C.ladY0
  ladY1 : s.lad_y2.len.val ≤ 20 ∧ Sample.steps s.lad_y2 = C.ladY1
  ladG : s.pk.lad_g.len.val ≤ 20 ∧ Sample.steps s.pk.lad_g = C.ladG
  samplers : Sample.samplersOk s = true
  tries : P.blindTries = 32 ∧ P.keyTries = 256
  g : wordsVal params_prf.PRF_G.val = P.g
  l : wordsVal params_prf.PRF_L.val = P.l
  small : P.N ≤ 1024 ∧ P.n ≤ 16 ∧ P.m ≤ 16 ∧ P.G ≤ 16 ∧ P.e ≤ 1 ∧ P.f ≤ 64 ∧ P.L < 2 ^ 16 ∧
    P.nMain + P.nChk ≤ 1024 ∧ C.reps ≤ 1024
  pos : 0 < P.n ∧ 0 < P.m ∧ 0 < P.G ∧ 0 < P.s
  comp : 1 ≤ P.du ∧ P.du ≤ 32 ∧ 2 ^ P.du ≤ P.q ∧ 1 ≤ P.dv ∧ P.dv ≤ 32 ∧ 2 ^ P.dv ≤ P.q
  /-- Every stream read stays inside the blocks that the specification keeps. -/
  blocks : 2 ^ 18 ≤ 17 * C.B ∧ C.B ≤ 2 ^ 64
  wMax : C.ladW.bound < 2 ^ 47
  kMax : C.ladβ.bound / 2 ^ C.κβ + 2 ≤ 2 ^ 16
  /-- The products in (K2) do not wrap modulo `q`. -/
  k2Fit : 2 * (Neg.l1 P.t * (8 * P.n * P.N + 3)) < P.q

/-- `cx` holds the tables for `P` and `C`; `Ctx::new` establishes it. -/
structure Ctx.WF (cx : params_ctx.Ctx) {P : Params} (C : Consts P) : Prop where
  num : Agrees cx.s C
  rg : Ring.WF cx.rg P.q P.N C.logN C.ψ
  bits : cx.rg.zq.bits.val = C.qb
  fc : FpCtx.WF cx.fc P.p
  nbytes : cx.fc.nbytes.val = num(fpBytes)
  sl : Slots.WF cx.sl P
  th : Vals rg cx.th.val fun _ : Fin 1 => P.tq
  tinv : Vals rg cx.tinv.val fun _ : Fin 1 => P.tinv
  pa : nizk.params_a cx.s cx.rg.zq = .ok cx.pa
  g : cx.g = params_prf.PRF_G

variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

/-- A list of ring elements in value form, one vector each. -/
def Rows (h : Ctx.WF cx C) {k : ℕ} (l : List (alloc.vec.Vec U64)) (v : Fin k → P.Rq) : Prop :=
  l.length = k ∧ ∀ (i : Fin k) (hi : i.val < l.length), Vals h.rg l[i.val].val fun _ : Fin 1 => v i

/-- A matrix as a list of ring elements, row by row. -/
def MatRows (h : Ctx.WF cx C) {a b : ℕ} (l : List (alloc.vec.Vec U64)) (M : Fin a → Fin b → P.Rq) :
    Prop := Rows h l fun u : Fin (a * b) => M (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2

structure PkStmt.Rep (h : Ctx.WF cx C) (st : nizk_pk.PkStmt) (K : P.FullKey) : Prop where
  a : MatRows h st.a.val K.A
  b : MatRows h st.b.val K.B
  u : MatRows h st.u.val (cols K.U)
  v : MatRows h st.v.val (cols K.V)
  tinv : st.tinv = cx.tinv

/-- The ring elements `P_r | P_u | P_v | k~` modulo `q`. -/
noncomputable def witList (w : P.PkWit) : List P.Rq :=
  ((List.finRange P.n).flatMap fun i => List.ofFn (cols w.Pr i)).map P.red ++
  ((List.finRange P.n).flatMap fun i => List.ofFn (cols w.Pu i)).map P.red ++
  ((List.finRange P.m).flatMap fun i => List.ofFn (cols w.Pv i)).map P.red ++
  List.ofFn fun b => P.red (P.incl (w.kt b))

/-- The entries of `y` are the integers `z` modulo `q`. -/
def ModList (q : ℕ) (y : List U64) (z : List ℤ) : Prop :=
  Bd q y ∧ y.map (fun x => (x.val : ZMod q)) = z.map fun x => (x : ZMod q)

/-- The coefficients of the witness are as small as those of CBD(2) samples and of short lifts. -/
structure SmallWit (w : P.PkWit) : Prop where
  Pr : ∀ i c u, |Neg.coeff (w.Pr i c) u| ≤ 2
  Pu : ∀ i c u, |Neg.coeff (w.Pu i c) u| ≤ 2
  Pv : ∀ i c u, |Neg.coeff (w.Pv i c) u| ≤ 2
  kt : ∀ b u, 2 * |Neg.coeff (w.kt b) u| ≤ Neg.l1 P.t

open Classical in
/-- What the protocol code needs of the proof-system code. `Hcl` and `Hpk` answer the provers' and
verifiers' hash queries. -/
structure NizkLink (h : Ctx.WF cx C) (N : Proofs P C.hashes) (Hcl : ∀ q, N.cl.R q)
    (Hpk : ∀ q, N.pk.R q) where
  encCl : N.cl.Proof → List Word
  encPk : N.pk.Proof → List Word
  /-- Proofs of the shape that the code can send and parse. -/
  wfCl : N.cl.Proof → Prop
  wfPk : N.pk.Proof → Prop
  nePk : Nonempty N.pk.Proof
  /-- The matrix of the client's relation, as the code stores it. -/
  Mx : List (alloc.vec.Vec (alloc.vec.Vec U64)) → P.FullKey → Prop
  detVerCl : ∀ st K π, ((N.cl.verify st K π).val Hcl).isSome
  detVerPk : ∀ st A π, ((N.pk.verify st A π).val Hpk).isSome
  detCl : ∀ st K w m c, ((N.proveCl st K w m c).val Hcl).isSome
  detPk : ∀ st A w m c, ((N.provePk st A w m c).val Hpk).isSome
  injCl : Function.Injective encCl
  injPk : Function.Injective encPk
  proveWfCl : ∀ st K w m c π, (N.proveCl st K w m c).val Hcl = some (some π) → wfCl π
  proveWfPk : ∀ st A w m c π, (N.provePk st A w m c).val Hpk = some (some π) → wfPk π
  key_matrix : ∀ st K, PkStmt.Rep h st K →
    nizk.key_matrix cx.rg.zq cx.pa.shape st cx.th.deref ⦃ mx => Mx mx.val K ⦄
  client_verify : ∀ (mx : Slice _) K (st : ClSt C.hashes) (hh u v pf : Slice U64) h0 x,
    Mx mx.val K → Vals h.rg hh.val (fun _ : Fin 1 => x) →
    (∀ b, x = P.red (P.incl (P.short (st.h b)))) → digestV h0 = C.h0Cl hashFn st →
    Coefs2 P.q P.N u.val st.ct.u → Coefs2 P.q P.N v.val st.ct.v →
    nizk.client_verify cx.rg.zq cx.rg.ntt cx.pa mx cx.th.deref cx.tinv.deref hh h0 u v pf ⦃ b =>
      b = true ↔ ∃ π, wfCl π ∧ wordsV pf.val = encCl π ∧ (N.cl.verify st K π).val Hcl = some true ⦄
  client_prove : ∀ (mx : Slice _) K (st : ClSt C.hashes) (hh u v w y : Slice U64) h0 x σ
    (wit : P.ClWit) (wr wb y0 y1 : List U64) (z0 z1 : List ℤ),
    Mx mx.val K → Vals h.rg hh.val (fun _ : Fin 1 => x) →
    (∀ b, x = P.red (P.incl (P.short (st.h b)))) → digestV h0 = C.h0Cl hashFn st →
    Coefs2 P.q P.N u.val st.ct.u → Coefs2 P.q P.N v.val st.ct.v →
    w.val = wr ++ wb → Coefs2 P.q P.N wr wit.r → Coefs2 P.q P.N wb (cols wit.β) →
    y.val = y0 ++ y1 → ModList P.q y0 z0 → ModList P.q y1 z1 → z0.length = C.J0 → z1.length = C.J1 →
    nizk.client_prove cx.rg.zq cx.rg.ntt cx.pa mx cx.th.deref cx.tinv.deref hh h0 u v w y
        cx.s.b_sq cx.s.w_sq σ ⦃ r =>
      (∀ pf ∈ r, pf.length ≤ 2 ^ 20) ∧
      r.map (fun pf => wordsV pf.val) =
        if wit.Short K st.h st.ct then
          ((N.coinsCl.run (C.strm hashFn 0x47 (digestV σ) 0).word).1.bind fun c =>
            ((N.proveCl st K wit (N.clMask z0 z1) c).val Hcl).join).map encCl
        else none ⦄
  verify_pk : ∀ st (pk : PubKey C.hashes) A (pf : Slice U64) h0,
    PkStmt.Rep h st ⟨pk.mat, A⟩ → digestV h0 = C.h0Pk hashFn pk →
    (do let p ← nizk.params_pk cx.s cx.rg.zq suites.COS_T
        nizk_pk.verify_pk cx.rg.zq cx.rg.ntt p st h0 pf) ⦃ b =>
      b = true ↔ ∃ π, wfPk π ∧ wordsV pf.val = encPk π ∧ (N.pk.verify pk A π).val Hpk = some true ⦄
  pk_prove : ∀ st (pk : PubKey C.hashes) A (w : P.PkWit) (xs : Slice _) (y : Slice U64) h0 σ
    (z : List ℤ), PkStmt.Rep h st ⟨pk.mat, A⟩ → digestV h0 = C.h0Pk hashFn pk → SmallWit w →
    Rows h xs.val (witList w).get → ModList P.q y.val z → z.length = C.Jg →
    (do let p ← nizk.params_pk cx.s cx.rg.zq suites.COS_T
        nizk.pk_prove cx.rg.zq cx.rg.ntt p st h0 xs y σ) ⦃ r =>
      (∀ pf ∈ r, pf.length ≤ 2 ^ 20) ∧
      r.map (fun pf => wordsV pf.val) =
        if N.cert w then
          ((N.coinsPk.run (C.strm hashFn 0x87 (digestV σ) 0).word).1.bind fun c =>
            ((N.provePk pk A w (N.pkMask z) c).val Hpk).join).map encPk
        else none ⦄

/-- A suite in Rust, its specification, and the hash read as the specification's hash functions. -/
structure Env where
  cx : params_ctx.Ctx
  P : Params
  C : Consts P
  N : Proofs P C.hashes
  H : ∀ q, (C.seeding N).R q
  wf : Ctx.WF cx C
  nz : NizkLink wf N (fun q => H (.inl (.inr (.inl q)))) fun q => H (.inl (.inr (.inr q)))
  eqs : C.HashEqs N hashFn nz.encPk H

namespace Env
variable (E : Env)
noncomputable abbrev S : Suite := E.C.suite E.N
noncomputable abbrev Z : Seeding E.S := E.C.seeding E.N

structure KeyRep (key : keygen.Key) (ck : E.S.ClientKey) : Prop where
  kid : digestV key.kid = ck.kid
  a : MatVals E.wf.rg key.a.val ck.K.A
  b : MatVals E.wf.rg key.body.b.val ck.K.B
  u : MatVals E.wf.rg key.body.u.val (cols ck.K.U)
  v : MatVals E.wf.rg key.body.v.val (cols ck.K.V)
  mx : E.nz.Mx key.mx.val ck.K

structure EkRep (ek : server.EvalKey) (kid : Digest) (k : E.P.Blk → E.P.F) : Prop where
  kid : digestV ek.kid = kid
  k : Fps E.P.p ek.k.val k

/-- The key proof in `sk` is not part of what the server holds. -/
structure ServerRep (srv : server.ServerKey) (sk : E.S.ServerKey) : Prop where
  key : E.KeyRep srv.key ⟨sk.kid, sk.full⟩
  st : MatVals E.wf.rg srv.st.val (sk.coins.S.map E.P.red)ᵀ
  ek : E.EkRep srv.ek sk.kid sk.coins.k

/-- `src` lists the main slots, then the selector; `nMain` marks a dummy. -/
def SrcRep (src : List U32) (sel : Fin E.P.nChk → Option (Fin E.P.nMain)) : Prop :=
  src.map (·.val) = List.range E.P.nMain ++ List.ofFn fun j => ((sel j).map Fin.val).getD E.P.nMain

def InputsRep (l : List (alloc.vec.Vec U8)) (xs : E.S.Inputs) : Prop :=
  l.map (fun v => bytesV v.val) = List.ofFn fun i => (xs i).1

structure StateRep (st : client.State) (cs : E.S.ClientState) : Prop where
  kid : digestV st.kid = cs.kid
  info : bytesV st.info.val = cs.tag.1.1
  inputs : E.InputsRep st.inputs.val cs.inputs
  src : E.SrcRep st.src.val cs.sel
  blind : Fps E.P.p st.blind.val cs.blind
  ct : bytesV st.ct.val = cs.ct.enc

end Env
end Sylvanite.Impl
