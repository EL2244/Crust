import Refine.MoulinUnaided.Statement.Load
import Refine.MoulinUnaided.Statement.Dealing
/-! # A party's messages, computed by the translated code

Each function here takes what the model's function of the same name takes. It hands these values to the code as Rust
values, runs the translated calls in the order of the session, and reads the result back. -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Common.Threshold _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset
open moulin_core (field.Fp.Insts.Moulin_coreFieldScalar field.Fq.Insts.Moulin_coreFieldScalar)

/-- Each run of the code gets its own calls Ext. ext H answers for SHAKE256 by H. weighing makes G give the weights g for a
session and its late seed. expanding makes SHAKE128 expand rho to A within 2^20 candidates for each entry. The table off answers each question on H that the
model's step does not ask. hand gives the code a Rust value that meets a relation, if there is one. lenient says what a
party does with values that the code does not take: the model's step, or nothing. -/
structure Setup : Type 1 where
  lenient : Bool
  off : Bytes → Out
  ext : (Bytes → Out) → Ext
  reads : ∀ H, @Reads (ext H) H
  weighing : Dig → LateSeed → Weights → Ext
  weighs : ∀ sid sd g, Wire.weightsOf (@Wire.calls (weighing sid sd g)) (List.ofFn sid) sd = g
  expanding : Rho → Mat → Ext
  expands : ∀ rho A, @Expands (expanding rho A) rho A
  hand : ∀ {α : Type} [Inhabited α], (α → Prop) → α
  holds : ∀ {α : Type} [Inhabited α] (R : α → Prop), (∃ a, R a) → R (hand R)
instance {α : Type} : Inhabited (Slice α) := ⟨(alloc.vec.Vec.new α).deref⟩
deriving instance Inhabited for mac.Rows, mac.Opening, load.Kept, keygen.program.Kept, reshare.program.Kept, online.AttemptRows,
  moulin_core.fips.Matrix, moulin_core.fips.PublicKey, moulin_core.params.KeyDist, moulin_core.gauss.widths.Gaussian, moulin_core.params.Params

/-! ## Reading results -/
/-- The result of a call. A call that fails gives the default value, which is True for a test and none for an option. The
claims on single steps say that the calls return. -/
def must {α : Type} [Inhabited α] (r : Result α) : α := open Classical in if h : ∃ a, r = ok a then h.choose else default
def readAs {ty : UScalarTy} (m : ℕ) {n : ℕ} (l : List (UScalar ty)) : Fin n → ZMod m := fun i => (l[i.val]!.val : ℕ)
/-- Elements, three words to each. -/
def readF {n : ℕ} (l : List U64) : Fin n → F := fun i => group (readAs Moulin.P (n := 3 * n) l) i
def readAuth (l : List U64) : Auth := (readF l, readF (n := 1) (l.drop 2946) 0, readF (l.drop 2949))
def readWide (l : List U64) : Wide Fp := (readAs _ l, readAs _ (l.drop 1280))
/-- A signature from its bytes, by sigDecode of FIPS 204. A refused field of hints reads as no hints. -/
def readSig (y : Bytes) : Sig :=
  let x := Fips204.sigDecode Fips204.ml65 y; Fips204.toSig x.1 x.2.1 (x.2.2.getD (.replicate _ (.replicate _ false)))

namespace Code
variable (σ : Setup) [X : Ext] (me : Fetched) (first : Bool)
def slice {ty : UScalarTy} {m n : ℕ} (x : Fin n → ZMod m) : Slice (UScalar ty) := σ.hand fun s => Below m s.val x
def vec {n : ℕ} (x : Fin n → Fp) : alloc.vec.Vec U64 := σ.hand fun s => Below P s.val x
def word {ty : UScalarTy} {m : ℕ} (x : ZMod m) : UScalar ty := σ.hand fun w => Word w x
def ints {ty : IScalarTy} {n : ℕ} (x : Fin n → ℤ) : Slice (IScalar ty) := σ.hand fun s => IntsAre s.val x
/-- The weights and the matrix as the code draws them, and the key that it forms from a vector t with the high part t₁. -/
def weights (sid : Dig) (sd : LateSeed) (g : Weights) :=
  must (@convert.weights (σ.weighing sid sd g) (arr 64#usize sid) (slice σ sd))
def matrix (rho : Rho) (A : Mat) := must (@moulin_core.fips.Matrix.expand (σ.expanding rho A).toMoulinMPC (arr 32#usize rho))
def key (pk : PK) := must (moulin_core.fips.PublicKey.new (matrix σ pk.rho pk.A) (σ.hand fun v => ∃ t, Below q v.val t ∧ high t = pk.t1))
/-- The check share of openings with their returned values. -/
def checked (sets : List (mac.Opening × alloc.vec.Vec U64)) : Result F := do
  let δ ← mac.check_share (σ.hand fun v => v.val = sets)
  ok (readF (n := 1) δ.val 0)
/-- The claims on the key rows, which return no value. -/
def keyClaims (kept : load.Kept) (D : Auth) : Result (mac.Opening × alloc.vec.Vec U64) := do
  let o ← load.key_claims kept (slice σ (authValues D))
  ok (o, alloc.vec.Vec.new _)
/-- The load L_i sh_i - M, for the stored share sh_i, which is the dealt point plus the sums D₀ of its session. -/
def load (kept : load.Kept) (l : Fp) (dealt D₀ : Auth) : Result Val := do
  let sh ← convert.shifted field.Fp.Insts.Moulin_coreFieldScalar (slice σ (authValues dealt)) (slice σ (authValues D₀))
  let v ← load.opened_share (word σ l) sh.deref kept
  ok (Field.load.of (readAuth v.val))

/-! ## Key generation (gen) and resharing -/
def made : keygen.program.Kept := σ.hand fun k => AfterSeedIs ⟨k.conversion, k.test_bits, k.t⟩ first me.keying ∧
  Carries k.seed first (.refl _) (.refl _) me.keying.2.2.2.1
def moved : reshare.program.Kept := σ.hand fun k => ConversionIs k.conversion first me.keying ∧
  Carries k.seed first (.refl _) (.refl _) me.keying.2.2.2.1 ∧ KeptIs k.loaded first me.keying.1 me.keying.2.1
/-- The returned slots of t~, row by row. -/
def slotValues (t : Vec 6 Fp) : Fin 1536 → Fp := ungroup fun r : Fin (256 * 2) => slotsAt t (finProdFinEquiv.symm r)
variable (gen : Bool)
def firstMessage (l : Fp) (dealt D₀ : Auth) : Result Val :=
  if gen then do
    let v ← keygen.program.Kept.masked (made σ me first) (ints σ (wideValues me.wide))
    ok (Field.conv.of (readWide v.val))
  else do
    let x ← load σ (moved σ me first).loaded l dealt D₀
    let v ← convert.masked (moved σ me first).conversion (ints σ (wideValues me.wide))
    ok (x + Field.conv.of (readWide v.val))
def seedOpening : Result mac.Opening :=
  if gen then do
    let r ← keygen.program.Kept.impl.seed (made σ me first)
    ok r.1
  else mac.Rows.elements (moved σ me first).seed (σ.hand fun c => Elts c.val (0 : Fin 4 → F))
def seed : Result Val := do
  let o ← seedOpening σ me first gen
  let s ← mac.Opening.shares o
  ok (Field.seed.of (readF s.val))
def seedCheck (sd : LateSeed) (D : Auth) : Result F := do
  let o ← seedOpening σ me first gen
  if gen then checked σ [(o, vec σ sd)] else do
    let x ← keyClaims σ (moved σ me first).loaded D
    checked σ [(o, vec σ sd), x]
def rhoOf (sd : LateSeed) : Result Rho := do
  let r ← convert.rho (slice σ sd)
  ok (Rust.fixed 32 r.val)
variable (w : alloc.vec.Vec (Array I16 1280#usize)) (rho : Rho) (A : Mat) (D : Auth) (a : Vec 5 Fp) (db Xi : Fin 21 → Fp) (b : F) (t : Vec 6 Fp)
/-- The openings of the test bits, of the conversion rows and of t~. -/
def genClaims : Result (List mac.Opening) := do
  let r ← keygen.program.Kept.impl.seed (made σ me first)
  let o ← keygen.program.AfterSeed.claims r.2.1 (matrix σ rho A) w (slice σ (wideValues (a, db)))
  ok o.val
def moveClaims : Result mac.Opening :=
  convert.claims (moved σ me first).conversion w (slice σ (wideValues (a, db))) (slice σ D.1.s1)
def opened : Result Val :=
  if gen then do
    let o ← genClaims σ me first w rho A a db
    let s₀ ← mac.Opening.shares o[0]!
    let s₁ ← mac.Opening.shares o[1]!
    let s₂ ← mac.Opening.shares o[2]!
    ok (Field.opened.of (readF s₁.val, readF (n := 1) s₀.val 0, fun r => readF s₂.val (finProdFinEquiv r)))
  else do
    let o ← moveClaims σ me first w D a db
    let s ← mac.Opening.shares o
    ok (Field.opened.of (readF s.val, 0))
def openedCheck : Result F :=
  if gen then do
    let o ← genClaims σ me first w rho A a db
    checked σ [(o[0]!, vec σ (coords b)), (o[1]!, vec σ Xi), (o[2]!, vec σ (slotValues t))]
  else do
    let o ← moveClaims σ me first w D a db
    checked σ [(o, vec σ Xi)]
def listing : Result (Fin 21 → Fq) := do
  let r ← convert.listed w (slice σ (wideValues me.dealt.2))
  ok (readAs _ r.val)
def accepted : Result Prop := do
  let t' ← keygen.program.t_values (slice σ (slotValues t))
  let r ← keygen.program.test_key (slice σ (coords b)) t'.deref
  ok (r = .Ok ())
def conforms (c : Committee τ) (l : Fin 128 → Fin 21 → Fq) : Result Prop := do
  let dq ← convert.dq (slice σ (wideValues (a, db))) (slice σ D.1.s1)
  let r ← convert.test (slice σ Xi) w dq.deref (σ.hand fun s => nats s.val = listedValues c l)
    (σ.hand fun t => t.val = c.T)
  ok (r = .Ok ())

/-! ## A batch -/
variable (k : Size) (pk : PK)
def kept : load.Kept := σ.hand fun x => KeptIs x first me.batch.1 me.batch.2.1
def rows (i : Slot) : online.AttemptRows := σ.hand (RowsAre (settingOf me true first k pk 0 0 i) (me.pub i))
def params := σ.hand fun p => ParamsAre p k
def hidden (i : Slot) :=
  batch.lifting.hide_commitment (params σ k) (key σ pk).matrix (rows σ me first k pk i)
    (slice σ (Fin.append (me.pads.1 i).1 (me.pads.1 i).2)) (ints σ (me.dithers i).1) (ints σ (me.dithers i).2)
def hiddenMessage (i : Slot) : Result Val := do
  let r ← hidden σ me first k pk i
  ok (Field.dw.of (Pi.single i (readAs _ r.2.val)))
def batchFirst (l : Fp) (dealt D₀ : Auth) : Result Val := do
  let x ← load σ (kept σ me first) l dealt D₀
  let w ← (univ : Finset Slot).toList.mapM (hiddenMessage σ me first k pk)
  ok (x + w.sum)
def batchCheck : Result F := do
  let x ← keyClaims σ (kept σ me first) D
  checked σ [x]

/-! ## An attempt -/
variable (i : Slot) (dw : Fin 768 → Fp)
def sentW := do
  let r ← hidden σ me first k pk i
  let x ← batch.lifting.attempt (params σ k) (rows σ me first k pk i) r.1 (slice σ dw)
  online.open_w x
def openW : Result Val := do
  let r ← sentW σ me first k pk i dw
  ok (Field.W.of (readAs _ r.2.val))
def openV (msg : Bytes) (W' : Fin 768 → Fp) : Result (Option (online.SentV × U64)) := do
  let r ← sentW σ me first k pk i dw
  let loaded ← batch.lifting.loaded (key σ pk) (params σ k) (slice σ (authValues D))
  let mu ← moulin_core.fips.PublicKey.mu (key σ pk) (σ.hand fun s => bytes s.val = msg)
  online.open_v r.1 loaded mu (σ.hand fun w => Below P w.val W')
/-- The pick that the state holds. -/
def pickOf (s : online.SentV) : Moulin.Pick :=
  ⟨.ofNat _ s.pick.offset.val, bytes s.pick.ctilde.val, fun j => s.pick.c.val[j.val]!.val⟩
def openCheck (s : online.SentV) (v' : Fp) : Result Val := do
  let r ← online.open_check s (params σ k) (word σ v')
  ok (Field.masked.of (readF (n := 1) r.2.val 0))
/-- The share of s₁ is L_i sq_i plus its pad, where sq_i is the dealt point plus the dq of its session. -/
def respond (s : online.SentV) (v' : Fp) (σ' : F) (l : Fq) (dealt : Vec 5 Fq) (dq : Vec 5 ℤ) : Result Val := do
  let sq ← convert.shifted field.Fq.Insts.Moulin_coreFieldScalar (slice σ dealt) (slice σ (modq dq))
  let ks ← load.signing_share (word σ l) sq.deref
  let r ← online.open_check s (params σ k) (word σ v')
  let z ← online.respond r.1 (σ.hand fun x => Elt x σ') (σ.hand fun x => Below q x.val (readAs q ks.val + me.pads.2))
  ok (Field.z.of (readAs _ z.val))
/-- The coordinator runs rounds 1 to 3 on zero shares, with the public part of the nonce as ties, and then assembles. The
outer none says that no offset passed. It is given D = 0, dw = 0 and its own v for the returned sums, which its result does not read. -/
def gather (pub : Vec 5 Fp × Vec 6 Fp) (msg : Bytes) (W' : Fin 768 → Fp) (Z : Vec 5 Fp) : Result (Option (Option Sig)) := do
  let x ← batch.lifting.attempt (params σ k) (rows σ { (default : Fetched) with pub := fun _ => pub } false k pk 0)
    (alloc.vec.Vec.new _) (slice σ (0 : Fin 768 → Fp))
  let r ← online.open_w x
  let loaded ← batch.lifting.loaded (key σ pk) (params σ k) (slice σ (authValues 0))
  let mu ← moulin_core.fips.PublicKey.mu (key σ pk) (σ.hand fun s => bytes s.val = msg)
  let o ← online.open_v r.1 loaded mu (σ.hand fun w => Below P w.val W')
  match o with
  | none => ok none
  | some (s, v) => do
    let c ← online.open_check s (params σ k) v
    let y ← online.assemble c.1 (key σ pk) mu (σ.hand fun z => Below P z.val Z)
    ok (some (y.map fun y => readSig (bytes y.val)))
end Code
end Refine.MoulinUnaided
