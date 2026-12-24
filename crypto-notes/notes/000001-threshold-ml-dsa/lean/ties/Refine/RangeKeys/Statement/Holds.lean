import Refine.RangeKeys.Statement.Coordinator
import Rust.RangeKeys.Funs
/-!
# Rust values of range-keys as values of the specification

Each Rust state is read by a function, and keeps an invariant: the lengths and ranges that its steps rely on (Ok, on the
value read), and that words which stand for values mod q lie below q.
-/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Result Common Rust range_keys Spec
open Refine.Nilas (label first Within modQ modB IsMat setNo encodeList RowOk weights sums terms nat signs)

/-! ## The calls that leave the code -/

def fq (l : List U32) : Vals := l.map fun x => (x.val : Fq)
def Red (l : List U32) : Prop := ∀ x ∈ l, x.val < q
/-- The calls of X return and answer as O does. Keys and ciphertexts of ML-KEM-1024 have 1,568 bytes, one-time keys 2,592,
and no signature that is made or accepted has more than 4,627. -/
structure Runs (X : Ext) (O : Oracles) : Prop where
  nilas : Refine.Nilas.Runs X.toExt O.toOracles
  values : ∀ (l x : Slice U8) (head n : Usize), l.val ≠ [] → l.val.length < 2 ^ 61 → X.hash_g_values l x head n ⦃ b v =>
    bytes b.val = first (O.g (bytes l.val) (bytes x.val)) head.val ∧ Red v.val ∧
      fq v.val = (List.range n.val).map (O.values (bytes l.val) (bytes x.val) head.val) ⦄
  opens : ∀ b, X.ext_open b = ok b
  valid : ∀ k : Slice U8, X.ext_valid_key k = ok (O.kemValid (bytes k.val))
  kemKey : ∀ s, X.ext_kem_key s ⦃ k => bytes k.val = O.kemKey (bytes s.val) ∧ k.val.length = 1568 ⦄
  encaps : ∀ (k : Slice U8) r, X.ext_encapsulate k r ⦃ y =>
    y.map (fun y => (bytes y.1.val, bytes y.2.val)) = O.encaps (bytes k.val) (bytes r.val) ∧ ∀ z ∈ y, z.1.val.length = 1568 ⦄
  decaps : ∀ s c, X.ext_decapsulate s c ⦃ k => bytes k.val = O.decaps (bytes s.val) (bytes c.val) ⦄
  once : ∀ s, ∀ k ∈ O.keygen 87 s, k.1.length = 2592
  made : ∀ set k m r, ∀ σ ∈ O.sign set k m r, σ.length ≤ 4627
  taken : ∀ set k m σ, O.verify set k m σ = true → σ.length ≤ 4627
/-- Words have 64 bits. -/
def Wide : Prop := 2 ^ 62 ≤ Usize.max

/-! ## The group -/

/-- The bounds on a row that the steps rely on. -/
def RowFits (w : nilas.params.Row) : Prop := RowOk w ∧ w.cap.val ≤ 8192
def Spec.Group.Ok (g : Group) : Prop :=
  g.L.Ok ∧ 4 ≤ g.n ∧ g.L.t = g.f + 1 ∧ (g.set = 65 ∨ g.set = 87) ∧
    (∀ k ∈ g.L.keys, k.length = if g.set = 65 then 1952 else 2592) ∧ g.h.length = 64 ∧ RowFits g.row
/-- The Rust group holds g. -/
structure GroupIs (x : shape.Group) (g : Group) : Prop where
  (ok : g.Ok) (set : setNo x.list.set = g.set) (list : bytes x.list.bytes.val = encodeList g.set g.L)
  (t : x.list.t.val = g.L.t) (listed : x.list.n.val = g.n) (last : x.list.not_after.val = g.L.last)
  (h : bytes x.list.hash.val = g.h) (row : x.row = g.row) (n : x.n.val = g.n) (f : x.f.val = g.f)
  (rho : fixed 32 x.basis.rho.val = g.a.1) (a : IsMat x.basis.a g.a.2) (red : Within q 6 x.basis.column.val)
  (column : modQ 6 x.basis.column.val = ShortLived.column g.a.2)

/-! ## A party's states -/

def arrays {n : Usize} (l : List (Std.Array U8 n)) : List Bytes := l.map fun a => bytes a.val
def rowsOf (l : List (alloc.vec.Vec U32)) : List Vals := l.map fun v => fq v.val
def AllRed (l : List (alloc.vec.Vec U32)) : Prop := ∀ v ∈ l, Red v.val
def identityOf (x : nilas.certificate.Identity) : Identity := ⟨setNo x.set, bytes x.public.val, bytes x.secret.val⟩
def shapeOf (x : shape.Shape) : Shape := ⟨x.nonces.val, x.spare_nonces.val, x.spare_keys.val⟩
def linksOf (x : echo.Links) : Links := ⟨x.me.val, arrays x.out.val, arrays x.back.val, x.heard.val⟩
def sessionOf (x : echo.Session) : Session :=
  ⟨bytes x.group.val, shapeOf x.shape, terms x.terms, bytes x.sid.val, linksOf x.links⟩
def greetedOf (x : keygen.Greeted) : Greeted := ⟨bytes x.group.val, x.me.val, bytes x.life.val, bytes x.once.val.val⟩
def joinedOf (x : keygen.Joined) : Joined := ⟨bytes x.group.val, x.me.val, shapeOf x.shape, terms x.terms, bytes x.sid.val,
  bytes x.lives.val, bytes x.once.val.val, arrays x.seeds.val.val, bytes x.keys.val⟩
def heldOf (x : keygen.Holdings) : Holdings := ⟨rowsOf x.points.val.val, owned x.digests.val, arrays x.headers.val⟩
def dealtOf (x : keygen.Dealt) : Dealt :=
  ⟨sessionOf x.session, arrays x.seeds.val.val, bytes x.keys.val, arrays x.once.val, heldOf x.held⟩
def checkedOf (x : keygen.Checked) : Checked := ⟨sessionOf x.session, heldOf x.held⟩
def echoedOf (x : keygen.DealEchoed) : DealEchoed := ⟨sessionOf x.session, heldOf x.held, nats x.counted.val, bytes x.deal.val⟩
def planOf (x : keygen.Plan) : Plan := ⟨nats x.passing.val, nats x.makers.val, modQ 6 x.sum.val, bytes x.marks.val⟩
def plannedOf (x : keygen.PlanEchoed) : PlanEchoed := ⟨echoedOf x.earlier, planOf x.plan, bytes x.digest.val⟩
def layoutOf (x : lot.Layout) : Layout := ⟨nats x.dealers.val, x.kept.val.map fun k => nats k.val, x.nonces.val, x.width.val⟩
def nonceOf (x : signer.Nonce) : Nonce :=
  ⟨x.stage, fq x.share.val, fq x.openings.val, bytes x.digests.val, bytes x.mark.val, bytes x.request.val, bytes x.mu.val,
    bytes x.sum.val⟩
def openedOf (x : keygen.KeyOpened) : KeyOpened := ⟨sessionOf x.session, planOf x.plan, bytes x.digest.val, nats x.lots.val,
  bytes x.digests.val, fq x.share.val.val, layoutOf x.layout, x.nonces.val.map nonceOf⟩
/-- The signer keeps the transform of its share. -/
def signerOf (x : signer.Signer) : Signer := ⟨sessionOf x.session, bytes x.plan.val, bytes x.pk.val, bytes x.tr.val,
  fun i => (Fips204.intt (Refine.Mldsa.rq x.share.val[i.divNat.val]!))[i.modNat], layoutOf x.layout,
  x.nonces.val.map nonceOf, sums x.ledger⟩

variable (g : Group)
def Spec.Links.Ok (k : Links) : Prop :=
  1 ≤ k.me ∧ k.me ≤ g.n ∧ k.out.length = g.n ∧ k.back.length = g.n ∧ k.heard.length = g.n
def Spec.Session.Ok (s : Session) : Prop := s.shape.Fits g ∧ s.terms.free.length ≤ 255 ∧ s.links.Ok g
def Spec.Holdings.Ok (h : Holdings) (sh : Shape) : Prop :=
  h.points.length = g.n ∧ h.digests.length = g.n ∧ h.headers.length = g.n ∧
    ∀ i : ℕ, h.points[i]! ≠ [] → h.points[i]!.length = sh.values g ∧ h.digests[i]!.length = 64 * sh.lots g
def Spec.DealEchoed.Ok (x : DealEchoed) : Prop := x.session.Ok g ∧ x.held.Ok g x.session.shape ∧ g.Rising x.counted ∧
  ∀ i ∈ x.counted, x.held.points[i - 1]! ≠ []
def Spec.Plan.Ok (π : Plan) (counted : List ℕ) : Prop := π.makers.length = g.f + 1 ∧ g.Rising π.makers ∧ π.passing.Nodup ∧
  (∀ i ∈ π.makers, i ∈ π.passing) ∧ ∀ i ∈ π.passing, i ∈ counted
/-- Each place of each nonce names a listed lot. -/
def Spec.Layout.Ok (y : Layout) : Prop := y.width = g.f + 1 ∧ y.kept.length = y.dealers.length ∧ y.nonces ≤ 8192 ∧
  ∃ m, (∀ k ∈ y.kept, k.length = m) ∧ y.nonces * y.width ≤ y.dealers.length * m
def Spec.Nonce.Ok (e : Nonce) : Prop := e.share.length ≤ 1280 ∧ e.openings.length = 17 * (g.f + 1) ∧
  (e.stage ≠ .Charged → e.share.length = 1280) ∧ (e.stage = .Echoed ∨ e.stage = .Held → e.sum.length = 192 * g.b)
def NoncesGood (l : List signer.Nonce) (y : lot.Layout) : Prop := (layoutOf y).Ok g ∧ l.length = y.nonces.val ∧
  ∀ e ∈ l, (nonceOf e).Ok g ∧ Red e.share.val ∧ Red e.openings.val

def GreetedGood (x : keygen.Greeted) : Prop := 1 ≤ x.me.val ∧ x.me.val ≤ g.n ∧ x.once.val.val.length = 32
def JoinedGood (x : keygen.Joined) : Prop := 1 ≤ x.me.val ∧ x.me.val ≤ g.n ∧ (shapeOf x.shape).Fits g ∧
  x.terms.note.val.length ≤ 255 ∧ x.lives.val.length = 64 * g.n ∧ x.seeds.val.val.length = g.n ∧
  x.keys.val.length = 64 * g.n ∧ x.once.val.val.length = 32
def HeldGood (s : echo.Session) (h : keygen.Holdings) : Prop :=
  (sessionOf s).Ok g ∧ (heldOf h).Ok g (shapeOf s.shape) ∧ AllRed h.points.val.val
def DealtGood (x : keygen.Dealt) : Prop :=
  HeldGood g x.session x.held ∧ x.seeds.val.val.length = g.n ∧ x.keys.val.length = 64 * g.n ∧ x.once.val.length = g.n
def CheckedGood (x : keygen.Checked) : Prop := HeldGood g x.session x.held
def EchoedGood (x : keygen.DealEchoed) : Prop := (echoedOf x).Ok g ∧ AllRed x.held.points.val.val
def PlannedGood (x : keygen.PlanEchoed) : Prop :=
  EchoedGood g x.earlier ∧ (planOf x.plan).Ok g (nats x.earlier.counted.val) ∧ Within q 6 x.plan.sum.val ∧
    x.plan.marks.val.length = 32 * (shapeOf x.earlier.session.shape).usable g x.plan.passing.val.length
def OpenedGood (x : keygen.KeyOpened) : Prop := (sessionOf x.session).Ok g ∧ x.plan.makers.val.length = g.f + 1 ∧
  x.lots.val.length = g.f + 1 ∧ x.digests.val.length = 64 * (g.f + 1) ∧ Within q 6 x.plan.sum.val ∧
  x.share.val.val.length = 1280 ∧ Red x.share.val.val ∧ NoncesGood g x.nonces.val x.layout
def SignerGood (x : signer.Signer) : Prop := (sessionOf x.session).Ok g ∧ x.share.val.length = 5 ∧ Within q 5 x.share.val ∧
  NoncesGood g x.nonces.val x.layout ∧ ∀ j, sums x.ledger j ≤ g.row.budget.val * 2 ^ 32

/-! ## The coordinator's states -/

def faultOf : coordinator.Fault → Fault 
  | .TooFew => .tooFew | .BadLot i => .badLot i.val | .Request => .request | .Spoiled => .spoiled
def stopOf {σ : Type} (e : coordinator.Stopped σ) : Stop := (faultOf e.fault, nats e.named.val)
def coOpenedOf (x : coordinator.Opened) : Opened := 
  ⟨shapeOf x.shape, terms x.terms, bytes x.sid.val, bytes x.lives.val, owned x.keys.val, bytes x.group.val⟩
def checkingOf (x : coordinator.Checking) : Checking :=
  ⟨coOpenedOf x.opened, owned x.replies.val, x.places.val.map fun p => nats p.val, owned x.apart.val, x.out.val⟩
def countedOf (x : coordinator.Counted) : Spec.Counted :=
  ⟨coOpenedOf x.opened, owned x.dealings.val, nats x.dealers.val, bytes x.deal.val, nats x.named.val⟩
def coPlannedOf (x : coordinator.Planned) : Planned := ⟨countedOf x.counted, planOf x.plan, bytes x.digest.val, nats x.named.val⟩
def keyOf (x : coordinator.Key) : Key :=
  ⟨countedOf x.counted, bytes x.plan.val, layoutOf x.layout, bytes x.pk.val, nats x.named.val⟩
def foundOf (x : nilas.challenge.Challenge) : Found :=
  ⟨x.kappa.val, fun i => (nat x.w1.val i : ZMod 16), bytes x.c_tilde.val, signs x.c⟩
def attemptOf (b : ℕ) (x : coordinator.Attempt) : Attempt b :=
  ⟨x.index.val, bytes x.mu.val, modB b 6 x.sum.val, x.challenge.map foundOf, bytes x.plan.val, nats x.named.val⟩
def outcomeOf : coordinator.Outcome → Outcome | .Signed σ l => .signed (bytes σ.val) (nats l.val) | .Missed => .missed

def Spec.Opened.Ok (x : Opened) : Prop := x.shape.Fits g ∧ x.terms.free.length ≤ 2 ^ 32 ∧ x.lives.length = 64 * g.n ∧
  x.keys.length = g.n ∧  ∀ k ∈ x.keys, k = [] ∨ k.length = 64 * g.n
def Spec.Checking.Ok (x : Checking) : Prop := x.opened.Ok g ∧ (x.places.length = g.n ∧ x.out.length = g.n ∧
    x.apart.length = g.n * g.n ∧ ∀ i ∈ g.parties, ∀ l ∈ g.parties, x.apart[x.slot i l]! ≠ [] →
      l ≠ i ∧ x.opened.keys[l - 1]! ≠ [] ∧ x.apart[x.slot i l]!.length = parcelLen g x.opened.shape i l) ∧ ∀ i ∈ g.parties,
  let p := x.places[i - 1]!; let sh := x.opened.shape
  p ≠ [] → p.length = g.n + 1 ∧ p[0]! = bodyAt g sh (sh.lots g) ∧ x.replies[i - 1]!.length = p[g.n]! ∧ ∀ l ∈ g.parties,
    p[l]! = p[l - 1]! ∨ l ≠ i ∧ x.opened.keys[l - 1]! ≠ [] ∧ p[l]! = p[l - 1]! + parcelLen g sh i l
def Spec.Counted.Ok (x : Spec.Counted) : Prop := x.opened.Ok g ∧ g.Rising x.dealers ∧
  ∀ i ∈ x.dealers, x.dealings[i - 1]!.length = bodyAt g x.opened.shape (x.opened.shape.lots g)
def CoPlannedGood (x : coordinator.Planned) : Prop :=
  (countedOf x.counted).Ok g ∧ (planOf x.plan).Ok g (nats x.counted.dealers.val) ∧ Within q 6 x.plan.sum.val
/-- The layout names nonce lots of counted dealers, and the key begins with the seed of the group's matrix and is expanded. -/
def KeyGood (x : coordinator.Key) : Prop :=
  let k := keyOf x; let sh := k.counted.opened.shape
  k.counted.Ok g ∧ k.layout.Ok g ∧ (∀ i ∈ k.layout.dealers, i ∈ k.counted.dealers) ∧
    (∀ l ∈ k.layout.kept, ∀ a ∈ l, sh.keyLots ≤ a ∧ a < sh.lots g) ∧ k.pk.take 32 = List.ofFn g.a.1 ∧
    x.key.set = .MlDsa65 ∧ Refine.Mldsa.IsPublic x.key k.pk
def AttemptGood (x : coordinator.Attempt) : Prop := Within (2 ^ g.b) 6 x.sum.val ∧
  ∀ c ∈ x.challenge, c.kappa.val < 16 ∧ Within 16 6 c.w1.val

end Refine.RangeKeys
