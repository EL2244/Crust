import Refine.Frazil.Statement.Keys
import Refine.MoulinCore.Statement.Readings.Fips
import Refine.MoulinCore.Statement.Readings.Signing
import MoulinTables.Statement.Vault
import Rust.Frazil.Funs.View
/-! # Names, digests, chains and Pick

Sections 5, 6, 11 and 12 of specs/frazil.md, with section 3 of specs/moulin-on-coverings.md: what signers and the coordinator compute alike. -/
noncomputable section
namespace Refine.Frazil
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.key (Group)
open Common (Bytes Mat Vec)
open Refine.Mldsa (read)
open _root_.Moulin (Digits phase)

/-! ## Names and sizes -/
/-- An item: the last digest of its batch and its index. -/
abbrev Ident := Bytes × ℕ
def ident (x : view.Name) : Ident := (bytes x.batch.val, x.index.val)
/-- The first n bytes of the digest and the index. The name takes 64 bytes, and the short name 8. -/
def nameBytes (n : ℕ) (x : Ident) : Bytes := x.1.take n ++ le 2 x.2
def keyBytes (p : Profile) : ℕ := if Three p then 32 else 64
/-- The bytes of the terms of a body, and of a body. -/
def termsBytes (p : Profile) : ℕ := if Three p then 32 * p.t.val else 4 + 5 * 33 * (late p + 1)
def bodyBytes (p : Profile) : ℕ := termsBytes p + (bundles p * 23 + 7) / 8
/-- The bytes of a body that go first with the index, and those of its rest. -/
def headBytes (p : Profile) : ℕ := termsBytes p + 8
def restBytes (p : Profile) : ℕ := (bundles p * 23 + 7) / 8

/-! ## Digests and chains -/
/-- d_a. -/
def attemptDigest (x : Ident) (w : Bytes) : Bytes := digest "frazil/attempt" (x.1 ++ le 2 x.2 ++ w)
/-- d₁, from d_a and the kit of each position. -/
def listDigest (g : Group) (S : ℕ) (μ : Bytes) (coin : Ident) (l : List (Bytes × Ident)) : Bytes :=
  digest "frazil/list" (bytes g.kid.val ++ le 4 S ++ μ ++ nameBytes 64 coin ++ le 1 l.length ++
    l.flatMap fun x => x.1 ++ if Three g.profile then nameBytes 64 x.2 else [])
/-- Under (I), d₁ also names the form of the list. -/
def withForm (p : Profile) (d₁ : Bytes) (index : Bool) : Bytes := if Pulls p 4 then digest "frazil/form" (d₁ ++ le 1 index.toNat) else d₁
/-- What a digest reads of a challenge, and the digest after a Step on c positions. -/
def challengeBytes (y : Moulin.Pick) : Bytes := y.ct ++ le 4 y.offset.val
def stepDigest (d : Bytes) (c : ℕ) (challenges reply : Bytes) : Bytes := digest "frazil/step" (d ++ le 1 c ++ challenges ++ reply)
/-- The chain at its start, after the key of a keeper and after a reject key. -/
def chainStart (d₁ : Bytes) (j : ℕ) (key : Bytes) : Bytes := digest "frazil/chain" (d₁ ++ le 1 j ++ key)
def chainKept (ch key : Bytes) : Bytes := digest "frazil/keeper" (ch ++ key)
def chainRejected (ch key : Bytes) : Bytes := digest "frazil/reject" (ch ++ key)
/-- Bytes plus as many bytes of a stream. -/
def under (t : Tape) (x : Bytes) : Bytes := xorBytes x (read t 0 x.length)
def locked (d : Bytes) (i j : ℕ) (key x : Bytes) : Bytes := under (oracle "frazil/lock" (d ++ le 1 i ++ le 1 j ++ key)) x
def wrapped (d : Bytes) (i : ℕ) (ch x : Bytes) : Bytes := under (oracle "frazil/body" (d ++ le 1 i ++ ch)) x
/-- Under a sealed key the name of the kit goes before the key of a lock. -/
def lockKey (guarded : Prop) (kit : Ident) (key : Bytes) : Bytes := if guarded then nameBytes 64 kit ++ key else key
/-- The tag τ from signer j toward signer l, under their layer key. -/
def tagOf (key kid d : Bytes) (j l : ℕ) : K := kOf (read (prf key "frazil/seal" (kid ++ d ++ le 1 j ++ le 1 l)) 0 32)

/-! ## Pick -/
/-- The half-bytes under 9 in the first n bytes of a stream, the low half first. -/
def halves (t : Tape) (n : ℕ) : List ℕ := ((List.range n).flatMap fun i => [(t i).val % 16, (t i).val / 16]).filter (· < 9)
/-- y⁺, if the stream holds enough such half-bytes. -/
def shiftOf (κ d₁ : Bytes) (i : ℕ) : Option (Vec 5 ℤ) :=
  let t := oracle "frazil/shift" (κ ++ d₁ ++ le 1 i)
  if h : ∃ n, 1280 ≤ (halves t n).length then some fun k => 4 - ((halves t (Nat.find h))[k.val]! : ℤ) else none
/-- The first 256 bytes of SHAKE256. -/
def H (y : Bytes) : Common.Out := fun i => Fips204.Keccak.shake256 y i.val
/-- Moulin's Pick on the rounded commitment w. -/
def pickOn (A : Mat) (μ : Bytes) (w : Digits) : Option Moulin.Pick :=
  let ct j := Common.take 48 (H (Moulin.hashPoint A μ w j))
  (Moulin.firstPassing fun j => Common.sampleInBall (H (ct j))).map fun j => ⟨Moulin.ranked A w j, ct j, Common.sampleInBall (H (ct j))⟩
/-- What Pick fixes at a position: the shift plus the offset, the pick and the high bits. -/
structure Chosen where (shift : Vec 5 Common.Fq) (pick : Moulin.Pick) (w₁ : Vec 6 (ZMod 16))
/-- Pick on w* + rd(A y⁺). -/
def chosen (A : Mat) (μ : Bytes) (w : Digits) (y : Vec 5 ℤ) : Option Chosen :=
  let v := w + phase (A.app (Common.modq y))
  (pickOn A μ v).map fun x => ⟨Common.modq (y + Refine.Moulin.Steer.shiftInt x.offset), x, Moulin.bucket (Moulin.offsetBy A v x.offset)⟩
/-- The value holds the pick, the high bits, and the product of the challenge with its conjugate. -/
def IsPick (r : moulin_core.pick.Pick) (x : Chosen) : Prop :=
  r.offset.val = x.pick.offset.val ∧ Below 16 r.w1.val x.w₁ ∧ bytes r.ctilde.val = x.pick.ct ∧ IntsAre r.c.val x.pick.c ∧
    IntsAre r.cc.val (Common.Negacyclic.mul x.pick.c (Common.Negacyclic.conj x.pick.c))
def IsChosen (r : view.Picked) (x : Chosen) : Prop := Below Common.q r.shift.val x.shift ∧ IsPick r.pick x
/-- A commitment: 1,536 values of 14 bits. -/
def IsDigits (l : List U16) (w : Digits) : Prop := nats l = List.ofFn fun i => (w i).val
/-- The table of offsets of the matrix of a group. -/
def HasTable (t : moulin_core.pick.OffsetTable) (g : Group) : Prop := Refine.Moulin.Steer.TableIs t (matrix g)
/-- ℓ_s(j), over the lanes -1, -2 and on. -/
def laneWeight (p : Profile) (s j : ℕ) : Fq :=
  ∏ o ∈ (Finset.range (lanes p)).erase s, (pointQ j + (o + 1 : ℕ)) * Ring.inverse ((o : Fq) - s)

/-! ## Claims -/
variable [X : Ext]
abbrev Digest := Array U8 64#usize
/-- **Names, sizes, digests and chains.** -/
def Digests : Prop := Words64 →
  (∀ (x : view.Name) (n : Usize) (out : alloc.vec.Vec U8), n.val ≤ 64 → out.val.length < 2 ^ 60 →
    view.Name.put x n out ⦃ r => bytes r.val = bytes out.val ++ nameBytes n.val (ident x) ⦄) ∧
  (∀ p, Served p → view.key_bytes p ⦃ r => r.val = keyBytes p ⦄ ∧ view.body_bytes p ⦃ r => r.val = bodyBytes p ⦄ ∧
    ∀ z : Usize, z.val ≤ 8 → view.head_bytes p z ⦃ r => r.val = termsBytes p + z.val ⦄) ∧
  (∀ x (w : Slice U8), view.attempt x w ⦃ r => bytes r.val = attemptDigest (ident x) (bytes w.val) ⦄) ∧
  (∀ g (S : U32) (μ : Digest) coin (l : Slice (Digest × view.Name)), l.val.length < 2 ^ 32 → view.list g S μ coin l ⦃ r =>
    bytes r.val = listDigest g S.val (bytes μ.val) (ident coin) (l.val.map fun x => (bytes x.1.val, ident x.2)) ⦄) ∧
  (∀ r x (out : alloc.vec.Vec U8), IsPick r x → out.val.length < 2 ^ 60 →
    view.challenge r out ⦃ v => bytes v.val = bytes out.val ++ challengeBytes x.pick ⦄) ∧
  ∀ (d ch : Digest) (i j : Usize) (a b : Slice U8),
    view.step d i a b ⦃ r => bytes r.val = stepDigest (bytes d.val) i.val (bytes a.val) (bytes b.val) ⦄ ∧
    view.chain d j a ⦃ r => bytes r.val = chainStart (bytes d.val) j.val (bytes a.val) ⦄ ∧
    view.kept ch a ⦃ r => bytes r.val = chainKept (bytes ch.val) (bytes a.val) ⦄ ∧
    view.rejected ch a ⦃ r => bytes r.val = chainRejected (bytes ch.val) (bytes a.val) ⦄ ∧
    view.lock d i j a b ⦃ r => bytes r.val = locked (bytes d.val) i.val j.val (bytes a.val) (bytes b.val) ⦄ ∧
    view.wrap d i ch b ⦃ r => bytes r.val = wrapped (bytes d.val) i.val (bytes ch.val) (bytes b.val) ⦄ ∧
    (∀ p index, view.formed p d index ⦃ r => bytes r.val = withForm p (bytes d.val) index ⦄) ∧
    (∀ (on : Bool) kit, a.val.length < 2 ^ 32 → sealed.lock (on, kit) d (i, j) a b ⦃ r =>
      bytes r.val = locked (bytes d.val) i.val j.val (lockKey on (ident kit) (bytes a.val)) (bytes b.val) ⦄) ∧
    ∀ key, sealed.tag key ch d i j ⦃ r => elK r = tagOf (bytes key.val) (bytes ch.val) (bytes d.val) i.val j.val ⦄

/-- **Pick,** the product with A, rd and the weights of lanes. -/
def Picks : Prop := ∀ aes, Real X aes → ∀ g, GroupOn Served g →
  view.offsets g ⦃ t => HasTable t g ⦄ ∧
  (∀ (v : Slice U32) x, Below Common.q v.val x → view.times g v ⦃ r => Below Common.q r.val ((matrix g).app x) ⦄) ∧
  (∀ (v : Slice U32) (x : Vec 6 Common.Fq), Below Common.q v.val x → view.phases v ⦃ r => IsDigits r.val (phase x) ⦄) ∧
  (∀ t (μ d₁ : Digest) (κ : Slice U8) (i : Usize) (w : Slice U16) W y, HasTable t g → IsDigits w.val W →
    shiftOf (bytes κ.val) (bytes d₁.val) i.val = some y →
    view.picked (g, t) (μ, κ, d₁) i w ⦃ r => Option.Rel IsChosen r (chosen (matrix g) (bytes μ.val) W y) ⦄) ∧
  ∀ s j : Usize, s.val < lanes g.profile → j.val < 32 → view.lane_weight g.profile s j ⦃ r => IsQ r (laneWeight g.profile s.val j.val) ⦄

/-- **This is the Pick of the model.** It is Moulin.pick under the fixed hash, and its challenge is the first admitted one among the
candidates of a profile that ranks as Moulin does. A chosen challenge has 49 signs or fewer. -/
def PickJoined : Prop := ∀ A μ w,
  (∀ (M : Type → Type 1) [Monad M] [LawfulMonad M], Moulin.pick (M := M) (fun y => pure (H y)) A μ w = pure (pickOn A μ w)) ∧
  (∀ x ∈ pickOn A μ w, MoulinTables.Fit x.c) ∧
  ∀ (p : MoulinTables.Profile) (y : MoulinTables.Plus), p.rank = Moulin.ranked → (chosen A μ w y.int).map (·.pick.c) =
    MoulinTables.firstAdmitted fun j => Common.sampleInBall (H (Common.take 48 (H (μ ++ Common.w1Encode (p.candidate A w y j)))))

end Refine.Frazil
