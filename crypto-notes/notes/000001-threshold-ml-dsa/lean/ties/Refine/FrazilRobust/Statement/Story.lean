import Refine.FrazilRobust.Statement.Audit
import Refine.FrazilRobust.Statement.Batch
import Rust.FrazilRobust.Funs.Story
/-! # The public view of a list: open elements, pads, tags, weights and sketches

Section 6 and the case of a dispute in section 7 of specs/frazil-robust.md. A value is none if a stream holds too few good strings. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)
open Refine.Mldsa (read)
open Refine.SeedEngineFirm (birthBytes)

/-! ## The view -/
/-- A masked or listed position: attempt and kit, each by the number of its source and its index, with e_u and the terms of the kit. -/
structure Seat where
  (attempt kit : ℕ × ℕ)
  shown : List ℕ
  told : ℕ × ℕ
deriving Inhabited
/-- A message after List: its digest, and the counts of masked and of released positions. -/
structure Stride where
  d : Bytes
  (masked released : ℕ)
structure Tale where
  signers : ℕ
  sources : List items.Source
  coin : ℕ × ℕ
  seats : List Seat
  (first shown : Bytes)
  steps : List Stride
  hashes : List Bytes
  numbers : List ℕ
def pairIn (x : Usize × Usize) : ℕ × ℕ := (x.1.val, x.2.val)
def tale (s : story.Story) : Tale :=
  ⟨s.signers.val, s.sources.val, pairIn s.coin, s.positions.val.map fun x => ⟨pairIn x.attempt, pairIn x.kit, nats x.shown.val, toldIn x.told⟩,
    bytes s.first.val, bytes s.shown.val, s.steps.val.map fun x => ⟨bytes x.d.val, x.masked.val, x.released.val⟩,
    s.hashes.val.map (bytes ·.val), nats s.numbers.val⟩
/-- What names a dispute: d, the height and dl. -/
structure Feud where
  d : Bytes
  height : ℕ
  dl : Bytes
def feud (x : story.Quarrel) : Feud := ⟨bytes x.d.val, x.height.val, bytes x.dl.val⟩
/-- Open elements under one stream of pads. The kinds are coin 0, keys of the coin 1, keepers 2, body 3 and Mask 4. For keepers, stop is
the first position after their Release. -/
structure Sheaf where
  d : Bytes
  (kind position stop count : ℕ)
def sheaf (b : story.Bunch) : Sheaf := ⟨bytes b.d.val, b.kind.val, b.position.val, b.«end».val, b.count.val⟩
def OverP (kind : ℕ) : Prop := kind = 2 ∨ kind = 4
/-- Values in both rings. -/
structure Both where
  k : List K
  p : List Six
deriving Inhabited
def both (o : story.Open) : Both := ⟨elsK o.k.val, elsSix o.p.val⟩
def IsBoth (o : story.Open) (y : Both) : Prop := both o = y ∧ RedSix o.p.val
def Both.bytes (x : Both) : Bytes := x.k.flatMap kBytes ++ x.p.flatMap sixBytes
def Both.under (x w : Both) : K × Six := (dot x.k w.k, dot x.p w.p)
instance : Append Both := ⟨fun a b => ⟨a.k ++ b.k, a.p ++ b.p⟩⟩
def zeros (n : ℕ) : Bytes := List.replicate n 0

namespace Tale
variable (y : Tale)
def empty (S : ℕ) : Tale := ⟨S, [], (0, 0), [], zeros 64, [], [], [], []⟩
/-- The digest of the last message, and the counts of masked and of released positions in the first n steps. -/
def d : Bytes := y.steps.getLast?.elim y.first (·.d)
def maskedIn (n : ℕ) : ℕ := ((y.steps.take n).map (·.masked)).sum
def releasedIn (n : ℕ) : ℕ := ((y.steps.take n).map (·.released)).sum
def masked : ℕ := y.maskedIn y.steps.length
def released : ℕ := y.releasedIn y.steps.length
/-- The digest under which the body of position i was sent. -/
def sentUnder (i : ℕ) : Option Bytes := (y.steps.zipIdx.find? fun s => i < y.releasedIn (s.2 + 1)).map (·.1.d)
/-- The number of a source, which joins if no source has its name. -/
def enter (s : items.Source) : ℕ × Tale := let i := y.sources.findIdx (·.rid = s.rid)
  (i, if i < y.sources.length then y else { y with sources := y.sources ++ [s] })
/-- The open elements of one signer at the height h. -/
def sheaves (p : Profile) (h : ℕ) : List Sheaf := ⟨y.first, 0, 0, 0, 2⟩ :: y.steps.zipIdx.flatMap fun s =>
  let a := y.releasedIn s.2; let b := a + s.1.released; let d := s.1.d
  (if a = 0 ∧ 0 < b then [⟨d, 1, 0, 0, p.t.val⟩] else []) ++ (if a < b then [⟨d, 2, a, b, p.f.val + 1⟩] else []) ++
    (List.range' a (min b h - a)).map (⟨d, 3, ·, 0, p.t.val⟩) ++ (List.range' (y.maskedIn s.2) s.1.masked).map (⟨d, 4, ·, 0, 1⟩)
/-- The case of a dispute after its first byte. -/
def bytes (x : Feud) : Bytes := le 4 y.signers ++ x.d ++ x.dl ++
  [x.height, y.sources.length, y.steps.length, y.coin.1, y.coin.2].flatMap (le 1) ++ y.sources.flatMap (birthBytes ·.birth) ++
  y.steps.flatMap (fun s => le 1 s.masked ++ le 1 s.released) ++
  (y.seats.zip y.hashes).flatMap (fun s => le 1 s.1.attempt.1 ++ le 1 s.1.attempt.2 ++ le 1 s.1.kit.1 ++ le 2 s.1.kit.2 ++ s.2) ++ pack 49 y.numbers
/-- The sources have this attempt (0), kit (1) or coin (2). -/
def Has (kind : ℕ) (x : ℕ × ℕ) : Prop := ∃ s ∈ y.sources[x.1]?, x.2 < [s.order.attempts.val, s.order.kits.val, s.order.coins.val][kind]!
/-- Each step releases all that waits, and masks or releases a position. -/
def InTurn : Prop := ∀ s ∈ y.steps.zipIdx, s.1.released = y.maskedIn s.2 - y.releasedIn s.2 ∧ 0 < s.1.masked + s.1.released
/-- T signers among the preparers of up to 33 sources, up to 16 masked positions, and a coin. -/
structure Sized (g : Group) (h : ℕ) : Prop where
  signers : card y.signers = g.profile.t.val ∧ y.signers < 2 ^ 32 ∧ ∀ s ∈ y.sources, IsSource g s ∧ y.signers &&& crew s = y.signers
  counts : y.sources.length ≤ 33 ∧ y.InTurn ∧ y.masked ≤ 16 ∧ h ≤ y.released ∧ y.Has 2 y.coin
/-- What a case of a dispute gives: items that the sources have, a hash for each masked and a number for each released position. -/
structure Told (g : Group) (h : ℕ) : Prop extends y.Sized g h where
  seats : y.masked ≤ y.seats.length ∧ ∀ s ∈ y.seats, y.Has 0 s.attempt ∧ y.Has 1 s.kit
  hashes : y.hashes.length = y.masked ∧ ∀ x ∈ y.hashes, x.length = 48
  numbers : Bounded y.released P y.numbers
end Tale
/-- The next n bytes and the rest, or Malformed. -/
def cutOff (n : ℕ) (b : Bytes) : Except Abort (Bytes × Bytes) := if n ≤ b.length then .ok (b.take n, b.drop n) else .error .Malformed
/-- n sources in turn, up to the first refusal. -/
def sourcesIn (g : Group) : ℕ → Bytes → Except Abort (List items.Source × Bytes)
  | 0, b => .ok ([], b)
  | n + 1, b => do
    let x ← cutOff 171 b
    let s ← sourceIn g x.1
    let r ← sourcesIn g n x.2
    pure (s :: r.1, r.2)
/-- The view in a case of a dispute, with no digest of a step and no public term. -/
def taleIn (g : Group) (b : Bytes) : Except Abort (Tale × Feud) := do
  let head ← cutOff 137 b
  let n (i : ℕ) := (head.1.getD i 0).val
  let s ← sourcesIn g (n 133) head.2
  let t ← cutOff (2 * n 134) s.2
  let steps := (List.range (n 134)).map fun i => Stride.mk (zeros 64) (t.1.getD (2 * i) 0).val (t.1.getD (2 * i + 1) 0).val
  let y : Tale := { Tale.empty (number (head.1.take 4)) with sources := s.1, coin := (n 135, n 136), steps }
  need (y.Sized g (n 132)) .Order
  let u ← cutOff (53 * y.masked) t.2
  let each := (List.range y.masked).map fun i => (u.1.drop (53 * i)).take 53
  let seats := each.map fun x => Seat.mk ((x.getD 0 0).val, (x.getD 1 0).val) ((x.getD 2 0).val, number ((x.drop 3).take 2)) [] (0, 0)
  need (∀ x ∈ seats, y.Has 0 x.attempt ∧ y.Has 1 x.kit) .Order
  let numbers ← orElse .Malformed (unpackP y.released u.2)
  pure ({ y with seats, hashes := each.map (·.drop 5), numbers }, ⟨(head.1.drop 4).take 64, n 132, (head.1.drop 68).take 64⟩)

/-! ## Tags, pads and weights -/
def tagOf (d : Bytes) (i j kind : ℕ) (key : Bytes) : Bytes := read (oracle "frazil-robust/tag" (d ++ le 1 i ++ le 1 j ++ le 1 kind ++ key)) 0 16
/-- The stream of pads of the pair j, l under its layer key. -/
def padsOf (layer kid d : Bytes) (kind i j l : ℕ) : Tape :=
  prf layer "frazil/pad" (kid ++ d ++ le 1 kind ++ le 1 i ++ le 1 (min j l) ++ le 1 (max j l))
/-- count elements of the field of P^6 elements from place i of a stream on. -/
def manySix (t : Tape) (count i : ℕ) : Option (List Six) :=
  (manyBelowP t (6 * count) i).map fun x => (List.range count).map fun n => sixFrom (x.1.drop (6 * n))
/-- The first count values of a stream for elements of this kind. A Mask is a constant. -/
def drawnAs (t : Tape) (kind count : ℕ) : Option Both :=
  if kind = 2 then (manySix t count 0).map (⟨[], ·⟩)
  else if kind = 4 then (manyBelowP t count 0).map fun x => ⟨[], x.1.map fun v => inSix v⟩
  else some ⟨elementsIn (read t 0 (32 * count)), []⟩
/-- The pads of a pair on all open elements. -/
def padsOn (layer kid : Bytes) (l : List Sheaf) (j k : ℕ) : Option Both :=
  (l.mapM fun b => drawnAs (padsOf layer kid b.d b.kind b.position j k) b.kind b.count).map (·.foldl (· ++ ·) ⟨[], []⟩)
/-- The counts of open elements in both rings. -/
def countsOf (l : List Sheaf) : ℕ × ℕ := (((l.filter (¬ OverP ·.kind)).map (·.count)).sum, ((l.filter (OverP ·.kind)).map (·.count)).sum)
namespace Feud
variable (x : Feud)
def input : Bytes := x.d ++ le 1 x.height ++ x.dl
/-- One weight for each open element, and the name of the streams of the masks r. -/
def weights (n : ℕ × ℕ) : Option Both := let t := oracle "frazil-robust/weights" x.input
  (manySix t n.2 (32 * n.1)).map (⟨elementsIn (read t 0 (32 * n.1)), ·⟩)
def masks : Bytes := digest "frazil-robust/sketch" x.input
/-- The digest on which the ends j < l sign a sketch. -/
def signedOn (kid : Bytes) (j l ring count : ℕ) : Bytes :=
  digest "frazil-robust/pair" (kid ++ le 1 j ++ le 1 l ++ le 1 ring ++ x.input ++ le 2 count)
end Feud
def maskWish (j l ring : ℕ) : Wish := (5 * (32 * min j l + max j l) + 2 * ring, 0, 2 ^ j ||| 2 ^ l)
/-- The weights χ of (Z1), and W_s for each lane. -/
def chi (p : Profile) (d : Bytes) (i : ℕ) (v : Bytes) : Option (List F) :=
  (manyF (oracle "frazil-robust/sums" (le 1 1 ++ d ++ le 1 i ++ v)) (bundles p) 0).map (·.1)
def laneSums (p : Profile) (χ : List F) (z : List ℕ) : List F := (List.range (lanes p)).map fun s =>
  ∑ i ∈ Finset.range z.length with i % lanes p = s, χ.getD (i / lanes p) 0 * (z[i]! : ℕ)

/-! ## Claims -/
/-- **The view.** The counts lie under 2^32. -/
def Tales : Prop := Words64 → Function.Injective tale ∧ (∀ S, story.Story.new S ⦃ r => tale r = .empty S.val ⦄) ∧ ∀ s, let y := tale s
  story.Story.d s ⦃ r => bytes r.val = y.d ⦄ ∧
  (∀ x, y.sources.length < 2 ^ 32 → story.Story.source s x ⦃ i r => (i.val, tale r) = y.enter x ⦄) ∧
  (y.masked + y.released + y.steps.length < 2 ^ 32 → ∀ i : Usize, story.Story.sent_under s i ⦃ r => r.map (bytes ·.val) = y.sentUnder i.val ⦄ ∧
    ∀ g : Group, Robust g.profile → story.Story.bunches s g i ⦃ r => r.val.map sheaf = y.sheaves g.profile i.val ⦄) ∧
  ∀ x, y.hashes.length ≤ y.seats.length → (∀ v ∈ y.numbers, v < P) → (y.bytes (feud x)).length < 2 ^ 50 →
    story.Story.encode s x ⦃ r => bytes r.val = y.bytes (feud x) ⦄

/-- **A holder reads the case of a dispute** on all bytes, and reads back what was written, less digests and public terms. -/
def Cases : Prop := Words64 → ∀ g : Group, Robust g.profile →
  (∀ b : Slice U8, story.Story.decode g b ⦃ r => Matches (fun a y => (tale a.1, feud a.2) = y) r (taleIn g (bytes b.val)) ⦄) ∧
  (∀ b y x, taleIn g b = .ok (y, x) → y.Told g x.height ∧ y.bytes x = b) ∧
  ∀ (y : Tale) (x : Feud), y.Told g x.height → x.d.length = 64 → x.dl.length = 64 → y.steps.length < 256 → taleIn g (y.bytes x) = .ok
    ({ y with first := zeros 64, shown := [], steps := y.steps.map ({ · with d := zeros 64 })
              seats := (y.seats.take y.masked).map ({ · with shown := [], told := (0, 0) }) }, x)

/-- **Tags, streams of pads, digests and the blocks of masks.** -/
def Tags : Prop := Words64 → ∀ (d kid : Digest) (i j l n : Usize) (kind : U8),
  (∀ key : Slice U8, story.tag d i j kind key ⦃ r => bytes r.val = tagOf (bytes d.val) i.val j.val kind.val (bytes key.val) ⦄) ∧
  (∀ layer : Array U8 32#usize, story.pads layer kid (d, kind, i) j l ⦃ r =>
    Mldsa.Gives r (padsOf (bytes layer.val) (bytes kid.val) (bytes d.val) kind.val i.val j.val l.val) 0 ⦄) ∧
  story.over_p kind ⦃ r => (r = true ↔ OverP kind.val) ⦄ ∧
  (j.val < 32 → l.val < 32 → n.val < 2 → story.Quarrel.mask j l n ⦃ r => wish r = maskWish j.val l.val n.val ⦄) ∧
  ∀ x, story.Quarrel.masks x ⦃ r => bytes r.val = (feud x).masks ⦄ ∧ story.Quarrel.seen x n true ⦃ a b => a = x ∧ b = n ⦄ ∧
    story.Quarrel.digest x kid (j, l) i n ⦃ r => bytes r.val = (feud x).signedOn (bytes kid.val) j.val l.val i.val n.val ⦄

/-- **Open elements,** their pads and weights, and the sums of (Z1). -/
def Opens : Prop := Words64 → story.unsent ⦃ r => ∀ o ∈ r.val, IsBoth o ⟨[], []⟩ ⦄ ∧
  (∀ l : Slice story.Bunch, let z := l.val.map sheaf; (z.map (·.count + 1)).sum < 2 ^ 32 →
    story.counts l ⦃ r => nats r.val = [(countsOf z).1, (countsOf z).2] ⦄ ∧ ∀ (layer : Array U8 32#usize) (kid : Digest) (j k : Usize) y,
      padsOn (bytes layer.val) (bytes kid.val) z j.val k.val = some y → story.Open.pads layer kid l j k ⦃ r => IsBoth r y ⦄) ∧
  (∀ x (n : Array Usize 2#usize) a b y, nats n.val = [a, b] → a + b < 2 ^ 32 → (feud x).weights (a, b) = some y → story.Quarrel.weights x n ⦃ r => IsBoth r y ⦄) ∧
  (∀ o y, IsBoth o y → y.k.length + y.p.length < 2 ^ 32 →
    (∀ out : alloc.vec.Vec U8, out.val.length < 2 ^ 50 → story.Open.put o out ⦃ r => bytes r.val = bytes out.val ++ y.bytes ⦄) ∧
    ∀ o' y', IsBoth o' y' → y'.k.length + y'.p.length < 2 ^ 32 →
      (y.k.length = y'.k.length → y.p.length ≤ y'.p.length → story.Open.under o o' ⦃ a b => elK a = (y.under y').1 ∧ IsSix b (y.under y').2 ⦄) ∧
      ∀ b (i : Usize), (OverP b.kind.val → i.val + b.count.val ≤ y'.p.length) → story.Open.add o o' b i ⦃ r =>
        IsBoth r (y ++ if OverP b.kind.val then ⟨[], (y'.p.drop i.val).take b.count.val⟩ else ⟨y'.k, []⟩) ⦄) ∧
  ∀ g : Group, Robust g.profile →
    (∀ (d : Digest) (i : Usize) (v : Slice U8) χ, chi g.profile (bytes d.val) i.val (bytes v.val) = some χ →
      story.bundle_weights g d i v ⦃ r => elsF r.val = χ ∧ RedF r.val ⦄) ∧
    ∀ (χ : Slice seed_engine.fq.F) (z : Slice U32), RedF χ.val → χ.val.length = bundles g.profile → Sized 1280 q z.val →
      story.lane_sums g χ z ⦃ r => elsF r.val = laneSums g.profile (elsF χ.val) (nats z.val) ∧ RedF r.val ⦄

open _root_.MoulinTables _root_.RobustTables in
/-- **These are the sums of (Z1) in the model,** on T - f lanes and under any ring homomorphism of F to its field. -/
def LanesJoined : Prop := ∀ (π : MoulinTables.Profile) (Y : Firm π) p (φ : F →+* Y.F) (χ : Vec 5 Y.F) (w : List F) (z : Vec 5 Fq),
  lanes p = π.T - π.f → (∀ a : ℕ, φ a = Y.emb a) → (∀ i : Fin (5 * 256), χ i = φ (w.getD i.val 0)) →
  List.ofFn (Firm.laneSums χ z) = (laneSums p w (asList z)).map φ

end Refine.FrazilRobust
