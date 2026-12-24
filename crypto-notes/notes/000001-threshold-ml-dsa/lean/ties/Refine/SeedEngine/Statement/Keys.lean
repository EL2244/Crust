import Refine.SeedEngine.Statement.Arith
import Refine.SeedEngine.Statement.Bytes
/-! # Terms, sets and stored keys

Sections 7 and 9 of specs/seed-engine.md, with the marks and the print of section 12. The specification reads the fields of Terms and Keys as numbers and bytes. -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open Common (Bytes)
open Refine.Mldsa (Gives read)

/-- The terms that a party accepts. -/
def Valid (t : keys.Terms) : Prop :=
  1 ≤ t.f.val ∧ 2 * t.f.val + 1 ≤ t.n.val ∧ t.n.val ≤ 31 ∧ (t.n.val - 1).choose t.f.val ≤ 2 ^ 22 ∧
  1 ≤ t.slots.val ∧ t.slots.val ≤ t.f.val + 1 ∧ 2 * t.f.val + t.slots.val ≤ t.n.val
/-- The degree of E. -/
def degreeOf (t : keys.Terms) : ℕ := degree (t.n.val + t.slots.val - 1)
/-- Slot s in E. -/
def slotE (t : keys.Terms) (s : ℕ) : K := if s = 0 then 0 else inE (degreeOf t) (t.n.val + s)
/-- The version of the specification. -/
def version : ℕ := 1
/-- The 67 bytes of the terms. The second one holds the version less one above f, so at version 1 it is f alone. No claim speaks of a build of another version. -/
def termBytes (t : keys.Terms) : Bytes :=
  le 1 t.n.val ++ le 1 (t.f.val + 16 * (version - 1)) ++ le 1 ((if t.long = .Keccak then 1 else 0) + 2 * (t.slots.val - 1)) ++ bytes t.holders.val
/-- All sets of f among n holders that avoid a set, rising. -/
def sets (n f without : ℕ) : List ℕ := (List.range (2 ^ n)).filter fun U => (members U).card = f ∧ U &&& without = 0
/-- An anchor is a set of κ holders in one of n_c groups. -/
def Anchor (t : keys.Terms) (A : Finset ℕ) : Prop :=
  let c := (t.n.val - t.f.val - 1) / (t.slots.val - 1)
  A.card = t.slots.val ∧ ∃ g, ∀ j ∈ A, j < t.f.val + c * (t.slots.val - 1) + 1 ∧ j % c = g
/-- The sets that have a key for covers, rising: an anchor and one more holder. One slot has none. -/
def covers (t : keys.Terms) : List ℕ :=
  (List.range (2 ^ t.n.val)).filter fun B => 2 ≤ t.slots.val ∧ ∃ j ∈ members B, Anchor t ((members B).erase j)
def coversOf (t : keys.Terms) (j : ℕ) : List ℕ := (covers t).filter (·.testBit j)

/-! ## Families of sets (section 1 of specs/moulin-on-coverings.md) -/
namespace Kin
/-- The size of the family for signers. -/
def span (n d : ℕ) : ℕ := min (n - 1 - d) (2 * d)
def familyBytes (F : family.Family) : Bytes := le 1 F.n.val ++ le 1 F.f.val ++ le 1 F.size.val ++ le 4 F.signers.val ++
  le 4 F.sets.val.length ++ (nats F.sets.val ++ nats F.signed.val).flatMap (le 4)
/-- This holds of each family that the calls give. Its members rise, and each set of f holders lies in one. -/
structure Ok (F : family.Family) : Prop where
  sizes : F.n.val ≤ 26 ∧ 1 ≤ F.f.val ∧ F.f.val ≤ F.size.val ∧ F.size.val + 2 ≤ F.n.val
  rising : (nats F.sets.val).Pairwise (· < ·) ∧ ∀ V ∈ nats F.sets.val, V < 2 ^ F.n.val ∧ (members V).card ≤ F.size.val
  signed : F.signed.val.length = if F.signers.val = 0 then 0 else F.sets.val.length
  digest : bytes F.digest.val = digest "seed-engine/family" (familyBytes F)
  covers : ∀ U < 2 ^ F.n.val, (members U).card = F.f.val → ∃ V ∈ nats F.sets.val, members U ⊆ members V
  many : F.signers.val ≠ 0 → 2 * F.f.val < (members F.signers.val).card
  below : ∀ V ∈ nats F.signed.val, V < 2 ^ F.n.val
/-- The terms are valid, and the family serves them. None stands for all sets. -/
def Serves (t : keys.Terms) : Option family.Family → Prop
  | none => Valid t
  | some F => Valid t ∧ t.n = F.n ∧ if F.signers.val = 0 then F.size = t.f
      else (members F.signers.val).card ≤ 2 * t.f.val ∧ F.size.val = span t.n.val t.f.val
/-- The sets that have a seed, and those that have a key for covers. -/
def setsOn (t : keys.Terms) : Option family.Family → List ℕ
  | none => sets t.n.val t.f.val 0
  | some F => nats F.sets.val
def crewsOn (t : keys.Terms) : Option family.Family → List ℕ
  | none => covers t
  | some F => if F.signers.val = 0 then covers { t with f := F.f } else []
/-- The digest of the family, or nothing. -/
def familyOf (on : Option family.Family) : Bytes := on.elim [] fun F => bytes F.digest.val
end Kin

/-- A list of keys as bytes. -/
def keyList (v : alloc.vec.Vec (Array U8 32#usize)) : List Bytes := v.val.map fun a => bytes a.val
/-- One byte, and the digest of the dealer or zeros. -/
def originBytes : keys.Origin → Bytes
  | .Run => List.replicate 65 0
  | .Dealt d => 1 :: bytes d.val
def dealtName (dealer : Bytes) (t : keys.Terms) (salt family : Bytes) : Bytes :=
  digest "seed-engine/dealt-name" (dealer ++ termBytes t ++ salt ++ family)
/-- The name fits the origin. -/
def NameFits (k : keys.Keys) : Prop := match k.origin with
  | .Run => bytes k.salt.val = List.replicate 64 0
  | .Dealt d => bytes k.«name».val = dealtName (bytes d.val) k.terms (bytes k.salt.val) (bytes k.tag.digest.val)
/-- The shape of stored keys on all sets, with no seal. The place of the own pair key holds zeros. -/
structure Fit (k : keys.Keys) : Prop where
  valid : Valid k.terms
  me : k.me.val < k.terms.n.val
  pairs : k.pairs.val.length = k.terms.n.val
  own : (keyList k.pairs)[k.me.val]! = List.replicate 32 0
  sets : nats k.sets.val = sets k.terms.n.val k.terms.f.val (2 ^ k.me.val)
  seeds : k.seeds.val.length = k.sets.val.length
  crews : nats k.crews.val = coversOf k.terms k.me.val
  covers : k.covers.val.length = k.crews.val.length
  tag : k.tag.digest.val = [] ∧ k.tag.cheaters = k.terms.f ∧ k.tag.signers.val = 0 ∧ k.tag.signed.val = []
  named : NameFits k
  plain : k.«seal» = none
/-- The same on all sets or on a family. -/
structure FitBy (on : Option family.Family) (k : keys.Keys) : Prop where
  kin : ∀ F ∈ on, Kin.Ok F
  serves : Kin.Serves k.terms on
  me : k.me.val < k.terms.n.val
  pairs : k.pairs.val.length = k.terms.n.val
  own : (keyList k.pairs)[k.me.val]! = List.replicate 32 0
  sets : nats k.sets.val = (Kin.setsOn k.terms on).filter (!·.testBit k.me.val)
  seeds : k.seeds.val.length = k.sets.val.length
  crews : nats k.crews.val = (Kin.crewsOn k.terms on).filter (·.testBit k.me.val)
  covers : k.covers.val.length = k.crews.val.length
  tag : bytes k.tag.digest.val = Kin.familyOf on ∧ k.tag.cheaters = on.elim k.terms.f (·.f) ∧
    k.tag.signers.val = on.elim 0 (·.signers.val) ∧ nats k.tag.signed.val = on.elim [] fun F =>
      (((nats F.sets.val).zip (nats F.signed.val)).filter (!·.1.testBit k.me.val)).map (·.2)
  named : NameFits k
  plain : k.«seal» = none
abbrev FitOn (F : family.Family) (k : keys.Keys) : Prop := FitBy (some F) k
/-- F_{jl}(label; x), under a pair key and the name of a set-up. -/
def pairTape (key setup : Bytes) (j l : ℕ) (label : String) (x : Bytes) : Tape :=
  prf key label (setup ++ le 1 (min j l) ++ le 1 (max j l) ++ x)
/-- The same under the keys of a holder, as pads of rounds read it. -/
def padTape (k : keys.Keys) (l : ℕ) (label : String) (x : Bytes) : Tape :=
  pairTape (keyList k.pairs)[l]! (bytes k.«name».val) k.me.val l label x
/-- The mark of holder l in sealed keys, or nothing, and the stream of all other uses, which reads it. -/
def markOf (k : keys.Keys) (l : ℕ) : Bytes := k.«seal».elim [] fun s => (s.marks.val.map (bytes ·.val))[l]!
def tape (k : keys.Keys) (l : ℕ) (label : String) (x : Bytes) : Tape := padTape k l label (markOf k l ++ x)
/-- Sealed keys hold one mark for each holder. -/
def Marked (k : keys.Keys) : Prop := ∀ s ∈ k.«seal», s.marks.val.length = k.pairs.val.length
/-- Keys on all sets, with a seal or without. The place of the own mark holds zeros. -/
structure Either (k : keys.Keys) : Prop where
  fit : Fit { k with «seal» := none }
  marks : Marked k ∧ (k.«seal».isSome → markOf k k.me.val = List.replicate 64 0)
/-- The print of sealed keys. -/
def printOf (k : keys.Keys) : Option Bytes := k.«seal».map (bytes ·.print.val)
/-- The terms, the number with its top bit set on a family, 64 bytes, and the keys. -/
def laidOut (k : keys.Keys) (third : Bytes) : Bytes :=
  termBytes k.terms ++ le 1 (k.me.val + if k.tag.digest.val = [] then 0 else 128) ++ third ++
  ((keyList k.pairs).eraseIdx k.me.val).flatten ++ (keyList k.seeds).flatten ++ (keyList k.covers).flatten
def storedBody (k : keys.Keys) : Bytes := laidOut k (bytes k.«name».val) ++ originBytes k.origin ++ bytes k.salt.val
/-- The digest that ends the stored form. -/
def sealOf (k : keys.Keys) : Bytes := digest "seed-engine/stored" (bytes k.tag.digest.val ++ storedBody k)
/-- The stored form. -/
def stored (k : keys.Keys) : Bytes := storedBody k ++ sealOf k
def reportBytes (r : keys.Report) : Bytes := bytes r.kid.val ++ bytes r.tr.val ++ bytes r.holders.val ++ bytes r.setup.val ++
  originBytes r.keys ++ originBytes r.shares ++ bytes r.profile.val

/-- The calls on terms. valid returns on all terms. -/
def OnTerms : Prop := Words64 → ∀ t : keys.Terms, keys.Terms.valid t ⦃ r => (r = true ↔ Valid t) ⦄ ∧ (Valid t →
  keys.Terms.small t ⦃ e => IsSmall e (degreeOf t) ⦄ ∧ keys.Terms.encode t ⦃ r => bytes r.val = termBytes t ⦄ ∧
  keys.Terms.covers t ⦃ r => nats r.val = covers t ⦄ ∧
  (∀ s : Usize, s.val < t.slots.val → keys.Terms.slot t s ⦃ r => IsE (degreeOf t) r (slotE t s.val) ⦄) ∧
  ∀ j : Usize, j.val < 32 → keys.Terms.covers_of t j ⦃ r => nats r.val = coversOf t j.val ⦄) ∧
  ∀ (n f : Usize) (without : U32), 1 ≤ f.val → f.val ≤ 31 → n.val ≤ 31 → keys.sets n f without ⦃ r => nats r.val = sets n.val f.val without.val ⦄

/-- With two or more slots, each set U of at most f holders misses an anchor A, and A has a key for covers with each other holder. -/
def Misses : Prop := ∀ t : keys.Terms, Valid t → 2 ≤ t.slots.val → ∀ U, (members U).card ≤ t.f.val →
  ∃ A < 2 ^ t.n.val, Anchor t (members A) ∧ A &&& U = 0 ∧ ∀ j < t.n.val, j ∉ members A → A + 2 ^ j ∈ covers t

/-- A reader gives the one value that fits and has these bytes as its stored form, and refuses if there is none. -/
def ReadsStored (P : keys.Keys → Prop) (b : Slice U8) : core.result.Result keys.Keys Abort → Prop
  | .Ok k => P k ∧ stored k = bytes b.val
  | .Err e => e = .Malformed ∧ ¬ ∃ k, P k ∧ stored k = bytes b.val
/-- encode gives the stored form. decode returns on all bytes. -/
def Stores : Prop := Words64 →
  (∀ k, Fit k → keys.Keys.encode k ⦃ r => bytes r.val.val = stored k ⦄ ∧ keys.Keys.stored_bytes k ⦃ r => r.val = (stored k).length ⦄ ∧
    keys.Keys.digest k ⦃ r => bytes r.val.val = sealOf k ⦄ ∧ keys.Keys.impl.origin k = .ok k.origin) ∧
  (∀ k k', Fit k → Fit k' → stored k = stored k' → k = k') ∧
  ∀ b : Slice U8, keys.Keys.decode b ⦃ ReadsStored Fit b ⦄
/-- The same on a family, and the calls that read the family. Keys on all sets are the case none. -/
def StoresOn : Prop := Words64 → (∀ k, Fit k ↔ FitBy none k) ∧ (∀ F, Kin.Ok F →
  (∀ k, FitOn F k → keys.Keys.encode k ⦃ r => bytes r.val.val = stored k ⦄ ∧ keys.Keys.stored_bytes k ⦃ r => r.val = (stored k).length ⦄ ∧
    keys.Keys.digest k ⦃ r => bytes r.val.val = sealOf k ⦄) ∧
  (∀ k k', FitOn F k → FitOn F k' → stored k = stored k' → k = k') ∧
  ∀ b : Slice U8, keys.Keys.decode_on F b ⦃ ReadsStored (FitOn F) b ⦄) ∧
  ∀ on k, FitBy on k → keys.Keys.family k ⦃ r => bytes r.val = Kin.familyOf on ⦄ ∧ keys.Keys.cheaters k = .ok k.tag.cheaters ∧
    keys.Keys.signed k ⦃ r => r.val = k.tag.signed.val ⦄ ∧ ∀ on' k', FitBy on' k' →
      keys.Keys.beside k k' ⦃ r => (r = true ↔ k.terms = k'.terms ∧ k.me = k'.me ∧ k.pairs = k'.pairs) ⦄
/-- Origins and reports. The reader of origins returns on all bytes. -/
def Origins : Prop := (∀ o, keys.Origin.encode o ⦃ r => bytes r.val = originBytes o ⦄) ∧ Function.Injective originBytes ∧
  (∀ b : Slice U8, keys.Origin.decode b ⦃ r => match r with
    | .Ok o => originBytes o = bytes b.val
    | .Err e => e = .Malformed ∧ ¬ ∃ o, originBytes o = bytes b.val ⦄) ∧
  (∀ k kid tr (p : Slice U8) o, keys.Report.of k kid tr p o ⦃ r =>
    r.kid = kid ∧ r.tr = tr ∧ r.profile.val = p.val ∧ r.holders = k.terms.holders ∧ r.setup = k.«name» ∧ r.keys = k.origin ∧ r.shares = o ⦄) ∧
  ∀ r : keys.Report, r.profile.val.length < 2 ^ 31 → keys.Report.encode r ⦃ x => bytes x.val = reportBytes r ⦄

/-- The origin of a dealer or owner is the digest of its public key. -/
def NamesOrigin : Prop := ∀ b : Slice U8,
  keys.Origin.of b ⦃ o => ∃ d, o = .Dealt d ∧ bytes d.val = digest "seed-engine/origin" (bytes b.val) ⦄

/-- The streams under pair keys. -/
def Streams : Prop := ∀ (k : keys.Keys) (l : Usize) s p, Label s → k.me.val < 256 → l.val < 256 → l.val < k.pairs.val.length → l ≠ k.me → Marked k →
  keys.Keys.stream k l (toStr s) p ⦃ r => Gives r (tape k l.val s (joined p)) 0 ⦄

/-- pair gives the first bytes of such a stream. It panics on a label that starts as those of the engine do. -/
def Pairs : Prop := ∀ (k : keys.Keys) (l : Usize) s p (out : Slice U8), Label s →
  ((text s).take 12 = text "seed-engine/" → keys.Keys.pair k l (toStr s) p out = .fail .assertionFailure) ∧
  ((text s).take 12 ≠ text "seed-engine/" → k.me.val < 256 → l.val < 256 → l.val < k.pairs.val.length → l ≠ k.me → Marked k →
    keys.Keys.pair k l (toStr s) p out ⦃ r => bytes r.val = read (tape k l.val s (joined p)) 0 out.val.length ⦄)

/-- The keys that a dealer gives to holder j. -/
def DealtBy (on : Option family.Family) (t : keys.Terms) (dealer : Array U8 64#usize) (seed : Bytes) (j : ℕ) (k : keys.Keys) : Prop :=
  let salt := digest "seed-engine/dealt-salt" (termBytes t ++ seed)
  let id := dealtName (bytes dealer.val) t salt (Kin.familyOf on)
  let key := read (oracle "seed-engine/dealt-key" seed) 0 32
  FitBy on k ∧ k.terms = t ∧ k.me.val = j ∧ bytes k.«name».val = id ∧
  (∀ l < t.n.val, l ≠ j → (keyList k.pairs)[l]! = short key "seed-engine/dealt-pair" (id ++ le 4 (2 ^ j + 2 ^ l))) ∧
  keyList k.seeds = (nats k.sets.val).map (fun U => short key "seed-engine/dealt-seed" (id ++ le 4 U)) ∧
  keyList k.covers = (nats k.crews.val).map (fun B => short key "seed-engine/dealt-cover" (id ++ le 4 B)) ∧
  k.origin = .Dealt dealer ∧ bytes k.salt.val = salt
def Dealt (t : keys.Terms) (dealer : Array U8 64#usize) (seed : Bytes) (j : ℕ) (k : keys.Keys) : Prop := Fit k ∧ DealtBy none t dealer seed j k
/-- deal returns on all terms, and refuses a seed of zeros. -/
def Deals : Prop := Words64 → ∀ (t : keys.Terms) (dealer seed : Array U8 64#usize), keys.deal t dealer seed ⦃ r => match r with
  | some all => (Valid t ∧ ∃ x ∈ seed.val, x.val ≠ 0) ∧ all.val.length = t.n.val ∧ ∀ j (h : j < all.val.length), Dealt t dealer (bytes seed.val) j all.val[j]
  | none => ¬ (Valid t ∧ ∃ x ∈ seed.val, x.val ≠ 0) ⦄
def DealsOn : Prop := Words64 → ∀ t F (dealer seed : Array U8 64#usize), Kin.Ok F → keys.deal_on t F dealer seed ⦃ r => match r with
  | some all => (Kin.Serves t (some F) ∧ ∃ x ∈ seed.val, x.val ≠ 0) ∧ all.val.length = t.n.val ∧
      ∀ j (h : j < all.val.length), DealtBy (some F) t dealer (bytes seed.val) j all.val[j]
  | none => ¬ (Kin.Serves t (some F) ∧ ∃ x ∈ seed.val, x.val ≠ 0) ⦄

/-- What a dealer sends: the keys with the salt in place of the name, and the digest of this string. -/
def sentForm (k : keys.Keys) : Bytes := ended "seed-engine/dealt-string" (laidOut k (bytes k.salt.val))
/-- k are keys from this dealer, which it sends as these bytes. -/
def SentAs (on : Option family.Family) (dealer : Array U8 64#usize) (b : Bytes) (k : keys.Keys) : Prop :=
  FitBy on k ∧ k.origin = .Dealt dealer ∧ sentForm k = b
/-- A holder forms the name itself. It refuses bytes that are torn or no keys, other terms or another number, and a name that it holds. -/
def TakenBy (on : Option family.Family) (t : keys.Terms) (j : Usize) (dealer : Array U8 64#usize) (held : List (Array U8 64#usize))
    (b : Bytes) : core.result.Result keys.Keys Abort → Prop
  | .Ok k => SentAs on dealer b k ∧ k.terms = t ∧ k.me = j ∧ k.«name» ∉ held
  | .Err e => if ∃ k, SentAs on dealer b k then ∀ k, SentAs on dealer b k →
      if k.terms = t ∧ k.me = j then e = .Used ∧ k.«name» ∈ held else e = .Order
    else e = .Malformed
/-- sent, and take and take_on on all bytes. -/
def Hands : Prop := Words64 →
  (∀ on k, FitBy on k → keys.Keys.sent k ⦃ r => r.map (bytes ·.val.val) = if k.origin = .Run then none else some (sentForm k) ⦄) ∧
  ∀ t j dealer (held : Slice (Array U8 64#usize)) (b : Slice U8), keys.take t j dealer held b ⦃ TakenBy none t j dealer held.val (bytes b.val) ⦄ ∧
    ∀ F, Kin.Ok F → keys.take_on (t, F) j dealer held b ⦃ TakenBy (some F) t j dealer held.val (bytes b.val) ⦄
/-- What sent gives: nothing on keys of a run and on sealed keys. -/
def sentOn (k : keys.Keys) : Option Bytes := if k.origin = .Run ∨ k.«seal».isSome then none else some (sentForm k)
/-- receipt gives the digest of this string, and repeats tells on all bytes whether they are this string, on keys that fit and on sealed keys. -/
def Receipts : Prop := Words64 → ∀ k, (∃ on, FitBy on k) ∨ Either k →
  keys.Keys.receipt k ⦃ r => r.map (bytes ·.val.val) = (sentOn k).map (digest "seed-engine/dealt-report") ⦄ ∧
  ∀ b : Slice U8, keys.Keys.repeats k b ⦃ r => (r = true ↔ sentOn k = some (bytes b.val)) ⦄
/-- sealed tells the kind of keys, and keys that fit are among the keys of either kind. -/
def Kinds : Prop := ∀ k, sealed.Keys.sealed k = .ok k.«seal».isSome ∧ (Fit k → Either k)

end Refine.SeedEngine
