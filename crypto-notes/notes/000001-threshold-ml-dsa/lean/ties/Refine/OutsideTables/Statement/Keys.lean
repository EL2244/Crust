import Refine.OutsideTables.Statement.Draw
import Refine.Frazil.Statement.Keygen
import Rust.OutsideTables.Funs.Key
/-! # Records, shares and key generation

Section 2 of specs/outside-tables.md. The calls of key generation of Frazil are taken as they return, and Refine.Frazil states
them. Named states the three calls that Frazil has for this crate. -/
noncomputable section
namespace Refine.OutsideTables
open Aeneas Aeneas.Std Aeneas.Std.WP Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open outside_tables.key (Record Share Keygen Host)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Mldsa (read)
open Refine.SeedEngine.Large (P)
open Refine.Frazil (GroupOn Read ShareOn Listed Seeded Serves Sized groupBytes deg heldBits)

/-! ## The record -/
structure FitRecord (r : Record) : Prop where
  row : Row r.profile
  group : GroupOn Listed r.group ∧ r.group.profile = r.profile.inner
  kid : bytes r.kid.val = digest "frazil-outside/kid" (bytes r.group.kid.val ++ bytes r.tie.val)
  title : bytes r.«name».val = digest "frazil-outside/record" (profileBytes r.profile ++ bytes r.tie.val ++ groupBytes r.group)
/-- r is the record of this profile, tie and group. -/
def Records (p : Profile) (tie group : Bytes) (r : Record) : Prop := FitRecord r ∧ r.profile = p ∧ bytes r.tie.val = tie ∧ groupBytes r.group = group
/-- This record. Bytes that are a group of another profile, or 4,645 bytes that name no profile of Frazil, are refused as Order. -/
def claimed (p : Profile) (tie b : Bytes) : Except Abort Record :=
  if h : ∃ r, Records p tie b r then .ok h.choose
  else if (∃ g, GroupOn Read g ∧ groupBytes g = b) ∨ b.length = 4645 ∧ ¬ ∃ q, Read q ∧ Frazil.profileBytes q = b.take 5 then .error .Order
  else .error .Malformed
/-- The MAC of helper a toward j on the record. -/
def keyMac (key : Bytes) (r : Record) (a j : ℕ) : Bytes := mac key "frazil-outside/key" (bytes r.«name».val) a j
/-- What a holder takes from the group and the sum of its MACs. -/
def admitted (x : Pairs) (b : Bytes) : Except Abort Record :=
  if b.length ≠ 4677 then .error .Malformed else (claimed x.profile (tie x) (b.take 4645)).bind fun r =>
    if r.group.holders ≠ x.helpers ∨ x.me.val < x.profile.m.val then .error .Order
    else if b.drop 4645 = xorAll ((everyone x.profile).map fun a => keyMac (layerOf x (bytes r.kid.val))[a]! r a x.me.val) then .ok r
    else .error .Test
/-- The sums of count MACs from each of m helpers. -/
def macSums (macs : List Bytes) (m count : ℕ) : Except Abort (List Bytes) :=
  if macs.length ≠ m then .error .Order else if ∃ x ∈ macs, x.length ≠ 32 * count then .error .Malformed
  else .ok ((List.range count).map fun i => xorAll (macs.map fun x => (x.drop (32 * i)).take 32))

/-! ## The share -/
structure FitShare (sh : Share) : Prop where
  record : FitRecord sh.record
  me : sh.me.val < sh.record.profile.m.val
  key : Sized 1280 q sh.s1.val ∧ Sized 128 P sh.gamma.val
  ring : sh.ring.val.length = slots sh.record.profile ∧
    ∀ v ∈ sh.ring.val, Sized (deg sh.record.profile.inner * 2816) (2 ^ heldBits sh.record.profile.inner) v.val
  locks : sh.locks.val.length = slots sh.record.profile ∧ ∀ x ∈ sh.locks.val, Has (4, 1) x (vals x)
def vectorBytes (sh : Share) : Bytes := pack 23 (nats sh.s1.val) ++ pack 49 (nats sh.gamma.val) ++
  (sh.ring.val.zip sh.locks.val).flatMap fun x => pack (heldBits sh.record.profile.inner) (nats x.1.val) ++ valBytes (4, 1) (vals x.2)
def storedShare (sh : Share) : Bytes := groupBytes sh.record.group ++ le 1 sh.me.val ++ bytes sh.record.tie.val ++ bytes sh.own.val ++
  bytes sh.bound.val ++ vectorBytes sh
/-- st, and the digest that a share holds. -/
def storesOf (k : Keys) (x : Pairs) : Bytes := digest "frazil-outside/stores" (storedPairs x ++ stored k)
def boundOf (sh : Share) (k : Keys) (x : Pairs) : Bytes :=
  digest "frazil-outside/keys" (bytes sh.record.«name».val ++ storesOf k x ++ bytes sh.own.val ++ vectorBytes sh)
/-- These are the keys on which the share was made, and its own values are whole. -/
def MadeOn (sh : Share) (k : Keys) (x : Pairs) : Prop := sh.record.profile = x.profile ∧ sh.record.group.holders = x.helpers ∧
  k.me = sh.me ∧ x.me = sh.me ∧ bytes sh.bound.val = boundOf sh k x
/-- The share that a helper forms from its share of Frazil: lane 0 alone, the ring forms, g₀Γ, the lock keys and its own key. -/
structure Formed (aes : Cipher) (base : frazil.key.Share) (k : Keys) (x : Pairs) (fresh : Bytes) (r : Record) (sh : Share) : Prop where
  fit : FitShare sh ∧ sh.record = r ∧ sh.me = k.me ∧ bytes sh.bound.val = boundOf sh k x
  kept : base.lanes.val[0]? = some sh.s1 ∧ sh.ring = base.ring ∧ sh.gamma = base.gamma
  locks : ∀ s, ∀ y ∈ sh.locks.val[s]?, Has (4, 1) y (lockAt (ofLocks aes k (bytes r.kid.val)) s)
  own : bytes sh.own.val = read (oracle "frazil-outside/own" (fresh ++ bytes r.kid.val ++ le 1 k.me.val ++ vectorBytes sh)) 0 32
/-- What stands for kid in key generation. -/
def standIn (p : Profile) (t : Terms) (tie : Bytes) : Bytes := digest "frazil-outside/stand-in" (profileBytes p ++ termBytes t ++ tie)

/-! ## Claims -/
variable [X : Ext]
abbrev Messages := Slice (alloc.vec.Vec U8)
abbrev Outcome (α : Type) := core.result.Result α Abort
/-- **Records.** claim, admit and tell return on all bytes. Profile, tie and group fix a record. -/
def Recorded : Prop := Words64 →
  (∀ p (t : Digest) (b : Slice U8), Record.claim p t b ⦃ r => Matches (· = ·) r (claimed p (bytes t.val) (bytes b.val)) ⦄) ∧
  (∀ p t b r r', Records p t b r → Records p t b r' → r = r') ∧
  (∀ x (b : Slice U8), FitPairs x → Record.admit x b ⦃ r => Matches (· = ·) r (admitted x (bytes b.val)) ⦄) ∧
  ∀ r, Record.impl.group r = .ok r.group ∧ Record.impl.kid r = .ok r.kid ∧ Record.impl.name r = .ok r.«name» ∧
    (FitRecord r → ∀ m : Messages, Record.tell r m ⦃ y => Matches (fun a b => owned a.val = b) y
      ((macSums (owned m.val) r.profile.m.val r.profile.n.val).map (·.map (groupBytes r.group ++ ·))) ⦄)

/-- **Shares,** on keys on all sets. decode returns on all bytes. -/
def Shared : Prop := Words64 →
  (∀ sh, Share.impl.record sh = .ok sh.record ∧ (FitShare sh → Share.encode sh ⦃ r => bytes r.val.val = storedShare sh ⦄ ∧
    Share.stored_bytes sh.record.profile ⦃ r => r.val = (storedShare sh).length ⦄ ∧ ∀ k x, Fit k → FitPairs x →
      Share.fits sh k x ⦃ r => (r = true ↔ MadeOn sh k x) ⦄ ∧
      Share.macs sh k x ⦃ r => Matches (fun a b => bytes a.val = b) r (if MadeOn sh k x then let p := x.profile
        .ok ((List.range' p.m.val p.n.val).flatMap fun j => keyMac (layerOf x (bytes sh.record.kid.val))[j]! sh.record sh.me.val j)
        else .error .Order) ⦄)) ∧
  (∀ sh sh', FitShare sh → FitShare sh' → sh.record.profile = sh'.record.profile → storedShare sh = storedShare sh' → sh = sh') ∧
  ∀ p (b : Slice U8), let b' := bytes b.val; Share.decode p b ⦃ r => match r with
    | .Ok sh => FitShare sh ∧ sh.record.profile = p ∧ storedShare sh = b'
    | .Err e => (¬ ∃ sh, FitShare sh ∧ sh.record.profile = p ∧ storedShare sh = b') ∧ e = if ¬ Row p ∨
        b'.length = 9270 + slots p * (deg p.inner * 352 * heldBits p.inner + 57) ∧
          claimed p ((b'.drop 4646).take 64) (b'.take 4645) = .error .Order then .Order else .Malformed ⦄

omit X in
/-- **The calls of Frazil under a given name.** A holder starts as new does after its test of the list, but with the salt for this name, and the coordinator asks once
under this name. The salt names another set-up if the fresh bytes are all zero. -/
def Named : Prop := Words64 → ∀ [frazil.Ext],
  (∀ sh, frazil.key.Share.points sh ⦃ a b c => a.val = sh.lanes.val ∧ b.val = sh.ring.val ∧ c.val = sh.gamma.val ⦄) ∧
  (∀ p k (kid fresh : Digest) x, frazil.keygen.Keygen.started p k fresh = .ok x → frazil.keygen.Keygen.named p k kid fresh ⦃ r =>
    match x with
    | .Err e => r = .Err e
    | .Ok (K, _) => ∃ s out, r = .Ok ({ K with waiting := K.waiting.map fun w => (s, w.2) }, out) ∧ s.kid = kid ∧
        (s.setup = k.«name» ↔ bytes fresh.val ≠ List.replicate 64 0) ∧ s.print = none ∧ out.val = s.bytes.val ∧
        bytes s.bytes.val = digest "seed-engine/salt" (bytes fresh.val ++ bytes kid.val ++ bytes k.«name».val ++ le 1 k.me.val) ⦄) ∧
  ∀ (H : frazil.keygen.Host) (kid : Digest) (m : Messages), Listed H.profile → Serves H.terms H.profile →
    let Refuses e := frazil.keygen.Host.named H kid m ⦃ r H' => r = .Err e ∧ H' = { H with plan := none } ⦄
    (H.plan = none ∨ m.val.length ≠ H.terms.n.val → Refuses .Order) ∧
    ∀ plan, H.plan = some plan → m.val.length = H.terms.n.val → ((∃ x ∈ m.val, x.val.length ≠ 64) → Refuses .Malformed) ∧
      ∀ (r : seed_engine.name.Request) (id : Digest) v, r.kid = kid → r.setup = H.setup → r.preparers.val = Frazil.everyone H.profile →
        r.outsiders.val = 0 → r.body.val = [] → r.salts.val.map (·.val) = m.val.map (·.val) → bytes id.val = rid r [] →
        seed_engine.relay.Relay.new plan id = .ok v → frazil.keygen.Host.named H kid m ⦃ y H' =>
          (∃ out, y = .Ok out ∧ owned out.val = List.replicate H.terms.n.val (requestBytes r)) ∧ H' = { H with plan := none, relay := some v } ⦄

/-- **A helper's key generation** runs that of Frazil under the stand-in, keeps st from its salt on, and forms its share at the pass. -/
def Generates : Prop := ∀ aes, Standard X aes → ∀ k x, Fit k → FitPairs x →
  (∀ fresh, if k.terms.holders ≠ x.helpers ∨ k.me ≠ x.me then Keygen.new k x fresh = .ok (.Err .Order) else
    ∀ (kid : Digest) y, bytes kid.val = standIn x.profile k.terms (tie x) →
      frazil.keygen.Keygen.named x.profile.inner k kid fresh = .ok y → Keygen.new k x fresh ⦃ r => match y with
        | .Err e => r = .Err e
        | .Ok (K, out) => ∃ st, r = .Ok (⟨K, st⟩, out) ∧ bytes st.val.val = storesOf k x ⦄) ∧
  ∀ (K : Keygen) (b : Slice U8), Keygen.waits_for_verdict K = frazil.keygen.Keygen.waits_for_verdict K.inner ∧
    Keygen.step K k b = (fun y => (y.1, { K with inner := y.2 })) <$> frazil.keygen.Keygen.step K.inner k b ∧
    ∀ fresh : Array U8 32#usize, if bytes K.stored.val.val ≠ storesOf k x then Keygen.finish K k x b fresh = .ok (.Err .Order) else
      ∀ y, frazil.keygen.Keygen.finish K.inner k b fresh = .ok y → match y with
        | .Err e => Keygen.finish K k x b fresh = .ok (.Err e)
        | .Ok base => ShareOn Listed base → Serves k.terms base.group.profile → Keygen.finish K k x b fresh ⦃ r =>
            Matches (fun sh g => Formed aes base k x (bytes fresh.val) g sh) r (claimed x.profile (tie x) (groupBytes base.group)) ⦄

/-- **The coordinator of key generation** refuses a profile that is no row and terms that do not serve it. It asks under the stand-in in its
first round, and names the record of the group that it saw. -/
def Hosts : Prop := Words64 →
  (∀ p t (setup tie : Digest), if Row p ∧ Serves t p.inner then
      ∀ y, frazil.keygen.Host.new p.inner t setup = .ok y → Host.new p t setup tie ⦃ r => match y with
        | .Err e => r = .Err e
        | .Ok H => ∃ kid, r = .Ok ⟨H, p, tie, some kid⟩ ∧ bytes kid.val = standIn p t (bytes tie.val) ⦄
    else Host.new p t setup tie = .ok (.Err .Order)) ∧
  ∀ H : Host, (∀ m, Host.round H m = (fun y => (y.1, { H with inner := y.2, kid := none })) <$> match H.kid with
      | some kid => frazil.keygen.Host.named H.inner kid m
      | none => frazil.keygen.Host.round H.inner m) ∧
    ∀ y, frazil.keygen.Host.group H.inner = .ok y → match y with
      | none => Host.record H = .ok (.Err .Test)
      | some g => GroupOn Listed g → Host.record H ⦃ r => Matches (· = ·) r (claimed H.profile (bytes H.tie.val) (groupBytes g)) ⦄

end Refine.OutsideTables

