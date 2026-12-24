import Refine.SeedEngine.Statement.Keys
/-! # Salts, requests and the name of a batch

Algorithm 1 of specs/seed-engine.md, steps 1 to 4. The specification reads the fields of a request as numbers and bytes. -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open Common (Bytes)

/-- The targets of a request are its preparers and its outsiders. -/
def targets (r : name.Request) : Finset ℕ := members r.preparers.val ∪ members r.outsiders.val
/-- The bytes of a request. -/
def requestBytes (r : name.Request) : Bytes :=
  bytes r.kid.val ++ bytes r.setup.val ++ le 4 r.preparers.val ++ le 4 r.outsiders.val ++ le 4 r.body.val.length ++
    bytes r.body.val ++ (r.salts.val.map fun s => bytes s.val).flatten
/-- The length of the body fits its four bytes, and each target has one salt. -/
def Formed (r : name.Request) : Prop := r.body.val.length < 2 ^ 32 ∧ r.salts.val.length = (targets r).card
/-- What the name of a batch hashes. -/
def nameInput (r : name.Request) (held : Bytes) : Bytes := le 4 (requestBytes r).length ++ requestBytes r ++ held
/-- The name of a batch. -/
def rid (r : name.Request) (held : Bytes) : Bytes := digest "seed-engine/name" (nameInput r held)

/-- The request names the key and the set-up of the salt and of the keys. Its sets are disjoint sets of holders with this holder
among them and 2f + 1 or more preparers, and it lists one salt for each target. -/
def Fits (r : name.Request) (k : keys.Keys) (s : name.Salt) : Prop :=
  r.kid = s.kid ∧ r.setup = s.setup ∧ r.setup = k.«name» ∧ Disjoint (members r.preparers.val) (members r.outsiders.val) ∧
  (∀ j ∈ targets r, j < k.terms.n.val) ∧ k.me.val ∈ targets r ∧ 2 * k.terms.f.val + 1 ≤ (members r.preparers.val).card ∧
  r.salts.val.length = (targets r).card
/-- The place of holder j in the rising list of targets. -/
def place (r : name.Request) (j : ℕ) : ℕ := ((targets r).filter (· < j)).card
/-- The request fits, and the salt stands at the place of this holder. -/
def Admits (r : name.Request) (k : keys.Keys) (s : name.Salt) : Prop :=
  Fits r k s ∧ r.salts.val[place r k.me.val]? = some s.bytes
/-- The print of the keys that drew a sealed salt. -/
def saltPrint (s : name.Salt) : Option Bytes := s.print.map (bytes ·.val.val)
/-- A pass if p holds, and else the refusal Order. -/
def orOrder (p : Prop) : core.result.Result Unit Abort := if p then .Ok () else .Err .Order

/-- A salt holds its key, the set-up of the keys and the bytes that are sent, a digest of the fresh bytes, both names and the number
of the holder. On fresh bytes that are all zero it holds another set-up, so no request fits. -/
def Salts : Prop :=
  (∀ (k : keys.Keys) (kid fresh : Array U8 64#usize), name.Salt.draw k kid fresh ⦃ s => s.kid = kid ∧
    (if ∃ x ∈ fresh.val, x.val ≠ 0 then s.setup = k.«name» else s.setup ≠ k.«name» ∧ ∀ r, ¬ Fits r k s) ∧
    bytes s.bytes.val = digest "seed-engine/salt" (bytes fresh.val ++ bytes kid.val ++ bytes k.«name».val ++ le 1 k.me.val) ∧ s.print = none ⦄) ∧
  ∀ s : name.Salt, name.Salt.impl.bytes s ⦃ r => r = s.bytes ⦄

/-- The names of a key from the last digest of the batch that made it, of an item in runs, and of a run. -/
def Names : Prop :=
  (∀ last : Array U8 64#usize, name.key_name last ⦃ r => bytes r.val = digest "seed-engine/keyname" (bytes last.val) ⦄) ∧
  (∀ (g : Array U8 64#usize) (x : U16), name.item g x ⦃ r => bytes r.val = digest "seed-engine/item" (bytes g.val ++ le 2 x.val) ⦄) ∧
  ∀ request : Slice U8, name.run request ⦃ r => bytes r.val = digest "seed-engine/run" (bytes request.val) ⦄

/-- encode and name, for a body and a list of salts under 2^32 items. decode returns on all bytes. It gives the one formed request
that has these bytes, and refuses if there is none. So on formed requests decode undoes encode, and the input of the name fixes the request and held. -/
def Requests : Prop := Words64 →
  (∀ (r : name.Request) (held : Slice U8), r.body.val.length < 2 ^ 32 → r.salts.val.length < 2 ^ 32 →
    name.Request.encode r ⦃ x => bytes x.val = requestBytes r ⦄ ∧
    name.Request.name r held ⦃ x => bytes x.val = rid r (bytes held.val) ⦄) ∧
  (∀ b : Slice U8, name.Request.decode b ⦃ x => match x with
    | .Ok r => Formed r ∧ requestBytes r = bytes b.val
    | .Err e => e = .Malformed ∧ ¬ ∃ r, Formed r ∧ requestBytes r = bytes b.val ⦄) ∧
  (∀ (r : name.Request) (b : Slice U8), Formed r → bytes b.val = requestBytes r → name.Request.decode b ⦃ x => x = .Ok r ⦄) ∧
  ∀ r r' held held', Formed r → Formed r' → nameInput r held = nameInput r' held' → r = r' ∧ held = held'

/-- The tests of step 3 return on all requests and salts. -/
def Admission : Prop := ∀ (r : name.Request) (k : keys.Keys) (s : name.Salt), Either k →
  name.Request.fits r k s ⦃ x => x = orOrder (Fits r k s) ⦄ ∧ name.Request.admits r k s ⦃ x => x = orOrder (Admits r k s) ⦄

end Refine.SeedEngine
