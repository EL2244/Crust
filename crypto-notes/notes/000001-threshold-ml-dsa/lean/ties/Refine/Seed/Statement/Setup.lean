import Refine.Seed.Statement.Session
import Refine.Seed.Statement.Parse
import Refine.Seed.Statement.Listed

/-!
# The setup, a party's identity, and the bytes of a table

A session starts from Setup::new, which takes the caller's name, a plan and each party's listed keys, and from
Identity::new, which makes a party's keys. The claims say what both calls give on any input, that the name of the
session hashes bytes that name the plan and all keys, that the results meet the premise Ready of the claims on a
member, that an identity is tested at its place, that Identity::sign refuses the context of posts, and that the bytes of the table of a member that follows the
machine read back under its root.
-/

noncomputable section
namespace Refine.Seed.Setup

open Aeneas Aeneas.Std Aeneas.Std.WP varve Classical
open Refine.Seed.Session (Wide wide octets)

/-! ## Outside calls -/

/-- The functions of the session, and those that a setup and an identity call besides. -/
structure Calls extends toSession : Session.Calls where
  sid : Key → List ℕ → Dig
  own : Wide → Key
  kemSeed : Wide → Wide
  lastingPair : Key → Option (ext.SigningKey × List ℕ)
  lastingKey : List ℕ → Option mldsa.verify.PublicKey

/-- The code's calls return, with the values of H. -/
def CallsAre [varve.Ext] (H : Calls) : Prop := Session.CallsAre H.toSession ∧
  (∀ c b, hash.sid c b ⦃ d => dig d = H.sid (key c) (Rust.nats b.val) ⦄) ∧
  (∀ s, hash.own s ⦃ k => key k = H.own (wide s) ⦄) ∧
  (∀ s, hash.kem_seed s ⦃ k => wide k = H.kemSeed (wide s) ⦄) ∧
  (∀ s, ext.lasting_pair s ⦃ r => r.map (fun y => (y.1, Rust.nats y.2.val)) = H.lastingPair (key s) ⦄) ∧
  ∀ k, ext.lasting_key k ⦃ r => r = H.lastingKey (Rust.nats k.val) ⦄

/-- The laws of the session. A key that passes ML-KEM's input check has 1,568 bytes. A public key of ML-DSA-65 that
expands has 1,952 bytes, and keys that expand or are generated are well formed. -/
def Laws (H : Calls) : Prop := Session.Laws H.toSession ∧ (∀ k, H.kemValid k → k.length = 1568) ∧
  (∀ b, ∀ k ∈ H.lastingKey b, b.length = 1952 ∧ Log.PublicOk k) ∧ ∀ s, ∀ y ∈ H.lastingPair s, Log.SigningOk y.1

/-! ## Specifications -/

/-- A party's listed keys: ML-DSA-65, then ML-KEM-1024. -/
def listed (l : setup.Listing) : List ℕ × List ℕ := (octets l.verifying, octets l.encapsulation)
/-- The low four bytes of a number, low byte first. -/
def four (x : ℕ) : List ℕ := [x % 256, x / 2 ^ 8 % 256, x / 2 ^ 16 % 256, x / 2 ^ 24 % 256]
/-- The bytes of a plan and of all listed keys. -/
def described (pl : setup.Plan) (ls : List (List ℕ × List ℕ)) : List ℕ :=
  [pl.views.val, pl.spare.val, pl.first.val, pl.every.val, pl.count.val].flatMap four ++ [if pl.timely then 1 else 0] ++
    ls.flatMap fun l => l.1 ++ l.2

variable (H : Calls)
/-- From 4 to 128 parties, a plan in range, and keys that pass their checks. -/
def Admitted (pl : setup.Plan) (ls : List (List ℕ × List ℕ)) : Prop :=
  4 ≤ ls.length ∧ ls.length ≤ 128 ∧ PlanOk pl ∧ ∀ l ∈ ls, H.kemValid l.2 ∧ (H.lastingKey l.1).isSome
/-- The setup of these inputs, field by field. Party j holds the j-th listed keys. -/
def Made (caller : Key) (pl : setup.Plan) (ls : List (List ℕ × List ℕ)) (st : setup.Setup) : Prop :=
  dig st.sid = H.sid caller (described pl ls) ∧ st.n.val = ls.length ∧ st.f.val = (ls.length - 1) / 3 ∧
  st.t.val = ls.length - (ls.length - 1) / 3 ∧ st.plan = pl ∧ Rust.nats st.keys.parties.val = List.range' 1 ls.length ∧
  st.keys.keys.val.map some = ls.map (H.lastingKey ·.1) ∧ st.encapsulation.val.map octets = ls.map (·.2)
/-- The identity and the listing of a seed and a secret, where y is the pair of ML-DSA-65 that the seed gives. -/
def Owns (secret : Array U8 64#usize) (y : ext.SigningKey × List ℕ) (x : setup.Identity × setup.Listing) : Prop :=
  x.1.signing = y.1 ∧ x.1.secret = secret ∧ key x.1.own = H.own (wide secret) ∧
  listed x.2 = (y.2, H.kemKey (H.kemSeed (wide secret)))
/-- The six bytes with which the contexts of these protocols begin. -/
def reserved : List ℕ := "varve-".toList.map Char.toNat
variable {H}

/-- The bytes of a table: its head, the capsules, and the packed rows in turn. -/
def tableBytes (t : table.Table) : List ℕ :=
  headBytes t.head ++ octets t.capsules ++ t.rows.val.flatMap fun rw => pack12 (Rust.nats rw.values.val)
/-- The root over the head and the rows. -/
def rootOf (D : Digests) (t : table.Table) : Dig :=
  D.root (headBytes t.head) ((nodesOf D.node (t.rows.val.map (leafOf D (dig t.head.run)))).getD 1 0)
/-- The table is whole: a head of this session, its capsules with the digest that the head names, rows 1, 2 and so on,
and the tree over them. -/
def TableOk (D : Digests) (st : setup.Setup) (t : table.Table) : Prop :=
  HeadOk st t.head ∧ t.head.sid = st.sid ∧ t.capsules.length = 1568 * t.head.missing.length * t.head.helpers.length ∧
  D.capsules (octets t.capsules) = dig t.head.capsules ∧ t.rows.val.map (·.u.val) = List.range' 1 (rowsOf st.plan) ∧
  (∀ rw ∈ t.rows.val, RowOk st t.head rw) ∧
  t.tree.val.map dig = nodesOf D.node (t.rows.val.map (leafOf D (dig t.head.run)))

/-! ## The claims -/

/-- Setup::new, on any input: a setup exactly if the inputs are admitted, and then the setup of these inputs. -/
def Setups [varve.Ext] : Prop := ∀ H caller pl (ls : Slice setup.Listing), CallsAre H → Laws H →
  setup.Setup.new caller pl ls ⦃ r => (r.isSome ↔ Admitted H pl (ls.val.map listed)) ∧
    ∀ st ∈ r, Made H (key caller) pl (ls.val.map listed) st ⦄

/-- Such a setup is in range, and its ring holds well-formed keys. -/
def InRange : Prop := ∀ H caller pl ls st, Laws H → Admitted H pl ls → Made H caller pl ls st →
  SetupOk st ∧ Log.KeysOk st.keys

/-- The bytes under the name of a session name the plan and all keys. -/
def Binds : Prop := ∀ H pl pl' ls ls', Laws H → Admitted H pl ls → Admitted H pl' ls' →
  described pl ls = described pl' ls' → pl = pl' ∧ ls = ls'

/-- Identity::new gives an identity exactly if the seed gives a pair. The listed key of ML-KEM is that of the seed with
which a voter opens capsules. Identity::sign refuses the contexts that begin with the reserved bytes, among them that of
posts, and is ML-DSA's Sign on the others. -/
def Identities [varve.Ext] : Prop := ∀ H, CallsAre H →
  (∀ seed secret, setup.Identity.new seed secret ⦃ r => (r.isSome ↔ (H.lastingPair (key seed)).isSome) ∧
    ∀ x ∈ r, ∀ y ∈ H.lastingPair (key seed), Owns H secret y x ⦄) ∧
  (∀ id, setup.Identity.kem_seed id ⦃ z => wide z.val = H.kemSeed (wide id.secret) ⦄ ∧
    setup.Identity.signing_key id ⦃ k => k = id.signing ⦄) ∧
  (∀ id c m rnd, Log.SigningOk id.signing → setup.Identity.sign id c m rnd ⦃ s => s.map octets =
    if reserved <+: Rust.nats c.val then none else H.sign id.signing (Rust.nats c.val) (Rust.nats m.val) (key rnd) ⦄) ∧
  reserved <+: Log.context

/-- With words of 64 bits, a setup and an identity that these calls made meet the premise of the claims on a member, for
each party and each seed of a process. -/
def Readies : Prop := ∀ H caller pl ls st s secret y x me seed, 2 ^ 63 ≤ Usize.max → Laws H → Admitted H pl ls →
  Made H caller pl ls st → y ∈ H.lastingPair s → Owns H secret y x → 1 ≤ me → me ≤ ls.length →
  Session.Ready H.toSession st ⟨me, key x.1.own, seed⟩ x.1

/-- How many of the first n entries of the statement in a signed post y hold the verdict v. -/
def said (y : List ℕ) (n v : ℕ) : ℕ :=
  (List.range n).countP fun m => 6 + 49 * m < 4 + Log.lengthAt y 0 ∧ y.getD (6 + 49 * m) 0 = v
/-- The guard on a statement. In turn: the count that it reads; it gives what step gives, or an abort after which the
member takes no more rounds and holds no secret but the coins of signatures and, after TooFew alone, its carry; a
statement with no complaint passes; and a statement with a complaint passes only with T goods. That the guard returns,
or lets the statement pass, when it holds a complaint is not claimed. -/
def Guards [varve.Ext] : Prop :=
  (∀ (y : Slice U8) (n : Usize) v, n.val ≤ 128 → 4 + Log.lengthAt (Rust.nats y.val) 0 ≤ y.length →
    count.says y n v ⦃ c => c.val = said (Rust.nats y.val) n.val v.val ⦄) ∧
  ∀ (r : session.Member) (st : setup.Setup) id b,
  (∀ o r', session.Member.guarded r st id b = .ok (o, r') → session.Member.step r st id b = .ok (o, r') ∨
    ∃ y r₀ e, session.Member.step r st id b = .ok (.Ok y, r₀) ∧ o = .Err e ∧ r'.last = some .Show ∧ r'.signer = none ∧
      r'.dealt = none ∧ r'.held.val = [] ∧ r'.shares.val = [] ∧ Session.sourceOf r'.seed = 0 ∧
      Session.sourceOf r'.bound = 0 ∧ r'.carry = if e = .TooFew then r₀.carry else none) ∧
  (∀ y r', session.Member.step r st id b = .ok (.Ok y, r') → count.says y.deref st.n 2#u8 = .ok 0#usize →
    session.Member.guarded r st id b = .ok (.Ok y, r')) ∧
  ∀ y r', session.Member.guarded r st id b = .ok (.Ok y, r') → count.says y.deref st.n 2#u8 = .ok 0#usize ∨
    ∃ g, count.says y.deref st.n 1#u8 = .ok g ∧ st.t.val ≤ g.val

/-- Setup::lists tests that both keys of an identity stand at a place, Member::at is Member::new after this test, and a round is its inner call step after it, with the guard in the round of statements. Witnesses and controls play new and step. An identity that
Identity::new made passes at the place of its listing, if the key that the listing expands to holds the hash tr of the signing key. -/
def Places [varve.Ext] : Prop := ∀ H, CallsAre H →
  let here (st : setup.Setup) (id : setup.Identity) := Listed st.keys st.encapsulation.val id (H.kemKey (H.kemSeed (wide id.secret)))
  (∀ st id (j : U16) fresh, Log.KeysOk st.keys → setup.Setup.lists st id j ⦃ r => r = true ↔ here st id j.val ⦄ ∧
    session.Member.at st id j fresh = if here st id j.val then some <$> session.Member.new st id j fresh else .ok none) ∧
  (∀ r st id b, Log.KeysOk st.keys → session.Member.round r st id b =
    if here st id r.me.val then (if r.last = some .Deal then session.Member.guarded r st id b else session.Member.step r st id b)
    else .ok (.Err .Order, r)) ∧
  ∀ caller pl ls st secret y x j, Made H caller pl ls st → Owns H secret y x → 1 ≤ j → ls[j - 1]? = some (listed x.2) →
    (∃ k ∈ H.lastingKey y.2, k.tr = y.1.1.parts.tr) → here st x.1 j

/-- On a whole table, Table::to_bytes gives its bytes if they fit in memory, Table::root gives its root, and the bytes read
back under that root. -/
def TableBytes [varve.Ext] : Prop := ∀ D st t, DigestsAre D → SetupOk st → TableOk D st t →
  ((tableBytes t).length ≤ Usize.max → table.Table.to_bytes t ⦃ b => octets b = tableBytes t ⦄) ∧
  table.Table.root t ⦃ d => dig d = rootOf D t ⦄ ∧
  ∀ b : List U8, Rust.nats b = tableBytes t → tableOf D st (rootOf D t) b =
    some (headView t.head, octets t.capsules, t.rows.val.map fun rw => Rust.nats rw.values.val)

/-- The table that a member holds while it follows the machine, and that finish gives up, is whole, and its root is the one that the member shows. -/
def TableOfRun [varve.Ext] : Prop := ∀ H st π m t x, Session.CallsAre H → SetupOk st → Session.Reached H st π m →
  m.table = some t → Session.TableIs H t x → TableOk H.toDigests st x ∧ rootOf H.toDigests x = (Session.planOf H st π m).root t

/-- All claims on the setup. -/
def Claim : Prop := (∀ [varve.Ext], Setups ∧ Identities ∧ TableBytes ∧ TableOfRun ∧ Places ∧ Guards) ∧ InRange ∧ Binds ∧ Readies

end Refine.Seed.Setup
