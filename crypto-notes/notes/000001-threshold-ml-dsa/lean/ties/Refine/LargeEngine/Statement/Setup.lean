import Refine.LargeEngine.Statement.Keys
import Rust.LargeEngineKeys.Funs.Setup
import Rust.LargeEngineKeys.Funs.Groups
/-! # The set-ups of pair keys and of keys of three

Pair keys stand in section 1 of specs/large-engine.md and keys of three in section 6. ML-KEM-1024 is any triple of functions on bytes. In Rust
a refusal ends the run of a holder, since each call consumes its state. The claims here do not say this. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.points (Terms)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read)

/-- The three outside calls return these values. -/
structure Encapsulates (κ : Kem) [Ext] : Prop where
  sized : κ.Sized
  key : ∀ d, ext.public_key d ⦃ r => bytes r.val = κ.key (bytes d.val) ⦄
  encaps : ∀ k c, ext.encapsulate k c ⦃ r => (r.map fun x => (bytes x.1.val, bytes x.2.val.val)) = κ.encaps (bytes k.val) (bytes c.val) ⦄
  decaps : ∀ d c, ext.decapsulate d c ⦃ r => (r.map fun e => bytes e.val.val) = κ.decaps (bytes d.val) (bytes c.val) ⦄

/-- The keys of a holder, as a run builds them. -/
structure Ring3 where
  terms : Terms
  me : ℕ
  (sid holders : Bytes)
  pair : ℕ → Bytes
  groups : List Bytes
structure Stores (k : Keys) (x : Ring3) : Prop where
  fit : Fit k ∧ Whole k.terms
  names : k.terms = x.terms ∧ k.me.val = x.me ∧ bytes k.«name».val = x.sid ∧ bytes k.holders.val = x.holders
  keys : keyList k.pairs = (List.range x.terms.n.val).map x.pair ∧ keyList k.groups = x.groups
def Ring3.n (x : Ring3) : ℕ := x.terms.n.val
def Ring3.rest (x : Ring3) : List ℕ := others x.n x.me
def two (a b : ℕ) : Bytes := le 1 a ++ le 1 b

/-! ## Pair keys -/
/-- The state after round messages. After round 2 held l is the secret sent to l, and after round 3 the MAC that l owes. -/
structure Pairing extends Ring3 where
  round : ℕ
  kems : List Bytes
  (own fresh salt : Bytes)
  held : ℕ → Bytes
def holdersDigest (kems : List Bytes) : Option Bytes :=
  if ∀ k ∈ kems, k.length = 1568 then some (digest "large-engine/holders" kems.flatten) else none
/-- Step 1, on the lasting seed d and the fresh bytes s. -/
def pairStart (κ : Kem) (t : Terms) (j : ℕ) (kems : List Bytes) (d s : Bytes) : Except Abort (Pairing × Bytes) :=
  let salt := digest "large-engine/setup-salt" (s ++ d)
  if Valid t ∧ Whole t ∧ j < t.n.val ∧ kems.length = t.n.val ∧ kems[j]! = κ.key d ∧ ¬ Unfilled s ∧ kems.Nodup ∧ ∀ k ∈ kems, k.length = 1568 then
    .ok (⟨⟨t, j, zeros 64, digest "large-engine/holders" kems.flatten, fun _ => zeros 32, []⟩, 1, kems, d, s, salt, fun _ => zeros 32⟩, salt)
  else .error .Order
namespace Pairing
variable (κ : Kem) (x : Pairing)
/-- Step 2. -/
def encapsulate (salts : Bytes) : Except Abort (Pairing × Bytes) :=
  let sid := digest "large-engine/setup-name" (termBytes x.terms ++ x.kems.flatten ++ salts)
  let out l := κ.encaps x.kems[l]! (read (oracle "large-engine/setup-coins" (x.own ++ x.fresh ++ sid ++ two x.me l)) 0 32)
  if salts.length ≠ 64 * x.n then .error .Malformed
  else if (salts.drop (64 * x.me)).take 64 ≠ x.salt ∨ ∃ l ∈ x.rest, out l = none then .error .Order
  else .ok ({ x with sid, fresh := zeros 64, held := fun l => if l = x.me then x.held l else ((out l).getD default).2 },
    x.rest.flatMap fun l => ((out l).getD default).1)
/-- Step 3. -/
def confirm (ciphertexts : Bytes) : Except Abort (Pairing × Bytes) :=
  let theirs l := κ.decaps x.own (part x.me (fun _ => 1568) ciphertexts l)
  let secrets l := if x.me < l then x.held l ++ (theirs l).getD [] else (theirs l).getD [] ++ x.held l
  let pair l := if l = x.me then x.pair l else read (oracle "large-engine/setup-pair" (x.sid ++ two (min x.me l) (max x.me l) ++ secrets l)) 0 32
  let echo a b := short (pair (a + b - x.me)) "large-engine/setup-echo" (x.sid ++ two a b)
  if ciphertexts.length ≠ 1568 * (x.n - 1) ∨ ∃ l ∈ x.rest, theirs l = none then .error .Malformed
  else .ok ({ x with pair, own := zeros 64, held := fun l => if l = x.me then x.held l else echo l x.me }, x.rest.flatMap (echo x.me))
def step (reply : Bytes) : Except Abort (Pairing × Bytes) :=
  (if x.round = 1 then x.encapsulate κ reply else if x.round = 2 then x.confirm κ reply else .error .Order).map
    fun y : Pairing × Bytes => ({ y.1 with round := y.1.round + 1 }, y.2)
def finish (macs : Bytes) : Except Abort Ring3 :=
  if x.round ≠ 3 then .error .Order else if macs.length ≠ 32 * (x.n - 1) then .error .Malformed
  else if macs = x.rest.flatMap x.held then .ok x.toRing3 else .error .Test
end Pairing
/-- The replies in a round with parts of len bytes. In round 1 all get all, and later each gets the parts toward it. -/
def pairRelayed (t : Terms) (round : ℕ) (m : List Bytes) : Except Abort (List Bytes) :=
  let (n, len) := (t.n.val, if round = 2 then 1568 else 32)
  if ¬ (Valid t ∧ Whole t ∧ m.length = n ∧ 1 ≤ round ∧ round ≤ 3) then .error .Order
  else if round = 1 then if ∀ x ∈ m, x.length = 64 then .ok (List.replicate n m.flatten) else .error .Malformed
  else if ∀ x ∈ m, x.length = len * (n - 1) then
    .ok ((List.range n).map fun v => (others n v).flatMap fun j => part j (fun _ => len) m[j]! v)
  else .error .Malformed
structure IsPairing (s : setup.Setup) (x : Pairing) : Prop where
  keys : Stores s.keys x.toRing3
  round : s.round.val = x.round
  kems : bytes s.kems.val = x.kems.flatten ∧ x.kems.length = x.n ∧ ∀ k ∈ x.kems, k.length = 1568
  secrets : bytes s.own.val.val = x.own ∧ bytes s.fresh.val.val = x.fresh ∧ bytes s.salt.val = x.salt
  held : keyList s.held.val = (List.range x.n).map x.held

/-- **The run of pair keys.** Holders and the relay refuse a part, and holders fresh bytes that are all zero. step and finish return on all bytes, and relay on all rounds and messages. -/
def Paired : Prop := Words64 → ∀ [Ext] (κ : Kem), Encapsulates κ →
  let Sends (a : setup.Setup × alloc.vec.Vec U8) (b : Pairing × Bytes) := IsPairing a.1 b.1 ∧ bytes a.2.val = b.2
  (∀ d, setup.kem_key d ⦃ r => bytes r.val = κ.key (bytes d.val) ⦄) ∧
  (∀ kems : Slice (alloc.vec.Vec U8), kems.val.length < 2 ^ 32 →
    setup.holders kems ⦃ r => r.map (bytes ·.val) = holdersDigest (owned kems.val) ⦄) ∧
  (∀ (t : Terms) (j : Usize) (kems : Slice (alloc.vec.Vec U8)) (d s : Digest), t.base.val < 2 ^ 63 → (∀ k ∈ kems.val, k.val.length < 2 ^ 32) →
    setup.Setup.new t j kems d s ⦃ r => Matches Sends r (pairStart κ t j.val (owned kems.val) (bytes d.val) (bytes s.val)) ⦄) ∧
  (∀ s x (b : Slice U8), IsPairing s x → setup.Setup.step s b ⦃ r => Matches Sends r (x.step κ (bytes b.val)) ⦄ ∧
    setup.Setup.finish s b ⦃ r => Matches Stores r (x.finish (bytes b.val)) ⦄) ∧
  ∀ (t : Terms) (round : Usize) (m : Slice (alloc.vec.Vec U8)), t.base.val < 2 ^ 63 →
    setup.relay t round m ⦃ r => Matches (fun a b => owned a.val = b) r (pairRelayed t round.val (owned m.val)) ⦄

/-! ## Keys of three -/
/-- The maker, the next member and the third. -/
def role (G : List ℕ) (i : ℕ) : ℕ := G[(G.sum % 3 + i) % 3]!
/-- The groups of j, by their places in its list, for which a is the maker and b the third. -/
def carriedBy (n j a b : ℕ) : List ℕ := ((groupsOf n j).zipIdx.filter fun G => role G.1 0 = a ∧ role G.1 2 = b).map (·.2)
/-- After round 2, keys stand for the groups in which the holder is not the third. held has the MACs that others owe after round 3. -/
structure Grouping extends Ring3 where
  round : ℕ
  (salt held : Bytes)
def grouping (k : Ring3) (s : Bytes) : Except Abort (Grouping × Bytes) :=
  let salt := digest "large-engine/group-salt" (s ++ k.sid ++ le 1 k.me)
  if k.groups = [] ∧ ¬ Unfilled s then .ok (⟨k, 1, salt, []⟩, salt) else .error .Order
namespace Grouping
variable (x : Grouping)
def all : List (List ℕ) := groupsOf x.n x.me
def stream (sid : Bytes) (a b : ℕ) : Tape := prf (x.pair (a + b - x.me)) "large-engine/group-send" (sid ++ two a b)
/-- Step 2. The maker and the next member derive the key, and the maker sends it to the third under the stream of both. -/
def make (salts : Bytes) : Except Abort (Grouping × Bytes) :=
  let sid := digest "large-engine/group-name" (x.sid ++ salts)
  let groups := x.all.map fun G => if role G 2 = x.me then zeros 32 else
    short (x.pair (role G 0 + role G 1 - x.me)) "large-engine/group-key" (sid ++ G.flatMap (le 1))
  if salts.length ≠ 64 * x.n then .error .Malformed else if (salts.drop (64 * x.me)).take 64 ≠ x.salt then .error .Order
  else .ok ({ x with sid, groups }, x.rest.flatMap fun v =>
    padded (x.stream sid x.me v) ((carriedBy x.n x.me x.me v).flatMap fun i => groups[i]!))
/-- Step 3. The third takes its keys, and each holder sends a MAC on the digests of the keys that both ends hold. -/
def echo (b : Bytes) : Except Abort (Grouping × Bytes) :=
  let size j := 32 * (carriedBy x.n x.me j x.me).length
  let groups := x.all.zipIdx.map fun G => if role G.1 2 = x.me then
    let j := role G.1 0
    ((padded (x.stream x.sid j x.me) (part x.me size b j)).drop (32 * (carriedBy x.n x.me j x.me).idxOf G.2)).take 32 else x.groups[G.2]!
  let hashed G := digest "large-engine/group-hash" (groups[x.all.idxOf G]! ++ x.sid ++ G.flatMap (le 1))
  let shared l := digest "large-engine/group-both" ((x.rest.filter (· ≠ l)).flatMap fun c => hashed (triple3 (min l c) (max l c) x.me))
  let mac a c := short (x.pair (a + c - x.me)) "large-engine/group-echo" (x.sid ++ two a c ++ shared (a + c - x.me))
  if b.length ≠ total x.n x.me size then .error .Malformed
  else .ok ({ x with groups, held := x.rest.flatMap (mac · x.me) }, x.rest.flatMap (mac x.me))
def step (reply : Bytes) : Except Abort (Grouping × Bytes) :=
  (if x.round = 1 then x.make reply else if x.round = 2 then x.echo reply else .error .Order).map
    fun y : Grouping × Bytes => ({ y.1 with round := y.1.round + 1 }, y.2)
def finish (macs : Bytes) : Except Abort Ring3 :=
  if x.round ≠ 3 then .error .Order else if macs.length ≠ x.held.length then .error .Malformed
  else if macs = x.held then .ok x.toRing3 else .error .Test
end Grouping
/-- The bytes from j toward v in a round. -/
def groupPart (n round j v : ℕ) : ℕ := if round = 1 then 64 else if round = 2 then 32 * (carriedBy n j j v).length else 32
def groupRelayed (t : Terms) (round : ℕ) (m : List Bytes) : Except Abort (List Bytes) :=
  let n := t.n.val
  if ¬ (Valid t ∧ Whole t ∧ m.length = n ∧ 1 ≤ round ∧ round ≤ 3) then .error .Order
  else if round = 1 then if ∀ x ∈ m, x.length = 64 then .ok (List.replicate n m.flatten) else .error .Malformed
  else if ∀ j < n, m[j]!.length = total n j (groupPart n round j) then
    .ok ((List.range n).map fun v => (others n v).flatMap fun j => part j (groupPart n round j) m[j]! v)
  else .error .Malformed
structure IsGrouping (s : groups.Setup) (x : Grouping) : Prop where
  keys : Stores s.keys x.toRing3 ∧ (x.round = 2 → x.groups.length = x.all.length)
  round : s.round.val = x.round
  rest : bytes s.salt.val = x.salt ∧ bytes s.held.val.val = x.held ∧ (x.round ≤ 2 → x.held = [])

/-- **The run of keys of three.** Holders and the relay refuse a part, and holders keys that hold keys of three and bytes that are all zero. step and finish return on all bytes, and relay on all rounds and messages. -/
def Joined3 : Prop := Words64 →
  let Sends (a : groups.Setup × alloc.vec.Vec U8) (b : Grouping × Bytes) := IsGrouping a.1 b.1 ∧ bytes a.2.val = b.2
  (∀ k (s : Digest), (¬ Whole k.terms → groups.Setup.new k s = .ok (.Err .Order)) ∧
    ∀ x, Stores k x → groups.Setup.new k s ⦃ r => Matches Sends r (grouping x (bytes s.val)) ⦄) ∧
  (∀ s x (b : Slice U8), IsGrouping s x → groups.Setup.step s b ⦃ r => Matches Sends r (x.step (bytes b.val)) ⦄ ∧
    groups.Setup.finish s b ⦃ r => Matches Stores r (x.finish (bytes b.val)) ⦄) ∧
  ∀ (t : Terms) (round : Usize) (m : Slice (alloc.vec.Vec U8)), t.base.val < 2 ^ 63 →
    groups.relay t round m ⦃ r => Matches (fun a b => owned a.val = b) r (groupRelayed t round.val (owned m.val)) ⦄

end Refine.LargeEngine
