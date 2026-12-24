import Refine.OutsideTables.Statement.Profile
import Refine.SeedEngine.Statement.Setup
import Rust.OutsideTables.Funs.Pairs
/-! # Pair keys

Section 1 of specs/outside-tables.md. ML-KEM-1024 is any triple of functions on bytes with keys and ciphertexts of 1,568 bytes. A refusal ends the run of a party, since each
call consumes its state. -/
noncomputable section
namespace Refine.OutsideTables
open Aeneas Aeneas.Std Aeneas.Std.WP Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open outside_tables.pairs (Pairing)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read)

/-- The three outside calls return these values. -/
structure Encapsulates (κ : Kem) [Ext] : Prop where
  sized : κ.Sized
  key : ∀ d, ext.public_key d ⦃ r => bytes r.val = κ.key (bytes d.val) ⦄
  encaps : ∀ k c, ext.encapsulate k c ⦃ r => (r.map fun x => (bytes x.1.val, bytes x.2.val.val)) = κ.encaps (bytes k.val) (bytes c.val) ⦄
  decaps : ∀ d c, ext.decapsulate d c ⦃ r => (r.map fun e => bytes e.val.val) = κ.decaps (bytes d.val) (bytes c.val) ⦄

/-! ## What a party stores -/
abbrev Pairs := pairs.Pairs
/-- Both ends of a pair, the lower one first. -/
def ends (a b : ℕ) : Bytes := le 1 (min a b) ++ le 1 (max a b)
def listsOf (p : Profile) (hd kems : Bytes) : Bytes := digest "frazil-outside/lists" (profileBytes p ++ hd ++ kems)
def tieOf (lists run : Bytes) : Bytes := digest "frazil-outside/tie" (lists ++ run)
def tie (x : Pairs) : Bytes := tieOf (bytes x.lists.val) (bytes x.«name».val)
structure FitPairs (x : Pairs) : Prop where
  row : Row x.profile
  me : x.me.val < parties x.profile
  keys : x.keys.val.length = parties x.profile
def storedPairs (x : Pairs) : Bytes := ended "frazil-outside/pairs-stored"
  (profileBytes x.profile ++ le 1 x.me.val ++ bytes x.helpers.val ++ bytes x.lists.val ++ bytes x.«name».val ++ (keyList x.keys).flatten)
/-- The layer keys k', by party. -/
def layerOf (x : Pairs) (kid : Bytes) : List Bytes :=
  (keyList x.keys).mapIdx fun l k => short k "frazil-outside/layer" (kid ++ bytes x.«name».val ++ ends x.me.val l)

/-! ## The run -/
/-- The state after round messages. After round 2 key l is the secret sent to l, and after round 3 the pair key. -/
structure Party where
  profile : Profile
  me : ℕ
  (hd lists run : Bytes)
  key : ℕ → Bytes
  round : ℕ
  kems : List Bytes
  (own fresh salt : Bytes)
/-- The salt of j, the name of the run, and the coins of j toward l, on the lasting seed d and the fresh bytes s. -/
def pairSalt (s lists : Bytes) (j : ℕ) : Bytes := digest "frazil-outside/pairs-salt" (s ++ lists ++ le 1 j)
def runOf (lists salts : Bytes) : Bytes := digest "frazil-outside/pairs-name" (lists ++ salts)
def pairCoins (d s run : Bytes) (j l : ℕ) : Bytes := read (oracle "frazil-outside/pairs-coins" (d ++ s ++ run ++ le 1 j ++ le 1 l)) 0 32
/-- Step 1, on the keys of this run and those of the helpers' set-up. -/
def pairing (κ : Kem) (p : Profile) (j : ℕ) (kems setup : List Bytes) (d s : Bytes) : Except Abort (Party × Bytes) :=
  let hd := holdersOf setup
  let lists := listsOf p hd kems.flatten
  let salt := pairSalt s lists j
  if Row p ∧ j < parties p ∧ kems.length = parties p ∧ kems[j]! = κ.key d ∧ setup.length = p.m.val ∧
      (∀ k ∈ kems ++ setup, k.length = 1568) ∧ (kems ++ setup).Nodup then
    .ok (⟨p, j, hd, lists, zeros 64, fun _ => zeros 32, 1, kems, d, s, salt⟩, salt)
  else .error .Order
namespace Party
variable (κ : Kem) (x : Party)
def rest : List ℕ := others (parties x.profile) x.me
/-- Step 2. -/
def encapsulate (salts : Bytes) : Except Abort (Party × Bytes) :=
  let run := runOf x.lists salts
  let out l := κ.encaps x.kems[l]! (pairCoins x.own x.fresh run x.me l)
  if salts.length ≠ 64 * parties x.profile then .error .Malformed
  else if (salts.drop (64 * x.me)).take 64 ≠ x.salt ∨ ∃ l ∈ x.rest, out l = none then .error .Order
  else .ok ({ x with run, fresh := zeros 64, key := fun l => if l = x.me then x.key l else ((out l).getD default).2 },
    x.rest.flatMap fun l => ((out l).getD default).1)
/-- The MACs toward all others, or those from all others. -/
def echoes (sends : Bool) : Bytes := x.rest.flatMap fun l =>
  short (x.key l) "frazil-outside/pairs-echo" (x.run ++ if sends then le 1 x.me ++ le 1 l else le 1 l ++ le 1 x.me)
/-- Step 3. -/
def pair (ciphertexts : Bytes) : Except Abort (Party × Bytes) :=
  let theirs l := κ.decaps x.own (part x.me (fun _ => 1568) ciphertexts l)
  let both l := if x.me < l then x.key l ++ (theirs l).getD [] else (theirs l).getD [] ++ x.key l
  let key l := if l = x.me then x.key l else read (oracle "frazil-outside/pair" (x.run ++ ends x.me l ++ both l)) 0 32
  if ciphertexts.length ≠ (parties x.profile - 1) * 1568 ∨ ∃ l ∈ x.rest, theirs l = none then .error .Malformed
  else .ok ({ x with key, own := zeros 64 }, echoes { x with key } true)
def step (reply : Bytes) : Except Abort (Party × Bytes) :=
  (if x.round = 1 then x.encapsulate κ reply else if x.round = 2 then x.pair κ reply else .error .Order).map
    fun y : Party × Bytes => ({ y.1 with round := y.1.round + 1 }, y.2)
def finish (macs : Bytes) : Except Abort Party :=
  if x.round ≠ 3 then .error .Order else if macs.length ≠ 32 * (parties x.profile - 1) then .error .Malformed
  else if macs = x.echoes false then .ok x else .error .Test
end Party
/-- The replies of the coordinator to the messages of a round. -/
def relayed (n round : ℕ) (m : List Bytes) : Except Abort (List Bytes) :=
  let len := if round = 2 then 1568 else 32
  if ¬ (m.length = n ∧ 1 ≤ round ∧ round ≤ 3) then .error .Order
  else if round = 1 then if ∀ x ∈ m, x.length = 64 then .ok (List.replicate n m.flatten) else .error .Malformed
  else if ∀ x ∈ m, x.length = len * (n - 1) then
    .ok ((List.range n).map fun v => (others n v).flatMap fun j => part j (fun _ => len) m[j]! v)
  else .error .Malformed

/-! ## Readings -/
structure Stores (k : Pairs) (x : Party) : Prop where
  fit : FitPairs k
  names : k.profile = x.profile ∧ k.me.val = x.me ∧ bytes k.helpers.val = x.hd ∧ bytes k.lists.val = x.lists ∧ bytes k.«name».val = x.run
  keys : keyList k.keys = (List.range (parties x.profile)).map x.key
structure IsParty (s : Pairing) (x : Party) : Prop where
  pairs : Stores s.pairs x
  round : s.round.val = x.round
  kems : bytes s.kems.val = x.kems.flatten ∧ x.kems.length = parties x.profile ∧ ∀ k ∈ x.kems, k.length = 1568
  secrets : bytes s.own.val.val = x.own ∧ bytes s.fresh.val.val = x.fresh ∧ bytes s.salt.val = x.salt
def Sends (a : Pairing × alloc.vec.Vec U8) (b : Party × Bytes) : Prop := IsParty a.1 b.1 ∧ bytes a.2.val = b.2

/-! ## Claims -/
abbrev Digest := Array U8 64#usize
/-- **Stored pair keys.** decode returns on all bytes. -/
def Stored : Prop := Words64 →
  (∀ p (hd : Digest) (kems : Slice U8), pairs.lists p hd kems ⦃ r => bytes r.val = listsOf p (bytes hd.val) (bytes kems.val) ⦄) ∧
  (∀ a b : Digest, pairs.tie a b ⦃ r => bytes r.val = tieOf (bytes a.val) (bytes b.val) ⦄) ∧
  (∀ x, pairs.Pairs.tie x ⦃ r => bytes r.val = tie x ⦄ ∧ pairs.Pairs.impl.profile x = .ok x.profile ∧ pairs.Pairs.impl.helpers x = .ok x.helpers ∧
    pairs.Pairs.run x = .ok x.«name» ∧ (FitPairs x → pairs.Pairs.encode x ⦃ r => bytes r.val.val = storedPairs x ⦄ ∧
      ∀ kid : Digest, pairs.Pairs.layer x kid ⦃ r => keyList r.val = layerOf x (bytes kid.val) ⦄)) ∧
  (∀ x x', FitPairs x → FitPairs x' → storedPairs x = storedPairs x' → x = x') ∧
  ∀ b : Slice U8, pairs.Pairs.decode b ⦃ r => match r with
    | .Ok x => FitPairs x ∧ storedPairs x = bytes b.val
    | .Err e => (¬ ∃ x, FitPairs x ∧ storedPairs x = bytes b.val) ∧
        e = if 198 ≤ b.val.length ∧ ¬ ∃ p, Row p ∧ profileBytes p = (bytes b.val).take 5 then .Order else .Malformed ⦄

/-- **The run.** new returns if M + N fits a word and each key has under 2^32 bytes. step and finish return on all bytes, and relay
under a row on all rounds and messages. -/
def Paired : Prop := Words64 → ∀ [Ext] (κ : Kem), Encapsulates κ →
  (∀ p (j : Usize) (kems setup : Slice (alloc.vec.Vec U8)) (d s : Digest), parties p < 2 ^ 64 → (∀ k ∈ kems.val ++ setup.val, k.val.length < 2 ^ 32) →
    Pairing.new p j (kems, setup) d s ⦃ r => Matches Sends r (pairing κ p j.val (owned kems.val) (owned setup.val) (bytes d.val) (bytes s.val)) ⦄) ∧
  (∀ s x (b : Slice U8), IsParty s x → Pairing.step s b ⦃ r => Matches Sends r (x.step κ (bytes b.val)) ⦄ ∧
    Pairing.finish s b ⦃ r => Matches Stores r (x.finish (bytes b.val)) ⦄) ∧
  ∀ p (round : Usize) (m : Slice (alloc.vec.Vec U8)), Row p →
    pairs.relay p round m ⦃ r => Matches (fun a b => owned a.val = b) r (relayed (parties p) round.val (owned m.val)) ⦄

/-- All parties and the coordinator follow the specification, on the seeds d and the fresh bytes s. -/
def honestPairs (κ : Kem) (p : Profile) (setup : List Bytes) (d s : ℕ → Bytes) : Except Abort (List Party) := do
  let n := parties p
  let round (r : ℕ) (all : List (Party × Bytes)) : Except Abort (List (Party × Bytes)) := do
    (all.zip (← relayed n r (all.map (·.2)))).mapM fun x => x.1.1.step κ x.2
  let all ← (List.range n).mapM fun j => pairing κ p j ((List.range n).map fun l => κ.key (d l)) setup (d j) (s j)
  let all ← round 1 all >>= round 2
  (all.zip (← relayed n 3 (all.map (·.2)))).mapM fun x => x.1.1.finish x.2
/-- **An honest run ends** with the digest of the set-up's keys, one name of the lists and of the run, and one key for each pair, if the
profile is a row, the set-up has M keys of 1,568 bytes, all keys differ, and on the coins of this run each encapsulation gives a secret that decapsulation finds. -/
def Agreed : Prop := ∀ (κ : Kem) p setup d s, let kems := (List.range (parties p)).map fun l => κ.key (d l)
  let lists := listsOf p (holdersOf setup) kems.flatten; let run := runOf lists ((List.range (parties p)).flatMap fun l => pairSalt (s l) lists l)
  κ.Sized → Row p → setup.length = p.m.val → (∀ k ∈ setup, k.length = 1568) → (kems ++ setup).Nodup →
  (∀ j < parties p, ∀ l ∈ others (parties p) j, ∃ y, κ.encaps (κ.key (d l)) (pairCoins (d j) (s j) run j l) = some y ∧ κ.decaps (d l) y.1 = some y.2) →
  ∃ x : ℕ → Party, honestPairs κ p setup d s = .ok ((List.range (parties p)).map x) ∧ ∀ j < parties p, (x j).me = j ∧ (x j).hd = holdersOf setup ∧
    ∀ l < parties p, (x j).lists = (x l).lists ∧ (x j).run = (x l).run ∧ (l ≠ j → (x j).key l = (x l).key j)

end Refine.OutsideTables

