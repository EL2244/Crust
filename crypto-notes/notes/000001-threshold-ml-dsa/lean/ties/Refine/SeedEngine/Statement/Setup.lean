import Refine.SeedEngine.Statement.Keys
/-! # The set-up

Algorithm 6 of specs/seed-engine.md, with the keys for covers of section 9, the families of specs/moulin-on-coverings.md and the steps of a
sealed run (section 12), whose start and end are in Statement/SealedSetup. ML-KEM-1024 is any triple of functions on bytes. A
refusal ends the run of a holder, since each call consumes its state. -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open Common (Bytes)
open Refine.Mldsa (read)

/-! ## ML-KEM -/
/-- The key of a seed, a ciphertext with its secret from a key and coins, and a secret from a seed and a ciphertext. None is a
refusal. -/
structure Kem where
  key : Bytes → Bytes
  encaps : Bytes → Bytes → Option (Bytes × Bytes)
  decaps : Bytes → Bytes → Option Bytes
/-- Keys and ciphertexts have 1,568 bytes. -/
def Kem.Sized (κ : Kem) : Prop := (∀ d, (κ.key d).length = 1568) ∧ ∀ k c x, κ.encaps k c = some x → x.1.length = 1568
/-- The three outside calls return these values. -/
structure Kem.Serves (κ : Kem) [Ext] : Prop where
  sized : κ.Sized
  key : ∀ d, ext.kem_key d ⦃ r => bytes r.val = κ.key (bytes d.val) ⦄
  encaps : ∀ k c, ext.encapsulate k c ⦃ r => (r.map fun x => (bytes x.1.val, bytes x.2.val.val)) = κ.encaps (bytes k.val) (bytes c.val) ⦄
  decaps : ∀ d c, ext.decapsulate d c ⦃ r => (r.map fun e => bytes e.val.val) = κ.decaps (bytes d.val) (bytes c.val) ⦄

/-! ## Sets, makers and parts -/
/-- The holders outside U, rising. -/
def outside (n U : ℕ) : List ℕ := (List.range n).filter fun j => !U.testBit j
/-- The holder outside U whose rank is r more than the sum of the members of U, modulo the number of holders outside U. -/
def ranked (n U r : ℕ) : ℕ := (outside n U)[(((List.range n).filter U.testBit).sum + r) % (outside n U).length]!
def maker (n U : ℕ) : ℕ := ranked n U 0
def next (n U : ℕ) : ℕ := ranked n U 1
/-- A key for a set: a seed or a key for covers, with the set U of the holders that lack it. -/
structure Entry where
  cover : Bool
  set : ℕ
/-- The terms, with the family of the seeds. Terms alone stand for all sets. -/
structure Ground extends keys.Terms where
  on : Option family.Family
instance : Coe keys.Terms Ground := ⟨fun t => ⟨t, none⟩⟩
def Ground.Serves (t : Ground) : Prop := Kin.Serves t.toTerms t.on
/-- The family has the shape that the calls give, and it serves the terms. -/
def Ground.Good (t : Ground) : Prop := (∀ F ∈ t.on, Kin.Ok F) ∧ t.Serves
/-- The seeds, and then the keys for covers by rising B, with all holders outside B for U. -/
def keyed (t : Ground) : List Entry :=
  (Kin.setsOn t.toTerms t.on).map (⟨false, ·⟩) ++ (Kin.crewsOn t.toTerms t.on).map fun B => ⟨true, 2 ^ t.n.val - 1 - B⟩
/-- The keys that j holds. -/
def heldBy (t : Ground) (j : ℕ) : List Entry := (keyed t).filter fun u => !u.set.testBit j
/-- The keys that j makes and of which another holder v is a holder but not the next one. -/
def sends (t : Ground) (j v : ℕ) : List Entry :=
  (heldBy t v).filter fun u => maker t.n.val u.set = j ∧ v ≠ j ∧ v ≠ next t.n.val u.set
/-- The holders below n other than j. -/
def others (n j : ℕ) : List ℕ := (List.range n).filter (· ≠ j)
/-- The bytes of one part of len l bytes for each such holder l. -/
def total (n j : ℕ) (len : ℕ → ℕ) : ℕ := ((others n j).map len).sum
/-- The part for l in a string with one part for each holder other than j. -/
def part (j : ℕ) (len : ℕ → ℕ) (b : Bytes) (l : ℕ) : Bytes := (b.drop (total l j len)).take (len l)
/-- A string plus the first bytes of a stream. -/
def padded (t : Tape) (x : Bytes) : Bytes := xorBytes (read t 0 x.length) x
def zeros (n : ℕ) : Bytes := List.replicate n 0

/-! ## A holder -/
/-- The keys of a holder. -/
structure Stock where
  terms : Ground
  me : ℕ
  /-- The name of the set-up. -/
  sid : Bytes
  pair : ℕ → Bytes
  key : Entry → Bytes
  /-- The mark of each holder on sealed keys, and nothing on plain ones. -/
  mark : ℕ → Bytes
/-- What a sealed run adds: the lasting key, the build and the number from the process, and the names and holders that the process
held. For each other holder it keeps the digest of the ciphertext that it sent, and later the digest of the echo. -/
structure Sealing where
  (lasting build : Bytes)
  number : ℕ
  names : List (Bytes × ℕ)
  kept : ℕ → Bytes
/-- The state after the message of this round, which beside a first set-up is 1 (held as 0), 3 or 4. For each other holder it keeps the secret that it sent, and later the MAC that is due. -/
structure Holder extends Stock where
  round : ℕ
  kems : List Bytes
  (own fresh salt : Bytes)
  held : ℕ → Bytes
  sealing : Option Sealing
abbrev Stock.n (h : Stock) : ℕ := h.terms.n.val
/-- F under the pair key with l. -/
def Stock.tape (h : Stock) (l : ℕ) (label : String) (x : Bytes) : Tape := pairTape (h.pair l) h.sid h.me l label (h.mark l ++ x)
/-- A sealed run keeps these digests for the other holders. -/
def Holder.keeps (h : Holder) (f : ℕ → Bytes) : Option Sealing :=
  h.sealing.map fun z => { z with kept := fun l => if l = h.me then z.kept l else f l }

def saltOf (s : Bytes) : Bytes := digest "seed-engine/setup-salt" s
/-- The digest of the holders, which the terms hold. -/
def holdersOf (kems : List Bytes) : Bytes := digest "seed-engine/holders" kems.flatten
def nameOf (t : Ground) (kems : List Bytes) (salts : Bytes) : Bytes :=
  digest "seed-engine/setup-name" (termBytes t.toTerms ++ kems.flatten ++ salts ++ Kin.familyOf t.on)
/-- The name of a sealed run, and the digest of a ciphertext. -/
def sealedName (sid : Bytes) : Bytes := digest "seed-engine/sealed-name" sid
def sentOf (c : Bytes) : Bytes := digest "seed-engine/ciphertext" c
def coinsOf (d s sid : Bytes) (j l : ℕ) : Bytes := read (oracle "seed-engine/setup-coins" (d ++ s ++ sid ++ le 1 j ++ le 1 l)) 0 32
/-- The pair key of a < b, from the secrets that a and b sent, and in a sealed run from the digests of both ciphertexts. -/
def pairOf (sid : Bytes) (a b : ℕ) (both : Option Bytes) (ab ba : Bytes) : Bytes :=
  read (oracle (if both.isSome then "seed-engine/sealed-pair" else "seed-engine/setup-pair")
    (sid ++ le 1 a ++ le 1 b ++ both.getD [] ++ ab ++ ba)) 0 32

/-- Step 1, on the lasting seed d and the fresh bytes s. The terms must hold the digest due. -/
def start (κ : Kem) (t : Ground) (j : ℕ) (kems : List Bytes) (d s : Bytes) (due : Bytes := holdersOf kems) : Except Abort (Holder × Bytes) :=
  if t.Serves ∧ j < t.n.val ∧ kems.length = t.n.val ∧ kems[j]! = κ.key d ∧ (∀ k ∈ kems, k.length = 1568) ∧ kems.Nodup ∧
      bytes t.holders.val = due then
    .ok ({ terms := t, me := j, sid := zeros 64, pair := fun _ => zeros 32, key := fun _ => zeros 32, mark := fun _ => [], round := 1,
           kems := kems, own := d, fresh := s, salt := saltOf s, held := fun _ => zeros 32, sealing := none }, saltOf s)
  else .error .Order

/-- Step 1 beside a first set-up, on its pair keys. Its name stands for the ML-KEM keys. -/
def beside (first : keys.Keys) (F : family.Family) (s : Bytes) : Except Abort (Holder × Bytes) :=
  if F.signers.val ≠ 0 ∧ Kin.Serves first.terms (some F) ∧ first.tag.signers.val = 0 ∧ F.f = first.tag.cheaters then
    .ok ({ terms := ⟨first.terms, some F⟩, me := first.me.val, sid := zeros 64, pair := ((keyList first.pairs)[·]!), key := fun _ => zeros 32,
           mark := fun _ => [], round := 0, kems := [bytes first.«name».val], own := zeros 64, fresh := zeros 64, salt := saltOf s,
           held := fun _ => zeros 32, sealing := none }, saltOf s)
  else .error .Order

/-- The calls new, on, firm and beside refuse fresh bytes that are all zero, and else take their step 1. -/
def onFresh (s : Bytes) (step : Except Abort (Holder × Bytes)) : Except Abort (Holder × Bytes) :=
  if s = zeros 64 then .error .Order else step

/-- The name, from the salts. A sealed run refuses a name that its process held for this holder. -/
def Holder.named (h : Holder) (salts : Bytes) : Except Abort Holder :=
  let sid := (if h.sealing.isSome then sealedName else id) (nameOf h.terms h.kems salts)
  if salts.length ≠ 64 * h.n then .error .Malformed
  else if (salts.drop (64 * h.me)).take 64 ≠ h.salt then .error .Order
  else if ∃ z ∈ h.sealing, (sid, h.me) ∈ z.names then .error .Used else .ok { h with sid := sid }
/-- Step 2. -/
def Holder.encapsulate (κ : Kem) (h : Holder) (salts : Bytes) : Except Abort (Holder × Bytes) := (h.named salts).bind fun h =>
  let out l := κ.encaps h.kems[l]! (coinsOf h.own h.fresh h.sid h.me l)
  if ∃ l ∈ others h.n h.me, out l = none then .error .Order
  else .ok ({ h with fresh := zeros 64, held := fun l => if l = h.me then h.held l else ((out l).getD default).2,
                     sealing := h.keeps fun l => sentOf ((out l).getD default).1 },
    (others h.n h.me).flatMap fun l => ((out l).getD default).1)

/-- The key that the maker and the next holder derive. -/
def Stock.derived (h : Stock) (u : Entry) : Bytes :=
  read (h.tape (if h.me = maker h.n u.set then next h.n u.set else maker h.n u.set)
    (if u.cover then "seed-engine/cover-key" else "seed-engine/setup-key") (le 4 u.set)) 0 32
/-- Step 3. In a sealed run, both gives the digests of both ciphertexts, that of the lower sender first, and their digest is the mark. -/
def Holder.make (κ : Kem) (h : Holder) (ciphertexts : Bytes) : Except Abort (Holder × Bytes) :=
  let got l := part h.me (fun _ => 1568) ciphertexts l
  let theirs l := κ.decaps h.own (got l)
  let both l := h.sealing.map fun z => if h.me < l then z.kept l ++ sentOf (got l) else sentOf (got l) ++ z.kept l
  let pair l := if h.me < l then pairOf h.sid h.me l (both l) (h.held l) ((theirs l).getD [])
    else if l < h.me then pairOf h.sid l h.me (both l) ((theirs l).getD []) (h.held l) else h.pair l
  let mark l := if l = h.me then h.mark l else (both l).elim (h.mark l) (digest "seed-engine/ciphertexts")
  let k : Stock := { h.toStock with pair := pair, mark := mark }
  let key u := if h.me = maker h.n u.set ∨ h.me = next h.n u.set then k.derived u else h.key u
  if ciphertexts.length ≠ (h.n - 1) * 1568 ∨ ∃ l ∈ others h.n h.me, theirs l = none then .error .Malformed
  else .ok ({ h with pair := pair, mark := mark, key := key, own := zeros 64, held := fun _ => zeros 32 },
    (others h.n h.me).flatMap fun v => padded (k.tape v "seed-engine/setup-send" (le 1 h.me ++ le 1 v)) ((sends h.terms h.me v).flatMap key))

/-- Steps 2 and 3 beside a first set-up, with no ciphertexts. -/
def Holder.second (h : Holder) (salts : Bytes) : Except Abort (Holder × Bytes) := (h.named salts).map fun h =>
  let key u := if h.me = maker h.n u.set ∨ h.me = next h.n u.set then h.toStock.derived u else h.key u
  ({ h with key := key, round := 2 },
    (others h.n h.me).flatMap fun v => padded (h.tape v "seed-engine/setup-send" (le 1 h.me ++ le 1 v)) ((sends h.terms h.me v).flatMap key))

/-- The digest of the digests h_U of all keys that l holds too. -/
def Stock.both (h : Stock) (l : ℕ) : Bytes :=
  digest "seed-engine/setup-both" (((heldBy h.terms h.me).filter fun u => !u.set.testBit l).flatMap fun u =>
    digest (if u.cover then "seed-engine/cover-seed" else "seed-engine/setup-seed") (h.key u ++ h.sid ++ le 4 u.set))
/-- The MAC from a to b under the pair key with l. -/
def Stock.mac (h : Stock) (l a b : ℕ) : Bytes := read (h.tape l "seed-engine/setup-echo" (le 1 a ++ le 1 b ++ h.both l)) 0 32
/-- Step 4. -/
def Holder.echo (h : Holder) (reply : Bytes) : Except Abort (Holder × Bytes) :=
  let len i := 32 * (sends h.terms i h.me).length
  let plain i := padded (h.tape i "seed-engine/setup-send" (le 1 i ++ le 1 h.me)) (part h.me len reply i)
  let key u := let i := maker h.n u.set
    if u ∈ sends h.terms i h.me then ((plain i).drop (32 * (sends h.terms i h.me).idxOf u)).take 32 else h.key u
  let k : Stock := { h.toStock with key := key }
  if reply.length ≠ total h.n h.me len then .error .Malformed
  else .ok ({ h with key := key, held := fun l => if l = h.me then h.held l else k.mac l l h.me, sealing := h.keeps k.both },
    (others h.n h.me).flatMap fun l => k.mac l h.me l)

/-- The step that is due. -/
def Holder.step (κ : Kem) (h : Holder) (reply : Bytes) : Except Abort (Holder × Bytes) :=
  (if h.round = 0 then h.second reply else if h.round = 1 then h.encapsulate κ reply else if h.round = 2 then h.make κ reply
    else if h.round = 3 then h.echo reply else .error .Order).map fun x : Holder × Bytes => ({ x.1 with round := x.1.round + 1 }, x.2)
/-- Step 5. The digests of the echo are the marks of sealed keys. -/
def Holder.finish (h : Holder) (macs : Bytes) : Except Abort Stock :=
  if h.round ≠ 4 then .error .Order
  else if macs.length ≠ 32 * (h.n - 1) then .error .Malformed
  else if macs = (others h.n h.me).flatMap h.held then .ok { h.toStock with mark := h.sealing.elim h.mark (·.kept) } else .error .Test

/-! ## The coordinator -/
/-- Bytes of the part of j for v in the rounds 2 to 4. -/
def size (t : Ground) (round j v : ℕ) : ℕ := if round = 2 then 1568 else if round = 3 then 32 * (sends t j v).length else 32
/-- The replies to the messages of a round. -/
def relay (t : Ground) (round : ℕ) (m : List Bytes) : Except Abort (List Bytes) :=
  if ¬ (t.Serves ∧ m.length = t.n.val ∧ 1 ≤ round ∧ round ≤ 4) then .error .Order
  else if round = 1 then if ∀ x ∈ m, x.length = 64 then .ok (List.replicate t.n.val m.flatten) else .error .Malformed
  else if ∀ j < t.n.val, m[j]!.length = total t.n.val j (size t round j) then
    .ok ((List.range t.n.val).map fun v => (others t.n.val v).flatMap fun j => part j (size t round j) m[j]! v)
  else .error .Malformed

/-! ## The code -/
/-- k holds these keys and marks, in the shape of stored keys but for a seal. -/
structure Carries (k : keys.Keys) (h : Stock) : Prop where
  bare : FitBy h.terms.on { k with «seal» := none }
  terms : k.terms = h.terms.toTerms
  me : k.me.val = h.me
  sid : bytes k.«name».val = h.sid
  pairs : keyList k.pairs = (List.range h.n).map h.pair
  keys : keyList k.seeds ++ keyList k.covers = (heldBy h.terms h.me).map h.key
  run : k.origin = .Run
  marks : Marked k ∧ ∀ l < h.n, markOf k l = h.mark l
/-- The same with no seal. -/
structure Stocked (k : keys.Keys) (h : Stock) : Prop extends Carries k h where
  plain : k.«seal» = none
/-- x holds these values of holder j in a sealed run on all sets, and the seal y of its keys has no key, print or count yet. -/
structure IsSealing (y : Option sealed.Hedge) (t : Ground) (j : ℕ) (x : setup.sealed.Sealing) (z : Sealing) : Prop where
  on : t.on = none
  lasting : bytes x.lasting.val.val = z.lasting
  build : bytes x.birth.build.val = z.build
  number : x.birth.number.val = z.number
  names : x.names.val.map (fun a => (bytes a.1.val, a.2.val)) = z.names
  kept : x.held.val.val.map (bytes ·.val) = (List.range t.n.val).map z.kept
  own : z.kept j = zeros 64
  blank : ∃ e ∈ y, bytes e.key.val = zeros 32 ∧ bytes e.print.val = zeros 64 ∧ e.drawn.val = 0
/-- s is this state, of a plain run or of a sealed one. -/
structure Is (s : setup.Setup) (h : Holder) : Prop where
  keys : Carries s.keys h.toStock
  round : s.round.val = h.round
  kems : bytes s.kems.val = h.kems.flatten
  count : h.round = 1 → h.kems.length = h.n
  sized : h.round = 1 → ∀ k ∈ h.kems, k.length = 1568
  own : bytes s.own.val.val = h.own
  fresh : bytes s.fresh.val.val = h.fresh
  salt : bytes s.salt.val = h.salt
  held : keyList s.held.val = (List.range h.n).map h.held
  without : s.without.val = 0
  sealing : s.sealing = none ∧ h.sealing = none ∧ s.keys.«seal» = none ∨
    ∃ x ∈ s.sealing, ∃ z ∈ h.sealing, IsSealing s.keys.«seal» h.terms h.me x z
/-- The state and the message. -/
def Sent (a : setup.Setup × alloc.vec.Vec U8) (b : Holder × Bytes) : Prop := Is a.1 b.1 ∧ bytes a.2.val = b.2

/-- makers, for a set that leaves out a holder. -/
def Makers : Prop := ∀ (n : Usize) (U : U32), n.val ≤ 32 → outside n.val U.val ≠ [] →
  setup.makers n U ⦃ a b => a.val = maker n.val U.val ∧ b.val = next n.val U.val ⦄
/-- kem_key, holders on up to 31 strings, and new and on for all terms, places and lists of strings under 2^32 bytes each. -/
def Starts : Prop := Words64 → ∀ [Ext] (κ : Kem), κ.Serves → ∀ (d s : Array U8 64#usize),
  setup.kem_key d ⦃ r => bytes r.val = κ.key (bytes d.val) ⦄ ∧
  ∀ (t : keys.Terms) (j : Usize) (kems : Slice (alloc.vec.Vec U8)), (∀ k ∈ kems.val, k.val.length < 2 ^ 32) →
    (kems.val.length ≤ 31 → setup.holders kems ⦃ r => r.map (bytes ·.val) =
      if ∀ k ∈ owned kems.val, k.length = 1568 then some (holdersOf (owned kems.val)) else none ⦄) ∧
    setup.Setup.new t j kems d s ⦃ r => Matches Sent r
      (onFresh (bytes s.val) (start κ t j.val (owned kems.val) (bytes d.val) (bytes s.val))) ⦄ ∧
    ∀ F, Kin.Ok F → setup.Setup.on (t, F) j kems d s ⦃ r => Matches Sent r (if F.signers.val = 0 then
      onFresh (bytes s.val) (start κ ⟨t, some F⟩ j.val (owned kems.val) (bytes d.val) (bytes s.val)) else .error .Order) ⦄
/-- beside, on all keys that fit. It passes only on first keys that lie on a covering. -/
def StartsBeside : Prop := Words64 → ∀ on first F (s : Array U8 64#usize), FitBy on first → Kin.Ok F →
  setup.Setup.beside first F s ⦃ r => Matches Sent r (onFresh (bytes s.val) (beside first F (bytes s.val))) ⦄ ∧
  ∀ x, beside first F (bytes s.val) = .ok x → ∃ G ∈ on, G.signers.val = 0
/-- step returns on all bytes, in plain and in sealed runs. -/
def Steps : Prop := Words64 → ∀ [Ext] (κ : Kem), κ.Serves → ∀ s h, Is s h → ∀ reply : Slice U8,
  setup.Setup.step s reply ⦃ r => Matches Sent r (h.step κ (bytes reply.val)) ⦄
/-- In a plain run finish returns on all bytes, and the keys that it gives fit. -/
def Finishes : Prop := Words64 → ∀ s h, Is s h → h.sealing = none → ∀ reply : Slice U8,
  setup.Setup.finish s reply ⦃ r => Matches Stocked r (h.finish (bytes reply.val)) ⦄
/-- relay and relay_on return on all terms, rounds and messages. A family for signers has no round 2. -/
def Relays : Prop := Words64 → ∀ (t : keys.Terms) (round : Usize) (m : Slice (alloc.vec.Vec U8)),
  setup.relay t round m ⦃ r => Matches (fun a b => owned a.val = b) r (relay t round.val (owned m.val)) ⦄ ∧
  ∀ F, Kin.Ok F → setup.relay_on (t, F) round m ⦃ r => Matches (fun a b => owned a.val = b) r
    (if F.signers.val ≠ 0 ∧ round.val = 2 then .error .Order else relay ⟨t, some F⟩ round.val (owned m.val)) ⦄

/-! ## An honest run

The runs start at step 1. The calls reach it on fresh bytes that are not all zero (onFresh), and on and relay_on take the plain run on a
family with no signers. -/
/-- All holders and the coordinator follow the specification, from these first steps. -/
def played (κ : Kem) (t : Ground) (first : ℕ → Except Abort (Holder × Bytes)) : Except Abort (List Stock) := do
  let round (r : ℕ) (all : List (Holder × Bytes)) : Except Abort (List (Holder × Bytes)) := do
    let replies ← relay t r (all.map (·.2))
    (all.zip replies).mapM fun x => x.1.1.step κ x.2
  let all ← (List.range t.n.val).mapM first
  let all ← round 1 all >>= round 2 >>= round 3
  let replies ← relay t 4 (all.map (·.2))
  (all.zip replies).mapM fun x => x.1.1.finish x.2
/-- A plain run on the seeds d and the fresh bytes s. -/
def honest (κ : Kem) (t : Ground) (d s : ℕ → Bytes) : Except Abort (List Stock) :=
  played κ t fun j => start κ t j ((List.range t.n.val).map fun l => κ.key (d l)) (d j) (s j)
/-- The terms are served and hold the digest of the keys, which differ. On the coins of this run each encapsulation gives a secret, and decapsulation gives
the same one. Firm terms hash the digest of the keys again (due), and sealed runs their name (again). -/
def Sound (κ : Kem) (t : Ground) (d s : ℕ → Bytes) (due again : Bytes → Bytes := id) : Prop :=
  let kems := (List.range t.n.val).map fun l => κ.key (d l)
  let sid := again (nameOf t kems ((List.range t.n.val).flatMap fun l => saltOf (s l)))
  t.Good ∧ kems.Nodup ∧ bytes t.holders.val = due (holdersOf kems) ∧ ∀ j < t.n.val, ∀ l ∈ others t.n.val j,
    ∃ c e, κ.encaps (κ.key (d l)) (coinsOf (d j) (s j) sid j l) = some (c, e) ∧ κ.decaps (d l) c = some e
/-- All finish under one name. Two holders hold the same pair key, and the same seed or key for covers for each set that both hold. -/
def Honest : Prop := ∀ κ t d s, κ.Sized → Sound κ t d s → ∃ (sid : Bytes) (k : ℕ → Stock),
  honest κ t d s = .ok ((List.range t.n.val).map k) ∧ ∀ j < t.n.val, (k j).terms = t ∧ (k j).me = j ∧ (k j).sid = sid ∧
    ∀ l ∈ others t.n.val j, (k j).pair l = (k l).pair j ∧ ∀ u ∈ heldBy t j, u ∈ heldBy t l → (k j).key u = (k l).key u
/-- The same beside a first set-up, in the rounds 1, 3 and 4 of the coordinator. -/
def honestBeside (κ : Kem) (t : keys.Terms) (F : family.Family) (first : ℕ → keys.Keys) (s : ℕ → Bytes) : Except Abort (List Stock) := do
  let round (r : ℕ) (all : List (Holder × Bytes)) : Except Abort (List (Holder × Bytes)) := do
    let replies ← relay ⟨t, some F⟩ r (all.map (·.2))
    (all.zip replies).mapM fun x => x.1.1.step κ x.2
  let all ← (List.range t.n.val).mapM fun j => beside (first j) F (s j)
  let all ← round 1 all >>= round 3
  let replies ← relay ⟨t, some F⟩ 4 (all.map (·.2))
  (all.zip replies).mapM fun x => x.1.1.finish x.2
/-- On first keys with one name, equal terms and equal pair keys, which pass the tests of beside, all finish under one name, keep their pair keys and hold equal seeds. -/
def HonestBeside : Prop := ∀ κ t F (first : ℕ → keys.Keys) s id, Kin.Ok F → F.signers.val ≠ 0 → Kin.Serves t (some F) →
  (∀ j < t.n.val, (first j).terms = t ∧ (first j).me.val = j ∧ bytes (first j).«name».val = id ∧ (first j).tag.signers.val = 0 ∧
    F.f = (first j).tag.cheaters ∧ ∀ l ∈ others t.n.val j, (keyList (first j).pairs)[l]! = (keyList (first l).pairs)[j]!) →
  ∃ (sid : Bytes) (k : ℕ → Stock), honestBeside κ t F first s = .ok ((List.range t.n.val).map k) ∧
    ∀ j < t.n.val, (k j).terms = ⟨t, some F⟩ ∧ (k j).me = j ∧ (k j).sid = sid ∧ ∀ l ∈ others t.n.val j,
      (k j).pair l = (keyList (first j).pairs)[l]! ∧ ∀ u ∈ heldBy ⟨t, some F⟩ j, u ∈ heldBy ⟨t, some F⟩ l → (k j).key u = (k l).key u
/-- The premises can be met, beside any outside calls for AES and on all served terms, given the digest of the holders. Some of these have keys for covers. -/
def Met : Prop := Nonempty Ext ∧ (∃ t, Valid t ∧ covers t ≠ []) ∧ ∀ X : Ext, ∃ (Y : Ext) (κ : Kem) (d : ℕ → Bytes),
  Y.ext_Cipher_new = X.ext_Cipher_new ∧ Y.ext_Cipher_encrypt = X.ext_Cipher_encrypt ∧ @Y.ext_Cipher_pour = @X.ext_Cipher_pour ∧
  @Kem.Serves κ Y ∧ (∀ j, (d j).length = 64) ∧ ∀ (t : Ground) s, t.Good → ∃ h, Sound κ { t with holders := h } d s

end Refine.SeedEngine
