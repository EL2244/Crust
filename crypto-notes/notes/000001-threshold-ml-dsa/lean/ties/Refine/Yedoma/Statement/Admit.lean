import Refine.Yedoma.Statement.Pool
import Refine.Yedoma.Statement.Request
/-! # The tests of a holder

The tests on a request for a batch (section 7 of specs/yedoma.md) and on a Start (section 6), what a run marks, and the round
of approval. Section 10 adds the test on guards. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Classical
open _root_.seed_engine (keys.Keys name.Salt name.Request Abort)
open Refine.SeedEngine (digest tape xorBytes requestBytes Admits orElse)
open Refine.Mldsa (read)
open Common (Bytes)

/-- A pass if p holds, and else the refusal e. -/
def unless' (p : Prop) (e : Abort) : Except Abort Unit := if p then .ok () else .error e

/-! ## Batches -/
/-- The salt that a holder draws for a key from fresh bytes, on plain keys. -/
def drawSalt (k : keys.Keys) (kid fresh : Tag) : name.Salt :=
  ⟨kid, saltSetup k (bytes fresh.val), tagOf (digest "seed-engine/salt" (bytes fresh.val ++ bytes kid.val ++ bytes k.name.val ++ le 1 k.me.val)), none⟩
/-- The one formed request with these bytes. -/
def readRequest (b : Bytes) : Except Abort name.Request :=
  if h : ∃ r, SeedEngine.Formed r ∧ requestBytes r = b then .ok h.choose else .error .Malformed
/-- The parts at these places. -/
def Pool.at (P : Pool) (places : List ℕ) : List Part := places.filterMap (P.parts[·]?.map (·.item))
/-- Under a sealed profile the guards U are all N holders, or a set that the caller has admitted. -/
def Guarded (p : Profile) (admitted : List U32) (U : U32) : Prop := p.Sealed → card U = p.n ∨ U ∈ admitted
/-- All tests on a request for a batch. The first is that under 4,096 parts, gates and attempts are held. It gives the request, its order and the places of the carried parts. -/
def admit (p : Profile) (k : keys.Keys) (admitted : List U32) (salt : name.Salt) (P : Pool) (b : Bytes) :
    Except Abort (name.Request × Order × List ℕ) := do
  unless' (P.size < 4096) .Order
  let q ← readRequest b
  unless' (Admits q k salt ∧ q.outsiders = 0#u32) .Order
  let o ← Order.decode p q.preparers (bytes q.body.val)
  unless' (Guarded p admitted (guardsOf o.online q.preparers)) .Order
  let places ← P.admits o q.preparers
  unless' (o.Fits p ((P.at places).map (·.new))) .Order
  pure (q, o, places)

/-! ## Runs -/
/-- The kind of a message: Start (0), a reply (1) or Close (2), which has no further byte. -/
def kindOf : Bytes → Except Abort ℕ
  | [] => .error .Malformed
  | x :: rest => if 2 < x.val ∨ x.val = 2 ∧ rest ≠ [] then .error .Malformed else .ok x.val
/-- The places that count names of ten bytes find, from byte a on. The first name that finds nothing, or a place again, refuses. -/
def lookUp (find : Bytes → Option ℕ) (b : Bytes) (a count : ℕ) : Except Abort (List ℕ) :=
  (List.range count).foldlM (init := []) fun l i => do
    let k ← orElse .Used (find ((b.drop (a + 10 * i)).take 10))
    unless' (k ∉ l) .Malformed
    pure (l ++ [k])
/-- Two requests have the same sets and message. -/
def Request.Alike (a b : Request) : Prop := a.online = b.online ∧ a.approvers = b.approvers ∧ a.mu = b.mu ∧ a.message = b.message
/-- The sets fit the profile, and the online set holds the approvers and the party. -/
def Request.Sets (r : Request) (p : Profile) (me : ℕ) : Prop :=
  card r.online = p.t ∧ card r.approvers = p.approvers ∧ r.approvers &&& ~~~r.online = 0#u32 ∧ r.online.val.testBit me
/-- The items have the same preparers, which hold the online set, and name no other one. -/
def Together (l : List Origin) (online : U32) : Prop :=
  ∀ x ∈ l, (∀ y ∈ l.head?, x.preparers = y.preparers) ∧ online &&& ~~~x.preparers = 0#u32 ∧ (x.online = 0#u32 ∨ x.online = online)
/-- The name of the kept approval, if the request names one. -/
def keptApproval (approved : Option (Tag × Request)) (r : Request) (named : Bool) : Except Abort (Option Tag) :=
  if named then orElse .Order ((approved.filter (·.2.Alike r)).map (some ·.1)) else .ok none
/-- All tests on a Start but the one on the caller's approval, which is Approves. It gives the request and the places of its attempts and gates. -/
def readStart (p : Profile) (me : ℕ) (P : Pool) (approved : Option (Tag × Request)) (b : Bytes) :
    Except Abort (Request × List ℕ × List ℕ) := do
  let h ← Head.decode b
  unless' (h.request.Sets p me) .Order
  let kept ← keptApproval approved h.request h.kept
  let places ← lookUp (fun s => firstWith (·.name.Fits s) P.attempts) b 140 h.attempts
  let locks ← lookUp (fun s => firstWith (·.name.Fits s) P.gates) b (140 + 10 * h.attempts) h.gates
  let attempts := places.filterMap (P.attempts[·]?)
  let gates := locks.filterMap (P.gates[·]?)
  unless' (Together (attempts.map (·.low.origin) ++ gates.map (·.item.origin)) h.request.online) .Used
  pure ({ h.request with approved := kept, attempts := attempts.map (·.name), gates := gates.map (·.name) }, places, locks)
/-- An approver's caller approves this message under this key. A helper needs no approval. -/
def Approves (kid tr : Tag) (me : ℕ) (approval : Option Approval) (r : Request) : Prop :=
  (∃ a ∈ approval, a.kid = kid ∧ a.tr = tr ∧ a.mu = r.mu ∧ a.message = r.message) ∨ r.approvers.val.testBit me = false
/-- What all know of the attempt at place i, if its K is held. -/
def Pool.facts (P : Pool) (i : ℕ) : Option Facts := do
  let a ← P.attempts[i]?
  let kept ← P.parts[← Pool.find P.parts a.kept]?
  pure ⟨a.low.origin.rid, [a.low.origin.index, kept.item.origin.index, a.fresh.origin.index],
    [a.low.near.slot, kept.item.near.slot, a.fresh.near.slot], kept.item.new.slot, a.fresh.new.slot⟩
/-- The name of the streams of an attempt. -/
def Facts.streams (x : Facts) : Tag := tagOf (digest "seed-engine/item" (bytes x.rid.val ++ le 2 x.index[0]!))
/-- The places of an attempt and of its K, and these places for all attempts up to the first one that is missing. -/
def Pool.place (P : Pool) (x : Name) : Option (ℕ × ℕ) := do
  let i ← P.attempt x
  pure (i, ← Pool.find P.parts (← P.attempts[i]?).kept)
def Pool.places (P : Pool) (names : List Name) : List (ℕ × ℕ) := ((names.map P.place).takeWhile (·.isSome)).filterMap id

/-- The parts K of the listed attempts are spent, and the items that a list of ten bytes each names are dropped. -/
def Pool.spend (P : Pool) (places : List (ℕ × ℕ)) (listed : List ℕ) : Pool :=
  places.zipIdx.foldl (fun P x => if x.2 ∈ listed then P.spendPart x.1.2 else P) P
def Pool.dropAll (P : Pool) (b : Bytes) : Pool := (List.range (b.length / 10)).foldl (fun P i => P.dropNamed ((b.drop (10 * i)).take 10)) P

/-! ## The round of approval -/
/-- The MAC from a to b on the run g, under the pair key with l. -/
def approvalMac (k : keys.Keys) (g : Tag) (l a b : ℕ) : Bytes := read (tape k l "yedoma/approve" (bytes g.val ++ le 1 a ++ le 1 b)) 0 32
def others (U : U32) (me : ℕ) : List ℕ := (listed U).filter (· ≠ me)
/-- The MACs toward all other online parties, and the sum of those of the other approvers. -/
def macsFrom (k : keys.Keys) (g : Tag) (online : U32) : Bytes := (others online k.me.val).flatMap fun v => approvalMac k g v k.me.val v
def macsTo (k : keys.Keys) (g : Tag) (approvers : U32) : Bytes :=
  (others approvers k.me.val).foldl (fun sum v => xorBytes sum (approvalMac k g v v k.me.val)) (.replicate 32 0)

end Refine.Yedoma
