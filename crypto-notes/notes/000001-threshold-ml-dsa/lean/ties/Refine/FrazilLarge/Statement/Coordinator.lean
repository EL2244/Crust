import Refine.FrazilLarge.Statement.Sums
import Rust.FrazilLargeRun.Funs.Coordinator
/-! # The coordinator

Sections 4 to 7 of specs/frazil-large.md, as the coordinator follows them. A board holds what changes between calls. A round gives none
if a stream holds too few good strings. The plan of a batch and the calls of the relay are taken as they return. Where that file is silent, these
are the choices of the code: the schedule, the counts, the order of free items, a new list after a pass whose signature Verify refuses, the first of the loads that fit a batch, what unload
and prune close and drop, a call of committed that gives up a batch which has not ended, and a Close with no chain for each
list on which no body has opened. With no chain a list takes the first coin that serves, and Statement.Desk shows that it is the coin of its attempt. -/
noncomputable section
namespace Refine.FrazilLarge.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open frazil_large.key (Group)
open frazil_large.coordinator (Coordinator)
open large_engine.relay (Relay)
open large_engine.keys (Request)
open seed_engine (Abort)
open Common (Bytes Vec)
open Fips204 (ml65 real verifyMu ofVec)
open Refine.Mldsa (used IsPublic)
open Refine.Frazil (Ident nameBytes)

/-! ## The board -/
/-- What is kept of an attempt: e, w*, d_a and the slots of its batch. -/
structure Held where (e w : List ℕ) (d : Bytes) (slots : ℕ)
/-- A list in work, with the bodies that have opened and those that the last step asked for. -/
structure Live where
  coin : Ident
  positions : List (Ident × Held × Ident)
  d : Bytes
  picks : List Taken
  chains : List Bytes
  (opened asked : ℕ)
structure Tally where (lists bodies : ℕ) (spent : List ℕ) (tested passed : ℕ)
structure Board where
  counts : Tally
  /-- The most positions of a list, and the bodies of a step. -/
  schedule : ℕ × ℕ
  attempts : List (Ident × Held)
  (coins kits : List Ident)
  /-- The entries owed to each holder. Up to 1,024 go out with its next List or call for a salt, and other messages carry none. -/
  owed : List Bytes
  taken : List Bytes
  next : Profile
  seats : List (Bytes × Seat)
  loads : List (Bytes × Profile)
  work : Option (Relay × Order × Seat)
  task : Option (List ℕ × Bytes)
  run : Option Live
inductive Next | list (messages : List Bytes) | step (messages : List Bytes) | signed (sig : Bytes) | empty (kits : Bool)
abbrev Move (α : Type) := Except Abort α × Board
def fresh (k : Profile) : Board := ⟨⟨0, 0, [0, 0], 0, 0⟩, if k.chain then (3, 3) else (1, 1), [], [], [], List.replicate k.terms.n.val [], [], k, [], [],
  none, none, none⟩
/-- The relay has sent its last replies, and its last digest. -/
def Ended (r : Relay) : Prop := r.stopped = false ∧ r.round.val = rounds r.plan
def lastOf (r : Relay) : Bytes := bytes r.view.val
/-- The bytes of the first n entries. -/
def ahead : ℕ → Bytes → ℕ
  | 0, _ => 0
  | n + 1, b => if b = [] then 0 else let len := if byteAt b 0 = 7 then 44 else 11; len + ahead n (b.drop len)
/-- T answers of this length, or some bytes less at the keepers. -/
def Sizes (p : Profile) (m : List Bytes) (len less : ℕ) : Prop :=
  m.length = p.t.val ∧ ∀ j < m.length, m[j]!.length = len - if j ≤ p.terms.f.val then less else 0
def cutAt (b : Bytes) (i len : ℕ) : Bytes := (b.drop i).take len
/-- The signature, where z is the response less its public part, if the format holds and Verify accepts. -/
def signature (g : Group) (μ : Bytes) (z : Vec 5 Fq) (y : Taken) : Option Bytes :=
  (Fips204.assemble ml65 real used (bytes g.pk.val) y.ct (ofVec fun i => z i + (y.shift.getD i 0 : ℕ)) (ofVec fun i => ((y.w₁.getD i 0 : ℕ) : ℤ))).filter
    fun sig => verifyMu ml65 real used (bytes g.pk.val) μ sig = some true
/-- Attempt a of the batch with the last digest γ. -/
def keptAt (g : Group) (p : Profile) (γ : Bytes) (m : List Bytes) (a : ℕ) : Except Abort (Ident × Held) := do
  let x ← addParts g p a (m.mapIdx fun j y => cutAt y (∑ i ∈ Finset.range a, commitBytes p i j) (commitBytes p a j))
  let w := List.ofFn fun i => (x.2 i).val
  pure ((γ, a), ⟨List.ofFn fun i => (x.1 i).val, w, attemptDigest (γ, a) (pack 14 w), p.terms.slots.val⟩)

namespace Board
variable (g : Group) (b : Board)
/-- These preparers are owed a Drop. -/
def owe (γ : Bytes) (p : Profile) : Board := { b with owed := b.owed.mapIdx fun j o => if j ∈ membersOf p then o ++ entry 6 (γ, 0) [] else o }
/-- The same for a batch in stock, whose seat is forgotten. -/
def oweDrop (γ : Bytes) : Board := ((b.seats.findIdx? (·.1 = γ)).bind fun i => b.seats[i]?.map (i, ·)).elim b fun x =>
  { b with seats := b.seats.eraseIdx x.1 }.owe γ x.2.2.profile
def forget (γ : Bytes) : Board :=
  { b with attempts := b.attempts.filter (·.1.1 ≠ γ), coins := b.coins.filter (·.1 ≠ γ), kits := b.kits.filter (·.1 ≠ γ) }.oweDrop γ
/-- What these holders are owed, up to 1,024 entries each. -/
def pay (l : List ℕ) : List Bytes × Board :=
  (l.map fun j => b.owed[j]!.take (ahead 1024 b.owed[j]!), { b with owed := b.owed.mapIdx fun j o => if j ∈ l then o.drop (ahead 1024 o) else o })
/-- The end of a list, with the keys for the locks of the position that passed or with none. Later attempts are free again and go first, and a
batch that is used up is dropped. -/
def ends (f : Live) (keys : Option Bytes) : Board :=
  let S := if g.profile.chain ∨ f.opened = 0 then b.task.elim [] (·.1) else []
  let e (i : ℕ) := keys.elim (entry 4 f.coin []) fun k => entry 7 f.coin (le 1 (f.opened - 1) ++ cutAt k (32 * i) 32)
  let keep := if keys.isSome then f.opened else f.positions.length
  let b := { b with owed := S.zipIdx.foldl (fun o x => o.modify x.1 (· ++ e x.2)) b.owed
                    counts := { b.counts with spent := List.zipWith (· + ·) b.counts.spent [keep, f.positions.length] }
                    attempts := (f.positions.drop keep).map (fun x => (x.1, x.2.1)) ++ b.attempts }
  (f.positions.reverse.flatMap fun x => [x.1.1, x.2.2.1]).eraseDups.foldl (init := b) fun b γ =>
    if (∃ x ∈ b.attempts, x.1.1 = γ) ∨ ∃ x ∈ b.kits, x.1 = γ then b else { b with coins := b.coins.filter (·.1 ≠ γ) }.oweDrop γ
def abandon : Board := b.run.elim b ({ b with run := none }.ends g · none)
/-- A digest with these first eight bytes was taken before. -/
def Took (γ : Bytes) : Prop := ∃ x ∈ b.taken, γ.take 8 <+: x
/-- The batch in work is given up. Under a taken short name no Drop is owed, here and in committed, so holders that have forgotten this name can keep the
batch until they discard. -/
def fail : Board := b.work.elim b fun w => let b := { b with work := none }
  if Ended w.1 ∧ ¬ b.Took (lastOf w.1) then b.owe (lastOf w.1) w.2.2.profile else b
def unload (γ : Bytes) : Board := ((b.loads.findIdx? (·.1 = γ)).bind fun i => b.loads[i]?.map (i, ·)).elim b fun x =>
  let b := b.abandon g
  let b := if ∃ w ∈ b.work, Attempts w.2.1 ∧ bytes w.2.2.load.val = γ then b.fail else b
  (b.seats.filter (bytes ·.2.load.val = γ)).foldl (fun b s => b.forget s.1) ({ b with loads := b.loads.eraseIdx x.1 }.owe γ x.2.2)
def prune (live : List ℕ) : Board :=
  let b := b.abandon g
  let few (p : Profile) := ((List.range g.profile.terms.n.val).filter fun j => j ∈ live ∧ j ∈ membersOf p).length < p.t.val
  (b.loads.filter (few ·.2)).foldl (fun b x => b.unload g x.1) ((b.seats.filter (few ·.2.profile)).foldl (fun b x => b.forget x.1) b)
/-- The load for the next batch of attempts. -/
def load : Option Bytes :=
  ((b.loads.find? fun x => x.2.terms.slots = b.next.terms.slots ∧ ∀ j ∈ membersOf b.next, j ∈ membersOf x.2).map (·.1)).or
    (if g.profile.absent then none else some (zeros 64))
def seat (o : Order) : Option Seat := (if Attempts o then b.load g else some (zeros 64)).map fun γ => ⟨b.next, arr 64#usize (fix _ γ)⟩

/-- The commitments for all preparers, and the new items. -/
def add (γ : Bytes) (o : Order) (s : Seat) (m : List Bytes) : Except Abort (Bytes × Board) := do
  let p := s.profile
  let count := if o.kits then 0 else o.count.val
  test (¬ b.Took γ) .Used
  test (m.length = p.terms.n.val ∧ ∀ j < p.terms.n.val, m[j]!.length = ∑ a ∈ Finset.range count, commitBytes p a j) .Malformed
  let all ← (List.range count).mapM (keptAt g p γ m)
  pure (γ.take 8 ++ all.flatMap (pack 14 ·.2.w), { b with
    attempts := b.attempts ++ all, coins := b.coins ++ all.map (·.1), kits := b.kits ++ (List.range (o.count.val - count)).map (γ, ·)
    taken := b.taken ++ [γ], loads := b.loads ++ (if Loads o then [(γ, p)] else []), seats := b.seats ++ if Loads o then [] else [(γ, s)] })
def committed (m : List Bytes) : Move Bytes :=
  let b' := { b with work := none }
  match b.work.filter (Ended ·.1) with
  | none => (.error .Order, b')
  | some (r, o, s) => match b'.add g (lastOf r) o s m with
    | .ok x => (.ok x.1, x.2)
    | .error e => (.error e, if e = .Used then b' else b'.owe (lastOf r) s.profile)

/-- All signers hold the items of this batch. -/
def Serving (S : List ℕ) (γ : Bytes) : Prop := ∃ s ∈ b.seats, s.1 = γ ∧ ∀ j ∈ S, j ∈ membersOf s.2.profile
/-- The list without its first n items that meet the test. -/
def without {α : Type} (c : α → Bool) : ℕ → List α → List α
  | n + 1, x :: l => if c x then without c n l else x :: without c (n + 1) l
  | _, l => l
/-- A new list on the message in work, on the first items that serve. -/
def resume : Move Next := match b.task, b.run with
  | some (S, μ), none =>
    let p := g.profile
    let attempts := (b.attempts.filter (b.Serving S ·.1.1)).take b.schedule.1
    let positions := List.zipWith (fun x y => (x.1, x.2, y)) attempts (b.kits.filter (b.Serving S ·.1))
    let coin := b.coins.find? (b.Serving S ·.1)
    match coin.filter fun _ => positions ≠ [] with
    | none => (if ∀ j ∈ S, j ∈ membersOf b.next then .ok (.empty (attempts ≠ [] ∧ coin.isSome)) else .error .Order, b)
    | some coin =>
      let list := (if p.chain then entry 0 coin [] else le 1 0) ++ positions.flatMap (fun x => nameBytes 8 x.1 ++ nameBytes 8 x.2.2) ++ setBytes p S
      let x := b.pay S
      (.ok (.list (x.1.map (· ++ list))), { x.2 with
        attempts := without (b.Serving S ·.1.1) positions.length b.attempts, kits := without (b.Serving S ·.1) positions.length b.kits
        coins := without (b.Serving S ·.1) 1 b.coins, counts := { b.counts with lists := b.counts.lists + 1 }
        run := some ⟨coin, positions, listDigest g (setBytes p S) μ coin (positions.map fun x => (x.2.1.d, x.2.2)), [], [], 0, 0⟩ })
  | _, _ => (.error .Order, b)
def begin (S : List ℕ) (ctx M : Bytes) : Move Next := match muOf g ctx M with
  | none => (.error .Malformed, b)
  | some μ => if Rising g.profile.terms.n.val S ∧ S.length = g.profile.t.val then { b.abandon g with task := some (S, μ) }.resume g
    else (.error .Order, b)

variable (S : List ℕ) (μ : Bytes) (f : Live) (m : List Bytes)
/-- Number for all signers, or none inside if Pick fails. -/
def number : Try (Option (List Bytes × Live)) := do
  need (Sizes g.profile m 32 0) .Malformed
  let κ := xorAt m 0 32
  let found ← drawn (f.positions.zipIdx.foldlM (init := some []) fun l x =>
    l.elim (some none) fun l => (pickAt g μ κ f.d x.2 x.1.2.1.w).map (·.map fun y => l ++ [takenOf y]))
  pure (found.map fun picks =>
    (List.replicate m.length (entry 1 f.coin κ), { f with picks, d := numberDigest f.d κ (picks.flatMap Taken.bytes) }))
/-- Release for all signers. -/
def release : Except Abort (List Bytes × Live) := do
  let p := g.profile
  let (t, c, n) := (p.t.val, p.terms.f.val, f.positions.length)
  test (if p.absent then Sizes p m (32 * t + 64 * n) 0 else Sizes p m (32 * (t + c + 1) + 64 * n) 32) .Malformed
  let key (j : ℕ) := cutAt (xorAt m 0 (32 * t)) (32 * j) 32
  let tail (j : ℕ) := wrapped f.d S[j]! (key j) (m[j]!.drop (32 * t))
  let points (i : ℕ) := (List.range (c + 1)).map fun j => pointNo (tail j) i
  let asked := min b.schedule.2 n
  let head := entry 2 f.coin (if p.chain then le 1 asked else [])
  let read := (List.range n).flatMap fun i => if p.absent then polynomialBytes p S (points i) else le 8 (traceOf (inSlot p S (points i)))
  let macs (k : ℕ) := xorAll (((List.range t).filter (· ≠ k)).map fun j => cutAt (tail j) (64 * n + 32 * if k < j then k else k - 1) 32)
  pure ((List.range t).map fun j => head ++ if p.absent then key j ++ read else
      read ++ if j ≤ c then (givenTo p j).flatMap (fun l => (tail l).take (64 * n)) ++ macs j else [],
    { f with asked, chains := f.chains ++ (List.range t).map (fun j => chainStart f.d S[j]! (key j)), d := releaseDigest f.d asked read })
/-- The profile on the slots of position i. -/
def onAt (i : ℕ) : Profile := onSlots g.profile ((f.positions[i]?.map (·.2.1.slots)).getD 1)
/-- The next body, from place a of the answers on. A pass gives the keys, in a chain whose points fit, and the signature if it is valid. -/
def opens (a : ℕ) : Option (Option Bytes × Option Bytes) × Live × Board :=
  let i := f.opened
  let p := onAt g f i
  let parts := m.mapIdx fun j x => let y := cutAt x a (bodyBytes p); if p.chain then hidden f.d i S[j]! f.chains[j]! y else y
  let keys := xorAt parts 0 (termsBytes p)
  let points := parts.mapIdx fun j x => locked f.d i S[j]! (cutAt keys (32 * j) 32) (x.drop (termsBytes p))
  let c := { b.counts with tested := b.counts.tested + 1 }
  match response p S points ((f.positions[i]?.map (·.2.1.e)).getD []) with
  | some z => (some (if p.chain ∧ OnDegree p S points then some keys else none, f.picks[i]?.bind (signature g μ z)), { f with opened := i + 1 },
      { b with counts := { c with passed := c.passed + 1 } })
  | none =>
    let moved := f.chains.mapIdx fun j ch => chainNext ch (cutAt keys (32 * (p.t.val + j)) 32)
    (none, { f with opened := i + 1, chains := if p.chain then moved else f.chains }, { b with counts := c })
/-- Opens n bodies in order, up to a pass. -/
def opensAll : ℕ → ℕ → Live → Board → Option (Option Bytes × Option Bytes) × Live × Board
  | 0, _, f, b => (none, f, b)
  | n + 1, a, f, b => match b.opens g S μ f m a with
    | (none, f', b) => opensAll n (a + bodyBytes (onAt g f f.opened)) f' b
    | x => x
/-- The bodies that the last step asked for. -/
def bodies : Move Next :=
  if Sizes g.profile m (∑ i ∈ Finset.range f.asked, bodyBytes (onAt g f (f.opened + i))) 0 then
    match opensAll g S μ m f.asked 0 f { b with counts := { b.counts with bodies := b.counts.bodies + f.asked } } with
    | (some (keys, some sig), f, b) => (.ok (.signed sig), { b.ends g f keys with task := none })
    | (some (keys, none), f, b) => (b.ends g f keys).resume g
    | (none, f, b) =>
      let asked := min b.schedule.2 (f.positions.length - f.opened)
      if asked = 0 then (b.ends g f none).resume g else (.ok (.step (List.replicate g.profile.t.val (entry 3 f.coin (le 1 asked)))),
        { b with run := some { f with asked, d := releaseDigest f.d asked [] } })
  else (.error .Malformed, b.ends g f none)
end Board
/-- A round on the answers of the signers. A refusal closes the list. -/
def Board.round (g : Group) (b : Board) (m : List Bytes) : Option (Move Next) := match b.task, b.run with
  | some (S, μ), some f =>
    let b := { b with run := none }
    if 0 < f.asked then some (b.bodies g S μ f m) else
    (if f.picks = [] then Board.number g μ f m else some <$> sure (b.release g S f m)).run.map fun
      | .ok (some x) => (.ok (.step x.1), { b with run := some x.2 })
      | .ok none => (b.ends g f none).resume g
      | .error e => (.error e, b.ends g f none)
  | _, _ => some (.error .Order, b)

/-! ## Readings -/
def held (k : coordinator.Kept) : Held := ⟨nats k.e.val, nats k.w.val, bytes k.d.val, k.slots.val⟩
def live (r : coordinator.Run) : Live := ⟨ident r.coin, r.positions.val.map fun x => (ident x.1, held x.2.1, ident x.2.2), bytes r.d.val,
  r.picks.val.map taken, digests r.chains, r.opened.val, r.asked.val⟩
def board (c : Coordinator) : Board :=
  ⟨⟨c.counts.lists.val, c.counts.bodies.val, nats c.counts.spent.val, c.counts.tested.val, c.counts.passed.val⟩, (c.schedule.1.val, c.schedule.2.val),
    c.attempts.val.map fun x => (ident x.1, held x.2), c.coins.val.map ident, c.kits.val.map ident, owned c.owed.val, digests c.taken, c.next,
    c.seats.val.map fun x => (bytes x.1.val, x.2), c.loads.val.map fun x => (bytes x.1.val, x.2), c.work,
    c.task.map fun t => (nats t.1.val, bytes t.2.val), c.run.map live⟩
def next : coordinator.Turn → Next
  | .List m => .list (owned m.val) | .Step m => .step (owned m.val) | .Signed s => .signed (bytes s.val) | .Empty k => .empty k
/-- Whole entries. -/
inductive Entered : Bytes → Prop
  | nil : Entered []
  | more e b : e ≠ [] → e.length = (if byteAt e 0 = 7 then 44 else 11) → Entered b → Entered (e ++ b)
def FitKept (k : Profile) (h : Held) : Prop := (h.e.length = 1280 ∧ ∀ x ∈ h.e, x < q) ∧ (h.w.length = 1536 ∧ ∀ x ∈ h.w, x < 2 ^ 14) ∧
  1 ≤ h.slots ∧ h.slots ≤ k.terms.slots.val
structure FitLive (k : Profile) (f : Live) : Prop where
  positions : 1 ≤ f.positions.length ∧ f.positions.length ≤ 16 ∧ ∀ x ∈ f.positions, FitKept k x.2.1
  picks : (f.picks = [] ∨ f.picks.length = f.positions.length) ∧ ∀ y ∈ f.picks, y.Fit
  steps : if f.asked = 0 then f.opened = 0 ∧ f.chains = [] else
    f.picks ≠ [] ∧ f.opened + f.asked ≤ f.positions.length ∧ f.chains.length = k.t.val
structure FitBoard (k : Profile) (b : Board) : Prop where
  schedule : 1 ≤ b.schedule.1 ∧ b.schedule.1 ≤ 16 ∧ 1 ≤ b.schedule.2
  attempts : ∀ x ∈ b.attempts, FitKept k x.2
  owed : b.owed.length = k.terms.n.val ∧ ∀ o ∈ b.owed, Entered o
  parts : Part k b.next ∧ (∀ s ∈ b.seats, Part k s.2.profile) ∧ (∀ s ∈ b.loads, Part k s.2) ∧ 
    ∀ w ∈ b.work, LargeEngine.Formed w.1.plan ∧ Bounded w.2.1 ∧ Part k w.2.2.profile
  task : ∀ t ∈ b.task, Rising k.terms.n.val t.1 ∧ t.1.length = k.t.val
  run : ∀ f ∈ b.run, b.task.isSome ∧ FitLive k f
/-- The coordinator holds its group, the table of offsets, the expanded public key and a board in shape. -/
structure FitDesk (c : Coordinator) : Prop where
  fixed : FitGroup c.group ∧ c.group.profile.few = false ∧ HasTable c.table c.group ∧ c.verifier.set = .MlDsa65 ∧ IsPublic c.verifier (bytes c.group.pk.val)
  fit : FitBoard c.group.profile (board c)
/-- c' holds the board b', and the call has changed nothing else. -/
def Moved (c c' : Coordinator) (b' : Board) : Prop := FitDesk c' ∧ board c' = b' ∧ c'.group = c.group ∧ c'.table = c.table ∧
  c'.verifier = c.verifier ∧ c'.without = c.without
/-- The call gives the answer x.1 in the reading ρ, and moves to the board x.2. -/
def Gave {α β : Type} (ρ : α → β) (c : Coordinator) (x : Move β) (r : core.result.Result α Abort × Coordinator) : Prop :=
  Matches (ρ · = ·) r.1 x.1 ∧ Moved c r.2 x.2
/-- Counts lie under 2^63, and lists and debts under 2^32. -/
def Small (b : Board) : Prop := (∀ x ∈ [b.counts.lists, b.counts.bodies, b.counts.tested, b.counts.passed] ++ b.counts.spent, x < 2 ^ 63) ∧
  (∀ n ∈ [b.attempts.length, b.coins.length, b.kits.length, b.taken.length, b.seats.length, b.loads.length], n < 2 ^ 32) ∧ ∀ o ∈ b.owed, o.length < 2 ^ 32
abbrev sent (v : alloc.vec.Vec U8) : Bytes := bytes v.val

/-! ## Claims -/
variable [X : frazil.Ext]
/-- **A new coordinator, and the calls that read or set fields.** The reading of a board loses nothing. -/
def Fields : Prop := (∀ c c', board c = board c' → c' = { c with group := c'.group, table := c'.table, verifier := c'.verifier, without := c'.without }) ∧
  (Real X → (∀ g, FitGroup g → Coordinator.new g ⦃ r => match r with
    | .Ok c => FitDesk c ∧ board c = fresh g.profile ∧ c.group = g ∧ c.without.val = 0
    | .Err e => e = .Order ∧ g.profile.few ⦄) ∧
  ∀ c, FitDesk c → let b := board c; let k := c.group.profile
    (∀ l w : Usize, Coordinator.reschedule c l w ⦃ Gave id c (if 1 ≤ l.val ∧ 1 ≤ w.val ∧ l.val ≤ (if k.chain then 16 else 1) then
      (.ok (), { b with schedule := (l.val, w.val) }) else (.error .Order, b)) ⦄) ∧
    Coordinator.free c ⦃ r => nats r.val = [b.attempts.length, b.kits.length] ⦄ ∧
    (∀ (m : Slice Usize) (slots : Usize), Coordinator.seat c m slots ⦃ Gave id c (((among k (nats m.val) slots.val).filter fun _ => k.absent).elim
      (.error .Order, b) fun p => (.ok (), { b with next := p })) ⦄) ∧
    Coordinator.load c ⦃ r => r.map (bytes ·.val) = b.load c.group ⦄ ∧
    Coordinator.ask c ⦃ r c' => owned r.val = (b.pay (membersOf b.next)).1 ∧ Moved c c' (b.pay (membersOf b.next)).2 ⦄ ∧
    Coordinator.discard c ⦃ c' => Moved c c' { fresh k with counts := b.counts, schedule := b.schedule, taken := b.taken, next := b.next } ⦄)

/-- **Batches,** on all salts and messages, where plan and relay return and the relay keeps a plan with the engine's rules of shape. -/
def Batches : Prop := Real X → ∀ c (m : Messages), FitDesk c → Small (board c) → let b := board c; let g := c.group
  (∀ o, match b.seat g o with
    | none => Coordinator.request c o m ⦃ r c' => r = .Err .Order ∧ c' = c ⦄
    | some s => if m.val.length = s.profile.terms.n.val ∧ ∀ x ∈ m.val, x.val.length = 64 then
        ∃ q : Request, q.kid = g.kid ∧ q.setup = g.setup ∧ bytes q.body.val = bodyOf g.profile o s ∧ digests q.salts = owned m.val ∧
        ∀ x, batch.plan s.profile o = .ok x → match x with
          | .Err e => Coordinator.request c o m ⦃ r c' => r = .Err e ∧ c' = c ⦄
          | .Ok P => ∀ y, Relay.new P q = .ok y → (∀ R, y = .Ok R → LargeEngine.Formed R.plan) → Coordinator.request c o m ⦃ Gave sent c (match y with
            | .Ok R => (.ok (requestBytes q), { b with work := some (R, o, s) })
            | .Err e => (.error e, b)) ⦄
      else Coordinator.request c o m ⦃ r c' => r = .Err .Malformed ∧ c' = c ⦄) ∧
  (match b.work with
    | none => Coordinator.batch c m ⦃ r c' => r = .Err .Order ∧ c' = c ⦄
    | some (R, w) => ∀ x R', Relay.impl.round R m = .ok (x, R') → LargeEngine.Formed R'.plan → Coordinator.batch c m ⦃ r c' => Moved c c' { b with work := some (R', w) } ∧
      match r, x with
      | .Ok r, .Ok x => r.1 = x ∧ (r.2 = true ↔ Ended R')
      | .Err e, .Err e' => e = e'
      | _, _ => False ⦄) ∧
  Coordinator.committed c m ⦃ Gave sent c (b.committed g (owned m.val)) ⦄ ∧ Coordinator.fail c ⦃ c' => Moved c c' b.fail ⦄

/-- **Lists that end, and batches and loads that are dropped.** -/
def Drops : Prop := Real X → ∀ c, FitDesk c → Small (board c) → let b := board c
  Coordinator.abandon c ⦃ c' => Moved c c' (b.abandon c.group) ⦄ ∧
  (∀ γ : Digest, Coordinator.unload c γ ⦃ c' => Moved c c' (b.unload c.group (bytes γ.val)) ⦄) ∧
  ∀ l : Slice Usize, Coordinator.prune c l ⦃ c' => Moved c c' (b.prune c.group (nats l.val)) ⦄

/-- **Signing,** on all signers, messages and answers. -/
def Signing : Prop := Real X → ∀ c, FitDesk c → Small (board c) → let b := board c
  Coordinator.resume c ⦃ Gave next c (b.resume c.group) ⦄ ∧
  (∀ (S : Slice Usize) (ctx M : Slice U8), Coordinator.begin c S ctx M ⦃ Gave next c (b.begin c.group (nats S.val) (bytes ctx.val) (bytes M.val)) ⦄) ∧
  ∀ (m : Messages) x, b.round c.group (owned m.val) = some x → Coordinator.round c m ⦃ Gave next c x ⦄

end Refine.FrazilLarge.Desk
