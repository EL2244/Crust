import Refine.OutsideTables.Statement.Coordinator
/-! # The coordinator's code holds the board -/
noncomputable section
namespace Refine.OutsideTables.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.key (Record)
open outside_tables.coordinator (Coordinator)
open seed_engine.relay (Relay)
open Common (Bytes)
open Refine.Mldsa (IsPublic)
open Refine.SeedEngine.Large (P)
open Refine.Frazil (IsChosen HasTable Serves)
open Refine.Frazil.Desk (batchName)

/-! ## Readings -/
def items (v : alloc.vec.Vec view.Name) : List Item := v.val.map item
def IsStored (p : Profile) (s : coordinator.Batch) (x : Stored) : Prop :=
  bytes s.rid.val = x.rid ∧ s.order = x.order ∧ IsHanded p s.handed x.handed ∧ s.left.val = x.left
def IsPool (s : coordinator.Pool) (x : Pool) : Prop := s.signers.val = x.S ∧ HasKey s.key x.key ∧
  s.free.val.map items = [x.attempts, x.kits, x.coins] ∧ bytes s.owed.val = x.owed.flatten
structure IsLive (p : Profile) (r : coordinator.Run) (f : Live) : Prop where
  names : r.pool.val = f.pool ∧ item r.coin = f.coin ∧ r.positions.val.map (·.val.map item) = f.positions.map fun x => [x.1, x.2]
  told : bytes r.first.val = f.first ∧ bytes r.seeds.val = f.seeds ∧ bytes r.owed.val = f.owed.flatten
  picks : List.Forall₂ (fun x y => IsChosen x y ∧ Picked x.pick y) r.picks.val f.picks
  sums : nats r.numbers.val = f.numbers ∧ List.Forall₂ (Has (4, 1)) r.checks.val f.checks ∧
    Option.Rel (Has (6 * keepers p, 2 * keepers p)) r.pass f.pass ∧ nats r.response.val = f.response
  asked : nats r.asked.val = [f.opened, f.answered] ∧ r.last.val.map (fun x => (x.1.val, x.2.val)) = f.last
def tally (c : coordinator.Counts) : Tally := ⟨c.lists.val, c.masked.val, c.tested.val, c.passed.val, nats c.spent.val⟩
def next : coordinator.Turn → Next
  | .List m => .list (bytes m.val) | .Step m => .step (bytes m.val) | .Signed s => .signed (bytes s.val) | .Empty => .empty

/-- An owed entry is a Show, a Close or a Spend of its length. -/
def Owed (p : Profile) (e : Bytes) : Prop := ∃ kind ∈ [6, 7, 8], (e.getD 0 0).val = kind ∧ e.length = 12 + toldBytes p kind
/-- The ranges of a list that waits for answers. It has asked for List alone, for Respond after a pass, or for no Answer or an Answer with or
without Respond, and then for Open and Mask at the positions whose sums are missing. -/
structure FitLive (p : Profile) (f : Live) : Prop where
  order : f.answered ≤ f.checks.length ∧ f.checks.length ≤ f.opened ∧ f.opened ≤ f.numbers.length ∧ f.numbers.length ≤ f.picks.length ∧
    f.picks.length ≤ f.positions.length ∧ 1 ≤ f.positions.length ∧ f.positions.length ≤ 16
  numbers : ∀ x ∈ f.numbers, x < P
  owed : f.owed.length ≤ 255 ∧ ∀ e ∈ f.owed, Owed p e
  first : if f.seeds = [] then f.last = [(0, 0)] ∧ f.picks = [] ∧ f.pass = none else f.seeds.length = 32 * keepers p ∧ f.last ≠ [] ∧
    ∃ head, f.last = head ++ (List.range' f.checks.length (f.opened - f.checks.length)).map (3, ·) ++
        (List.range' f.numbers.length (f.picks.length - f.numbers.length)).map (2, ·) ∧
      if f.pass = none then head = [] ∨ 0 < f.answered ∧ (head = [(4, f.answered - 1)] ∨ head = [(4, f.answered - 1), (5, f.answered - 1)])
      else 0 < f.answered ∧ f.last = [(5, f.answered - 1)]
/-- The items that are free or listed, each with its pool. -/
def Board.unspent (b : Board) : List (ℕ × Item) := (b.pools.zipIdx.flatMap fun x => (x.1.attempts ++ x.1.kits ++ x.1.coins).map (x.2, ·)) ++
  b.run.elim [] fun f => (f.coin :: f.positions.flatMap fun x => [x.1, x.2]).map (f.pool, ·)
/-- The books agree. No item is free or listed twice. Each such item has its kind and lies in a held batch of the signers of its pool,
and each batch counts these items. -/
structure FitBoard (p : Profile) (b : Board) : Prop where
  plain : Suits b.schedule ∧ b.turn < p.m.val ∧ b.counts.spent.length = 3 ∧ ∀ w ∈ b.work, Fits p w.1
  pools : (b.pools.map (·.S)).Nodup ∧ ∀ x ∈ b.pools, Admitted p x.S ∧ (∀ e ∈ x.owed, Owed p e) ∧
    (∀ y ∈ x.attempts, y.kind = 0) ∧ (∀ y ∈ x.kits, y.kind = 1) ∧ ∀ y ∈ x.coins, y.kind = 2
  batches : (b.batches.map (·.rid)).Nodup ∧ ∀ s ∈ b.batches, Fits p s.order ∧ 0 < s.left ∧ s.left = b.unspent.countP (·.2.rid = s.rid) ∧
    s.handed.attempts.length = count s.order 0 ∧ s.handed.kits.length = count s.order 1 ∧ s.handed.coins.length = count s.order 2
  items : (b.unspent.map (·.2)).Nodup ∧ ∀ x ∈ b.unspent, ∃ s ∈ b.batches, s.rid = x.2.rid ∧ x.2.index < count s.order x.2.kind ∧
    ∃ y ∈ b.pools[x.1]?, y.S = s.order.signers.val
  message : ∀ x ∈ b.message, x.1 < b.pools.length
  run : ∀ f ∈ b.run, FitLive p f ∧ (∃ μ, b.message = some (f.pool, μ)) ∧ f.coin.kind = 2 ∧ ∀ x ∈ f.positions, x.1.kind = 0 ∧ x.2.kind = 1
/-- The coordinator holds its record, the table of offsets, the expanded public key and the board b. -/
structure At (c : Coordinator) (b : Board) : Prop where
  fixed : FitRecord c.record ∧ Serves c.terms c.record.profile.inner ∧ HasTable c.table c.record.group ∧ c.verifier.set = .MlDsa65 ∧
    IsPublic c.verifier (bytes c.record.group.pk.val)
  plain : b.schedule = c.schedule ∧ b.counts = tally c.counts ∧ b.turn = c.turn.val ∧
    b.work = c.work.map (fun w => (w.1, bytes w.2.1.val, w.2.2)) ∧ b.message = c.message.map fun t => (t.1.val, bytes t.2.val)
  pools : List.Forall₂ IsPool c.pools.val b.pools
  batches : List.Forall₂ (IsStored c.record.profile) c.batches.val b.batches
  run : Option.Rel (IsLive c.record.profile) c.run b.run
  fit : FitBoard c.record.profile b
/-- c' holds the board b', and the call has changed nothing else. -/
def Moved (c c' : Coordinator) (b' : Board) : Prop :=
  At c' b' ∧ c'.record = c.record ∧ c'.terms = c.terms ∧ c'.table = c.table ∧ c'.verifier = c.verifier ∧ c'.without = c.without
/-- The call gives the answer x.1 in the reading ρ, and moves to the board x.2. -/
def Gave {α β : Type} (ρ : α → β) (c : Coordinator) (x : Move β) (r : Outcome α × Coordinator) : Prop := Matches (ρ · = ·) r.1 x.1 ∧ Moved c r.2 x.2
/-- Counts lie under 2^62, and the numbers of pools, batches, free items and owed entries under 2^32. -/
def Small (b : Board) : Prop := (∀ x ∈ [b.counts.lists, b.counts.masked, b.counts.tested, b.counts.passed] ++ b.counts.spent, x < 2 ^ 62) ∧
  b.pools.length < 2 ^ 32 ∧ b.batches.length < 2 ^ 32 ∧
    ∀ x ∈ b.pools, x.owed.length < 2 ^ 32 ∧ x.attempts.length < 2 ^ 32 ∧ x.kits.length < 2 ^ 32 ∧ x.coins.length < 2 ^ 32

/-! ## Claims -/
variable [X : Ext]
/-- **A new coordinator, and the calls that read or set a field.** -/
def Fields : Prop := ∀ aes, Standard X aes →
  (∀ g t s, FitRecord g → Coordinator.new g t s ⦃ r => match r with
    | .Ok c => At c { schedule := s } ∧ c.record = g ∧ c.terms = t
    | .Err e => e = .Order ∧ ¬ (Serves t g.profile.inner ∧ Suits s) ⦄) ∧
  ∀ c b, At c b → Coordinator.impl.schedule c = .ok b.schedule ∧
    (∀ s, Coordinator.reschedule c s ⦃ Gave id c (if Suits s then (.ok (), { b with schedule := s }) else (.error .Order, b)) ⦄) ∧
    Coordinator.fail c ⦃ (Moved c · { b with work := none }) ⦄ ∧ Coordinator.discard c ⦃ (Moved c · b.discard) ⦄ ∧
    (Small b → ∀ (S : U64) (attempts : Usize) short, Coordinator.order c S attempts short ⦃ r =>
      match ((b.poolOf S.val).bind (b.pools[·]?)).filter fun _ => attempts.val ≤ 128 with
      | none => r = .Err .Order
      | some x => ∃ o, r = .Ok o ∧ nats o.counts.val = b.usual c.record x attempts.val ∧ o.short = short ∧ o.turn.val = b.turn ∧ o.signers = S ∧
          (Fits c.record.profile o ∨ count o 0 + count o 1 = 0) ⦄)

/-- **Enrolments and batches.** The plan and the calls new, round and ended of the relay are taken as they return. All else returns on
all salts and messages. -/
def Batches : Prop := ∀ aes, Standard X aes → ∀ c b, At c b → Small b → ∀ m : Messages, let g := c.record; let p := g.profile; let m' := owned m.val
  (∀ S : U64, Coordinator.enrolled c S m ⦃ Gave id c (b.enrolled g S.val m') ⦄ ∧
    Coordinator.retire c S ⦃ Gave (owned ·.val) c (b.retire S.val) ⦄) ∧
  (∀ o, if m'.length ≠ p.m.val + p.t.val ∨ ¬ Fits p o ∨ b.poolOf o.signers.val = none then Coordinator.request c o m = .ok (.Err .Order, c)
    else if ∃ x ∈ m', x.length ≠ 64 then Coordinator.request c o m = .ok (.Err .Malformed, c) else
      let request := Board.requestFor g o m'
      ∀ x, frazil.batch.plan p.inner c.terms (inner o) = .ok x → match x with
        | .Err e => Coordinator.request c o m = .ok (.Err e, c)
        | .Ok plan => ∀ (id : Digest) R, bytes id.val = batchName request → Relay.new plan id = .ok R →
          Coordinator.request c o m ⦃ Gave (bytes ·.val) c (.ok request, { b with work := some (o, batchName request, R) }) ⦄) ∧
  match b.work with
  | none => Coordinator.batch c m = .ok (.Err .Order, c) ∧ Coordinator.handed c m = .ok (.Err .Order, c)
  | some (o, id, R) =>
    (∀ x R' last, Relay.round R m = .ok (x, R') → Relay.ended R' = .ok last → Coordinator.batch c m ⦃ r c' =>
      r = (match x with | .Ok out => .Ok (out, last) | .Err e => .Err e) ∧ Moved c c' { b with work := some (o, id, R') } ⦄) ∧
    ∀ last, Relay.ended R = .ok last → let b := { b with work := none }
      Coordinator.handed c m ⦃ Gave (owned ·.val) c (match if last then b.add g id o m' else .error .Order with
        | .ok y => (.ok y.1, y.2)
        | .error e => (.error e, b)) ⦄

/-- **Lists,** on all messages, and on all answers where no stream runs dry. -/
def Lists : Prop := ∀ aes, Standard X aes → ∀ c b, At c b → Small b →
  (∀ (S : U64) (ctx M : Slice U8), Coordinator.begin c S ctx M ⦃ Gave next c (b.begin c.record S.val (bytes ctx.val) (bytes M.val)) ⦄) ∧
  Coordinator.resume c ⦃ Gave next c (b.resume c.record) ⦄ ∧ Coordinator.abandon c ⦃ (Moved c · (b.abandon c.record)) ⦄ ∧
  ∀ (answers : Messages) x, b.round c.record (owned answers.val) = some x → Coordinator.round c answers ⦃ Gave next c x ⦄

omit X in
/-- **A given signature verifies.** Only a round gives one, and Algorithm 3 accepts it on the context and the message of begin. Round,
resume and abandon set no message. -/
def Verifies : Prop := ∀ g (b : Board), FitRecord g →
  (∀ answers sig b', b.round g answers = some (.ok (.signed sig), b') → b'.message = none ∧ ∀ i ctx M, ctx.length ≤ 255 →
    b.message = some (i, muOf g.group ctx M) → Fips204.verify Fips204.ml65 Fips204.real Mldsa.used (bytes g.group.pk.val) M sig ctx = some (some true)) ∧
  (∀ answers x, b.round g answers = some x → x.2.message = b.message ∨ x.2.message = none) ∧
  (b.resume g).2.message = b.message ∧ (b.abandon g).message = b.message ∧ (∀ sig, (b.resume g).1 ≠ .ok (.signed sig)) ∧
  ∀ S ctx M, (∀ sig, (b.begin g S ctx M).1 ≠ .ok (.signed sig)) ∧
    ((b.begin g S ctx M).2 = b ∨ ctx.length ≤ 255 ∧ ∃ i ∈ b.poolOf S, (b.begin g S ctx M).2.message = some (i, muOf g.group ctx M))

end Refine.OutsideTables.Desk
