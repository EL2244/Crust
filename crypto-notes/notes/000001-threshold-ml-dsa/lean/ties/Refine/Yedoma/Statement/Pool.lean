import Refine.Yedoma.Statement.Items
/-! # What a party holds between batches

Section 7 of specs/yedoma.md: parts, gates and attempts in the order in which the code keeps them, and each call as a
function. Statement.Rules reads a pool as the memory of a party of the model. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.seed_engine (Abort)
open Refine.SeedEngine (Matches Words64)
open Common (Bytes)
open profile (Kind)

/-- A part is free, locked by the batch in work, bound to an attempt or spent. A gate is free, locked by the run in work or spent. -/
inductive Pool.State | free | locked | bound (a : Name) | spent
structure Pool.Held (α : Type) where («name» : Name) (item : α) (state : Pool.State)
/-- An attempt that is not closed: its low part, the name of its K, its F, and whether it has left ready. -/
structure Pool.Attempt where («name» : Name) (low : Low) (kept : Name) (fresh : Part) (started : Bool)
/-- broken tells that the run in work has lost an attempt or an item. -/
structure Pool where (parts : List (Pool.Held Part)) (gates : List (Pool.Held Gate)) (attempts : List Pool.Attempt) (broken : Bool)

/-- The last item takes the place of item i. -/
def swapOut {α : Type} (l : List α) (i : ℕ) : List α := l.getLast?.elim l fun z => (l.set i z).dropLast
/-- A pass from place i on that takes out the items that gone marks, in k steps. It gives what is left and what was taken. -/
def thin {α : Type} (gone : α → Prop) : ℕ → ℕ → List α → List α × List α
  | 0, _, l => (l, [])
  | k + 1, i, l => l[i]?.elim (l, []) fun x =>
    if gone x then ((thin gone k i (swapOut l i)).1, x :: (thin gone k i (swapOut l i)).2) else thin gone k (i + 1) l
def without {α : Type} (gone : α → Prop) (l : List α) : List α × List α := thin gone l.length 0 l
/-- The last and the first place whose item meets p. -/
def lastWith {α : Type} (p : α → Prop) (l : List α) : Option ℕ := ((List.range l.length).filter fun i => ∃ x ∈ l[i]?, p x).getLast?
def firstWith {α : Type} (p : α → Prop) (l : List α) : Option ℕ := ((List.range l.length).filter fun i => ∃ x ∈ l[i]?, p x).head?
/-- The ten bytes of a name, and the names that ten bytes fit. -/
def Name.short (x : Name) : Bytes := (bytes x.batch.val).take 8 ++ le 2 x.index
def Name.Fits (x : Name) (short : Bytes) : Prop :=
  (bytes x.batch.val).take 8 = short.take 8 ∧ x.index = (short.getD 8 0).val + 256 * (short.getD 9 0).val

namespace Pool
def State.of : pool.State → State
  | .Free => .free
  | .Locked => .locked
  | .Bound a => .bound (.of a)
  | .Spent => .spent
def Held.of {α β : Type} (f : α → β) (x : pool.Held α) : Held β := ⟨.of x.name, f x.item, .of x.state⟩
def Attempt.of (x : pool.Attempt) : Attempt := ⟨.of x.name, .of x.low, .of x.kept, .of x.fresh, x.started⟩
def of (x : pool.Pool) : Pool := ⟨x.parts.val.map (.of .of), x.gates.val.map (.of .of), x.attempts.val.map .of, x.broken⟩
def empty : Pool := ⟨[], [], [], false⟩
/-- The place of an item. -/
def find {α : Type} (l : List (Held α)) (x : Name) : Option ℕ := lastWith (·.name = x) l
/-- Item i takes the state s, and all items whose state meets p become free. -/
def mark {α : Type} (l : List (Held α)) (i : ℕ) (s : State) : List (Held α) := l.modify i ({ · with state := s })
def release {α : Type} (p : State → Prop) (l : List (Held α)) : List (Held α) :=
  l.map fun x => if p x.state then { x with state := .free } else x

variable (P : Pool)
def attempt (x : Name) : Option ℕ := lastWith (·.name = x) P.attempts
/-- An item, an attempt or its K has a name in the batch with the last digest g. -/
def Knows (g : Tag) : Prop :=
  (∃ x ∈ P.parts, x.name.batch = g) ∨ (∃ x ∈ P.gates, x.name.batch = g) ∨ ∃ a ∈ P.attempts, a.name.batch = g ∨ a.kept.batch = g
/-- These attempts are closed and left is what remains: their parts F are erased, and their parts K are free if still bound. -/
def closed (left gone : List Attempt) : Pool :=
  { P with attempts := left, broken := P.broken || gone.any (·.started), parts := release (fun s => ∃ a ∈ gone, s = .bound a.name) P.parts }
/-- Closes all attempts that gone marks. -/
def shut (gone : Attempt → Prop) : Pool := P.closed (without gone P.attempts).1 (without gone P.attempts).2
/-- A part with the state s leaves its attempt, which closes. The loss of a spent part breaks the run. -/
def unhook : State → Pool
  | .bound a => (P.attempt a).elim P fun i => P.closed (swapOut P.attempts i) P.attempts[i]?.toList
  | .spent => { P with broken := true }
  | _ => P
/-- The run in work closes: its attempts close, spent items are erased and locked gates are free. -/
def closeRun : Pool :=
  let Q := P.shut (·.started)
  ⟨(without (·.state = .spent) Q.parts).1, release (fun _ => True) (without (·.state = .spent) Q.gates).1, Q.attempts, false⟩
/-- Drops the parts that fit, from place i on and in k steps. -/
def dropParts (short : Bytes) : ℕ → ℕ → Pool → Pool
  | 0, _, P => P
  | k + 1, i, P => P.parts[i]?.elim P fun x =>
    if x.name.Fits short then dropParts short k i (unhook { P with parts := swapOut P.parts i } x.state) else dropParts short k (i + 1) P
/-- Drops all parts and gates and closes all attempts that fit ten bytes. -/
def dropNamed (short : Bytes) : Pool :=
  let Q := dropParts short P.parts.length 0 P
  let (left, gone) := without (·.name.Fits short) Q.gates
  shut { Q with gates := left, broken := Q.broken || decide (∃ x ∈ gone, x.state ≠ .free) } (·.name.Fits short)
/-- The part may be carried as one of kind k. -/
def Serves (x : Held Part) (k : Kind) (preparers online : U32) : Prop :=
  x.item.kind = k ∧ x.item.origin.preparers = preparers ∧ x.item.origin.online = online ∧ x.state ≠ .locked ∧ x.state ≠ .spent
/-- The places of the carried parts of an order, if all are held and serve. -/
def admits (o : Order) (preparers : U32) : Except Abort (List ℕ) :=
  if ∀ c ∈ o.carried, ∃ i ∈ find P.parts c.1, ∃ x ∈ P.parts[i]?, Serves x c.2 preparers o.online
  then .ok (o.carried.filterMap fun c => find P.parts c.1) else .error .Used
/-- Join: these parts leave their attempts and are locked. -/
def lock (places : List ℕ) : Pool := places.foldl (init := P) fun P i =>
  let Q := (P.parts[i]?.map (·.state)).elim P P.unhook
  { Q with parts := mark Q.parts i .locked }
/-- Fail: the locked parts are dropped. -/
def fail : Pool := { P with parts := (without (·.state = .locked) P.parts).1 }
/-- New items, the last one first, with the indexes from first on. -/
def named {α : Type} (g : Tag) (first : ℕ) (s : State) (l : List (Option α)) : List (Held α) :=
  l.zipIdx.reverse.filterMap fun x => x.1.map (⟨⟨g, first + x.2⟩, ·, s⟩)
/-- An attempt takes its F and binds its K. If it has no low part or lacks a part, it is closed at once. -/
def bind (y kept fresh : Name) (low : Option Low) : Pool :=
  let f := (find P.parts fresh).bind (P.parts[·]?)
  let parts := (find P.parts fresh).elim P.parts (swapOut P.parts)
  match low, f, (find parts kept).filter fun i => ∃ x ∈ parts[i]?, x.state = .locked with
  | some low, some f, some i => { P with parts := mark parts i (.bound y), attempts := P.attempts ++ [⟨y, low, kept, f.item, false⟩] }
  | _, _, _ => { P with parts }
/-- Pass: the new items are held, the attempts bind from the last one on, and the other locked parts are free. -/
def pass (o : Order) (made : Outputs) : Pool :=
  let g := made.digest
  let Q := { P with gates := P.gates ++ named g (o.gate 0) .free (made.gates.map some)
                    parts := P.parts ++ named g 0 .locked made.kept ++ named g (o.index .Fresh 0) .locked made.fresh }
  let Q := (made.attempts.zip o.attempts).zipIdx.reverse.foldl (init := Q) fun Q x =>
    Q.bind ⟨g, o.index .Low x.2⟩ (o.nameOf g (x.1.2.1, .Kept)) (o.nameOf g (x.1.2.2, .Fresh)) x.1.1
  { Q with parts := release (· = .locked) Q.parts }
/-- A run starts: its attempts leave ready and its gates are locked. It spends part or gate i. -/
def claim (places locks : List ℕ) : Pool :=
  { P with attempts := places.foldl (·.modify · ({ · with started := true })) P.attempts, gates := locks.foldl (mark · · .locked) P.gates }
def spendPart (i : ℕ) : Pool := { P with parts := mark P.parts i .spent }
def spendGate (i : ℕ) : Pool := { P with gates := mark P.gates i .spent }
/-- The bits of all values, packed. -/
def nearBits (x : Near) : ℕ := 10 * (x.a.length + x.b.length + x.zeta.length) + 64 * (x.lambda.length + x.high.length + x.low.length)
def partBits (x : Part) : ℕ := 23 * (x.y.length * (1 + x.summands.length) + x.own.length) + nearBits x.near
def bits : ℕ := (P.parts.map (partBits ·.item)).sum + (P.gates.map (23 * ·.item.m.length)).sum +
  (P.attempts.map fun a => partBits a.fresh + (nearBits a.low.near + (a.low.w1.map (64 * ·.length)).sum)).sum

/-! ## The invariant -/
/-- Names differ, items have their shapes, a bound part has its attempt, and an attempt has its K unless the run is broken. -/
structure Sound (p : Profile) : Prop where
  names : (P.parts.map (·.name)).Nodup ∧ (P.gates.map (·.name)).Nodup ∧ (P.attempts.map (·.name)).Nodup
  parts : ∀ x ∈ P.parts, x.item.Fits p ∧ ∀ y, x.state = .bound y → ∃ a ∈ P.attempts, a.name = y ∧ a.kept = x.name
  gates : ∀ x ∈ P.gates, x.item.Fits p ∧ ∀ y, x.state ≠ .bound y
  attempts : ∀ a ∈ P.attempts, a.low.Fits p ∧ a.fresh.Fits p ∧ a.fresh.kind = .Fresh ∧
    (∀ x ∈ P.parts, x.name = a.kept → x.item.kind = .Kept ∧ (x.state = .bound a.name ∨ x.state = .spent ∧ a.started)) ∧
    ((∃ x ∈ P.parts, x.name = a.kept) ∨ a.started ∧ P.broken)
/-- Each part that the list names is held, locked and of the listed kind. -/
def Locks (carried : List (Name × Kind)) : Prop :=
  ∀ c ∈ carried, (∃ x ∈ P.parts, x.name = c.1) ∧ ∀ x ∈ P.parts, x.name = c.1 → x.state = .locked ∧ x.item.kind = c.2
def size : ℕ := P.parts.length + P.gates.length + P.attempts.length
/-- Unless Q is broken, it holds all that the run in work reads in P. -/
def Spares (Q : Pool) : Prop := Q.broken = false → P.broken = false ∧ (∀ a ∈ P.attempts, a.started → a ∈ Q.attempts) ∧
  (∀ x ∈ P.gates, x.state ≠ .free → x ∈ Q.gates) ∧ ∀ x ∈ P.parts, x.state = .spent → x ∈ Q.parts
/-- What a pass needs: the outputs have the counts and shapes of the order, the last digest of the batch is new (a holder
refuses the pass otherwise), and each carried part is held, locked and of its kind. -/
structure MayPass (p : Profile) (o : Order) (made : Outputs) : Prop where
  formed : o.Formed
  counts : made.kept.length = o.kept.length ∧ made.fresh.length = o.fresh.length ∧ made.attempts.length = o.attempts.length ∧
    made.gates.length = o.gates
  shapes : (∀ x, some x ∈ made.kept → x.Fits p ∧ x.kind = .Kept) ∧ (∀ x, some x ∈ made.fresh → x.Fits p ∧ x.kind = .Fresh) ∧
    (∀ x, some x ∈ made.attempts → x.Fits p) ∧ ∀ x ∈ made.gates, x.Fits p
  new : ∀ y ∈ P.parts.map (·.name) ++ P.gates.map (·.name) ++ P.attempts.flatMap (fun a => [a.name, a.kept]) ++ o.carried.map (·.1),
    y.batch ≠ made.digest
  locked : P.Locks o.carried
end Pool

/-! ## Claims -/
abbrev Place (o : Option Usize) (i : Option ℕ) : Prop := o.map (·.val) = i

/-- **The calls that read a pool**, on all pools and on ten or more bytes. -/
def PoolReads : Prop := Words64 →
  pool.Pool.Insts.CoreDefaultDefault.default ⦃ x => Pool.of x = .empty ⦄ ∧
  (∀ (α β : Type) (f : α → β) (l : Slice (pool.Held α)) y, pool.find l y ⦃ o => Place o (Pool.find (l.val.map (.of f)) (.of y)) ⦄) ∧
  (∀ (out : alloc.vec.Vec U8) y, out.val.length < 2 ^ 60 → pool.put_short out y ⦃ r => bytes r.val = bytes out.val ++ (Name.of y).short ⦄) ∧
  ∀ x : pool.Pool, let P := Pool.of x
    (∀ y, pool.Pool.attempt x y ⦃ o => Place o (P.attempt (.of y)) ⦄) ∧
    (∀ short : Slice U8, 10 ≤ short.val.length → (∀ y, pool.fits y short ⦃ b => (b = true ↔ (Name.of y).Fits (bytes short.val)) ⦄) ∧
      pool.Pool.first_attempt x short ⦃ o => Place o (firstWith (·.name.Fits (bytes short.val)) P.attempts) ⦄ ∧
      pool.Pool.first_gate x short ⦃ o => Place o (firstWith (·.name.Fits (bytes short.val)) P.gates) ⦄) ∧
    (∀ l (o : items.Order) U, (Order.of o).Small →
      pool.Pool.admits x l o U ⦃ r => Matches (nats ·.val = ·) r (P.admits (.of o) U) ⦄) ∧
    (P.bits < 2 ^ 64 → (∀ a ∈ P.parts.map (·.item) ++ P.attempts.map (·.fresh), a.summands.length < lanes) →
      pool.Pool.bytes x ⦃ n => n.val = P.bits / 8 ⦄) ∧
    ∀ g, pool.Pool.knows x g ⦃ b => (b = true ↔ P.Knows g) ⦄

/-- **The calls that change a pool**, on all pools. A pass needs room for its items. -/
def PoolChanges : Prop := Words64 → ∀ (x : pool.Pool) (l : rule.Limits), let P := Pool.of x
  pool.Pool.close_run x ⦃ r => Pool.of r = P.closeRun ⦄ ∧ pool.Pool.fail x l ⦃ r => Pool.of r = P.fail ⦄ ∧
  (∀ short : Slice U8, 10 ≤ short.val.length → pool.Pool.drop_named x short ⦃ r => Pool.of r = P.dropNamed (bytes short.val) ⦄) ∧
  (∀ places : Slice Usize, (∀ i ∈ places.val, i.val < P.parts.length) → pool.Pool.lock x l places ⦃ r => Pool.of r = P.lock (nats places.val) ⦄) ∧
  ∀ (o : items.Order) (made : items.Made), (Order.of o).Formed → made.attempts.val.length ≤ o.attempts.val.length →
    made.kept.val.length < lanes → made.fresh.val.length < lanes → made.gates.val.length < lanes →
    P.parts.length < 2 ^ 62 → P.gates.length < 2 ^ 62 → P.attempts.length < 2 ^ 62 →
    pool.Pool.pass x l o made ⦃ r => Pool.of r = P.pass (.of o) (.of made) ⦄

/-- **Each call keeps the invariant.** After closeRun no attempt is started, no part is spent and all gates are free. A run spends a part
only for a started attempt. The calls of a run keep the locks of a batch, and those of a batch spare a run or break it. -/
def PoolKeeps : Prop := ∀ p, Pool.empty.Sound p ∧ ∀ P : Pool, P.Sound p →
  (P.closeRun.Sound p ∧ P.closeRun.size ≤ P.size ∧ (∀ c, P.Locks c → P.closeRun.Locks c) ∧
    (∀ a ∈ P.closeRun.attempts, a.started = false) ∧ (∀ x ∈ P.closeRun.parts, x.state ≠ .spent) ∧ ∀ x ∈ P.closeRun.gates, x.state = .free) ∧
  (P.fail.Sound p ∧ P.fail.size ≤ P.size ∧ P.Spares P.fail) ∧
  (∀ short, (P.dropNamed short).Sound p ∧ (P.dropNamed short).size ≤ P.size ∧ P.Spares (P.dropNamed short)) ∧
  (∀ o U places, P.admits o U = .ok places → (∀ i ∈ places, i < P.parts.length) ∧ (P.lock places).Sound p ∧
    (P.lock places).size ≤ P.size ∧ P.Spares (P.lock places) ∧ (P.lock places).Locks o.carried) ∧
  (∀ o made, P.MayPass p o made → (P.pass o made).Sound p ∧ (P.pass o made).size ≤ P.size + 256 ∧ P.Spares (P.pass o made)) ∧
  (∀ places locks, (P.claim places locks).Sound p) ∧ (∀ i, (P.spendGate i).Sound p) ∧
  ∀ a ∈ P.attempts, a.started → ∀ i ∈ Pool.find P.parts a.kept, (P.spendPart i).Sound p ∧ ∀ c, P.Locks c → (P.spendPart i).Locks c

end Refine.Yedoma
