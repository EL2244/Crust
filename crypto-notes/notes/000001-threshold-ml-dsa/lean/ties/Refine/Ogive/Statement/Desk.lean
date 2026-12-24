import Refine.Ogive.Statement.Values
/-! # The coordinator: pools, free attempts and blocks (section 12)

Requests and replies are listed by place. A refusal leaves the coordinator as it was. -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Result Rust ogive
open Common hiding fixed
open Fips204 (part)

/-- A pool with the counters of Commit and of kits, and the link strings of the last block that opened. -/
structure Known where (seen : Seen) (next counter : ℕ) (taken : Bytes)
instance : Inhabited Known := ⟨⟨⟨[], [], 0, [], 0, 0⟩, 0, 0, []⟩⟩
/-- A free attempt. -/
structure Opened where (pool : Bytes) (j : ℕ) (ct : Bytes) (w : Vec 6 Fq) deriving Inhabited
/-- The coordinator of one key and one set. On states that the calls reach from new, named holds the names of all pools that it has recorded, ended ones too. -/
structure Coordinator where (g : Group) (set : ℕ) (pools : List Known) (free : List Opened) (named : List Bytes)
/-- A block in work, under the form of the coordinator that began it. links says that it carries the link strings. -/
structure Stocking where (form : Form) (pid : Bytes) (first count : ℕ) (links : Bool) (cms sums taken : Bytes)

namespace Coordinator
def new (g : Group) (S : ℕ) : Step Coordinator := do
  need (g.τ.Serves S) .refused
  pure ⟨g, S, [], [], []⟩
variable (c : Coordinator)
def places : List ℕ := c.g.τ.places c.set
/-- The place of a recorded pool. -/
def pool (id : Bytes) : Step ℕ := must .refused (c.pools.findIdx? (nameOf ·.seen.pid = id))
/-- Records a finished pool of this key and set under a name that no earlier record of this coordinator has borne, at most 2^16 in its life. -/
def keep (x : Seen) : Step (Coordinator × Bytes) := do
  need (x.gid = c.g.gid ∧ x.set = c.set ∧ nameOf x.pid ∉ c.named ∧ c.named.length < 2 ^ 16) .refused
  pure ({ c with pools := c.pools ++ [⟨x, 0, 0, []⟩], named := c.named ++ [nameOf x.pid] }, nameOf x.pid)
def forget (id : Bytes) : Coordinator :=
  { c with pools := c.pools.eraseP (nameOf ·.seen.pid = id), free := c.free.filter (·.pool ≠ id) }
/-- The coordinator keeps a pool with the name of the attempt's pool. -/
def Keeps (a : Opened) : Prop := ∃ y ∈ c.pools, nameOf y.seen.pid = a.pool
/-- The attempts and the kits that a pool has left. -/
def left (id : Bytes) : Step (ℕ × ℕ) := do
  let x := c.pools[← c.pool id]!
  pure (x.seen.J - x.next, x.seen.kits - x.counter)
/-- The Commit request for the next K attempts. Each block of two pairs carries the link strings. -/
def commit (id : Bytes) (K : ℕ) : Step (Coordinator × Stocking × Bytes) := do
  let n ← c.pool id
  let x := c.pools[n]!
  need (1 ≤ K ∧ K ≤ 64 ∧ K ≤ x.seen.J - x.next) .refused
  pure ({ c with pools := c.pools.set n { x with next := x.next + K } },
    ⟨c.g.τ.form, x.seen.pid, x.next, K, c.g.τ.form ≠ .three, [], [], []⟩, blockHead id x.next K)
/-- There is one reply of n bytes for each place. -/
def lengths (replies : List Bytes) (n : ℕ) : Step Unit := do
  need (replies.length = c.places.length) .refused
  need (∀ p < c.places.length, replies[p]!.length = n) .malformed
end Coordinator

namespace Stocking
variable (φ : Fns) (x : Stocking) (c : Coordinator) (replies : List Bytes)
/-- The coordinator keeps the pool of the block. -/
def known : Step Unit := do
  need (c.pools[← c.pool (nameOf x.pid)]!.seen.pid = x.pid) .refused
/-- Adds the padded parts, passes each link string to the mate of its sender, and gives the Open request of each place. -/
def committed : Step (Stocking × List Bytes) := do
  let ρ := c.g.τ.row
  let len := 64 + x.count * ρ.h
  x.known c
  need (x.cms = []) .refused
  c.lengths replies (len + if x.links then 32 else 0)
  let half (j p : ℕ) := ρ.dec (part replies[p]! (64 + ρ.h * j) ρ.h)
  let sums ← (List.range x.count).mapM fun j => do
    need (∀ p < c.g.τ.width, (half j p).isSome) .malformed
    let y := addHalves c.g.τ.form ρ.m fun p => (half j p).getD []
    pure (ρ.enc y.1 ++ ρ.enc y.2)
  let cms := replies.flatMap (·.take 64)
  let link (p : ℕ) := if x.links then replies[p ^^^ 2]!.drop len else []
  pure ({ x with cms := cms, sums := sums.flatten, taken := (upTo replies.length link).flatten },
    upTo replies.length fun p => blockHead (nameOf x.pid) x.first x.count ++ cms ++ sums.flatten ++ link p)
/-- The seed of place p, less the gates that its partners give. -/
def ungated (form : Form) (p : ℕ) : Bytes :=
  (partners form p).foldl (fun sd l => xor sd (part replies[l]! (48 * (1 + (partners form l).idxOf p)) 48)) (replies[p]!.take 48)
/-- Removes the gates, opens the sums as Take does, records the attempts as free, and gives the Take request. -/
def opened : Step (Coordinator × Bytes) := do
  let form := c.g.τ.form
  x.known c
  c.lengths replies (48 * (1 + (partners form 0).length))
  need (x.cms ≠ []) .refused
  let sds := (upTo replies.length (ungated replies form)).flatten
  let sums ← readSums c.g x.sums x.count
  let w ← must .nobody (openedSums φ c.g x.pid c.places x.first x.count x.cms sums sds).toOption
  let n ← c.pool (nameOf x.pid)
  let ct := content φ c.g x.pid c.set x.first x.count x.cms x.sums
  pure ({ c with pools := if x.links then c.pools.set n { c.pools[n]! with taken := x.taken } else c.pools
                 free := c.free ++ upTo x.count fun m => ⟨nameOf x.pid, x.first + m, ct, w[m]!⟩ },
    blockHead (nameOf x.pid) x.first x.count ++ sds)
/-- One pid has one form: a coordinator that keeps the pool of the block has the form under which the block began. -/
def Fits : Prop := x.known c = .ok () → x.form = c.g.τ.form
end Stocking

variable [ogive.Ext] (φ : Fns)
/-- A call that changes the coordinator c gives the value and the next state of the step s, and a refusal changes nothing. -/
def Moved {α β : Type} (desk : coordinator.Coordinator → Coordinator → Prop) (R : α → β → Prop) (c : Coordinator)
    (s : Step (Coordinator × β)) (r : Res α) (y : coordinator.Coordinator) : Prop :=
  match r, s with
  | .Ok a, .ok b => R a b.2 ∧ desk y b.1
  | .Err e, .error w => why e = w ∧ desk y c
  | _, _ => False
/-- The calls on a coordinator and on a block in work. A record comes from a pool of the coordinator's terms if it names its key,
and the coordinator holds fewer than 2^30 free attempts. -/
structure DeskClaims (desk : coordinator.Coordinator → Coordinator → Prop) (block : coordinator.Stocking → Stocking → Prop) : Prop where
  new : ∀ x g S, IsGroup x g → coordinator.Coordinator.new x S ⦃ r => Gave desk r (Coordinator.new g S.val) ⦄
  shows : ∀ y c, desk y c → coordinator.Coordinator.group y ⦃ x => IsGroup x c.g ⦄ ∧
    coordinator.Coordinator.impl.places y ⦃ s => nats s.val = c.places ⦄ ∧ coordinator.Coordinator.impl.free y ⦃ n => n.val = c.free.length ⦄
  keep : ∀ y c τ x a, desk y c → IsSeen τ x a → (a.gid = c.g.gid → τ = c.g.τ) →
    coordinator.Coordinator.keep y x ⦃ r y' => Moved desk (bytes ·.val = ·) c (c.keep a) r y' ⦄
  forget : ∀ y c id, desk y c → coordinator.Coordinator.forget y id ⦃ y' => desk y' (c.forget (bytes id.val)) ⦄
  left : ∀ y c id, desk y c →
    coordinator.Coordinator.left y id ⦃ r => Gave (fun a b => (a.1.val, a.2.val) = b) r (c.left (bytes id.val)) ⦄
  commit : ∀ y c id K, desk y c →
    coordinator.Coordinator.commit y id K ⦃ r y' => Moved desk (Sends block) c (c.commit (bytes id.val) K.val) r y' ⦄
  committed : ∀ y c u x (replies : Slice (alloc.vec.Vec U8)), desk y c → block u x → x.Fits c → coordinator.Stocking.committed u y replies
    ⦃ r => Gave (fun a b => block a.1 b.1 ∧ Sames a.2 b.2) r (x.committed c (owned replies.val)) ⦄
  opened : ∀ y c u x (replies : Slice (alloc.vec.Vec U8)), desk y c → block u x → x.Fits c → c.free.length < cap →
    coordinator.Stocking.opened u y replies ⦃ r y' => Moved desk Same c (x.opened φ c (owned replies.val)) r y' ⦄
end Refine.Ogive
