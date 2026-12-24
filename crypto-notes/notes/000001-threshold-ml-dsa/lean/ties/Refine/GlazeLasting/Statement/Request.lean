import Refine.GlazeLasting.Statement.Plan
import Refine.GlazeLasting.Statement.Coin
import Refine.GlazeLasting.Statement.Group
import Refine.GlazeLasting.Statement.Channel
import Rust.GlazeLastingPool.Funs
/-! # The request for a pool, its task and the fields of its rounds (section 9 of specs/glaze-lasting.md) -/
noncomputable section
namespace Refine.GlazeLasting.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical
open Common (Bytes)
open Glaze (Hash Words64 cshake digest eight fp Canon)
open GlazeJoined (zeros)
open MoulinUnaided.Wire (Chan Field FieldsAre Parties ascii commitments nonces partsOf plain tossName)

/-- A pool as the caller approves it: set, layout, kind of proof, far, and the names of key, steering file and store, with the form of the store. -/
structure Ask where
  set : List ℕ
  L : Layout
  tossed : Bool
  far : ℕ
  (key sn store : Bytes)
  form : params.Form
namespace Ask
/-- The request on a group, or the refusal. -/
def of (g : glaze_joined.keys.Group) (store : Bytes) (form : params.Form) (set : List ℕ) (blocks groups : ℕ) (tree : Bool) : Except error.Abort Ask := do
  let r := g.row.core
  need (Bare g.row.form ∧ set.length = r.signers.val ∧ 2 ≤ r.t.val ∧ r.t.val ≤ set.length ∧ set.length ≤ 32 ∧ set.Pairwise (· < ·) ∧
    ∀ i ∈ set, i < r.n.val) .Task
  let some L := Layout.of r.per_block.val blocks groups r.chain.val g.row.comb.val tree | throw .Task
  pure ⟨set, L, g.row.form.kind.val = 4, g.follows.far.val, bytes g.digest.val, bytes g.«name».val, store, form⟩
variable (H : Hash) (a : Ask)
def Fits : Prop := 2 ≤ a.set.length ∧ a.set.length ≤ 32 ∧ a.set.Pairwise (· < ·) ∧ (∀ i ∈ a.set, i < 128) ∧ a.L.Fits ∧ a.far < Moulin.P
def plan : Plan := ⟨a.L.opened, a.L.groups, if a.tossed then 3 else 5⟩
def indices : List ℕ := a.set.map (· + 1)
def task : List Bytes := let L := a.L
  [ascii "glaze/lp", le 1 2, le 1 0, a.key, le 1 a.set.length ++ a.indices.flatMap (le 2), digest H "glaze-lasting/pool-task"
    [[L.blocks, L.per, L.groups, L.chain, L.index, L.tree.toNat, a.plan.lanes].flatMap (le 4), eight a.far, a.sn, a.store,
      [a.form.number.val, a.form.rank.val, a.form.digit.val].flatMap (le 1)]]
def channel (place : ℕ) (key : ℕ → Bytes) (party : Bool) : Chan :=
  ⟨⟨false, a.indices, 0⟩, place, key, zeros 64, zeros 64, party, some (a.task H), 0, some (zeros 64)⟩
/-- The bytes of an entry of List or of Roots. -/
def entry : ℕ := 48 * a.L.blocks + 64
def rounds : ℕ := a.L.rounds + 8
/-- Table 4. -/
def fields (r : ℕ) : List Field :=
  let listed := plain .listed [.bytes a.entry] .signers .signers
  let echo (toss n : ℕ) := [plain (.echo (tossName toss)) [.bytes n] .signers .signers]
  let step := a.plan.fields a.set.length
  match r with
  | 0 => nonces .signers
  | 1 => commitments 2 .signers .signers :: listed :: step .upload
  | 2 => echo 1 96
  | 3 => (if a.tossed then [listed] else []) ++ step .project
  | 4 => echo 2 (if a.tossed then 96 else 64)
  | 5 => step .early
  | 6 => step .multiply
  | r + 7 => [.values (a.L.openings r)]
end Ask

structure RequestIs (q : pool.Request) (a : Ask) : Prop where
  (set : nats q.set.val = a.set) (layout : LayoutIs q.layout a.L) (plan : planOf q.plan = a.plan) (tossed : q.tossed = a.tossed)
  (far : q.far.val = a.far) (key : bytes q.key.val = a.key) (sn : bytes q.«name».val = a.sn) (store : bytes q.store.val = a.store)
  (form : q.form = a.form) (fits : a.Fits)
def TaskIs (t : moulin_mpc.task.Task) (a : Ask) : Prop :=
  partsOf t = a.task cshake ∧ t.kind = .Batch ∧ nats t.signers.val = a.indices ∧ t.resharing = none

/-- **Requests.** new gives the request of the text or refuses, on a built group and all other arguments. It refuses each group in another form. -/
class Requests [Ext] : Prop where
  new : ∀ g A Φ store form (set : Slice Usize) (blocks groups : Usize) tree, Built g A Φ → pool.Request.new g store form set blocks groups tree ⦃ r =>
    Alike RequestIs r (Ask.of g (bytes store.val) form (nats set.val) blocks.val groups.val tree) ⦄
  other : ∀ g store form set blocks groups tree, ¬ Bare g.row.form → pool.Request.new g store form set blocks groups tree = .ok (.Err .Task)
  counts : ∀ {q a}, RequestIs q a → pool.Request.impl.set q ⦃ r => nats r.val = a.set ⦄ ∧ q.counts ⦃ r => nats r.val = [a.L.blocks, a.L.groups] ⦄ ∧
    q.rounds ⦃ r => r.val = a.rounds ⦄ ∧ q.seeded ⦃ r => r.val = if a.tossed then 4 else 2 ⦄ ∧ q.entry ⦃ r => r.val = a.entry ⦄ ∧
    pool.Request.Insts.CoreCloneClone.clone q = .ok q
  task : ∀ {q a}, RequestIs q a → q.task ⦃ t => TaskIs t a ∧ t.write ⦃ y => bytes y.val = MoulinUnaided.Wire.encode (a.task cshake) ∧ y.length < 2 ^ 20 ⦄ ⦄
  fields : ∀ {q a} (r : Usize), RequestIs q a → q.fields r ⦃ v => FieldsAre v.val ⟨false, a.indices, 0⟩ (a.fields r.val) ⦄
  moved : ∀ {x v}, MoulinUnaided.Word x v → pool.moved x ⦃ y => Canon y ∧ fp y = v ⦄

end Refine.GlazeLasting.Pool
