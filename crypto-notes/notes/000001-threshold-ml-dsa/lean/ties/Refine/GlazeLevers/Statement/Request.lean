import Refine.GlazeLevers.Statement.Plan
import Refine.GlazeLevers.Statement.Reached
import Refine.GlazeLevers.Statement.Coin
import Refine.GlazeLevers.Statement.Session
import Refine.GlazeSamples.Statement.Pool
import Refine.GlazeLasting.Statement.Group
import Refine.GlazeLasting.Statement.Channel
import Rust.GlazeLeversPool.Funs
/-! # The request for a pool, its task and the fields of its rounds (section 5 of specs/glaze-lasting-levers.md) -/
noncomputable section
namespace Refine.GlazeLevers.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_levers Classical
open glaze_lasting (error.Abort)
open glaze_lasting_samples (params.Form)
open Common (Bytes)
open Glaze (Hash Words64 cshake digest eight fp Canon)
open GlazeJoined (setting zeros)
open GlazeLasting (Alike Built need)
open GlazeSamples.Pool (rowOf)
open GlazeSamples.Score (Numbers numbersOf)
open MoulinUnaided.Wire (Chan Field FieldsAre Parties ascii commitments nonces partsOf plain tossName)

inductive Stage | nonces | upload | toss | project | early | chain
def stageOf : pool.Stage → Stage
  | .Nonces => .nonces | .Upload => .upload | .Toss => .toss | .Project => .project | .Early => .early | .Chain => .chain
/-- A pool as the caller approves it: set, layout with class and tree, numbers, far, one block ahead, and the names of key, steering file and store, with the
form of the store. -/
structure Ask where
  set : List ℕ
  L : Layout
  row : Numbers
  far : ℕ
  ahead : Bool
  (key sn store : Bytes)
  form : params.Form
def Layout.plan (L : Layout) : Plan := ⟨L.cls, L.samples, L.products, L.last, L.groups⟩
namespace Ask
/-- The request on a group with these numbers, or the refusal. -/
def of (g : glaze_joined.keys.Group) (row : Numbers) (store : Bytes) (form : params.Form) (set : List ℕ) (blocks groups : ℕ) (v : pool.Levers) : Except error.Abort Ask := do
  let r := g.row.core
  need (g.row.form = glaze_joined.form.Form.PLAIN ∧ set.length = r.signers.val ∧ row.Taken ∧ 2 ≤ r.t.val ∧ r.t.val ≤ set.length ∧ set.length ≤ 32 ∧
    set.Pairwise (· < ·) ∧ ∀ i ∈ set, i < r.n.val) .Task
  let some L := Layout.of r.per_block.val blocks groups r.chain.val g.row.comb.val v.tree v.class | throw .Task
  need (v.ahead → L.rounds ≤ 4) .Task
  pure ⟨set, L, row, g.follows.far.val, v.ahead, bytes g.digest.val, bytes g.«name».val, store, form⟩
variable (H : Hash) (a : Ask)
def Fits : Prop := 2 ≤ a.set.length ∧ a.set.length ≤ 32 ∧ a.set.Pairwise (· < ·) ∧ (∀ i ∈ a.set, i < 128) ∧ a.L.Fits ∧ a.far < Moulin.P ∧ a.row.Taken
def plan : Plan := Layout.plan a.L
def hashed : Prop := 4 ≤ (kind a.L.cls).number
def indices : List ℕ := a.set.map (· + 1)
def task : List Bytes := let L := a.L; let f := a.form
  [ascii "glaze/lv", le 1 2, le 1 0, a.key, le 1 a.set.length ++ a.indices.flatMap (le 2), digest H "glaze-levers/pool-task"
    [[L.blocks, L.per, L.groups, L.chain, L.index, L.tree.toNat, (kind L.cls).number, a.ahead.toNat].flatMap (le 4), eight a.far, a.sn, a.store,
      [f.number.val, f.rank.val, f.own.val, f.depths.val[0]!.val, f.depths.val[1]!.val].flatMap (le 1)]]
def channel (place : ℕ) (key : ℕ → Bytes) (party : Bool) : Chan :=
  ⟨⟨false, a.indices, 0⟩, place, key, zeros 64, zeros 64, party, some (a.task H), 0, some (zeros 64)⟩
/-- The bytes of an entry of List, and of the listed part of a proof with its path, in blocks of per attempts. -/
def entry : ℕ := 48 * a.L.blocks + 64
def listed (per : ℕ) : ℕ := 48 * Glaze.depth per + GlazeSamples.Prover.listedBytes a.row
/-- The round of Multiply. -/
def multiply : ℕ := if a.hashed then 4 else 5
/-- Table 4. With a dash z leaves beside the toss. -/
def stage (r : ℕ) : Stage := [Stage.nonces, .upload, .toss, .project, .early].getD (if 2 < r ∧ a.hashed then r + 1 else r) .chain
def fields (r : ℕ) : List Field := match a.stage r with
  | .nonces => nonces .signers
  | .upload => commitments 1 .signers .signers :: plain .listed [.bytes a.entry] .signers .signers :: a.plan.fields .listed
  | .toss => plain (.echo (tossName 1)) [.bytes 96] .signers .signers :: if a.hashed then a.plan.fields .project else []
  | .project => a.plan.fields .project
  | .early => a.plan.fields .early
  | .chain => []
end Ask

structure RequestIs (q : pool.Request) (a : Ask) : Prop where
  (set : nats q.set.val = a.set) (layout : LayoutIs q.layout a.L) (plan : planOf q.plan = a.plan) (row : numbersOf q.numbers = a.row)
  (far : q.far.val = a.far) (ahead : q.ahead = a.ahead) (key : bytes q.key.val = a.key) (sn : bytes q.«name».val = a.sn)
  (store : bytes q.store.val = a.store) (form : q.form = a.form) (fits : a.Fits)
def TaskIs (t : moulin_mpc.task.Task) (a : Ask) : Prop :=
  partsOf t = a.task cshake ∧ t.kind = .Batch ∧ nats t.signers.val = a.indices ∧ t.resharing = none

/-- **Requests.** new gives the request of the text or refuses, on a built group and all other arguments. It refuses each group in another form. -/
class Requests [Ext] : Prop where
  new : ∀ g A Φ store form (set : Slice Usize) (blocks groups : Usize) v, Built g A Φ → pool.Request.new g store form set blocks groups v ⦃ r =>
    Alike RequestIs r (Ask.of g (rowOf (setting g A Φ)) (bytes store.val) form (nats set.val) blocks.val groups.val v) ⦄
  other : ∀ g store form set blocks groups v, g.row.form ≠ glaze_joined.form.Form.PLAIN → pool.Request.new g store form set blocks groups v = .ok (.Err .Task)
  numbers : ∀ {g A Φ}, Built g A Φ → pool.numbers g ⦃ r => numbersOf r = rowOf (setting g A Φ) ⦄
  counts : ∀ {q a}, RequestIs q a → pool.Request.impl.set q ⦃ r => nats r.val = a.set ⦄ ∧ q.counts ⦃ r => nats r.val = [a.L.blocks, a.L.groups] ⦄ ∧
    q.entry ⦃ r => r.val = a.entry ⦄ ∧ pool.Request.Insts.CoreCloneClone.clone q = .ok q
  stage : ∀ {q a} (r : Usize), RequestIs q a → r.val < 2 ^ 32 → q.stage r ⦃ s => stageOf s = a.stage r.val ⦄
  listed : ∀ {q a g A Φ}, RequestIs q a → Built g A Φ → q.listed g ⦃ r => r.val = a.listed (setting g A Φ).per ∧ r.val < 2 ^ 14 ⦄
  task : ∀ {q a}, RequestIs q a → q.task ⦃ t => TaskIs t a ∧ t.write ⦃ y => bytes y.val = MoulinUnaided.Wire.encode (a.task cshake) ∧ y.length < 2 ^ 20 ⦄ ⦄
  fields : ∀ {q a} (r : Usize), RequestIs q a → r.val < 2 ^ 32 → q.fields r ⦃ v => FieldsAre v.val ⟨false, a.indices, 0⟩ (a.fields r.val) ⦄
  moved : ∀ {x v}, MoulinUnaided.Word x v → pool.moved x ⦃ y => Canon y ∧ fp y = v ⦄
/-- **The plan of a layout keeps the caps of a session.** -/
def Planned : Prop := ∀ L : Layout, L.Fits → (Layout.plan L).Fits

end Refine.GlazeLevers.Pool
