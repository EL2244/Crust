import Refine.MoulinUnaided.Statement.Runs
import Refine.MoulinUnaided.Statement.Engine
import Refine.MoulinUnaided.Statement.Stored
/-! # The lattice engine and the crate's programs meet the premises of the claims on sessions

The claims on sessions hold for any engine and programs that meet the premises of Boxes. Here the engine is the lattice
engine on the model's layout of each kind of session, and the programs are the crate's, held to the model's rounds. -/
noncomputable section
namespace Refine.MoulinUnaided.Met
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Wire
open _root_.MoulinUnaided.Layout (Kind placing)
open _root_.Moulin.Engine (Setup Scene Party)

/-- The places of the opened products, and of those that place i of n is handed, counted from the first product. -/
def shown (k : Kind) : List ℕ := (shownSlots k).map fun x => 16384 * x.1.val + x.2.val
def held (k : Kind) (i n : ℕ) : List ℕ := (hidden k i n).map (· - 16384 * k.cts)
/-- The final check's combination of what was opened, under the weights of a stream. -/
def read (seen : List (Moulin.Engine.Form × Fp)) (f : Stream) : Moulin.Engine.Form × Fp := ∑ i, filled P seen.length f i • seen[i]
/-- The scene has the model's layout of the kind k, and the party j has its place among the signers of the seat. -/
structure Sits (k : Kind) {G : Setup} (D : Scene G) (j : Party G) (σ : Seat) : Prop where
  layout : ∃ r ρ, D.L = (placing k).layout k r ρ
  signers : σ.signers = (Engine.signers D).map G.point ∧ D.T ≤ 128
  place : (Engine.signers D)[σ.place]? = some j
/-- Each seat of rising indices in [1, 128] has such a scene. -/
def Seats : Prop := ∀ k (σ : Seat), σ.signers.IsChain (· < ·) → (∀ i ∈ σ.signers, 1 ≤ i ∧ i ≤ 128) → σ.place < σ.signers.length →
  ∃ (G : Setup) (D : Scene G) (j : Party G), Sits k D j σ
variable [X : Ext]
/-- The code's placement for the kind, with FIPS 204 keys. -/
def Placed (pl : placement.Placement) : Kind → Prop
  | .batch nb => 1 ≤ nb ∧ nb ≤ 8 ∧ ∃ n : Usize, n.val = 4 * nb ∧ placement.Placement.batch n = ok pl
  | .keygen => placement.Placement.keygen .Fips204 = ok pl
  | .reshare => placement.Placement.reshare = ok pl
/-- A setting of the code at the seat meets the premise of the claims on the engine. -/
def Seated : Prop := Wide → ∀ k pl, Placed pl k → ∀ (G : Setup) (D : Scene G) j (s : engine.Setting), s.layout = pl.layout →
  Sits k D j ⟨nats s.parties.val, s.place.val, s.seed.map (bytes ·.val)⟩ →
  Engine.InPlace ⟨s, j, (shown k).length, (List.range D.T).map fun i => (held k i D.T).length⟩ D
/-- The engine meets the box at the seat, a reference string that is expanded for the task is ready, and the programs run as
the model's. -/
def Boxed : Prop := Wide → ∀ k pl, Placed pl k → ∀ (G : Setup) (D : Scene G) j σ, Sits k D j σ →
  ∃ B : Box engine.lattice.Lattice.Insts.Moulin_mpcEngineEngine pl.layout (Engine.lattice calls j D (shown k) (held k)) σ,
    (∀ c job, Engine.Expanded calls c → Serves c pl.layout σ.crs job → job.signers = σ.signers → B.Ready c) ∧
    (∀ nb size, k = .batch nb → BatchRuns pl B (4 * nb) size (Runs.batchRun G read nb size)) ∧
    (∀ size, k = .keygen → KeygenRuns pl B size (Runs.keyRun G k read (Runs.row size) keygenAbort Runs.madeOf)) ∧
    ∀ r, k = .reshare → ReshareRuns pl B (Runs.keyRun G k read r (fun _ => .OpenedValue) Runs.movedOf)
end Refine.MoulinUnaided.Met
