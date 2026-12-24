import Refine.GraupelKeygen.Statement.Program
import Refine.MoulinUnaided.Statement.Engine
import Refine.MoulinUnaided.Statement.Stored
/-! # The lattice engine and the crate's program meet what rounds 0 to 22 ask of them -/
noncomputable section
namespace Refine.GraupelKeygen.Met
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire Layout Program
open _root_.Moulin.Engine (Setup Scene Party Var)

/-- The opened products, and those that place i of n is handed, counted from the first product. -/
def opened : List ℕ := shown.map (· - 16384 * 95)
def held (i n : ℕ) : List ℕ := (Layout.hidden i n).map (· - 16384 * 95)
/-- A value of the program as a form of the engine's model. -/
def formOf (f : Program.Val) : Moulin.Engine.Form :=
  (fun | .inl x => if x.1.val < 95 then f (Pi.single (16384 * x.1.val + x.2.val) 1) else 0
       | .inr x => if x.1.val < 108 then f (Pi.single (16384 * (95 + x.1.val) + x.2.val) 1) else 0,
   f (Pi.single one 1))
/-- The final check's combination of what was opened, under the weights of a stream. -/
def read (seen : List (Program.Val × Fp)) (f : Stream) : Moulin.Engine.Form × Fp :=
  ∑ i, filled P seen.length f i • (formOf seen[i].1, seen[i].2)
/-- The scene has the layout, and the party j has its place among the signers of the seat. -/
structure Sits {G : Setup} (D : Scene G) (j : Party G) (σ : Seat) : Prop where
  layout : D.L.cts = 95 ∧ D.L.pairs = pairs.map (fun p => (.ofNat 176 p.1, .ofNat 176 p.2)) ∧
    ∀ p c, D.L.shown p c ↔ 16384 * (95 + p.val) + c.val ∈ Layout.shown
  signers : σ.signers = (Engine.signers D).map G.point ∧ D.T ≤ 128
  place : (Engine.signers D)[σ.place]? = some j
/-- Each seat of rising indices in [1, 128] has such a scene. -/
def Seats : Prop := ∀ σ : Seat, σ.signers.IsChain (· < ·) → (∀ i ∈ σ.signers, 1 ≤ i ∧ i ≤ 128) → σ.place < σ.signers.length →
  ∃ (G : Setup) (D : Scene G) (j : Party G), Sits D j σ
variable [X : graupel_keygen.Ext]
/-- The engine meets the box at the seat, an expanded reference string that passes the test is ready, and the program runs as
this folder says. -/
def Boxed : Prop := Wide → ∀ pl, graupel_keygen.layout.placement = ok pl → ∀ (G : Setup) (D : Scene G) j σ, Sits D j σ →
  ∃ B : Box engine.lattice.Lattice.Insts.Moulin_mpcEngineEngine pl.layout (Engine.lattice calls j D opened held) σ,
    (∀ c, Engine.Expanded calls c → Stocks c pl.layout σ.crs σ.signers → B.Ready c) ∧ Runs pl B (run read)
/-- The call that makes the reference string gives an expanded string that passes the test for the signers of the task. -/
def Lends : Prop := Wide → ∀ com t, graupel_keygen.early.task_of com = ok t → t.signers.val.length ≤ 128 →
  (∀ i ∈ t.signers.val, 1 ≤ i.val ∧ i.val ≤ 128) → graupel_keygen.reference_string com ⦃ c => Engine.Expanded calls c ∧
    ∀ pl, graupel_keygen.layout.placement = ok pl → Stocks c pl.layout none (nats t.signers.val) ⦄
end Refine.GraupelKeygen.Met
