import Refine.GlazeEngine.Statement.Calls
/-! # The lattice engine and the crate's program meet what a pool asks of them -/
noncomputable section
namespace Refine.GlazeEngine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_engine
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request
open _root_.Glaze.Game.OnEngine (Request)
open _root_.Moulin.Engine (Setup Scene)

variable (r : Request)
/-- The opened products, and those that place i of n is handed, counted from the first product. -/
def shown : List ℕ := (shownSlots r).map fun x => 16384 * x.1.val + x.2.val
def held (i n : ℕ) : List ℕ := (List.range (16384 * r.pairs.length)).filter fun a => a / 16384 % n = i ∧ a ∉ shown r
/-- The scene has the model's layout of the pool, and the party j has its place among the signers of the seat. -/
structure Sits {G : Setup} (D : Scene G) (j : Moulin.Engine.Party G) (σ : Seat) : Prop where
  layout : D.L = r.layout True G
  signers : σ.signers = (Engine.signers D).map G.point ∧ D.T ≤ 128
  place : (Engine.signers D)[σ.place]? = some j
/-- Each seat of rising indices in [1, 128] has such a scene. -/
def Seats : Prop := ∀ r (σ : Seat), σ.signers.IsChain (· < ·) → (∀ i ∈ σ.signers, 1 ≤ i ∧ i ≤ 128) → σ.place < σ.signers.length →
  ∃ (G : Setup) (D : Scene G) (j : Moulin.Engine.Party G), Sits r D j σ
variable [X : glaze_engine.Ext]
/-- **The engine meets the box** at the seat, an expanded reference string that passes the test is ready, and the stages follow the model's program. -/
def Boxed : Prop := Wide → ∀ (q : pool.Request) pl, q.placement = ok (.Ok pl) → q.far.val < Moulin.P → let r := (askOf q).model
  ∀ (G : Setup) (D : Scene G) j σ, Sits r D j σ →
  ∃ B : Box engine.lattice.Lattice.Insts.Moulin_mpcEngineEngine pl.layout (Engine.lattice calls j D (shown r) (held r)) σ,
    (∀ c, Engine.Expanded calls c → Stocks c pl.layout σ.crs σ.signers → B.Ready c) ∧ Follows pl q.far B (run r G Met.read)
/-- **expand** keeps a reference string expanded with all that it held, and makes it pass the test of the pool. -/
def Expands : Prop := Wide → ∀ (q : pool.Request) pl c, q.placement = ok (.Ok pl) → Engine.Expanded calls c → c.keys.val.length < 2 ^ 63 →
  q.expand c ⦃ y => y.1 = .Ok () ∧ Engine.Expanded calls y.2 ∧ Stocks y.2 pl.layout (some ((askOf q).seed Glaze.cshake)) (askOf q).indices ∧
    (∀ L s S, Stocks c L s S → Stocks y.2 L s S) ∧ y.2.keys.val.length ≤ c.keys.val.length + 128 ⦄
end Refine.GlazeEngine
