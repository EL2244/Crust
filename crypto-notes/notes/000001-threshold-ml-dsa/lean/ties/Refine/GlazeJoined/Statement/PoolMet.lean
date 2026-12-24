import Refine.GlazeJoined.Statement.PoolCalls
import Refine.GlazeJoined.Statement.Model
/-! # The request of the model, and a pool that opens -/
noncomputable section
namespace Refine.GlazeJoined.Pooled
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust moulin_mpc glaze_joined
open Refine.MoulinUnaided.Wire (Stocks Wide calls)
open _root_.Glaze.Game.Joined (Setting Order lines)
open Refine.Glaze (cshake Small ip)

variable [X : glaze_joined.Ext]
/-- **The request is the model's.** On a group at the row of a line, the request for the blocks of an order on this line is the request of the order,
for a set of the size that the line names. -/
def InGame : Prop := Wide → ∀ (Γ : Glaze.Game.Joined.Setting) (B : Order Γ) g A Φ (set : Slice Usize) (blocks : Usize), B.line ∈ lines → Made g A Φ →
  Model.Names B.line g.row → blocks.val = B.blocks → pool.Request.new g set blocks ⦃ q =>
    (askOf q).model = Glaze.Game.Joined.OnEngine.request B ∧ (askOf q).signers = B.line.T' ⦄
/-- **A pool opens.** For some request that is built and placed and some expanded reference string that passes the test, the coordinator of the lattice
engine gives the task, and each member of the set starts on it with some key. -/
def Opens : Prop := Wide → ∃ (q : pool.Request) (pl : place.Placement) (c : crs.Crs), let I := engine.lattice.Lattice.Insts.Moulin_mpcEngineEngine
  Built q ∧ q.placement = ok (.Ok (.Kinds pl)) ∧ MoulinUnaided.Engine.Expanded calls c ∧ Stocks c pl.layout (some ((askOf q).seed cshake)) (askOf q).indices ∧
  ∃ x, pool.Pool.coordinator I q = ok (.Ok x) ∧ ∀ i ∈ (askOf q).set, ∃ (K : keys.Key) (n : U64) (u : _) (y : _), K.id.val = i ∧ Small 31 (ip K.tested.kappa) ∧
    pool.Pool.party I c K q x.2.deref n u = ok (.Ok y)
end Refine.GlazeJoined.Pooled
