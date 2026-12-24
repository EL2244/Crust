import Refine.GlazeLasting.Statement.SetupParty
import Refine.GlazeLasting.Statement.SetupEngine
/-! # A set-up starts -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Rust glaze_lasting
open Glaze (Words64 text)
open MoulinUnaided.Wire (Box Engine Seat Stocks calls encode)

/-- The member has the key, T and N of the request. -/
def Ask.Has (a : Ask) (μ : Member) : Prop := μ.key = a.key ∧ μ.T = a.T ∧ μ.pairs.length = a.N
/-- **A start passes.** Some member fits some request. For each such pair, each count below 1,024 and fresh bytes that are not all zero, the text starts on the
task and on a reference string that expand gives, and the text's coordinator takes the first message. Where Parties holds, the code on the lattice engine
sends that message and holds a run that reads as the text's. -/
def Starts : Prop := ∀ [Ext], Words64 → (∃ q a m μ, RequestIs q a ∧ IsMember m μ ∧ a.Has μ) ∧
  ∀ q a m μ (count : U64) (fresh : Std.Array U8 64#usize), RequestIs q a → IsMember m μ → a.Has μ → count.val < 1024 → (∃ y ∈ bytes fresh.val, y ≠ 0) →
  let A := moulin_mpc.engine.lattice.Lattice.Insts.Glaze_lastingSetupAllowed; let σ : Seat := ⟨a.indices, μ.party, some a.seed⟩
  ∃ (ε ω : Type) (En : Engine ε ω) (L : _) (B : Box A.moulin_mpcengineEngineInst L En σ) (c₀ c : _) (task : Slice U8) (y : _),
    q.shape.layout = .ok L ∧ MoulinUnaided.Engine.Expanded calls c₀ ∧ q.expand c₀ = .ok c ∧ B.Ready c ∧ bytes task.val = encode a.task ∧
    Run'.start calls En (Stocks c L σ.crs σ.signers) μ a (bytes task.val) count.val (bytes fresh.val) = .ok y ∧ y.2.round = 0 ∧
    (∃ d, (Desk.start En a).1.take μ.party y.1 = .ok d) ∧
    ∀ G X, Parties G X → ∃ x s, setup.Party.start A c m q task count fresh = .ok (.Ok x) ∧ text x.2 = y.1 ∧ x.1.run = some s ∧ RunIs' B s y.2

end Refine.GlazeLasting.Setup
