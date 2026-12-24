import Refine.ChainFields.Witness.Game
import Refine.ChainFields.Statement.OneSeed
/-! # The parts of TwoSeeds can be met -/
noncomputable section
namespace Refine.ChainFields
open Aeneas Aeneas.Std chain_fields Refine.Seed Refine.Seed.Bridge _root_.Seed.Session _root_.Seed.Session.Real

/-- On the state of genuine_closed a certificate passes with a seed under a final table, on keys whose pads were asked for. -/
theorem bears_met (w64 : Words64) (n : ℕ) (n4 : 4 ≤ n) (n128 : n ≤ 128) (pl) (hp : PlanOk pl) :
    ∃ st : varve.setup.Setup, st.n.val = n ∧
    ∃ (X : Ext) (x : varve.table.Table) (z : Draws (w0 st) Dig Key) (σ : State (w0 st) Dig), ∃ O t c,
      Final O (fun _ => []) z σ X.toVarveKeys.toExt t x ∧ Bears σ t x 0#u64 st.n 1#u64 c := by
  obtain ⟨st, hn, X, x, z, σ, O, t, c, v, h, fin, -, ver, all⟩ := genuine_closed w64 n n4 n128 pl hp
  exact ⟨st, hn, X, x, z, σ, O, t, c, fin, ⟨h, _, v, ver⟩, fun _ _ _ _ _ _ _ _ _ _ => all _⟩

end Refine.ChainFields
