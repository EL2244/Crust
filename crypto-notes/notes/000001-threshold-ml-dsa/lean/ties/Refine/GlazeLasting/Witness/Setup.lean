import Refine.GlazeLasting.Proof.Setup.Engine
import Refine.GlazeLasting.Proof.Setup.Desk
import Refine.GlazeLasting.Proof.Setup.Staged
/-! # The premises on a set-up can be met -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Refine.MoulinUnaided.Wire (Box Engine Seat)
open Glaze (Words64)

/-- **The lattice engine and the plan of the text meet the premises** of the claims on coordinator and party, for each request and place. -/
theorem met [glaze_lasting.Ext] (w : Words64) {q a} (hq : RequestIs q a) (place : ℕ) (hp : place < a.N) :
    ∃ (ε ω : Type) (En : Engine ε ω) (σ : Seat) (L : _) (B : Box moulin_mpc.engine.lattice.Lattice.Insts.Glaze_lastingSetupAllowed.moulin_mpcengineEngineInst L En σ) (plan : Plan ω),
      q.shape.layout = ok L ∧ σ = ⟨a.indices, place, some a.seed⟩ ∧ Stages B q.shape a plan ∧
      ∀ c, MoulinUnaided.Engine.Expanded MoulinUnaided.Wire.calls c → MoulinUnaided.Wire.Stocks c L σ.crs σ.signers → B.Ready c := by
  obtain ⟨L, e, -⟩ := spec_imp_exists (layout_spec hq.1)
  obtain ⟨G, D, j, S⟩ := Engine.claim.1 a ⟨a.indices, place, some a.seed⟩ hq.1.2.2.2 rfl hp
  obtain ⟨B, -, -, ready, weighs⟩ := boxed (wide_of w) _ a L hq.1 e G D j _ S
  exact ⟨_, _, _, _, L, B, _, e, rfl, Prg.staged (wide_of w) _ a L hq.1 e _ _ _ _ _ _ _ B weighs, ready⟩
/-- Some request is in range. -/
theorem asked : ∃ q a, RequestIs q a :=
  ⟨⟨Array.repeat 64#usize 0#u8, params.Form.LATE, 2#usize, 4#usize⟩, ⟨_, 2, 4⟩, ⟨rfl, rfl, rfl, by simp [Ask.Fits]⟩, rfl⟩

end Refine.GlazeLasting.Setup
