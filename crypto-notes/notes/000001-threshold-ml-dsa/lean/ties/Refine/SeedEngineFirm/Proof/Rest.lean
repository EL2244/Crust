import Refine.SeedEngineFirm.Proof.Even
import Refine.SeedEngine.Proof.Relay
/-! # Small calls -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof

theorem getters : Getters := ⟨fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun W _ _ _ h k => ⟨Relay.ended_spec W h.toFramed k.engine, (spec_ok _).2 k.engine.plan,
  (spec_ok _).2 k.engine.g, Relay.getters_spec k.engine⟩⟩

end Refine.SeedEngineFirm.Proof
