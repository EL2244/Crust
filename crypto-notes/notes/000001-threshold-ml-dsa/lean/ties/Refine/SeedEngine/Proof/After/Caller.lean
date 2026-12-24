import Refine.SeedEngine.Proof.After.Base
import Refine.SeedEngine.Proof.Run.Gifts
import Refine.SeedEngine.Proof.Run.Tells
/-! # A run after the message: the calls that give values and that read the state -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.After
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof
open Gifts
variable {r : run.Run} {x : Online}

theorem staged (R : Drives r x) : Staged (fun r' y => Drives r' { x with toParty := y }) r x.toParty := ⟨core R, R.view.2.1, fun S =>
  ⟨R.fixed, R.view, S, R.coins, R.waiting, R.tables, R.panels, R.bounds, R.unused, R.names, R.pending, R.seals⟩⟩

theorem servesCaller_holds : ServesCaller := fun _ r x R i => by
  have G := staged R
  refine ⟨fun c => ⟨fun l => ⟨give_bits_spec G i l, fun hl => give_public_spec G i l hl⟩, fun l hl hr => give_residues_spec G i l hl hr,
    fun l hl => ⟨give_shorts_spec G i l hl, give_picks_spec G i l hl⟩, give_p_spec G i, fun l hl => give_k_spec G i l hl,
    fun l hl hr => give_f_spec G i l hl hr⟩, (spec_ok _).2 R.fixed.2.2.2.1, (spec_ok _).2 R.fixed.1,
    (spec_ok _).2 R.view.2.2.1, fun hi => ?_, fun hi => ?_⟩
  · have p := point_is R.store i hi
    exact ⟨spec_bind p fun _ => Tells.asBits, spec_bind p fun _ => Tells.asResidues, spec_bind p fun _ => Tells.asK, spec_bind p fun _ => Tells.asF,
      spec_bind p fun _ => Tells.asP⟩
  · have p := public_any R.store i hi
    exact ⟨spec_bind p fun _ => Tells.shownBits, spec_bind p fun _ => Tells.shownResidues⟩

end Refine.SeedEngine.Batch.Proof.After
