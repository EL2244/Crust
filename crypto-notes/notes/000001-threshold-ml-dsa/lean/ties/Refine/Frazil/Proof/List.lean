import Refine.Frazil.Proof.List.Step
/-! # The claims on list.rs -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.list (Signer Seeds Pass)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P Fp Six inSix sixFrom sixBytes pBytes pointP unpackP RedP RedSix IsP IsSix resP elSix elsSix)
open _root_.MoulinCores (Chal)
variable [X : Ext]

theorem signers_holds : Signers :=
  ⟨Lists.opened_inj, fun _ hX _ _ on sh k x hR h ho hk hm hx => ⟨Lists.new_on hX on sh k x hR h ho hk hm hx, Lists.holds_spec⟩⟩
theorem starts_holds : Starts := Lists.start_spec
theorem steps_holds : Steps := Lists.step_spec
theorem keeps_holds : Keeps := Lists.keeps_holds
theorem waits_holds : Waits := Lists.waits_spec
theorem listJoined_holds : ListJoined := Lists.listJoined_holds

end Refine.Frazil.Proof
