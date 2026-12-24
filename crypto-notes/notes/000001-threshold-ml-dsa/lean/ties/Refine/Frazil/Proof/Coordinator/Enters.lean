import Refine.Frazil.Proof.Coordinator.Fields
import Refine.Frazil.Proof.Profile.Rows
import Refine.Frazil.Proof.Second.Store
/-! # A coordinator for fixed signers -/
noncomputable section
namespace Refine.Frazil.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.SeedEngine hiding sixFrom sixBytes unpackP IsSix
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Group)
open frazil.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P unpackP sixFrom sixBytes IsSix)
variable [X : Ext]

theorem enters_holds : Enters := fun aes hX g t s n hg => by
  unfold Coordinator.for_signers
  have := hg.row.sizes
  step with Frazil.Proof.valid_spec as ⟨b0, hb0⟩
  rw [if_pos (hb0.2 hg.row)]
  step with serves_on (p := g.profile) (by omega) n.signers as ⟨b, hb⟩
  split
  swap
  · exact (spec_ok _).2 fun c e => by cases e
  have sv := hb.1 ‹_›
  step with Refine.Frazil.Proof.group_clone_spec as ⟨g', hg'⟩
  subst hg'
  refine spec_bind (of_spec hX { g' with profile := { g'.profile with signers := n.signers } } t s
    ⟨⟨{ hg.row with signers := .inr sv }, fun _ => sv⟩, hg.t, hg.pk, hg.tr, hg.matrix, hg.spare⟩) fun r hr => ?_
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  | Ok c =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind (Second.Proof.names_spec n) fun v _ => (spec_ok _).2 ?_
    rintro _ ⟨⟩
    obtain ⟨⟨⟨f1, f2, f3, f4, f5, -⟩, a1, a2, a3, a4, a5⟩, eg, -⟩ := hr
    exact ⟨⟨f1, f2, f3, f4, f5, fun x => absurd (eg ▸ sv.1) x⟩, a1, a2, a3, a4, a5⟩

end Refine.Frazil.Desk.Proof
