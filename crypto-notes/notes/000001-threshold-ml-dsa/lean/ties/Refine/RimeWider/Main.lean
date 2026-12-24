import Refine.RimeWider.Proof.All
import Refine.RimeWider.Proof.Bodies
import Refine.RimeWider.Proof.Ends
import Refine.RimeWider.Proof.Honest
import Refine.RimeWider.Proof.Named.Carries
import Refine.RimeWider.Proof.Named.Matches
import Refine.RimeWider.Proof.Sums
import Refine.RimeWider.Witness.Decides
import Refine.RimeWider.Witness.Runs
/-! # The crate rime-wider computes its specification -/
namespace Refine.RimeWider.Main

theorem refines : Refines := Proof.refines
theorem hashes : Bodies := Proof.bodies
theorem verifies : Verifies := verifies_of refines hashes
theorem carries : Carries := Heads.carries
theorem hostVerifies : HostVerifies := Heads.host_verifies verifies
theorem plain : Plain := RimeWider.plain
theorem adds : Adds := RimeWider.adds
theorem own : Local := RimeWider.local
theorem rests : Rests := RimeWider.rests
theorem modelled : Modelled := RimeWider.modelled
theorem widths : Widths := RimeWider.widths
theorem bounded : Bounded := RimeWider.bounded
theorem exact : Exact := RimeWider.exact
theorem picks : Picks := RimeWider.picks
theorem short : Short := RimeWider.short
theorem cancels : Cancels := RimeWider.cancels
theorem images : Images := RimeWider.images
theorem passes : Passes := RimeWider.passes
theorem readsBack : ReadsBack := RimeWider.readsBack
theorem delivers : Delivers := RimeWider.delivers
theorem fit : Matches := Heads.fit
theorem naming : Naming := Heads.naming
theorem relays : Relays := Heads.relays
theorem sealed : Sealed := RimeWider.sealed
theorem agree : Agree := RimeWider.agree
theorem met : Met := Witness.met
theorem rampRuns : SessionRuns 1 := Witness.ramp_of refines
theorem groupsRun : SessionRuns 2 := Witness.groups_of refines
theorem keysRun : KeysRun := Witness.keys_of refines
theorem decides : Decides := Witness.decides
theorem drops : Drops := Witness.drops

end Refine.RimeWider.Main
