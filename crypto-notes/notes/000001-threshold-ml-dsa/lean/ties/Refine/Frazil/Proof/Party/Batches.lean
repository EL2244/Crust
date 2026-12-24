import Refine.Frazil.Proof.Party.Start
import Refine.Frazil.Proof.Party.Commit
import Refine.Frazil.Proof.Party.Take
import Refine.Frazil.Proof.Keys
import Refine.Frazil.Proof.Commit
import Refine.Frazil.Proof.Garble.Send
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil Refine.SeedEngine Classical Shelf
open frazil.profile (Profile)
open frazil.party (Party Approval)
open frazil.stock (Held Ready Mark)
open seed_engine (Abort)
open Common (Bytes)

variable [X : Ext]
theorem starts_with (hS : Signers) : Starts := starts_of hS
theorem rounds_holds : Rounds := rounds_of Proof.commits_holds Proof.garbles_holds

end Refine.Frazil.Holder
