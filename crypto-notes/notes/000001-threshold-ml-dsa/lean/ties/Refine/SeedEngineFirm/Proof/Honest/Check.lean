import Refine.SeedEngineFirm.Proof.Honest.Track.End
import Refine.SeedEngineFirm.Proof.Honest.Track.Join
namespace Refine.SeedEngineFirm.Proof
open Honest
theorem firstTracks : FirstTracks := Track.inEach fun _ _ _ _ _ _ _ _ _ _ L ht _ => Track.first_in L ht
theorem levelTracks : LevelTracks := Track.inEach fun _ _ _ _ _ _ _ _ _ hP L ht _ => Track.level_in hP L ht
theorem endCancels : EndCancels := Track.inEach fun _ _ _ _ _ _ _ _ _ hP L ht hc => Track.end_in hP L ht hc
theorem commitWords : CommitWords := Track.commit_words
theorem entriesCancel : EntriesCancel := Track.entries_cancel
end Refine.SeedEngineFirm.Proof
