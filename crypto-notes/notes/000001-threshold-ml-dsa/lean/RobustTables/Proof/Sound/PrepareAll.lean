import RobustTables.Proof.Sound.Prepare
import RobustTables.Proof.Sound.PrepareMake
import RobustTables.Proof.Sound.PrepareLock
import RobustTables.Proof.Sound.PrepareReady
import RobustTables.Proof.Sound.PrepareOpen
import RobustTables.Proof.Sound.PrepareSums

/-! # Progress: one batch -/
namespace RobustTables.Sound
open Batch

theorem prepares_of (k : Keeps) (k' : KeepsNet) (ex : Examines) : Prepares :=
  prepares_of_steps k k' ex (makes_of k k') (locks_of k k') (readies_of k k') (opens_of k k') sums' (takes_of k k')

end RobustTables.Sound
