import RobustTables.Proof.Luck.Join
import RobustTables.Proof.Luck.Logged
import RobustTables.Proof.Luck.Tag
import RobustTables.Proof.Luck.Key
import RobustTables.Proof.Luck.Row
import RobustTables.Proof.Luck.Lane
import RobustTables.Proof.Luck.Leaf
import RobustTables.Proof.Luck.Frames
import RobustTables.Proof.Luck.Apart
import RobustTables.Proof.Luck.Before
import RobustTables.Proof.Luck.Testing
import RobustTables.Proof.Luck.Closing
import RobustTables.Proof.Luck.Mass
import RobustTables.Proof.Luck.LateBatch
import RobustTables.Proof.Luck.Audit
import RobustTables.Proof.Luck.Steps
import RobustTables.Proof.Luck.Few
import RobustTables.Proof.Luck.FramesStart
import RobustTables.Proof.Sound.Copy
import RobustTables.Proof.Sound.Twice
import RobustTables.Proof.Sound.KeepsNet
import RobustTables.Proof.Sound.Timely

/-! # Progress and the count of foul attempts, from the claims on runs with no luck -/
namespace RobustTables.Luck
open Sound

/-- The count on ends at which failed batches have named cheaters. -/
theorem few_of_keeps (hk : Keeps) : Few :=
  have fr := frames_of hk
  have run := framesRun_of fr
  have be := before_of hk fr run apart
  have bw := between_of fr run apart
  have cl := closing_of hk fr run apart
  have bk := batchKeeps_of split be bw cl run apart
  few_of (start_of hk) bk
    (batchStep_of bk (lateBatch_of lateFalls fr run apart split) (audit_of split be bw (testing_of hk) cl mass run apart) run apart)
    (listStep_of lateFalls run apart) within
theorem progress_of (shut : KeysShut) (copy : Copy) (steady : Steady) (timely : Timely) (twice : Twice) (hk : Keeps) (hn : KeepsNet) : Progress :=
  join copy (union_of copy steady) (rareTag_of hk timely logged) (rareKey_of shut logged) (rareRow_of hk timely logged)
    (rareLane_of hk hn twice logged) (rareLeaf_of logged)
theorem foulUnder_of_parts (shut : KeysShut) (copy : Copy) (steady : Steady) (timely : Timely) (twice : Twice) (hk : Keeps) (hn : KeepsNet) : FoulUnder :=
  foulUnder_of (few_of_keeps hk) copy (union_of copy steady) (rareTag_of hk timely logged) (rareKey_of shut logged) (rareRow_of hk timely logged)
    (rareLane_of hk hn twice logged) (rareLeaf_of logged)

end RobustTables.Luck

namespace RobustTables
open Sound
theorem progress_of (shut : KeysShut) (steady : Steady) : Progress :=
  Luck.progress_of shut copy steady (timely_of keeps keepsNet) twice keeps keepsNet
theorem foulUnder_of (shut : KeysShut) (steady : Steady) : Luck.FoulUnder :=
  Luck.foulUnder_of_parts shut copy steady (timely_of keeps keepsNet) twice keeps keepsNet
end RobustTables
