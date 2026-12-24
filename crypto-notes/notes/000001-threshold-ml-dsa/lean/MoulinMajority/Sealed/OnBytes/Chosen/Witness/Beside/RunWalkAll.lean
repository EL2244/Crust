import MoulinMajority.Sealed.OnBytes.Chosen.Witness.Beside.RunWalkReply
/-! # The run beside a corrupt member: RunWalkAll -/
noncomputable section
namespace MoulinMajority.Beside.ByteMove.Run.Walk
open MoulinMajority.ByteMove
open MoulinMajority.ByteMove.Run hiding Early' Fits Has Hit KeyRun Keys Late' Plain Sit Tested Tri all_rounds at' commonOf handOf heard hit_one keyRun_of keyRun_zero listOf listed lvl lvl_next lvl_other lvl_out lvl_self number_inj outOf ownOf padEnd padEnd_inj padEnd_length padEnd_one privateOf seatAt spotAt sumOf tableG tablePrf
open MoulinMajority.ByteMove.Run.Walk hiding First Shape audits_plain bytesAt cands_plain common_eq csAt cs_keys cutOf cut_eq find_eq find_seats handed_eq heard_eq listed_eq listed_first listed_late lone mem_ps on_zero pieceAt private_eq ps_find s0 s1 s2 shape sit sorted spreads
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte
open MoulinMajority.Approvals (Path Does hashOf keyOf)
open MoulinMajority.Linking.Keep (openRest short_parts)
variable {pk : Sit → Bytes}
def s0 : Sit := ⟨0, by decide⟩
def s1 : Sit := ⟨1, by decide⟩
def s2 : Sit := ⟨2, by decide⟩
theorem sorted : (univ : Finset Sit).sort (· ≤ ·) = [s0, s1, s2] := by rw [Fin.sort_univ]; rfl
theorem sit (j : Sit) : j = s0 ∨ j = s1 ∨ j = s2 := by simpa [sorted] using (Finset.mem_sort (· ≤ ·)).2 (mem_univ j)
theorem on_zero : Tri.members 0 = univ := Witness.trio_on_zero
end MoulinMajority.Beside.ByteMove.Run.Walk
namespace MoulinMajority.Beside.ByteMove.Run
open MoulinMajority.ByteMove
open MoulinMajority.ByteMove.Run hiding Early' Fits Has Hit KeyRun Keys Late' Plain Sit Tested Tri all_rounds at' commonOf handOf heard hit_one keyRun_of keyRun_zero listOf listed lvl lvl_next lvl_other lvl_out lvl_self number_inj outOf ownOf padEnd padEnd_inj padEnd_length padEnd_one privateOf seatAt spotAt sumOf tableG tablePrf
end MoulinMajority.Beside.ByteMove.Run
