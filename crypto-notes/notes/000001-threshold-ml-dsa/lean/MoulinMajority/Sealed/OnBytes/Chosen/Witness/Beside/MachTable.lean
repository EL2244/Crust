import MoulinMajority.Sealed.OnBytes.Chosen.Witness.Beside.MachTableSpot
/-! # The run beside a corrupt member: MachTable -/
noncomputable section
namespace MoulinMajority.Beside.ByteMove.Run
open MoulinMajority.ByteMove
open MoulinMajority.ByteMove.Run hiding Early' Fits Has Hit KeyRun Keys Late' Plain Sit Tested Tri all_rounds at' commonOf handOf heard hit_one keyRun_of keyRun_zero listOf listed lvl lvl_next lvl_other lvl_out lvl_self number_inj outOf ownOf padEnd padEnd_inj padEnd_length padEnd_one privateOf seatAt spotAt sumOf tableG tablePrf
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Byte
def seatAt (b : Fin 256) : Sit := Fin.ofNat 3 b.val
def tableG (T : Table Tri) (v : Sit → Fin 4 → Stream) (w y : Bytes) : Stream :=
  if w = label "source" then fun _ => y.getD 3 0
  else if w = label "draw" then v (seatAt (y.getD 3 0)) (Fin.ofNat 4 (y.getD 75 0).val)
  else pick (Hit w y) fun x => streamOf x.2.2.2 (T x.1 x.2.1 x.2.2.1)
def tablePrf (T : Table Tri) (w y : Bytes) : Stream :=
  if w = label "pad" then pick (padEnd · <:+ y) fun x => streamOf x.2.2 (T x.1 x.2.1 .online) else 0
end MoulinMajority.Beside.ByteMove.Run
