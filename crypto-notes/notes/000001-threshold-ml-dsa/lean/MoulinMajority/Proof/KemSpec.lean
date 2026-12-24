import MoulinMajority.Model.Bytes.Game
noncomputable section
namespace MoulinMajority.KemHyb
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing)
variable {G : Setup}

variable (k : Kit G)
def uniformRing : Game (Party G → Bytes) (KemCall.Reply (G := G)) Bool :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim) (KemState.first k) (KemCall.answer k true fun _ => false) fun b _ => pure b
end MoulinMajority.KemHyb
