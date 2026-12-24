import MoulinMajority.Model.Bytes.Further
noncomputable section
namespace MoulinMajority.ByteMove
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Common (Layer Game Nothing Gains Sends)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

def probeGame (k : Kit G) (α : Type) : Game (Party G → Bytes) (Reply (G := G)) α :=
  (aboveKeyed k α).comp ((safe k true).comp (kemGame k))

end MoulinMajority.ByteMove
