import Refine.GlazeSamples.Statement.Steps
import Refine.GlazeLasting.Statement.Check
/-! # Calls and verdicts of Check (section 6 of specs/glaze-lasting-samples.md)

Calls and verdicts name no session, group or load: the signer ties them. Lanes and beta are those of Refine.GlazeLasting. The steps stand in Refine.GlazeLevers. -/
noncomputable section
namespace Refine.GlazeSamples.Check
open Common (Bytes)
open Glaze (F)
open GlazeLasting (ZQ)
open GlazeLasting.Check (joined)

/-- A call whose messages have left. For each lane: the weights on the share, what the party adds to the sum of all omega, and the value t less the own part
of the claims. It keeps the joined keys of its group, partner by partner. -/
structure Call where
  cx : Bytes
  beta : List ZQ
  lasting : List (List ZQ)
  own : List ZQ
  due : List F
  keys : List ZQ
structure Read where
  call : Call
  messages : List (List ZQ × Bytes × Bytes)
/-- A call whose digit tests are made: the sums lw, the same values, and whether a test failed. -/
structure Tested where
  sums : List ZQ
  due : List F
  failed : Bool
/-- The sums of the five claims on joined tags or keys: those of the group, and under the weight w those on the share. -/
def Call.sums (c : Call) (fresh : List ZQ) (w : ZQ) (lasting : List ZQ) : List ZQ :=
  (List.range 5).map fun l => joined c.beta fresh l + w * dot c.lasting[l]! lasting

end Refine.GlazeSamples.Check
