import Refine.Glaze.Statement.Values
/-! # The hedge of fresh bytes -/
noncomputable section
namespace Refine.Glaze
open Rust
open Common (Bytes)

/-- The input of H_glaze/hedge: the party's own secret, the group's name, the party, the step, the request and the caller's bytes. -/
def hedgeParts (own group : Bytes) (party step : ℕ) (request fresh : Bytes) : List Bytes :=
  [own, group, two party, le 1 step, request, fresh]
/-- The 32 bytes that a step reads in the place of the caller's bytes. -/
def hedge (H : Hash) (κ : Key) (step : ℕ) (request fresh : Bytes) : Bytes :=
  Mldsa.read (stream H "glaze/hedge" (hedgeParts (κ.pairs.getD κ.id (.replicate 32 0)) κ.group κ.id step request fresh)) 0 32
end Refine.Glaze
