import Refine.Yedoma.Statement.Admit
import Refine.Yedoma.Proof.Key.Salt
import Refine.Yedoma.Proof.Seals
import Refine.SeedEngine.Proof.Name
import Refine.SeedEngine.Proof.Keys
import Refine.SeedEngine.Proof.Keys.Pair
/-! # The claims on the calls below a holder -/
namespace Refine.Yedoma.PartyProof
open Refine.SeedEngine (Words64)

/-- The claims on pools, orders, requests, sets, profiles and shares. -/
structure Below : Prop where
  (words : Words64) (reads : PoolReads) (changes : PoolChanges) (keeps : PoolKeeps) (orders : OnOrders) (requests : OnRequests)
  (sets : OnSets) (profiles : OnProfiles) (shares : OnShares)

end Refine.Yedoma.PartyProof
