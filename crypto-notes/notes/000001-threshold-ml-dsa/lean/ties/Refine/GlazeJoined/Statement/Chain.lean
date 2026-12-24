import Refine.GlazeJoined.Statement.Keys
import Refine.GlazeJoined.Statement.PoolCalls
/-! # The calls on keys and pools give the premises on a signer -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Rust glaze_joined Classical
open Glaze (Words64)

/-- **The premises are met.** On a made group, each key that load or checked gives from a list in the plain kind meets what Premises asks of a key and the premise of the start
of a pool, and each pool that a session on a request by kinds for this group gives may be handed to take. -/
def Chains : Prop := ∀ [Ext] g A Φ, Words64 → Made g A Φ →
  (∀ named (l : keys.List) e K, Plain l.form →
    keys.load named l e = .ok (.Ok K) ∨ keys.checked named l e = .ok (.Ok K) →
      ((keyOf g A K).Serves (setting g A Φ) → Tested g.row K) ∧ Glaze.Small 31 (Glaze.ip K.tested.kappa)) ∧
  ∀ set blocks q r x, pool.Request.new g set blocks = .ok q → Pooled.Gave (Pooled.askOf q) r x → (Ask.take r).Ok (setting g A Φ)

end Refine.GlazeJoined
