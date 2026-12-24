import Refine.GlazeJoined.Statement.Calls
/-! # Witnesses for the premises on a signer, the coordinator and the proofs -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Rust glaze_joined Classical
open Glaze (Words64)

/-- At each row in the plain kind, some group, key and pool meet the premises of Signs, the key serves the group, and a new signer takes the
pool. The coordinator opens a block on some replies. -/
def Met : Prop := Words64 → ∀ r, IsRow r → Plain r.form → ∃ (_ : Ext) (g : keys.Group) (A : _) (Φ : _) (K : keys.Key) (p : pool.Ready),
  g.row = r ∧ Premises g A Φ K ∧ (keyOf g A K).Serves (setting g A Φ) ∧ 0 < p.blocks.val ∧
  (∃ s, After g (setting g A Φ) K [(.take (readyOf p), .ok [])] s) ∧ ∃ d, Kept g (setting g A Φ) d
/-- At each layout, under some family of streams, the two verifiers accept some proof on a statement that is well formed, and refuse it with
one more byte. -/
def Accepts : Prop := ∀ L, L = narrow ∨ L = wide → ∃ H,
  (∃ s π y, verify H L s π = some (some y) ∧ verify H L s (π ++ [0]) = some none) ∧
  ∃ ctx d binding U t π, verifyKey H L ctx d binding U t π = some true ∧ verifyKey H L ctx d binding U t (π ++ [0]) = some false

end Refine.GlazeJoined
