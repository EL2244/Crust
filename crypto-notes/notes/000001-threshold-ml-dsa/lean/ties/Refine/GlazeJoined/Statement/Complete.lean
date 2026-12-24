import Refine.GlazeJoined.Statement.Relation
/-! # The verifiers accept what the provers give, under each family of streams -/
noncomputable section
namespace Refine.GlazeJoined

/-- **A proof of a score on the cap of its block is accepted**, and it opens to the digest of the block and to the digest of its leaf. -/
def Completes : Prop := ∀ H L b s d cap first (x : List Leaf) l k r fresh π, L = narrow ∨ L = wide →
  commitBlock H L b = some (d, cap) → leaves H L b first x = some l → ∀ hk : k < x.length, x[k].a.length = 257 → s.attempt = first + k →
  prove H L b s cap x[k] r fresh = some (.ok π) → verify H L s π = some (some (d, l[k]!))
/-- **A proof on a key block is accepted** for its digest and its tie. -/
def KeyCompletes : Prop := ∀ H L b binding U d π, L = narrow ∨ L = wide → commitKey H L b = some d →
  proveKey H L b binding U = some (.ok π) → verifyKey H L b.context d binding U (tie b.kappa b.nu U) π = some true

end Refine.GlazeJoined
