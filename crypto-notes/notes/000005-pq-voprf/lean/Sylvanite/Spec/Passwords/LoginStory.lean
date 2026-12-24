import Sylvanite.Spec.Passwords.World
import Sylvanite.Spec.Passwords.Login
/-! Fresh keys for honest runs. -/
namespace Sylvanite.Pw.Login
open Final

variable {K St SK : Type} (shape : Bytes → Option Shape) (t : Tables)

/-- An OPRF key with its reference, as the client and the server hold it, and the costs of its epoch. -/
structure Both (K SK : Type) where
  kref : Bytes
  pk : K
  sk : SK
  stretch : Stretch

/-- The cache is empty, the quota table has room, and every name has two units left. -/
def Tables.Room (rates : Rate × Rate) : Prop :=
  (∀ k, t.seen k = none) ∧ t.full = false ∧ ∀ k n, n ≤ 2 → ∃ q, charge rates (t.quota k) n t.now = .ok q

/-- KeyGen on the seed, and the client's validation of the key. -/
def generated {Leak : Type} (S : Scheme Bytes H Leak) (c : Stretch) (seed : Bytes) :
    Comp Bytes H (Option (Both S.CK S.SK)) := do
  let some (sk, pk) := (← S.keyGen seed).2 | pure none
  pure ((← S.validate pk (some (S.ref sk))).2.map (⟨S.ref sk, ·, sk, c⟩))

/-- Two fresh keys, then the party `c`. The result says that all succeeded, unless the keys have the same reference. -/
noncomputable def onFresh {Leak : Type} (S : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes)
    (c₁ c₂ : Stretch) (c : (old new : Both S.CK S.SK) → Party S.CK S.St S.SK Prop) : Comp Bytes H Prop := do
  let (s₁, s₂) := (← Comp.coin S.seed, ← Comp.coin S.seed)
  let (some old, some new) := (← generated S c₁ s₁, ← generated S c₂ s₂) | pure False
  (fun o => new.kref ≠ old.kref → o.1 = .ok True) <$> (c old new).run.sim (world S hard) []

end Sylvanite.Pw.Login
