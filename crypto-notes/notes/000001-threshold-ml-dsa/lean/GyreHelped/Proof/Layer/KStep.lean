import GyreHelped.Proof.Layer.Frame
import GyreHelped.Proof.Layer.InvKeep
/-! # The step that the honest holders and the middle host share

`StepOK` says of an ask that drawing the honest holders' state by `kappa` and then taking the honest holders' step gives the same law as
taking the middle host's step with keys and then drawing the new honest holders' state by `kappa`. Given this for each ask,
`lawWith_kernel` gives the whole run. The key shares are those of polynomials of degree `T - 1` through `s₁` and through each `σᵢ`, which is
what the sums with Lagrange weights below say. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open scoped BigOperators

section KStep
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)

/-- The honest holders' step, as a law. -/
def realHost (x : (W H expandA).Q ⊕ Ask L N) (st : State L N) : PMF (Two (W H expandA).R Ask.Reply x × State L N) :=
  LowerBounds.Exact.law (parties (fun y => call (R := (W H expandA).R) y) H L T a.2 s (PK.of a (image a.2 s)) C K key x st)

/-- The middle host's step with the keys `K`, as a law. -/
def midHostK (x : (W H expandA).Q ⊕ Ask L N) (u : MidSt L N) : PMF (Two (W H expandA).R Ask.Reply x × MidSt L N) :=
  LowerBounds.Exact.law (midParties H expandA L T a s C K key (some K) x u)

/-- The key shares sum with Lagrange weights to `s₁` and to each `σᵢ` over every signer set of `T` holders. -/
def KeysFit : Prop :=
  (∀ S : Finset (Fin N), #S = T → ∑ j ∈ S, weight S j • (key j).1 = modq s.1) ∧
  ∀ S : Finset (Fin N), #S = T → ∀ i k, ∑ j ∈ S, weight S j • (key j).2 i k = sigma L a.2 s (K i) k

/-- **The shared step** for the ask `x` from the state `u`. -/
def StepOK (x : (W H expandA).Q ⊕ Ask L N) (u : MidSt L N) : Prop :=
  (kappa H L a s C K key u).bind (realHost H expandA L T a s C K key x) =
    (midHostK H expandA L T a s C K key x u).bind fun r => (kappa H L a s C K key r.2).map (r.1, ·)

end KStep
end GyreHelped.Layer
