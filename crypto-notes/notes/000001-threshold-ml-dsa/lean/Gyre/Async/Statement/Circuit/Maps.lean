import Gyre.Async.Statement.Circuit.Base
/-! # Linear maps on shared values -/
open Common

noncomputable section
namespace Gyre.Async.Arith
variable {S S' α α' : Type} [AddCommGroup S] [Module Fq S] [One S] [AddCommGroup S'] [Module Fq S'] [One S']

/-- `Image φ ψ c c'` holds when the circuit `c'` makes the same calls as the circuit `c`, with `φ` applied to every shared
value and `ψ` applied to the result. -/
inductive Image (φ : S → S') (ψ : α → α') : Circ S α → Circ S' α' → Prop
  /-- A circuit that returns `a` corresponds to a circuit that returns `ψ a`. -/
  | ret (a) : Image φ ψ (.ret a) (.ret (ψ a))
  /-- A request for `n` fresh shared values corresponds to the same request. The continuations must correspond for every
  answer `v`, where the second continuation receives `φ ∘ v`. -/
  | fresh {n k k'} : (∀ v, Image φ ψ (k v) (k' (φ ∘ v))) → Image φ ψ (.ask (.fresh n) k) (.ask (.fresh n) k')
  /-- A hash query on `x` corresponds to the same query. The continuations must correspond for every answer `o`. -/
  | hash {x k k'} : (∀ o, Image φ ψ (k o) (k' o)) → Image φ ψ (.ask (.hash x) k) (.ask (.hash x) k')
  /-- Opening the `n` shared values `v` corresponds to opening `φ ∘ v`. The continuations must correspond for every opened
  result `o`. -/
  | reveal {n v k k'} : (∀ o, Image φ ψ (k o) (k' o)) →
      Image φ ψ (.ask (.reveal n v) k) (.ask (.reveal n (φ ∘ v)) k')
  /-- A multiplication call on the shared arguments `x`, `y` and `l` corresponds to the same call on `φ ∘ x`, `φ ∘ y` and
  `φ ∘ l`. The continuations must correspond for every answer `o`. -/
  | multiply {n x y l k k'} : (∀ o, Image φ ψ (k o) (k' o)) →
      Image φ ψ (.ask (.multiply n x y l) k) (.ask (.multiply n (φ ∘ x) (φ ∘ y) (φ ∘ l)) k')
/-- This applies `φ` to the shared fields `xi`, `lam` (the mask m), `x` and `e` of a `Ready` value and keeps the field `d`
unchanged. -/
def Ready.map (φ : S → S') (r : Ready S) : Ready S' := ⟨φ ∘ r.xi, φ ∘ r.lam, φ ∘ r.x, φ ∘ r.e, r.d⟩

end Gyre.Async.Arith
