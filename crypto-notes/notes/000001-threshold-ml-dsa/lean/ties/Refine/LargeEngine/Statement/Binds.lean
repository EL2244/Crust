import Refine.LargeEngine.Statement.Run
/-! # The chain fixes what a party has seen

In the model LargeTables the labels of streams, pads and MACs of a batch hold views, and in the code they hold the digests g of section 4 of specs/large-engine.md. Here a
view is written out as the digest of the plan, the request and the public part of each reply before the last list. The digest that a party holds is the name of its view after
each round, and two views with one name are equal unless two of the strings that they hash collide. No claim bounds the chance of a collision, and none
says that the digest of a plan fixes the plan. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Rust large_engine Classical Refine.SeedEngine
open Common (Bytes)

/-- The digest of the plan with the request, and then for each round its number and the public part of its reply. -/
inductive Trail
  | start (plan request : Bytes)
  | round (v : Trail) (r : ℕ) (shown : Bytes)
/-- A label with an input of H'. -/
abbrev Hashed := String × Bytes
def Hashed.value (x : Hashed) : Bytes := digest x.1 x.2
namespace Trail
/-- The call of H' that names the view. -/
def input : Trail → Hashed
  | start plan request => ("large-engine/name", plan ++ request)
  | round v r shown => ("large-engine/chain", le 2 r ++ v.input.value ++ shown)
/-- The name of the view. -/
def tag (v : Trail) : Bytes := v.input.value
/-- The calls of H' along the view. -/
def inputs : Trail → List Hashed
  | v@(start ..) => [v.input]
  | v@(round u ..) => v.input :: u.inputs
def Sized : Trail → Prop
  | start plan _ => plan.length = 64
  | round v r _ => v.Sized ∧ r < 2 ^ 16
end Trail

/-- **One name, one view,** or two of the strings hashed along the two views collide. -/
def Binds : Prop := ∀ v v' : Trail, v.Sized → v'.Sized → v.tag = v'.tag → v = v' ∨ ∃ x ∈ v.inputs, ∃ y ∈ v'.inputs, x ≠ y ∧ x.value = y.value

/-- The public part of the reply b in the round of s: all notes, all sums, and at form all but the sum of MACs. -/
def Party.shownOf (s : Party) (b : Bytes) : Bytes := let σ := stage s.plan s.round; let n := handedBytes (partsAt s.plan σ)
  match σ with
  | .Notes | .Level _ | .Blind => b
  | .Form => b.take n ++ b.drop (n + 32)
  | _ => []
/-- **A party holds the name of its view,** from the start to the last list, in rounds under 2^16. -/
def Tracked : Prop := (∀ k P q salt given chosen fresh y, (Party.start k P q salt given chosen fresh).run = some (.ok y) →
    let v := Trail.start (planDigest P) (requestBytes q); v.Sized ∧ y.1.view = v.tag) ∧
  ∀ (s : Party) (v : Trail) k b fresh y, v.Sized → s.view = v.tag → s.round < 2 ^ 16 → (s.step k b fresh).run = some (.ok y) →
    if stage s.plan s.round = .Last then y.2.view = s.view else let u := v.round s.round (s.shownOf b); u.Sized ∧ y.2.view = u.tag

/-- **The labels of MACs, pads and lists fix their fields:** use, round or number, the digest and the numbers of both ends. -/
def Labels : Prop := ∀ (t t' : points.Terms) (g g' x x' : Bytes) (u u' a a' b b' : ℕ), g.length = 64 → g'.length = 64 →
  let Same := g = g' ∧ numberAt t a = numberAt t' a' ∧ numberAt t b = numberAt t' b'
  (∀ k, macOn k u g a b = short (pairAt k (a + b - k.me.val)) "large-engine/mac" (le 1 u ++ ends k.terms a b ++ g) ∧
    listMac k g a b x = short (pairAt k (a + b - k.me.val)) "large-engine/list" (g ++ ends k.terms a b ++ digest "large-engine/points" x) ∧
    padsOf k u g = (List.range k.terms.n.val).map fun l => (prf (pairAt k l) "large-engine/pad" (le 2 u ++ g ++ ends k.terms (min k.me.val l) (max k.me.val l)), 0)) ∧
  listName u g = digest "large-engine/list-name" (le 1 u ++ g) ∧
  (u < 256 → u' < 256 → le 1 u ++ ends t a b ++ g = le 1 u' ++ ends t' a' b' ++ g' → u = u' ∧ Same) ∧
  (u < 2 ^ 16 → u' < 2 ^ 16 → le 2 u ++ g ++ ends t a b = le 2 u' ++ g' ++ ends t' a' b' → u = u' ∧ Same) ∧
  (g ++ ends t a b ++ x = g' ++ ends t' a' b' ++ x' → x = x' ∧ Same) ∧ (u < 256 → u' < 256 → le 1 u ++ g = le 1 u' ++ g' → u = u' ∧ g = g')

/-- The chain and the labels. -/
def Named : Prop := Binds ∧ Tracked ∧ Labels

end Refine.LargeEngine
