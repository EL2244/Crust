import NilasRoot.Statement
/-! # Small models: the premises can be met, both terms are needed, and so is each condition

The toy root keeps a list of the strings that it signed. The toy short-lived scheme has two keys: `true` is an honest key
with vouches, and `false` is the adversary's own, for which it has none. There are no oracles. -/
noncomputable section
namespace NilasRoot.Toy
open Classical Function Common

abbrev noOracles : Oracles := ⟨Empty, fun _ => Unit, fun _ => .pure ()⟩
/-- A signature is valid on the strings that were signed. A `weak` root takes no request, and each string is valid. -/
abbrev root (weak : Prop) : Root (noOracles.sum noOracles) where
  I := Unit
  Q := Bytes
  σ := List Bytes
  R _ := Unit
  first := pure ((), [])
  host m s := pure ((), m :: s)
  Key := Unit
  names m := some ((), m)
  took _ _ := ¬ weak
  Witness := Unit
  valid _ m _ s := pure (weak ∨ m ∈ s)
  enough _ _ l := l ≠ []
/-- The one move approves the message. A signature is the name of the key under which it verifies. If `coin` holds, the
test of the vouches tosses a coin, and lets the adversary's key pass on heads. -/
abbrev leaf (coin : Prop) : Leaf (noOracles.sum noOracles) where
  I := Unit
  Q := Unit
  σ := Bool
  R _ := Unit
  first := pure ((), false)
  host _ _ := pure ((), true)
  Cert := Bool
  Fields := Bool
  Signed := Bool
  check c := if coin then (fun b => if b then some false else none) <$> sample (unif Bool)
    else pure (if c then some true else none)
  passes f s _ := pure (s = f)
  unapproved _ _ _ s := s = false
/-- The string of a key is one byte. `careless` approvers take any string, and `loose` parties hold every string free. -/
abbrev join (weak coin careless loose : Prop) : Join where
  S := noOracles
  Z₀ := noOracles
  Z₁ := noOracles
  root := root weak
  leaf := leaf coin
  holds _ _ _ := True
  forms _ f m := pure (careless ∨ m = [if f then 1 else 0])
  View := Bool
  view := id
  verify := (leaf coin).passes
  read m := if m = [1] then some true else if m = [0] then some false else none
  free m := loose ∨ m = []
variable {weak coin careless loose : Prop}
/-- Makes the moves in order, then shows the string and signature of the key `k`, and names the honest certificate. -/
def plays (l : List (Move (join weak coin careless loose))) (k : Bool) :
    (join weak coin careless loose).game.Adversary (Output (join weak coin careless loose) × Bool) := fun _ =>
  l.foldr (fun x p => .ask (.inr x) fun _ => p) (.ret (⟨(), [if k then 1 else 0], (), k⟩, true))

/-- The conditions hold, an honest run is accepted and is no win, and each term is reached while the other is 0. A request
that the root refuses certifies nothing. -/
def Witnesses : Prop := (∀ weak, (join weak False False False).Ok) ∧
  (let Y := join False False False False; let A := plays (weak := False) [.approve [1] true, .leaf ()] true
    Y.game.adv (fun o => accepted (fun _ _ => True) o.1) A = 1 ∧ Y.broken A = 0) ∧
  (let Y := join False False False False; let A := plays (weak := False) [.approve [1] true] true
    Y.broken A = 1 ∧ Y.rootTerm A = 0) ∧
  (let Y := join True False False False; let A := plays (weak := True) [] false
    Y.broken A = 1 ∧ Y.leafTerm A = 0) ∧
  (let Y := join True False False False; let A := plays (weak := True) [.approve [1] true, .leaf ()] true
    Y.broken A = 1 ∧ Y.rootTerm A = 1)
/-- The same join with a verifier that accepts every signature. -/
abbrev blind : Join := { join False False False False with verify := fun _ _ _ => pure True }
/-- Gets the honest key certified, and shows a signature under the other key. -/
def fools : blind.game.Adversary (Output blind × Bool) := fun _ =>
  .ask (.inr (.approve [1] true)) fun _ => .ret (⟨(), [1], (), false⟩, true)
/-- The bound fails if one of the first three conditions is dropped and the other two hold, and it fails with all three if
the verifier's test is not the scheme's. -/
def Controls : Prop :=
  (let Y := join False False True False; let A := plays (careless := True) [.approve [0] true] false
    (∀ m, Y.free m → Y.read m = none) ∧ (∀ c, NoDraw (Y.leaf.check c)) ∧ Y.rootTerm A + Y.leafTerm A < Y.broken A) ∧
  (let Y := join False False False True; let A := plays (loose := True) [.root [0]] false
    (∀ x f m, Leaves (fun ok => ok → Y.read m = some f) (Y.forms x f m)) ∧ (∀ c, NoDraw (Y.leaf.check c)) ∧
    Y.rootTerm A + Y.leafTerm A < Y.broken A) ∧
  (let Y := join False True False False; let A := plays (coin := True) [.approve [0] true, .approve [0] true] false
    (∀ x f m, Leaves (fun ok => ok → Y.read m = some f) (Y.forms x f m)) ∧ (∀ m, Y.free m → Y.read m = none) ∧
    Y.rootTerm A + Y.leafTerm A < Y.broken A) ∧
  ((∀ x f m, Leaves (fun ok => ok → blind.read m = some f) (blind.forms x f m)) ∧ (∀ m, blind.free m → blind.read m = none) ∧
    (∀ c, NoDraw (blind.leaf.check c)) ∧ blind.rootTerm fools + blind.leafTerm fools < blind.broken fools)
end NilasRoot.Toy
