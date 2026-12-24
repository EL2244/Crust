import Refine.GyreHelpedBatch.Statement.Outputs
import Refine.GyreHelpedBatch.Statement.Play.Game
/-! # The preparer: one stored key from the batch to its sender

Outside the crate a sender comes from `Preparer` alone, and one preparer gives one sender. This rests on the privacy of `Sender::new` and of
the fields, on the move of `self` in `sender` and on the feature `testing` being off. The translation shows none of these.

The calls test that the key serves the public value that the caller gives (`kid`, `ρ`, `t` and the shape) and that its number is a helper's,
and make the geometry from these numbers. `for_key` refuses more than 70 groups. That a key comes from key generation or from its stored form rests on privacy too.
A loaded key holds the parts and the pin of its string, so the host keeps the guard secret and never forms or seals a string itself.
No claim here shows that the parts of a key come from one key generation.
`OwnKey` and `AsCaller` speak of calls that return, and `InGames` and `Prepared` say when they do. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open prepare (Preparer)
open List (ofFn)

/-- The key serves the public value, and its number is that of a helper. -/
def Suits (p : key.Public) (k : key.HelperKey) : Prop := Pinned k.kid k.pin p ∧ k.me.val < p.helpers.val
/-- **Its own key.** A key that does not suit makes no preparer, and neither do more than 70 groups. A preparer keeps its key and the geometry of the public value's numbers, and
its helper is made on this geometry and on the number, the pair keys and the `kid` of this key. Rounds are the helper's on this geometry
and keep both. A sender holds this key and the helper's names, and comes only from a helper that has passed, under a public value that the
key serves. -/
def OwnKey : Prop := Wide → ∀ [Streams],
  (∀ p k task seed B, (¬ Suits p k ∨ 70 < B.val → Preparer.for_key p k task seed B = ok none) ∧
    ∀ x, Preparer.for_key p k task seed B = ok (some x) → x.key = k ∧ pack.Geometry.new p.helpers p.corrupt p.lanes = ok (some x.geo) ∧
      ∃ m, engine.Helper.new groupsOf x.geo k.me k.peers k.kid task seed m = ok x.engine) ∧
  ∀ x : Preparer, x.step = ok x.engine.step ∧ x.rid = ok x.engine.rid ∧
    (∀ b, x.round b = (fun r => (r.1, { x with engine := r.2 })) <$> x.engine.round groupsOf x.geo b) ∧
    ∀ p s v, x.sender p = ok (some (s, v)) →
      s.key = x.key ∧ s.kid = x.engine.kid ∧ s.rid = x.engine.rid ∧ x.engine.step = .Passed ∧ Pinned x.key.kid x.key.pin p
/-- **The callers of `Hands` and of the games take the preparer's steps.** For a key that suits, the helper that they make on the geometry of
the public value is the preparer's, up to 70 groups. Above 70 the call gives none, where their helper sends its nonce, refuses the next message and never
passes. Where both return, a sender that the preparer gives is theirs, and so is the lack of one. -/
def AsCaller : Prop := Wide → ∀ [Streams] (p : key.Public) (k : key.HelperKey),
  (∀ geo task seed (B : Usize) x, Suits p k → pack.Geometry.new p.helpers p.corrupt p.lanes = ok (some geo) →
    makeHelper geo p k B.val task seed = ok x → Preparer.for_key p k task seed B = ok (if B.val ≤ 70 then some ⟨geo, x, k⟩ else none)) ∧
  (∀ task seed (B : Usize) n, Play.begin p k B.val task seed = ok n → n.pub = p ∧ n.sk = k ∧ n.sender = none ∧ (Suits p k →
    Preparer.for_key p k (arr 32#usize task) (arr 32#usize seed) B = ok (if B.val ≤ 70 then some ⟨n.geo, n.helper, k⟩ else none))) ∧
  ∀ geo x r, Preparer.sender ⟨geo, x, k⟩ p = ok r → (∀ s x', makeSender p k x = ok (s, x') → r.map (·.1) = s) ∧
    ∀ s, Play.Node.sends ⟨p, k, geo, x, none⟩ = ok s → r.map (·.1) = s
/-- **In the games** the keys suit, and where the caller's step to a sender returns, so does the preparer's. The game's helper goes on after
a request for a hand-off, and a preparer ends there. No claim carries the count of groups through the games' rounds, and the public part
that `sender` also gives does not occur in the games. -/
def InGames : Prop := Wide → ∀ [X : Streams] (P : Setting) p, IsPublic p P → ∀ k (y : HelperKey P), IsHelperKey k y →
  Suits p k ∧ ∀ O, Plays X.toExt O → ∀ (x : engine.Helper Groups) geo s, Small x.program.parts.val →
    Play.Node.sends ⟨p, k, geo, x, none⟩ = ok s → ∃ r, Preparer.sender ⟨geo, x, k⟩ p = ok r
/-- **A signing batch on the public calls.** On a valid shape a valid key makes a preparer of up to 70 groups, and else none.
It follows the model's plan on the model's circuit. It gives a
sender exactly when the plan has passed. That sender holds the plan's result with no group marked, beside the public parts of all groups.
At two lanes or more, a batch of 62 to 70 groups stops after its nonce and never passes. Allocation always succeeds here, and `OwnKey` binds `step` and `rid` to the
helper's fields alone. -/
def Prepared : Prop := Wide → ∀ (X : Streams) O, Draws X O → ∀ (P : Setting) p, IsPublic p P →
  ∀ k (y : HelperKey P), IsHelperKey k y → ∀ (B : Usize) (task seed : Array U8 32#usize),
  let w : Part ⟨P.m, P.h, P.k⟩ (Fin B.val → Circuit.Out P.k Fq) :=
    ⟨y.me, y.peer, P.kid, bytes task.val, bytes seed.val, sizes P.k B, Circuit.groups (At P.k (helperPt y.me)) B P.a.2⟩
  ∃ R : Preparer → Helper ⟨P.m, P.h, P.k⟩ → Prop, Preparer.for_key p k task seed B ⦃ r => match r with
      | some x => B.val ≤ 70 ∧ IsGeometry x.geo ⟨P.m, P.h, P.k⟩ ∧ R x (.new _)
      | none => ¬ Valid ⟨P.m, P.h, P.k⟩ ∨ 70 < B.val ⦄ ∧ ∀ x z, R x z →
    (∀ b : Slice U8, Small b.val →
      x.round b ⦃ r x' => Gives Sent r (z.round O w (bytes b.val)).1 ∧ R x' (z.round O w (bytes b.val)).2 ⦄) ∧
    x.sender p ⦃ r => match r with
      | some (s, v) => z.stage = .passed ∧ ∃ o, z.node O w = .pass o ∧
          IsSender s ⟨y, z.rid, ofFn fun b => (readyOf (o b), false), P.kid⟩ ∧ Sent v ((ofFn o).flatMap fun a => (readyOf a).shown)
      | none => z.stage ≠ .passed ⦄
end Refine.GyreHelpedBatch
