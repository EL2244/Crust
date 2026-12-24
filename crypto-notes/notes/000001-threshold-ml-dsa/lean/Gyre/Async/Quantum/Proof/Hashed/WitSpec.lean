import Gyre.Async.Quantum.Proof.Hashed.Sides
import Gyre.Async.Witness.Model.WideDef
/-! # Gyre with real digests: paths, binding and a dealing

This module states `Paths`, `Binds` and the witness `Deals`. The digests `digs` of the game in Statement/HashedGame lie
below 2^512, so they never satisfy `Digs.OneToOne`. No claim ties the view `see` to the view with ideal digests. No witness here
reaches box M or a key under `Scene.Ok`, drops an action in `Passes`, or opens a root in part. -/
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Hashed
open Gyre.Async Gyre.Async.Ctx
section
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Game
variable (L : Type) [Field L] [Algebra Fq L]
end
/-- The digests are one to one. This holds for leaf digests on leaves that differ at most in `part`, together with their
extra argument. It also holds for list digests on leaves that differ at most in `frag`, for node digests, and for
vector digests with fixed names. -/
def Digs.OneToOne {P A : Type} (D : Digs P A) : Prop :=
  (∀ (a b : Leaf P A) d e, { a with part := b.part } = b → D.leaf a d = D.leaf b e → a = b ∧ d = e) ∧
  (∀ a b : Leaf P A, { a with frag := b.frag } = b → D.list a = D.list b → a = b) ∧ Function.Injective2 D.node ∧
  ∀ s st j k, Function.Injective (D.vec s st j k)
variable (K A P : Type) [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
/-- Each leaf of an honest header on a good committee is valid at its place, and its key agrees, on some `way` that the
view `see` shows. The entries of the leaf path lie in the levels of the leaf tree or are the key hash. When the item
has values, the total and its path come from the tree of totals. -/
def Paths : Prop := ∀ (D : Digs P A) (c : Ctx K A P) s i prev N keys sh l h, c.committeeOk s.committee → s.t ≤ s.m →
  i ∈ s.members → nOk s i N → keys.length = s.n → (∀ g ∈ keys, g.length = s.f + 1) → l ∈ s.members → l ≠ i → h ∈ s.members →
  let H := header D c s i prev N keys sh; let item := c.mkItem s i prev N keys sh l
  let r := c.mkRoot s i prev N l (keyOf keys l) item; let zs := totals c (c.weighs s i H) s i prev N keys sh
  ∃ way, valid D c way s i H l h (c.mkLeaf s i prev N l (keyOf keys l) item h) ∧
    agree D c way s i H l h ((keyOf keys l).headD 0) ∧
    (∀ d ∈ way.leaf l h, d ∈ levels D (Plan.lg s.m) (r.dropLast.map (leafDig D)) ++ r.getLast?.toList.map (D.leaf · 0)) ∧
    (c.itemVals s i prev N l ≠ [] → way.total l ∈ zs.map (·.frag) ∧
      ∀ d ∈ way.path l, d ∈ levels D (Plan.lg s.m) (totalDigs D zs))
/-- Under one-to-one digests, a root fixes each stub that `leads` to it together with its path. It also fixes each valid
leaf, each rooted total, and the root built from each key and item that pass. A proof fixes the vector that a king
takes with `takeVec`. -/
def Binds : Prop := ∀ (D : Digs P A) (c : Ctx K A P), D.OneToOne →
  (∀ way way' s i H l z z', leads D way s i H l z → leads D way' s i H l z' → z.h = z'.h →
    z = z' ∧ way.leaf l z.h = way'.leaf l z.h) ∧
  (∀ way way' s i H l h lf lf', valid D c way s i H l h lf → valid D c way' s i H l h lf' → lf = lf') ∧
  (∀ way way' s i H l, rooted D c way s i H l → rooted D c way' s i H l → way.total l = way'.total l) ∧
  (∀ way way' s i H l key item key' item', pass D c way s i H l key item → pass D c way' s i H l key' item' →
    c.mkRoot s i H.prev H.N l key item = c.mkRoot s i H.prev H.N l key' item') ∧
  ∀ x x' s st k ds ds' m m' j pf xs xs', takeVec D c x s st k ds m j = some (pf, xs) →
    takeVec D c x' s st k ds' m' j = some (pf, xs') → xs = xs'
variable {K A P}
/-- Some scene with `Scene.Ok` over `Game.K48` reaches a dealing, so the premises of `Lifts` hold on a run with a dealing. -/
def Deals : Prop := ∃ S : Scene K48, S.Ok ∧ ∃ s ks H, S.last.Had (.dealt s ks H)
end Gyre.Async.Hashed
