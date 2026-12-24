import Refine.MoulinMajorityFull.Proof.Game.Field
import MoulinMajority.Model.CheckTerms
import MoulinMajority.Model.PackedParty
open Moulin MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof MoulinMajority

inductive Kd | square | masked | mixed | nx | tie | good
  deriving DecidableEq
def Kd.side : Kd → ℕ | .nx => 1 | .tie => 2 | .good => 2 | _ => 0

structure View where
  (shows : ℕ) (kind : ℕ → Kd) (values pairs : ℕ → ℕ) (pair : ℕ → ℕ → ℕ → ℕ → Fp) (v out : ℕ → ℕ → Fp)

structure Cl where (kind : Kd) (pairs : List (Fp × Fp)) (add : Fp) (z : ℕ → Fp) (out : Fp)

namespace View
variable (V : View) (k : ℕ)
def prods (s i : ℕ) : List (Fp × Fp) := (List.range (V.pairs s)).map fun p => (V.pair s p 0 i, V.pair s p 1 i)
def zOf (s i : ℕ) : ℕ → Fp := if 0 < (V.kind s).side then fun sl => V.out s (k * i + sl) else 0
def cl (s i : ℕ) : List Cl := match V.kind s with
  | .square => [⟨.square, [(V.pair s 0 0 i - V.out s i, V.pair s 0 0 i + V.out s i)], V.v s i, 0, V.out s i⟩,
      ⟨.square, [(V.out s (V.values s + i), V.out s i)], V.v s i - 1, 0, V.out s (V.values s + i)⟩]
  | .masked => [⟨.masked, V.prods s i, V.v s i - V.out s i, 0, V.out s i⟩]
  | kd => [⟨kd, V.prods s i, V.v s i, V.zOf k s i, V.out s i⟩]
def flat : List Cl := (List.range V.shows).flatMap fun s => (List.range (V.values s)).flatMap (V.cl k s)
end View

variable {G : Setup}
def clOf (k : ℕ) (v : Dealt) (y : SlotRelation) : List (Fp × Fp) × Fp × (ℕ → Fp) :=
  (y.pairs.map fun p => (MoulinMajority.read v p.1, MoulinMajority.read v p.2), MoulinMajority.read v y.l, fun s => if s < k then MoulinMajority.read v (y.z s) else 0)
def clBase (v : Dealt) (y : SlotRelation) : List (Fp × Fp) × Fp := (y.pairs.map fun p => (MoulinMajority.read v p.1, MoulinMajority.read v p.2), MoulinMajority.read v y.l)
def Cl.base (y : Cl) : List (Fp × Fp) × Fp := (y.pairs, y.add)
def Cl.low (k : ℕ) (y : Cl) : List (Fp × Fp) × Fp × (ℕ → Fp) := (y.pairs, y.add, fun s => if s < k then y.z s else 0)
def mixBase (t : MoulinMajority.Task G) : ℕ := 2 * roots t + zeroed t 4
structure Reads (V : View) (t : MoulinMajority.Task G) (v : Dealt) (l : List SlotRelation) (keeps : Bool) : Prop where
  claims : (V.flat t.slots).map Cl.base = l.map (clBase v)
  outputs : keeps = true → (V.flat t.slots).map (Cl.low t.slots) = l.map (clOf t.slots v)
  mixed : ∀ j (h : j < (V.flat t.slots).length), (V.flat t.slots)[j].kind = .mixed ↔ mixBase t ≤ j ∧ j < mixBase t + polysPerVector t
  outs : ∀ j (h : j < (V.flat t.slots).length), (V.flat t.slots)[j].kind = .mixed →
    (V.flat t.slots)[j].out = MoulinMajority.read v (Packed.mixed t (j - mixBase t))

theorem Reads.length {V : View} {t : MoulinMajority.Task G} {v : Dealt} {l : List SlotRelation} {keeps : Bool} (h : Reads V t v l keeps) :
    (V.flat t.slots).length = l.length := by
  simpa using congrArg List.length h.claims
end Refine.MoulinMajorityFull.Packed
