import Refine.SeedEngine.Statement.CheckWide
import Refine.SeedEngine.Statement.CoversShort
/-! # An honest check passes with dots, parts and residues modulo p

These claims read no code. They hold for batches and for the checks of runs. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

section
variable {R : Type} [CommRing R] (C : Checks R) (pt slot : ℕ → R) (P : Plan) (f : Folds) (S d : ℕ) (x : ℕ → Mem) (v : Mem)
/-- The lanes of wire a, as the line L reads them, share those of v in slot s. -/
def WireOn (L : Line) (s a : ℕ) : Prop := let read (u : Vec) := if L.ring = C.small then C.lanes u else C.values u
  ListOn pt slot S s d (fun j => read ((x j).points a)) (read (v.points a))
/-- The wires of a line share the values v, each part in its own slot, replies are public, and the rows hold on v. -/
def TrueLine (L : Line) : Prop := match L.slot with
  | some s => (∀ a ∈ formWires L.form ++ nats (L.wire.toList ++ L.dot.toList.flatMap fun e => [e.left.wire, e.right.wire]),
        WireOn C pt slot S d x v L s.val a) ∧ (∀ a ∈ L.parts.val, WireOn C pt slot S d x v L (node P a.val).slot.val a.val) ∧
      (∀ u ∈ L.public, ∀ j ∈ members S, (x j).publics u.val = v.publics u.val) ∧ ∀ r < L.count.val,
        row C v L r + L.dot.elim 0 (dotAt C v · r) + (L.parts.val.map fun a => entry C L (v.points a.val) r).sum = 0
  | none => (∀ a ∈ L.form.linear, ∀ s < P.terms.slots.val,
        OnCurve pt (slot s) S d (fun j => entry C L ((x j).points a.val) s) (entry C L (v.points a.val) s)) ∧
      ∑ s ∈ Finset.range P.terms.slots.val, row C v L s = 0
/-- True lines give first claims that share the claims on v slot by slot, and the errors of these add up to zero, under all weights. -/
def FirstIn : Prop := (∀ i ∈ order f, TrueLine C pt slot P S d x v (line P i)) →
  (∀ a ∈ f.last, ListOn pt slot S 0 d (fun j => C.values ((x j).points a.1.val)) (C.values (v.points a.1.val))) → ∀ w,
  (∀ s < P.terms.slots.val, PartsOn pt slot S s d (fun j => claimIn C P f (x j) w s (x j).points) (claimIn C P f v w s v.points)) ∧
  ∑ s ∈ Finset.range P.terms.slots.val, (claimIn C P f v w s v.points).error C = 0
end

/-- **First claims** in K, F and the ring over p, for values v that a store can hold. -/
def FirstLater : Prop := ∀ P, Plain P → CheckOk P → ∀ f ∈ allFolds P, ∀ S d x v store, Stands P store v → RowsThere P f v →
  (f.ring = .K → FirstIn checkK (pointE (deg P)) (slotE P.terms) P f S d x v) ∧ (f.ring = .F → FirstIn checkF pointF slotF P f S d x v) ∧
  (f.ring = .P26 → FirstIn checkP (fun j => inP (pointS j)) (fun s => inP (slotS s)) P f S d x v)
/-- **Levels** keep a claim with no error in these rings. -/
def StepsLater : Prop := (∀ P, StepsIn checkK (pointE (deg P)) (slotE P.terms)) ∧ StepsIn checkF pointF slotF ∧
  StepsIn checkP (fun j => inP (pointS j)) fun s => inP (slotS s)

def ChecksLater : Prop := FirstLater ∧ StepsLater

end Refine.SeedEngine.Batch.Check
