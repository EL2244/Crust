import Refine.SeedEngine.Statement.HonestCheck
/-! # An honest check passes modulo 2^n, P and the large prime

These claims read no code. True rows give first claims with no error, and each level keeps this. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- **Levels.** Let the claims p j share a claim v with no error. Then their errors share zero, and the values of a level are shared with
degree 2d. If the kept wire shares them with degree d, the next claims share a claim with no error. With one entry left, both tested
wires share zero once X is opened. -/
def StepsIn {R : Type} [CommRing R] (C : Checks R) (pt slot : ℕ → R) : Prop := ∀ S s d (p : ℕ → Parts R) v,
  PartsOn pt slot S s d p v → v.error C = 0 → OnCurve pt (slot s) S (2 * d) (fun j => (p j).error C) 0 ∧
  (∀ b, 1 ≤ b → b ≤ 8 → C.pack ∣ v.xs.length → ListOn pt slot S s (2 * d) (fun j => (p j).values C b) (v.values C b) ∧
    ∀ kept apart z, ListOn pt slot S s d kept (v.values C b) →
      PartsOn pt slot S s d (fun j => (p j).next C b apart (kept j) z) (v.next C b apart (v.values C b) z) ∧
      (v.next C b apart (v.values C b) z).error C = 0) ∧
  (v.size C 1 = 1 → ∀ i, OnCurve pt (slot s) S d (fun j => ((p j).laid C 1).tested (fun _ => (v.laid C 1).X () 0) i ()) 0)
def StepsWide : Prop := (∀ P n, 1 ≤ n → StepsIn (Wide.checkL n) (pointZ (deg P) n) (slotZ P.terms n)) ∧
  StepsIn checkSix (fun j => inSix (pointP j)) (fun _ => 0) ∧ StepsIn checkLarge (fun j => Large.inSix (Large.pointP j)) fun _ => 0
/-- **First claims modulo 2^n,** where points are held in all n bits, as when the check folds. The wires of the rows in slot s share the values v, replies are public, and each row of width k
vanishes modulo 2^k. Then the claims of slot s share a claim with no error, under all weights. -/
def FirstL : Prop := ∀ P f n S s d (x : ℕ → Wide.Seen (Lam n)) (v : Wide.Seen (Lam n)) w, Wide.RingOk n P f →
  let On := ListOn (pointZ (deg P) n) (slotZ P.terms n) S s d
  (∀ i ∈ nats f.small.val, let L := line P i
    (∀ a ∈ reads L.form, (v.points a).length = (node P a).count.val) ∧ (inSlot s (L, ([] : List (Lam n))) →
      (∀ a ∈ reads L.form ++ L.wire.toList.map (·.val), On (fun j => (x j).points a) (v.points a)) ∧
      (∀ u ∈ L.public, ∀ j ∈ members S, (x j).publics u.val = v.publics u.val) ∧
      ∀ r < L.count.val, 2 ^ (n - Wide.low L.ring) * rowL v L r = 0)) →
  (∀ a ∈ f.last, On (fun j => (x j).points a.1.val) (v.points a.1.val)) →
  PartsOn (pointZ (deg P) n) (slotZ P.terms n) S s d (fun j => Wide.claimIn P f (x j) w s (x j).points) (Wide.claimIn P f v w s v.points) ∧
    (Wide.claimIn P f v w s v.points).error (Wide.checkL n) = 0
/-- **With no folds,** on one slot or more, a row of width k holds its points in k bits alone. Let the wires of each row in slot s share their values modulo 2^k,
and let the row vanish modulo 2^k. Then the errors of the claims of slot s share zero with degree 2d. -/
def FirstOnSlots : Prop := ∀ P f n S s d (x : ℕ → Wide.Seen (Lam n)) (v : Wide.Seen (Lam n)) w, Valid P.terms → Wide.RingOk n P f →
  (∀ i ∈ nats f.small.val, let L := line P i; let k := Wide.low L.ring
    (∀ a ∈ reads L.form, (v.points a).length = (node P a).count.val ∧ ∀ j ∈ members S, ((x j).points a).length = (node P a).count.val) ∧
    (inSlot s (L, ([] : List (Lam n))) → 1 ≤ k ∧ k ≤ n ∧
      (∀ a ∈ reads L.form ++ L.wire.toList.map (·.val), ListOn (pointZ (deg P) k) (slotZ P.terms k) S s d
        (fun j => ((x j).points a).map (readAt (genL k))) ((v.points a).map (readAt (genL k)))) ∧
      (∀ u ∈ L.public, ∀ j ∈ members S, (x j).publics u.val = v.publics u.val) ∧ ∀ r < L.count.val, 2 ^ (n - k) * rowL v L r = 0)) →
  OnCurve (pointZ (deg P) n) (slotZ P.terms n s) S (2 * d) (fun j => (Wide.claimIn P f (x j) w s (x j).points).error (Wide.checkL n)) 0
/-- **First claims modulo P,** for values v that a store can hold. -/
def FirstSix : Prop := ∀ P f S d (x : ℕ → Mem) (v : Mem) store w, Plain P → (P.parties.folds = true → P.terms.slots.val = 1) →
  FoldsOk checkSix P f → f.whole.val = [] → Stands P store v → RowsThere P f v →
  let On := ListOn (fun j => inSix (pointP j)) (fun _ => 0) S 0 d
  (∀ i ∈ nats f.small.val, let L := line P i
    (∀ a ∈ reads L.form ++ L.wire.toList.map (·.val), On (fun j => checkSix.lanes ((x j).points a)) (checkSix.lanes (v.points a))) ∧
    (∀ u ∈ L.public, ∀ j ∈ members S, (x j).publics u.val = v.publics u.val) ∧ ∀ r < L.count.val, row checkSix v L r = 0) →
  (∀ a ∈ f.last, On (fun j => ((x j).points a.1.val).sixes) (v.points a.1.val).sixes) →
  PartsOn (fun j => inSix (pointP j)) (fun _ => 0) S 0 d (fun j => claimIn checkSix P f (x j) w 0 (x j).points)
    (claimIn checkSix P f v w 0 v.points) ∧ (claimIn checkSix P f v w 0 v.points).error checkSix = 0
/-- **First claims modulo the large prime,** where all products are whole and no line lies in the check ring. -/
def FirstLarge : Prop := ∀ P f S d (x : ℕ → Mem) (v : Mem) store w, FoldsOk checkLarge P f → f.whole.val = [] → Stands P store v → RowsThere P f v →
  let On := ListOn (fun j => Large.inSix (Large.pointP j)) (fun _ => 0) S 0 d
  (∀ i ∈ nats f.small.val, let L := line P i
    (∀ a ∈ reads L.form ++ L.wire.toList.map (·.val), On (fun j => checkLarge.lanes ((x j).points a)) (checkLarge.lanes (v.points a))) ∧
    (∀ u ∈ L.public, ∀ j ∈ members S, (x j).publics u.val = v.publics u.val) ∧ ∀ r < L.count.val, row checkLarge v L r = 0) →
  (∀ a ∈ f.last, On (fun j => ((x j).points a.1.val).large6s) (v.points a.1.val).large6s) →
  PartsOn (fun j => Large.inSix (Large.pointP j)) (fun _ => 0) S 0 d (fun j => wholeClaim checkLarge P f (x j) w) (wholeClaim checkLarge P f v w) ∧
    (wholeClaim checkLarge P f v w).error checkLarge = 0

def ChecksWide : Prop := StepsWide ∧ FirstL ∧ FirstOnSlots ∧ FirstSix ∧ FirstLarge

end Refine.SeedEngine.Batch.Check
