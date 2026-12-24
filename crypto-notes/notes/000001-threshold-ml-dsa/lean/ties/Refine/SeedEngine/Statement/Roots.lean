import Refine.SeedEngine.Statement.Readings
import SeedEngine.Statement.Moduli
/-! # Bits and trits modulo q, and the map γ of the link

Section 6 of specs/seed-engine.md. The opened values come from the coordinator, so the claims hold for all of them. The lists a and b
hold a party's own points of a and of a². -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical

/-- The places from n on whose opened value is not zero, in rising order. -/
def spareLanes (opened : List ℕ) (n : ℕ) : List ℕ := (List.range' n (opened.length - n)).filter fun i => opened[i]! ≠ 0
/-- The place that serves digit i of n. A digit whose opened value is zero takes the next spare, after those that earlier digits
took. There is none if the spares have run out. -/
def pick (opened : List ℕ) (n i : ℕ) : Option ℕ :=
  if opened[i]! ≠ 0 then some i else (spareLanes opened n)[(opened.take i).count 0]?
/-- The points of n digits, where point p is the point that place p gives. Malformed on a value of q or more, and Test if a value,
a spare's too, is not good, or if the spares run out. -/
def digitPoints (good : Fq → Prop) (point : ℕ → Fq) (opened : List ℕ) (n : ℕ) : Except Abort (List Fq) :=
  if ∃ y ∈ opened, q ≤ y then .error .Malformed
  else if ∃ y ∈ opened, ¬ good y then .error .Test
  else orElse .Test (((List.range n).mapM (pick opened n)).map (·.map point))

/-- The root r ≤ (q - 1) / 2 of a square. -/
def root (y : Fq) : Fq := epsilon fun r => r.val ≤ (q - 1) / 2 ∧ r ^ 2 = y
/-- (a / r + 1) / 2 for the root r of y. -/
def bitPoint (a y : Fq) : Fq := (a * Ring.inverse (root y) + 1) * Ring.inverse 2
def IsCube (y : Fq) : Prop := ∃ c, y = c ^ 3
/-- (a / s - b / s²) / 1898495 for s = y^1862315. -/
def tritPoint (a b y : Fq) : Fq :=
  let s := y ^ 1862315
  (a * Ring.inverse s - b * Ring.inverse (s ^ 2)) * Ring.inverse 1898495

def bits (a opened : List ℕ) (n : ℕ) : Except Abort (List Fq) :=
  digitPoints IsSquare (fun p => bitPoint a[p]! opened[p]!) opened n
def trits (a b opened : List ℕ) (n : ℕ) : Except Abort (List Fq) :=
  digitPoints IsCube (fun p => tritPoint a[p]! b[p]! opened[p]!) opened n

/-- The words hold these residues, each under q. -/
def HoldQ (v : zeroize.Zeroizing (alloc.vec.Vec U32)) (l : List Fq) : Prop := nats v.val.val = l.map ZMod.val

/-- **The calls of roots.rs**, on lists of one length under 2^30, with count digits and any number of spares. -/
def Roots : Prop := ∀ (a b opened : Slice U32) (count : Usize), opened.val.length < 2 ^ 30 → count.val ≤ opened.val.length →
  a.val.length = opened.val.length → Red a.val →
  roots.bits a opened count ⦃ r => Matches HoldQ r (bits (nats a.val) (nats opened.val) count.val) ⦄ ∧
  (b.val.length = opened.val.length → Red b.val →
    roots.trits a b opened count ⦃ r => Matches HoldQ r (trits (nats a.val) (nats b.val) (nats opened.val) count.val) ⦄)

/-- **The values are bits and trits.** A place that serves a digit has an opened value other than zero, and serves no other digit.
On the true square of a, the bit tells in which half a lies. On the true square and cube, the value is -1, 0 or 1, and the three
cube roots of an opened value give each of these once. -/
def BitsAndTrits : Prop :=
  (∀ opened n i p, i < n → n ≤ opened.length → pick opened n i = some p →
    p < opened.length ∧ opened[p]! ≠ 0 ∧ ∀ j < n, pick opened n j = some p → j = i) ∧
  ∀ a : Fq, a ≠ 0 → bitPoint a (a ^ 2) = (if a.val ≤ (q - 1) / 2 then 1 else 0) ∧
    tritPoint a (a ^ 2) (a ^ 3) ∈ ({-1, 0, 1} : Set Fq) ∧
    ∀ t ∈ ({-1, 0, 1} : Set Fq), ∃! c, c ^ 3 = a ^ 3 ∧ tritPoint c (c ^ 2) (a ^ 3) = t

/-- **The larger preimage under γ and the weights of γ** are those of the model. -/
def GammaCalls : Prop :=
  (∀ x : U32, x.val < q → link.preimage x ⦃ r => r.val = min (x.val + x.val / 1023) (2 ^ 23 - 1) ∧
    ∀ n i, r.val.testBit i.val = (SeedEngine.Modulus.large n).preimage (res x) i ⦄) ∧
  ∀ (i : Usize) (h : i.val < 23), link.gamma_weight i ⦃ r => r.val = SeedEngine.gammaWeight ⟨i.val, h⟩ ⦄

end Refine.SeedEngine
