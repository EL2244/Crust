import Refine.SeedEngine.Statement.Roots
import Refine.SeedEngine.Statement.Prime
import Rust.SeedEngineRings.Funs.RootsWide
/-! # Bits and trits modulo P

They follow the rule for q (Statement.Roots), with the constants of P. The opened values come from the coordinator, so the claims hold
for all of them. The lists a and b hold a party's own points of a and of a². -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical

/-- The points of n digits, where point p is the point that place p gives. Malformed on a value of P or more, and Test if a value,
a spare's too, is not good, or if the spares run out. -/
def digitPointsP (good : Fp → Prop) (point : ℕ → Fp) (opened : List ℕ) (n : ℕ) : Except Abort (List Fp) :=
  if ∃ y ∈ opened, wideP ≤ y then .error .Malformed
  else if ∃ y ∈ opened, ¬ good y then .error .Test
  else orElse .Test (((List.range n).mapM (pick opened n)).map (·.map point))

/-- The root r ≤ (P - 1) / 2 of a square. -/
def rootP (y : Fp) : Fp := epsilon fun r => r.val ≤ (wideP - 1) / 2 ∧ r ^ 2 = y
/-- (a / r + 1) / 2 for the root r of y. -/
def bitPointP (a y : Fp) : Fp := (a * Ring.inverse (rootP y) + 1) * Ring.inverse 2
/-- (a / s - b / s²) / 16231567131392 for s = y^80552121248427. -/
def tritPointP (a b y : Fp) : Fp :=
  let s := y ^ 80552121248427
  (a * Ring.inverse s - b * Ring.inverse (s ^ 2)) * Ring.inverse 16231567131392

def bitsP (a opened : List ℕ) (n : ℕ) : Except Abort (List Fp) :=
  digitPointsP IsSquare (fun p => bitPointP a[p]! opened[p]!) opened n
def tritsP (a b opened : List ℕ) (n : ℕ) : Except Abort (List Fp) :=
  digitPointsP (fun y => ∃ c, y = c ^ 3) (fun p => tritPointP a[p]! b[p]! opened[p]!) opened n

/-- The words hold these residues, each under P. -/
def HoldP (v : zeroize.Zeroizing (alloc.vec.Vec U64)) (l : List Fp) : Prop := nats v.val.val = l.map ZMod.val

/-- **The calls of roots/wide.rs**, on lists of one length under 2^30, with count digits and any number of spares. -/
def WideRoots : Prop := ∀ (a b opened : Slice U64) (count : Usize), opened.val.length < 2 ^ 30 → count.val ≤ opened.val.length →
  a.val.length = opened.val.length → RedP a.val →
  roots.wide.bits a opened count ⦃ r => Matches HoldP r (bitsP (nats a.val) (nats opened.val) count.val) ⦄ ∧
  (b.val.length = opened.val.length → RedP b.val →
    roots.wide.trits a b opened count ⦃ r => Matches HoldP r (tritsP (nats a.val) (nats b.val) (nats opened.val) count.val) ⦄)

/-- **The values are bits and trits.** Let a be other than zero. On the true square of a, the bit tells in which half a lies. On the true square and cube, the
value is -1, 0 or 1, and the three cube roots of an opened value give each of these once. -/
def BitsAndTritsP : Prop := ∀ a : Fp, a ≠ 0 → bitPointP a (a ^ 2) = (if a.val ≤ (wideP - 1) / 2 then 1 else 0) ∧
  tritPointP a (a ^ 2) (a ^ 3) ∈ ({-1, 0, 1} : Set Fp) ∧
  ∀ t ∈ ({-1, 0, 1} : Set Fp), ∃! c, c ^ 3 = a ^ 3 ∧ tritPointP c (c ^ 2) (a ^ 3) = t

end Refine.SeedEngine
