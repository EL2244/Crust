import Refine.OutsideTables.Statement.Hand
/-! # The coordinator's sums of rows

Sections 3 and 4 of specs/outside-tables.md. A sum has no value if a part is malformed. -/
noncomputable section
namespace Refine.OutsideTables
open Aeneas Aeneas.Std Aeneas.Std.WP Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp unpackP)
open Refine.Frazil (IsDigits)
open _root_.Moulin (Digits phase)

/-- n bytes from place i on, and part k of a string cut into parts of these lengths. -/
def piece (b : Bytes) (i n : ℕ) : Bytes := (b.drop i).take n
def partOf (lens : List ℕ) (b : Bytes) (k : ℕ) : Bytes := piece b (lens.take k).sum lens[k]!
def ifIn (a : ℕ) (O : List ℕ) (n : ℕ) : ℕ := if a ∈ O then n else 0

/-! ## Enrolment -/
def enrolLens (p : Profile) (S a : ℕ) : List ℕ := let first := (enrollers p S).take (keepers p)
  [ifIn a first 3680, ifIn a first (valLen (132, 1)), ifIn a (enrollers p S) (valLen (512, 0))]
def enrolSums (p : Profile) (S : ℕ) (m : List Bytes) : Except Abort Keyed :=
  let first := (enrollers p S).take (keepers p); let part a := partOf (enrolLens p S a) m[a]!
  if m.length ≠ p.m.val then .error .Order else orElse .Malformed do
    guard (∀ a < p.m.val, m[a]!.length = (enrolLens p S a).sum)
    let s₁ ← total first fun a => (unpackQ 1280 (part a 0)).map fun y => cast y * fun _ => weight pointQ (-1) (setOf first) a
    let wires ← total first fun a => (readVals (132, 1) (part a 1)).map (· * weightAt p first a 0)
    let products ← total (enrollers p S) fun a => (readVals (512, 0) (part a 2)).map (· * weightAt p (enrollers p S) a 0)
    pure ⟨s₁, wires, products⟩

/-! ## The hand-off -/
section
variable (p : Profile) (o : Order)
/-- The lengths of the parts that helper a sends for attempt y, and for bundle b. -/
def attemptLens (a y : ℕ) : List ℕ := let τ := o.turn.val
  [ifIn a (makersOf p 1 τ y) (192 * p.digits.val), ifIn a (makersOf p 0 τ y) 3680, ifIn a (sendersOf p τ y) (valLen (rows p, 0)),
    valLen (4 * rows p, 0), ifIn a (keepersOf p τ y) (64 * keepers p)]
def bundleLens (a b : ℕ) : List ℕ := [ifIn a (sendersOf p o.turn.val b) (valLen (wireLens p)), valLen (productLens p)]
/-- The lengths of all parts: attempts, bundles, the commitments on attempts and on coins, and the MACs. -/
def handLens (a : ℕ) : List ℕ :=
  let shown (n : ℕ) := (List.range n).map fun i => ifIn a (keepersOf p o.turn.val i) 64
  (List.range (count o 0)).flatMap (attemptLens p o a) ++ (List.range (count o 1 / slots p)).flatMap (bundleLens p o a) ++
    shown (count o 0) ++ shown (count o 2) ++ [32 * p.t.val]
end
/-- The sums for an attempt: the messages for y, w*, the rows of û and λ û, the wraps, and the commitments by place. -/
structure Kept where
  y : ℕ → Fq
  w : Digits
  (u lu : ℕ → Fp)
  wraps : Vals
  shown : Bytes
structure Handed where
  attempts : List Kept
  kits : List (Vals × Vals)
  (coins macs : List Bytes)
section
variable (p : Profile) (o : Order) (part : ℕ → ℕ → Bytes)
/-- Attempt y, from part k of helper a. The digits add up to J, and w* = rd(⌊q (2J + T₂) / 2^(r + 1)⌉). -/
def keptOf (y : ℕ) : Option Kept := do
  let τ := o.turn.val; let r := p.digits.val; let all := everyone p
  let J ← total (makersOf p 1 τ y) fun a => (unpack r 1536 (part a (5 * y))).map fun l (i : ℕ) => l[i]!
  let z ← total (makersOf p 0 τ y) fun a => (unpackQ 1280 (part a (5 * y + 1))).map cast
  let u ← total (sendersOf p τ y) fun a => (unpackP (rows p) (part a (5 * y + 2))).map fun l => spread p (sendersOf p τ y) a 1 (cast l)
  let lu ← total all fun a => (unpackP (4 * rows p) (part a (5 * y + 3))).map fun l => spread p all a 4 (cast l)
  let wraps ← total (keepersOf p τ y) fun a => readVals (0, 2 * keepers p) (part a (5 * y + 4))
  pure ⟨z, phase fun i => ((q * (2 * (J i.val % 2 ^ r) + makers p 1) + 2 ^ r) / 2 ^ (r + 1) : ℕ), u, lu, wraps,
    (keepersOf p τ y).flatMap fun a => part a (5 * count o 0 + 2 * (count o 1 / slots p) + y)⟩
/-- Kit y, in slot y mod κ of bundle y / κ. -/
def kitOf (y : ℕ) : Option (Vals × Vals) := do
  let b := y / slots p; let O := sendersOf p o.turn.val b; let all := everyone p
  let wires ← total O fun a => (readVals (wireLens p) (part a (5 * count o 0 + 2 * b))).map (· * weightAt p O a (y % slots p))
  let products ← total all fun a => (readVals (productLens p) (part a (5 * count o 0 + 2 * b + 1))).map (· * weightAt p all a (y % slots p))
  pure (wires, products)
end
def handSums (p : Profile) (o : Order) (m : List Bytes) : Except Abort Handed :=
  let part a := partOf (handLens p o a) m[a]!; let coins := 6 * count o 0 + 2 * (count o 1 / slots p)
  if m.length ≠ p.m.val then .error .Order else orElse .Malformed do
    guard (∀ a < p.m.val, m[a]!.length = (handLens p o a).sum)
    let attempts ← (List.range (count o 0)).mapM (keptOf p o part)
    let kits ← (List.range (count o 1)).mapM (kitOf p o part)
    pure ⟨attempts, kits, (List.range (count o 2)).map fun i => (keepersOf p o.turn.val i).flatMap fun a => part a (coins + i),
      (List.range p.t.val).map fun i => xorAll ((everyone p).map fun a => piece (part a (coins + count o 2)) (32 * i) 32)⟩

/-! ## Readings -/
structure IsKept (p : Profile) (x : hand.Kept) (v : Kept) : Prop where
  y : Holds 1280 x.y.val v.y
  w : IsDigits x.w.val v.w
  u : ∃ a b, x.u.val = [a, b] ∧ Holds 256 a.val v.u ∧ Holds 1024 b.val v.lu
  wraps : Has (0, 2 * keepers p) x.wraps v.wraps
  shown : bytes x.shown.val = v.shown ∧ v.shown.length = 64 * keepers p
structure IsHanded (p : Profile) (x : hand.Handed) (v : Handed) : Prop where
  attempts : List.Forall₂ (IsKept p) x.attempts.val v.attempts
  kits : List.Forall₂ (HasKit p) x.kits.val v.kits
  coins : owned x.coins.val = v.coins ∧ ∀ c ∈ v.coins, c.length = 64 * keepers p
  macs : owned x.macs.val = v.macs

/-- **The sums** return on all messages. -/
def Adds : Prop := ∀ (X : Ext) aes, Standard X aes → ∀ p (m : Messages), Row p →
  (∀ S : U64, hand.enrolled p S m ⦃ r => Matches HasKey r (enrolSums p S.val (owned m.val)) ⦄) ∧
  ∀ o, Fits p o → hand.add p o m ⦃ r => Matches (IsHanded p) r (handSums p o (owned m.val)) ⦄ ∧
    ∀ a : Usize, a.val < p.m.val → hand.sent_bytes p o a ⦃ r => r.val = (handLens p o a.val).sum ⦄

end Refine.OutsideTables
