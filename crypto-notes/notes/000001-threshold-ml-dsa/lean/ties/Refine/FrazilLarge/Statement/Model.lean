import Refine.FrazilLarge.Statement.List
import Refine.FrazilLarge.Statement.Keygen
import Refine.LargeEngine.Statement.Model
import LargeTables.Statement.Wire.Messages
import Rust.FrazilLarge.Funs.Profile
/-! # Single functions of the model

The model LargeTables has rings, points and labels of its own, and a reading maps the code's values to them. No game is claimed, and no bound
of the model is carried to the code. The model has all holders prepare, so these claims read a key and not its parts.

Model and code differ in these places. The model reads Γ with the element of a lane, and the code with θ_*, which reads coordinate 0. Masked gives
the gap. The model holds Γ on 256 wires, and the code on 128 with doubled weights. The model sends a term for w whole, and the code its top digits.
The model holds a bundle at its first place, and the code in a vector of bundles. In the model pads, keys, MACs and streams are random functions of
views and are added, and 1 + b is 1 - b. In the code they are hashes of digests, so no claim here joins them. The clerk of the model takes a response
under 2^20 as short, and the coordinator one under 2^21. A failed test, a false showing, and each refused or second step close a list in the
code alone. The model has no form with absent holders, so it has no loads and its Release always has keepers and MACs, though the claims admit such
rows. Its keeper takes the points of any f senders, and its coin is an item in both forms. Noise, places, Pick, the tests of Release and the programs
of batches and of key generation are not compared. -/
noncomputable section
namespace Refine.FrazilLarge.Model
open Aeneas Aeneas.Std Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open Common (Vec)
open _root_.LargeTables (gain lead index Long)
open _root_.LargeTables.Wire (Rings Mine keepers share weighted cellOf)
open _root_.MoulinCores (Chal)
open _root_.MoulinTables (Row ChainsFit)

variable {π : LargeTables.Profile} (R : Rings π)
/-- Maps of points modulo 2^17 and 2^64 and of K, and the numbers of slots and lanes. -/
structure Reading where
  short : Pt .Small →+* R.short.P
  long : Pt .Wide →+* R.long.P
  k : R.K →+* K
  slot : R.σ → ℕ
  (lane : R.short.Lane → ℕ) (wideLane : R.long.Lane → ℕ)
variable {R} (ρ : Reading R)
/-- The profile and the rings of the model have the sizes, points, slots and lanes of the row p. -/
structure Reads (p : Profile) : Prop where
  sizes : π.N = p.terms.n.val ∧ π.f = p.terms.f.val ∧ π.T = p.t.val ∧ π.T₁ = panelSize p 0 ∧ π.T₂ = panelSize p 1 ∧ π.chain = p.chain ∧ R.κz = turnsOf p
  numbers : (∀ s, ρ.slot s < p.terms.slots.val) ∧ ρ.slot R.base = 0 ∧ (∀ ς, ρ.slot (R.zslot ς) = ς) ∧ (∀ b, ρ.lane b < 4) ∧ (∀ b, ρ.wideLane b < 4) ∧
    ∀ b, ρ.wideLane (R.lane b) = ρ.lane b
  points : ∀ j, R.short.pts.x j = ρ.short (pointAt p.terms .Small j) ∧ R.long.pts.x j = ρ.long (pointAt p.terms .Wide j) ∧
    R.ptsQ.x j = coord .Q (pointAt p.terms .Q j) 0 ∧ ρ.k (R.ptsK.x j) = intoK (pointAt p.terms .Bit j)
  slots : ρ.k R.slotK = intoK (slotAt .Bit 0) ∧ ∀ s, R.short.slots.a s = ρ.short (slotAt .Small (ρ.slot s)) ∧
    R.long.slots.a s = ρ.long (slotAt .Wide (ρ.slot s)) ∧ R.slotsQ.a s = coord .Q (slotAt .Q (ρ.slot s)) 0
  values : R.short.N = 2 ^ 17 ∧ R.long.N = 2 ^ 64 ∧ Function.Bijective ρ.long ∧ (∀ y, R.long.tr (ρ.long y) = traceAt .Wide 0 y) ∧
    (∀ y b, R.short.out (ρ.short y) b = outAt .Small (ρ.lane b) y) ∧ (∀ y b, R.long.out (ρ.long y) b = outAt .Wide (ρ.wideLane b) y) ∧
    ∀ f, R.up.map (ρ.short (elem .Small f)) = ρ.long (2 ^ 47 * elem .Wide f)
/-- The numbers of a set, rising, and a vector of n bundles to a polynomial at their first places. -/
def listed (S : Finset π.Party) : List ℕ := (S.sort (· ≤ ·)).map (·.val)
def spread (κ : ℕ) (v : ℕ → Fq) : Vec 5 Fq := fun i => if κ ∣ i.val then v (i.val / κ) else 0

/-- **The two integers and the index of the verdict bit.** -/
def Numbers : Prop := profile.FACTOR.val = gain ∧ profile.LEVEL.val = lead ∧ (∀ D : Long, (firstCell D.val : ℤ) = index D % 128) ∧
  ∀ (π : LargeTables.Profile) (v : LargeTables.View π) i, (cellOf v i).val = firstCell (v.numbers.getD i 0).val

/-- **Keepers, shares at a given scale, slot and lane, the two scales, and the mask terms of Commit.** The first f + 1 of a list are written out again. -/
def Commits : Prop := (scaleOf 0 = Row.three.k₁ ∧ scaleOf 1 = Row.three.k₂) ∧ ∀ p π (R : Rings π) (ρ : Reading R), Listed p → Reads ρ p → ∀ (O : Finset π.Party) (j : π.Party), j ∈ O →
  (∀ l, l ∈ keepers O ↔ l.val ∈ (listed O).take (p.terms.f.val + 1)) ∧
  (∀ k s b x, share O j k (s, b) (ρ.short x) = centre (weightOver .Small p.terms (listed O) j (ρ.slot s)) (ρ.lane b) k x) ∧
  ∀ g x a, let μ := weighted (R := R) O j (spread (turnsOf p) (bundle p x a))
    (∀ i, maskAt g p j x a 0 (listed O) i.val = -μ i) ∧ ∀ i, maskAt g p j x a 1 (listed O) i.val = (matrix g).app μ i

/-- **The number and the response.** The points of Γ have Γ₁₂₈ = 0 and Γ_(256 - k) = -Γ_k, and coefficient k of u lies in lane k mod 4 of wire k / 4. The
factor of the gap has trace zero on plain values. -/
def Masked : Prop := ∀ p π (R : Rings π) (ρ : Reading R), Listed p → Reads ρ p → 
  (∀ n : ℤ, R.long.tr ((R.long.lane R.first - ρ.long (theta 4)) * n) = 0) ∧ ∀ (m : Mine R) a κ (c : Chal),
  (∀ gamma (x : stock.Attempt) (y : stock.Kit) places, m.places a = some places → (∀ i, ρ.lane (places.u i) = i.val % 4) → ρ.wideLane (m.lane κ) = y.lane.val →
    (m.kit κ).cover = ρ.long (pointIn y.cover) → (m.kit κ).rho = ρ.long (pointIn y.rho) →
    (∀ i, (m.attempt a).u i = ρ.short (elem .Small fun d => (nats x.u.val).getD (64 * d + i.val / 4) 0)) →
    (∀ i, m.key.gram i = ρ.long (if i.val < 128 then gamma.point .Wide 0 i else if i.val = 128 then 0 else -gamma.point .Wide 0 (256 - i))) →
    let cc := Common.Negacyclic.mul c (Common.Negacyclic.conj c)
    m.masked a κ c = ρ.long (numberPoint gamma (.ofFn c) (.ofFn cc) x y) +
      gain * (R.long.lane R.first - ρ.long (theta 4)) * ∑ i, (cc i : ℤ) * m.key.gram i) ∧
  ∀ μ x v : List U32, μ.length = bundles p → Laid (256 / turnsOf p) x v → (m.attempt a).μ = spread (turnsOf p) (res μ[·]!) →
    (∀ ς, m.key.turn ς = spread (turnsOf p) fun b => res x[bundles p * ς + b]!) →
    m.response a c = spread (turnsOf p) fun b => ((respond (.ofFn c) μ v).getD b 0 : ℕ)

/-- **The weights and ranks in the terms of List, Number and Release.** The formulas are written out again; `Statement/Messages` reads them from the steps. Coins, blinds
and bits are those of the model on both sides. -/
def Terms : Prop := ∀ p π (R : Rings π) (ρ : Reading R), Listed p → Reads ρ p → ∀ (m : Mine R) (j : π.Party) A y,
  let L (O : Finset π.Party) := intoK (weightOver .Bit p.terms (listed O) j 0)
  let blind (a) (i : ℕ) : K := if h : i < π.T then ρ.k ((m.attempt a).blind ⟨i, h⟩) else 0
  (∀ l O, j ∈ O → ρ.k (m.term j A y (.list l) O) = ρ.k (m.coin l.coin) * L O) ∧
  ∀ v O, j ∈ O → ∀ l ∈ O, let r := (listed O).idxOf l.val; let at' := LargeTables.Wire.position v
    (∀ κ ∈ v.toss, ρ.k (m.term j A y (.number v) O l) = blind (at' 0).attempt r * ((ρ.k (m.coin v.list.coin) + ρ.k (R.enc κ)) * L O)) ∧
    ∀ i : Fin 16, let b := ρ.k ((m.kit (at' i).kit).bit (cellOf v i))
      ρ.k ((m.term j A y (.release v) O i).1 l) = blind (at' i).attempt r * ((1 + b) * L O) ∧
      ρ.k ((m.term j A y (.release v) O i).2 l) = blind (at' i).attempt r * (b * L O)

/-- A key as one vector, and the mass of the value v in the table nine, in units of 2^-44, counted cell by cell. -/
def flat (s : Common.Pair) (a : ℕ) : ℤ := if h : a < 1280 then s.1 ⟨a, h⟩ else if h : a - 1280 < 1536 then s.2 ⟨a - 1280, h⟩ else 0
def massOf (v : ℕ) : ℤ := (Generation.nine.cells.val.zipIdx.map fun x =>
  (if x.2 = v then (x.1.1.val : ℤ) else 0) + if x.1.2.val = v then 2 ^ 40 - (x.1.1.val : ℤ) else 0).sum
/-- **Γ and the key test of the dealer** are those of the model. Nine times the mass of a value of nine is 2^44 - 4 for 0 to 6 and 2^44 + 14 for 7 and 8. -/
def Keys : Prop := (∀ s, (∀ i : Fin 256, gammaAt (flat s) i = MoulinTables.gram s i) ∧ (Passes (flat s) ↔ MoulinTables.KeyTest s)) ∧
  ∀ v < 16, 9 * massOf v = if v < 7 then 2 ^ 44 - 4 else if v < 9 then 2 ^ 44 + 14 else 0

/-- **Each row is a profile of the model,** with the panels and chains of the code, and rings in bounds with all slots and four lanes. An item a of the model is attempt number at' a of
its batch. -/
def Rowed : Prop := ∀ p, Listed p → p.few = false → let d := (noiseChain 0 (panelSize p 0 - p.terms.f.val), noiseChain 1 (panelSize p 1 - p.terms.f.val))
  (ChainsFit ⟨d.1, d.2⟩ ∧
    MoulinCores.Picked (2 ^ 17 * √((Row.three.smooth₁ + 32 * 1183 ^ 2) / (panelSize p 0 - p.terms.f.val : ℕ))) d.1 ∧
    MoulinCores.Picked (2 ^ 17 * √((Row.three.smooth₂ + 1200 ^ 2) / (panelSize p 1 - p.terms.f.val : ℕ))) d.2) ∧
  ∀ at' : MoulinTables.Name → ℕ, ∃ π : LargeTables.Profile, π.Ok ∧ π.dev = LargeTables.devs ⟨d.1, d.2⟩ ∧ π.rank = Moulin.ranked ∧
    (∀ a i j, j ∈ π.wide a i ↔ i.val ∈ sentPlaces p 0 (at' a) j.val) ∧ (∀ a i j, j ∈ π.narrow a i ↔ i.val ∈ sentPlaces p 1 (at' a) j.val) ∧
    ∃ (R : Rings π) (ρ : Reading R), Reads ρ p ∧ R.Ok ∧ Function.Bijective ρ.k ∧ Fintype.card R.σ = p.terms.slots.val ∧
      ∀ b < 4, (∃ l, ρ.lane l = b) ∧ ∃ l, ρ.wideLane l = b

end Refine.FrazilLarge.Model
