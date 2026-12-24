import LargeTables.Statement.Vault
import LargeTables.Statement.Engine.Rings

/-! # Frazil for large groups on messages: rings and points

After a pass each holder has points of the outputs of a batch and of the key. This file defines the rings, the points that a party holds, and what it
computes from them. Coins, blinds, keys and MACs lie in the field K, and so do the points of verdict bits. Packed wires have degree f' = f + κ - 1, and
single ones have degree f and their value in the slot base.

A *bundle* of residues is named by its first place, a multiple of κ_z. A vector of points of bundles holds the point of each bundle at this place and zeros
elsewhere. The specification keeps Γ_0 to Γ_127 and doubles the weights, since Γ_128 = 0 and Γ_(256-k) = -Γ_k. Here all 256 have wires, and points of C⁺
with this symmetry give the form of the specification. -/
noncomputable section
namespace LargeTables.Wire
open Common Common.Negacyclic SeedEngine Finset Function Classical
open MoulinTables (Name Row Short)
open MoulinCores (Chal)

/-- The rings of a profile. -/
structure Rings (p : Profile) where
  σ : Type
  [slots : Fintype σ]
  base : σ
  K : Type
  [fieldK : Field K] [finK : Fintype K]
  (ptsK : Points p.Party K) (slotK : K)
  /-- The coin as an element of K. -/
  enc : p.Toss ≃ K
  /-- Points modulo 2^17 and modulo 2^64, the map y ↦ 2^47 y between them with its lanes, and one lane that reads plain values. -/
  (short long : Ring p.Party σ)
  (up : short.Map long) (lane : short.Lane → long.Lane) (first : long.Lane)
  /-- Points of residues, the number κ_z and the slots of a bundle. -/
  (ptsQ : Points p.Party Fq) (slotsQ : Slots ptsQ σ) (κz : ℕ) (zslot : Fin κz ↪ σ)
attribute [instance] Rings.slots Rings.fieldK Rings.finK

variable {p : Profile} (R : Rings p)
/-- The premises on the profile and the rings. They are met at 67 of 100 with four lanes (Witness). The bounds M ≥ 2f' + 1 and f + 1 ≤ 127 of
proofs/frazil-large.md serve the engine and key generation. -/
structure Rings.Ok : Prop where
  majority : 2 * p.f + 1 ≤ p.T
  /-- A keeper has another honest signer, whose MAC it tests. In proofs/frazil-large.md this follows from T > f' and the engine's bound κ ≥ 2. -/
  two : 2 ≤ p.T
  /-- Signer sets and panels exceed f'. -/
  above : ∀ T ∈ [p.T, p.T₁, p.T₂], p.f + Fintype.card R.σ ≤ T
  slotK : R.ptsK.Slot R.slotK
  sizes : R.short.N = 2 ^ 17 ∧ R.long.N = 2 ^ 64
  up : ∀ y b, R.long.out (R.up.map y) (R.lane b) = 2 ^ 47 * (R.short.out y b).val
  bundles : R.κz ∣ 256

/-- A slot and a lane. -/
abbrev Place := R.σ × R.short.Lane
/-- The points of the key at one party: the bundles of each turn X^ς s₁, and Γ. -/
structure KeyPoints where (turn : Fin R.κz → Vec 5 Fq := 0) (gram : Fin 256 → R.long.P := 0)
/-- The points of an attempt at one party: for each place of x₁ and 2 x₂ and each coefficient of u the wire that holds it, the bundles of μ, and the blinds. -/
structure AttemptPoints where
  (x₁ : Vec 5 R.short.P := 0) (x₂ : Vec 6 R.short.P := 0) (u : Fin 256 → R.short.P := 0) (μ : Vec 5 Fq := 0) (blind : Fin p.T → R.K := 0)
/-- Where the values of an attempt lie in their wires. -/
structure Places where (x₁ : Vec 5 (Place R)) (x₂ : Vec 6 (Place R)) (u : Fin 256 → R.short.Lane)
/-- The points of a kit at one party: the wire that holds ρ, the cover z and the verdict bits. -/
structure KitPoints where (rho cover : R.long.P := 0) (bit : Fin 128 → R.K := 0)
/-- What a party holds from its own passes. -/
structure Mine where
  key : KeyPoints R := {}
  attempt : Name → AttemptPoints R := fun _ => {}
  places : Name → Option (Places R) := fun _ => none
  kit : Name → KitPoints R := fun _ => {}
  lane : Name → R.long.Lane := fun _ => R.first
  coin : Name → R.K := 0

variable {R}
/-- The first f + 1 members of S, in the order of the holders. -/
def keepers (S : Finset p.Party) : Finset p.Party := {g ∈ S | #{l ∈ S | l < g} ≤ p.f}
/-- The blind of l: the one with the number of its rank in S. -/
def AttemptPoints.blindOf (m : AttemptPoints R) (S : Finset p.Party) (l : p.Party) : R.K :=
  ∑ i : Fin p.T with i.val = #{l' ∈ S | l' < l}, m.blind i
/-- The slots of the bundle with the first place i of the vector v. The other slots are zero. -/
def bundle (v : Vec 5 Fq) (i : Fin (5 * 256)) : R.σ → Fq := fun s =>
  ∑ ς with R.zslot ς = s, ∑ l : Fin (5 * 256) with l.val = i.val + ς.val, v l
/-- The points of j on all bundles of v, from the points y of the holders in B. -/
def bundled (B : Finset p.Party) (v : Vec 5 Fq) (y : p.Party → Vec 5 Fq) (j : p.Party) : Vec 5 Fq := fun i => if R.κz ∣ i.val then
  lagrange (Sum.elim R.slotsQ.a R.ptsQ.x) (univ.disjSum B) (Sum.elim (bundle (R := R) v i) (y · i)) (R.ptsQ.x j) else 0
/-- The points m of j on bundles, each times the weight of j among O at the slot of the place. Over O these sum to the values. -/
def weighted (O : Finset p.Party) (j : p.Party) (m : Vec 5 Fq) : Vec 5 Fq := fun l =>
  ∑ ς with ς.val = l.val % R.κz, ∑ i : Fin (5 * 256) with i.val + ς.val = l.val, R.ptsQ.weight (R.slotsQ.a (R.zslot ς)) O j * m i
/-- The part of c that meets the turn ς: the coefficients κ_z e' + ς, at the places κ_z e'. -/
def part (c : Chal) (ς : Fin R.κz) : Chal := fun i => if R.κz ∣ i.val then ∑ e : Fin 256 with e.val = i.val + ς.val, c e else 0
/-- The share a_j = out_b(L_{j,s} k x(j)) among the panel O. -/
def share (O : Finset p.Party) (j : p.Party) (k : ℕ) (at' : Place R) (x : R.short.P) : Short :=
  (R.short.out (R.short.pts.weight (R.short.slots.a at'.1) O j * k * x) at'.2).val

namespace Mine
variable (m : Mine R)
/-- The points of the bundles of μ + c s₁. -/
def response (a : Name) (c : Chal) : Vec 5 Fq := (m.attempt a).μ + ∑ ς, scale (part c ς) (m.key.turn ς)
/-- The point of z + ϖ, where tr ϖ = T'(c) + ρ. -/
def masked (a κ : Name) (c : Chal) : R.long.P :=
  (m.kit κ).cover + R.long.lane (m.lane κ) * (m.kit κ).rho +
    ∑ k, c k * ((m.places a).map fun at' => R.long.lane (R.lane (at'.u k))).getD 0 * R.up.map ((m.attempt a).u k) +
    gain * R.long.lane R.first * ∑ k, (mul c (conj c) k : ℤ) * m.key.gram k
end Mine

end LargeTables.Wire
