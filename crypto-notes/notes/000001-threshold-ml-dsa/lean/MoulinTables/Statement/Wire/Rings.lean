import MoulinTables.Statement.Vault
import SeedEngine.Statement.Points

/-! # Frazil on messages: rings, points and terms

After a pass each preparer holds points of degree `f` of the outputs of a batch and of the key. A value and the points of the `f` holders `C⁺` fix all
points, and the adversary names those of `C⁺`. This file defines the rings, what the adversary names, and the points that a party reads.

Points of bits lie in the field `K` and points of residues modulo `P` in the field `L`. The file proofs/frazil.md takes the case in which the elements `x j` of holders, and the
named points of bits and residues, lie in smaller rings. A nonce lies in one slot, and a kit with its bits and seeds in one slot. All other values lie at 0, but for the lane forms. -/
noncomputable section
namespace MoulinTables.Wire
open Common Common.Negacyclic SeedEngine Finset Function Classical
open MoulinCores (Chal)

abbrev Narrow := ZMod (2 ^ 16)
/-- The rings of a profile. `R₁` and `R₂` hold the points of the two parts of a nonce. -/
structure Rings (p : Profile) where
  (K L R₁ R₂ Slot : Type)
  [fieldK : Field K] [finK : Fintype K] [fieldL : Field L] [finL : Fintype L] [ring₁ : CommRing R₁] [ring₂ : CommRing R₂] [slots : Inhabited Slot]
  (ptsK : Points p.Party K) (ptsL : Points p.Party L) (ptsQ : Points p.Party Fq) (pts₁ : Points p.Party R₁) (pts₂ : Points p.Party R₂)
  (slotK : Slot → K) (slot₁ : Slot → R₁) (slot₂ : Slot → R₂)
  /-- The `κ' = T - f` lanes. -/
  lanes : Points (Fin (p.T - p.f)) Fq
  (up₁ : Short →+* R₁) (pr₁ : R₁ →+ Short) (up₂ : Narrow →+* R₂) (pr₂ : R₂ →+ Narrow) (up : Fp →+* L) (pr : L →+ Fp)
  /-- The coin as two elements of `K`. -/
  enc : Toss → K × K
attribute [instance] Rings.fieldK Rings.finK Rings.fieldL Rings.finL Rings.ring₁ Rings.ring₂ Rings.slots

variable {p : Profile} (R : Rings p)
/-- The premises on the profile and the rings, with the error `ε`. The fields of proofs/frazil.md meet them at `ε = 2^-256` (`Witness/Wire/Rings`). -/
structure Rings.Ok (ε : ℝ) : Prop where
  majority : 2 * p.f + 1 ≤ p.T
  /-- Zero, each slot and each lane differ from the element `x j` of each holder by a unit. -/
  zero : R.ptsK.Slot 0 ∧ R.ptsL.Slot 0 ∧ R.ptsQ.Slot 0
  slots : ∀ s, R.ptsK.Slot (R.slotK s) ∧ R.pts₁.Slot (R.slot₁ s) ∧ R.pts₂.Slot (R.slot₂ s)
  lanes : ∀ s, R.ptsQ.Slot (R.lanes.x s)
  /-- `pr` is linear over the values, and undoes `up`. -/
  linear : (∀ c y, R.pr₁ (R.up₁ c * y) = c * R.pr₁ y) ∧ R.pr₁ 1 = 1 ∧ (∀ c y, R.pr₂ (R.up₂ c * y) = c * R.pr₂ y) ∧ R.pr₂ 1 = 1
  back : ∀ v, R.pr (R.up v) = v
  enc : Injective R.enc
  large : 1 / (Fintype.card R.K : ℝ) ≤ ε ∧ 1 / (Fintype.card R.L : ℝ) ≤ ε

/-- What the adversary names for the key or for an item. Only the points of `C⁺` are read, and a key or seed counts only if its owner lies in `C⁺`. -/
structure Named where
  slot : R.Slot := default
  /-- The key: `s₁` in each lane, and `g₀ Γ`. -/
  (s₁ : Fin (p.T - p.f) → p.Party → Vec 5 Fq := 0) (gram : Fin 256 → p.Party → R.L := 0)
  /-- An attempt: the nonce, `μ` at 0 and in its lanes, `û`, and the moves of the centres of the noise. -/
  (x₁ : Fin (5 * 256) → p.Party → R.R₁ := 0) (x₂ : Fin (6 * 256) → p.Party → R.R₂ := 0) (μ₀ μ : p.Party → Vec 5 Fq := 0)
  (second : Fin 256 → p.Party → R.L := 0) (move₁ : p.Party → Vec 5 ℝ := 0) (move₂ : p.Party → Vec 6 ℝ := 0)
  /-- A kit: `r̂`, the verdict bits, and for each owner the values and points of `(σ, δ)` and `ξ'` and the points of `λ'`. -/
  (mask : p.Party → R.L := 0) (bit : Fin 128 → p.Party → R.K := 0)
  (seed : p.Party → (R.K × R.K) × (p.Party → R.K × R.K) := 0) (guard : p.Party → R.L × (p.Party → R.L × R.L) := 0)
  /-- A coin: `κ`, and for each owner the value and points of `ξ` and the points of `λ`. -/
  (toss : p.Party → R.K × R.K := 0) (gate : p.Party → R.K × (p.Party → R.K × R.K × R.K) := 0)
/-- The hidden values of a coin: for each owner `ξ` and `λ`. -/
abbrev CoinKeys := p.Party → R.K × R.K × R.K
/-- The hidden values of a kit: for each owner `(σ, δ)` and `(ξ', λ')`. -/
abbrev KitKeys := p.Party → (R.K × R.K) × R.L × R.L

variable {R} (C' : Finset p.Party)
namespace Named
variable (m : Named R)
/-- The key `ξ` of an owner. -/
def gateKey (s : CoinKeys R) (l : p.Party) : R.K := if l ∈ C' then (m.gate l).1 else (s l).1
/-- The seeds `(σ, δ)` of an owner. -/
def seeds (s : KitKeys R) (l : p.Party) : R.K × R.K := if l ∈ C' then (m.seed l).1 else (s l).1
/-- The accept seed `σ¹ = σ + δ`. -/
def accept (s : KitKeys R) (l : p.Party) : R.K := (m.seeds C' s l).1 + (m.seeds C' s l).2
/-- The key `ξ'` of an owner. -/
def guardKey (s : KitKeys R) (l : p.Party) : R.L := if l ∈ C' then (m.guard l).1 else (s l).2.1

/-- The share `a_j = pr(L_j k x(j))` at each place, among its panel. -/
def share₁ (a : Name) (x : Vec 5 ℤ) (j : p.Party) (i : Fin (5 * 256)) : Short := let s := R.slot₁ m.slot
  R.pr₁ (R.pts₁.weight s (p.wide a i) j * Row.three.k₁ * R.pts₁.fill s C' (x i) (m.x₁ i) j)
def share₂ (a : Name) (x : Vec 6 ℤ) (j : p.Party) (i : Fin (6 * 256)) : Narrow := let s := R.slot₂ m.slot
  R.pr₂ (R.pts₂.weight s (p.narrow a i) j * Row.three.k₂ * R.pts₂.fill s C' (x i) (m.x₂ i) j)
/-- The noise `(y_j, y'_j)` that `j` draws at its Commit. -/
def noise (a : Name) (x : Pair) (j : p.Party) : PMF Pair := indep₂
  (fun i => gauss p.dev.1 (q * (m.share₁ C' a x.1 j i).val / 2 ^ 17 + m.move₁ j i))
  fun i => gauss p.dev.2 (q * (m.share₂ C' a x.2 j i).val / 2 ^ 16 + m.move₂ j i)
/-- The same shares, in the form that the ideal Commit reads. -/
def split (a : Name) : Split p where
  unit₁ j i := R.pr₁ (R.pts₁.weight (R.slot₁ m.slot) (p.wide a i) j * R.pts₁.phi (R.slot₁ m.slot) C' (R.pts₁.x j))
  base₁ := m.share₁ C' a 0
  unit₂ j i := R.pr₂ (R.pts₂.weight (R.slot₂ m.slot) (p.narrow a i) j * R.pts₂.phi (R.slot₂ m.slot) C' (R.pts₂.x j))
  base₂ := m.share₂ C' a 0
  move₁ := m.move₁
  move₂ := m.move₂
/-- The point of `j` of `μ` at 0. -/
def atZero (μ : Vec 5 Fq) (j : p.Party) : Vec 5 Fq := fun i => R.ptsQ.fill 0 C' (μ i) (m.μ₀ · i) j
end Named

/-- The point of the response, bundle by bundle, from the points `k` of the key and `m` of the attempt. Place `i` has the lane `i mod κ'` and the bundle
`⌊i/κ'⌋`. Bundles past the last are zero, and their streams are sent too, which proofs/frazil.md leaves out. -/
def response (k m : Named R) (s₁ μ : Vec 5 Fq) (c : Chal) (j : p.Party) : Vec 5 Fq := fun t =>
  ∑ s, R.lanes.weight (R.ptsQ.x j) univ s * ∑ i with i.val / (p.T - p.f) = t.val ∧ i.val % (p.T - p.f) = s.val,
    (R.ptsQ.fill (R.lanes.x s) C' (μ i) (m.μ · i) j + scale c (fun l => R.ptsQ.fill (R.lanes.x s) C' (s₁ l) (k.s₁ s · l) j) i)
/-- The point of `T(c) + r̂`, from the values `g₀ Γ`, `û` and `r̂` and the points of the key, the attempt and the kit. -/
def masked (k m n : Named R) (g u : Fin 256 → Fp) (r : Fp) (c : Chal) (j : p.Party) : R.L :=
  ∑ i, c i * R.ptsL.fill 0 C' (R.up (u i)) (m.second i) j + ∑ i, (mul c (conj c) i : ℤ) * R.ptsL.fill 0 C' (R.up (g i)) (k.gram i) j +
    R.ptsL.fill 0 C' (R.up r) n.mask j
/-- The first `f + 1` members of `S`, in the order of the holders. -/
def keepers (S : Finset p.Party) : Finset p.Party := {g ∈ S | #{l ∈ S | l < g} ≤ p.f}

end MoulinTables.Wire
