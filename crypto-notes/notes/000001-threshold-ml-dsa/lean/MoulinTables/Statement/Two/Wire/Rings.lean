import MoulinTables.Statement.Two.Game
import SeedEngine.Statement.Points

/-! # Frazil on messages in two rounds: rings, roles and points

As in three rounds (`Wire/Rings`), each preparer holds points of degree `f` of the outputs of a batch and of the key, and the adversary names those of
`C⁺`. A value modulo `M₀` has points modulo each of the five primes. An attempt lies in one slot with its bits and seeds, or in two if `Slot` is read as a
pair. All other values lie at 0, but for the lane forms. -/
noncomputable section
namespace MoulinTables.Two.Wire
open Common Common.Negacyclic SeedEngine Finset Function Classical
open MoulinCores (Chal)

instance (m : ℕ) (i : Fin 5) : NeZero (primes m i) := ⟨by unfold primes; split <;> revert i <;> decide⟩
instance (r : Row) : NeZero r.cells := ⟨by cases r <;> decide⟩
/-- Residues modulo one of the five primes. -/
abbrev Res (p : Profile) (i : Fin 5) := ZMod (primes p.seeds i)
/-- The cells of the circle. -/
abbrev Cell (p : Profile) := Fin p.row.cells
/-- The rings and roles of a profile. `R₁` and `R₂` hold the points of the two parts of a nonce. -/
structure Rings (p : Profile) where
  (K R₁ R₂ Slot : Type)
  [fieldK : Field K] [finK : Fintype K] [ring₁ : CommRing R₁] [ring₂ : CommRing R₂] [slots : Inhabited Slot] [digit : NeZero p.digit]
  (ptsK : Points p.Party K) (ptsQ : Points p.Party Fq) (pts₁ : Points p.Party R₁) (pts₂ : Points p.Party R₂)
  /-- Such points, apart from 0, exist for up to 30 or 40 holders. -/
  pts : (i : Fin 5) → Points p.Party (Res p i)
  (slotK : Slot → K) (slot₁ : Slot → R₁) (slot₂ : Slot → R₂)
  /-- The `κ' = T - f` lanes. -/
  lanes : Points (Fin (p.T - p.f)) Fq
  (up₁ : Ring p.row →+* R₁) (pr₁ : R₁ →+ Ring p.row) (up₂ : ZMod (2 ^ (p.row.n - 1)) →+* R₂) (pr₂ : R₂ →+ ZMod (2 ^ (p.row.n - 1)))
  /-- The coin as two elements of `K`. -/
  enc : Toss → K × K
  /-- The lengths of the labels modulo each prime and modulo `p'`. -/
  (len : Fin 5 → ℕ) (len' : ℕ)
  /-- A name stands for a batch with an index. These maps give the batch, the garblers, and the panel that sends the rows. -/
  (batch : Name → ℕ) (garblers panel : Name → Finset p.Party)
attribute [instance] Rings.fieldK Rings.finK Rings.ring₁ Rings.ring₂ Rings.slots

variable {p : Profile} (R : Rings p)
/-- The premises on the profile, the rings and the roles, with the error `ε`. -/
structure Rings.Ok (ε : ℝ) : Prop where
  majority : 2 * p.f + 1 ≤ p.T
  roles : ∀ a, p.f + 1 ≤ #(R.garblers a) ∧ R.garblers a ⊆ R.panel a ∧ 2 * p.f + 1 ≤ #(R.panel a)
  /-- Zero, each slot and each lane differ from the element `x j` of each holder by a unit. -/
  zero : R.ptsK.Slot 0 ∧ R.ptsQ.Slot 0 ∧ ∀ i, (R.pts i).Slot 0
  slots : ∀ s, R.ptsK.Slot (R.slotK s) ∧ R.pts₁.Slot (R.slot₁ s) ∧ R.pts₂.Slot (R.slot₂ s)
  lanes : ∀ s, R.ptsQ.Slot (R.lanes.x s)
  /-- `pr` is linear over the values, and undoes `up`. -/
  linear : (∀ c y, R.pr₁ (R.up₁ c * y) = c * R.pr₁ y) ∧ R.pr₁ 1 = 1 ∧ (∀ c y, R.pr₂ (R.up₂ c * y) = c * R.pr₂ y) ∧ R.pr₂ 1 = 1
  enc : Injective R.enc
  prime : p.digit.Prime
  large : 1 / (Fintype.card R.K : ℝ) ≤ ε ∧ (∀ i, 1 / (primes p.seeds i : ℝ) ^ R.len i ≤ ε) ∧ 1 / (p.digit : ℝ) ^ R.len' ≤ ε

/-- A value modulo each prime. -/
abbrev Residues (p : Profile) := (i : Fin 5) → Res p i
/-- A label modulo each prime, such as `K_g` or `Δ_g`. -/
abbrev Labels := (i : Fin 5) → Fin (R.len i) → Res p i
/-- Residues modulo `p'`. -/
abbrev Rings.Digit (_ : Rings p) := ZMod p.digit
instance : Fintype R.Digit := have := R.digit; inferInstance
/-- A label modulo `p'`. -/
abbrev Exit := Fin R.len' → R.Digit
/-- A key `k_l^b`, as the list of the values `ρ^b_gl` that it hashes. -/
abbrev Bunch := p.Party → R.K

/-- What the adversary names for the key or for an item. Only the points of `C⁺` are read. A key, seed or label counts only if its owner lies in `C⁺`,
and a value `ρ` only if one of its two ends is corrupt. -/
structure Named where
  slot : R.Slot := default
  /-- The key: `s₁` in each lane. -/
  s₁ : Fin (p.T - p.f) → p.Party → Vec 5 Fq := 0
  /-- An attempt: the nonce, `μ` at 0 and in its lanes, and the moves of the centres of the noise. -/
  (x₁ : Fin (5 * 256) → p.Party → R.R₁ := 0) (x₂ : Fin (6 * 256) → p.Party → R.R₂ := 0) (μ₀ μ : p.Party → Vec 5 Fq := 0)
  (move₁ : p.Party → Vec 5 ℝ := 0) (move₂ : p.Party → Vec 6 ℝ := 0)
  /-- The points of `û`, `Γ̂`, `r̂` and the verdict bits. -/
  (second : p.Party → Fin 256 → Residues p := 0) (gram : p.Party → Fin 128 → Residues p := 0) (mask : p.Party → Residues p := 0)
  bit : Cell p → p.Party → R.K := 0
  /-- For each owner the values and points of `(σ, δ)` and of `(K, Δ)`, and the values `ρ^b_gl`. -/
  (seed : p.Party → (R.K × R.K) × (p.Party → R.K × R.K) := 0) (label : p.Party → (Labels R × Labels R) × (p.Party → Labels R × Labels R) := 0)
  pair : p.Party → p.Party → Bool → R.K := 0
  /-- A coin: `κ`, and for each owner the value and points of `ξ` and the points of `λ`. -/
  (toss : p.Party → R.K × R.K := 0) (gate : p.Party → R.K × (p.Party → R.K × R.K × R.K) := 0)
/-- The hidden values of a coin: for each owner `ξ` and `λ`. -/
abbrev CoinKeys := p.Party → R.K × R.K × R.K
/-- What a garbler draws for an attempt: `β_p`, `Δ'` and the keys `k_g[j]`. -/
abbrev Own := (Fin 5 → Exit R) × Exit R × (Cell p → R.K)
/-- The hidden values of an attempt, for each owner: `(σ, δ)`, `K`, the values `ρ` toward each party, and its own draws. -/
abbrev Keys := p.Party → (R.K × R.K) × Labels R × (p.Party → Bool → R.K) × Own R
/-- The same, with the values `Δ` of the batch. -/
abbrev Hidden := Keys R × (p.Party → Labels R)
instance : Zero (Keys R) := ⟨fun _ => (0, 0, 0, 0)⟩
instance : Fintype (Own R) := inferInstance
instance : Fintype (Keys R) := inferInstance

variable {R} (C C' : Finset p.Party)
namespace Named
variable (m : Named R)
/-- The key `ξ` of an owner. -/
def gateKey (s : CoinKeys R) (l : p.Party) : R.K := if l ∈ C' then (m.gate l).1 else (s l).1
/-- The seeds `(σ, δ)` of an owner. -/
def seeds (s : Hidden R) (l : p.Party) : R.K × R.K := if l ∈ C' then (m.seed l).1 else (s.1 l).1
/-- The reject seed `σ⁰` and the accept seed `σ¹`. -/
def seedAt (s : Hidden R) (l : p.Party) (b : Bool) : R.K := (m.seeds C' s l).1 + if b then (m.seeds C' s l).2 else 0
/-- The labels `(K, Δ)` of an owner. -/
def labels (s : Hidden R) (g : p.Party) : Labels R × Labels R := if g ∈ C' then (m.label g).1 else ((s.1 g).2.1, s.2 g)
/-- The label `K + v Δ`. -/
def labelAt (s : Hidden R) (g : p.Party) (v : Residues p) : Labels R := fun i k => (m.labels C' s g).1 i k + v i * (m.labels C' s g).2 i k
/-- `ρ^b_gl`. -/
def rho (s : Hidden R) (g l : p.Party) (b : Bool) : R.K :=
  if g = l then m.seedAt C' s g b else if g ∈ C ∨ l ∈ C then m.pair g l b else (s.1 g).2.2.1 l b
/-- The key `k_l^b` of the attempt `a`. -/
def bunch (s : Hidden R) (a : Name) (l : p.Party) (b : Bool) : Bunch R := fun g => if g ∈ R.garblers a then m.rho C C' s g l b else 0

/-- The share `a_j = pr(L_j k x(j))` at each place, among its panel. -/
def share₁ (a : Name) (x : Vec 5 ℤ) (j : p.Party) (i : Fin (5 * 256)) : Ring p.row := let s := R.slot₁ m.slot
  R.pr₁ (R.pts₁.weight s (p.wide a i) j * p.row.k₁ * R.pts₁.fill s C' (x i) (m.x₁ i) j)
def share₂ (a : Name) (x : Vec 6 ℤ) (j : p.Party) (i : Fin (6 * 256)) : ZMod (2 ^ (p.row.n - 1)) := let s := R.slot₂ m.slot
  R.pr₂ (R.pts₂.weight s (p.narrow a i) j * p.row.k₂ * R.pts₂.fill s C' (x i) (m.x₂ i) j)
/-- The noise `(y_j, y'_j)` that `j` draws at its Commit. -/
def noise (a : Name) (x : Pair) (j : p.Party) : PMF Pair := indep₂
  (fun i => gauss p.dev.1 (q * (m.share₁ C' a x.1 j i).val / 2 ^ p.row.n + m.move₁ j i))
  fun i => gauss p.dev.2 (q * (m.share₂ C' a x.2 j i).val / 2 ^ (p.row.n - 1) + m.move₂ j i)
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
/-- The point of `v = T(c) + r̂` modulo each prime, from the values `û`, `Γ̂` and `r̂`. -/
def masked (u : Fin 256 → Fm p.seeds) (g : Fin 128 → Fm p.seeds) (r : Fm p.seeds) (c : Chal) (j : p.Party) : Residues p := fun i =>
  let point (x : Fm p.seeds) (y : p.Party → Res p i) := (R.pts i).fill 0 C' x.val y j
  weigh c (fun k => point (u k) (m.second · k i)) (fun k => point (g k) (m.gram · k i)) + point r (m.mask · i)
end Named

/-- The point of the response, bundle by bundle, from the points `k` of the key and `m` of the attempt, as in three rounds. Bundles past the last are
zero, and their streams are sent too, which proofs/frazil.md leaves out. -/
def response (k m : Named R) (s₁ μ : Vec 5 Fq) (c : Chal) (j : p.Party) : Vec 5 Fq := fun t =>
  ∑ s, R.lanes.weight (R.ptsQ.x j) univ s * ∑ i with i.val / (p.T - p.f) = t.val ∧ i.val % (p.T - p.f) = s.val,
    (R.ptsQ.fill (R.lanes.x s) C' (μ i) (m.μ · i) j + scale c (fun l => R.ptsQ.fill (R.lanes.x s) C' (s₁ l) (k.s₁ s · l) j) i)

/-! ## The path through the tables -/
/-- A value modulo `M₀`, read modulo each prime. -/
def residues (v : Fm p.seeds) : Residues p := fun _ => v.val
variable (R)
/-- `a_p(x)`. -/
def stride (i : Fin 5) (x : Res p i) : R.Digit := near p.digit (x * ((modulus p.seeds / primes p.seeds i : ℕ) : Res p i)⁻¹)
/-- `arc(d')`. -/
def cellAt (d : R.Digit) : Cell p :=
  .ofNat _ (⌈p.row.cells * ((d.val + 5 / 2) / p.digit + lead p.row p.seeds)⌉ % p.row.cells).toNat
variable {R}
/-- The value under row `x` of the table for a prime. -/
def Own.step (o : Own R) (i : Fin 5) (x : Res p i) : Exit R := fun k => o.1 i k + stride R i x * o.2.1 k
/-- The key of row `d` of the last table. -/
def Own.exit (o : Own R) (d : R.Digit) : Exit R := fun k => ∑ i, o.1 i k + d * o.2.1 k

end MoulinTables.Two.Wire
