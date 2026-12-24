import Moulin.Statement.Field
import Common.Dist
/-! # One-time MACs and the cover

Preprocessing gives the parties additive shares of *rows*. A row has a one-time key `Δ ∈ F` and masks `m_k ∈ F_P`, and the
parties share `Δ` and each product `Δ m_k`. A row serves once, to test a public *claim* `∑ a_k m_k = target`. Each signing
attempt has rows for the opened commitment `w`, for the opened value `v` and for the claim `b = 1` on the accept bit.

The parties do not open the check value of these rows. They open it less a shared mask `φ ∈ F`, and the coordinator
returns the sum. So `δ = φ + (returned sum)` is 0 if every claim and the returned sum are true. The parties then hold
shares of `Ext_j(δ) Δ'_j` under 429 further one-time keys, where `Ext_j` extends the three coordinates of `δ` to 429
points. A public Vandermonde map spreads these over the 1,280 coefficients of the response. This is the *cover*. -/
noncomputable section
namespace Moulin
open Common Finset

/-! ## Rows and claims -/
section Row
variable {κ S : Type} [Fintype κ] [CommRing S] [Algebra S F]
/-- A share of one row with masks named by `κ`: the share of the key `Δ`, and the share of `Δ m_k` for each mask. -/
abbrev RowShare (κ : Type) := F × (κ → F)
/-- The public claim `∑ a_k m_k = target` on the masks of one row. -/
structure Claim (κ : Type) where (a : κ → F) (target : F)
/-- The error of a claim on the true masks. They lie in `S = F_P`, or in `S = F` where three masks count as one element. -/
def Claim.error (c : Claim κ) (m : κ → S) : F := ∑ k, m k • c.a k - c.target
/-- A party's share of the check value. Over all parties the shares sum to `Δ` times the error. -/
def Claim.check (c : Claim κ) (S : RowShare κ) : F := ∑ k, c.a k * S.2 k - c.target * S.1
end Row

/-! ## The cover -/
/-- The points 1 to 429. -/
def point (j : ℕ) : Fp := (j + 1 : ℕ)
/-- `Ext`: the value at `x` of the polynomial of degree at most 2 that takes the coordinates of `a` at 1, 2 and 3. -/
def extend (a : F) (x : Fp) : Fp :=
  ∑ b : Fin 3, (∏ c ∈ univ.erase b, (x - point c) / (point b - point c)) * coords a b
/-- The public map from 429 elements of `F` to 1,280 values: place `427 l + g` gets `∑ j^g x_j,l`. -/
def spread (x : Fin 429 → F) : Vec 5 Fp :=
  fun n => ∑ j : Fin 429, point j ^ (n.val % 427) * coords (x j) (.ofNat 3 (n / 427))
/-- The sum of all parties' covers, for the check value `δ` and the keys `Δ'`. -/
def cover (δ : F) (Δ' : Fin 429 → F) : Vec 5 Fp := spread fun j => extend δ (point j) • Δ' j

/-! ## What a party holds and sends in one attempt -/
variable {Rows : Type} [Fintype Rows] {κ : Rows → Type} [∀ ρ, Fintype (κ ρ)]
/-- Shares for one attempt: of each row, of the mask `φ`, and of `Δ'_j` and `Ext_j(φ) Δ'_j` for each cover row. Shares add. -/
abbrev Shares (κ : Rows → Type) := ((ρ : Rows) → RowShare (κ ρ)) × F × (Fin 429 → F × F)
/-- The secret keys of one attempt: the row keys `Δ`, the mask `φ` and the keys `Δ'` of the cover rows. -/
abbrev Keys (Rows : Type) := (Rows → F) × F × (Fin 429 → F)
/-- The sum of all parties' shares, for the masks `m` and the keys `K`. -/
def total {S : Type} [CommRing S] [Algebra S F] (m : (ρ : Rows) → κ ρ → S) (K : Keys Rows) : Shares κ :=
  (fun ρ => (K.1 ρ, fun k => m ρ k • K.1 ρ), K.2.1, fun j => (K.2.2 j, extend K.2.1 (point j) • K.2.2 j))
/-- The third message: the party's share of the check value of all claims, less its share of `φ`. -/
def Shares.masked (S : Shares κ) (c : (ρ : Rows) → Claim (κ ρ)) : F := ∑ ρ, (c ρ).check (S.1 ρ) - S.2.1
/-- The party's cover for the returned sum `sum`, which it adds to its share of the response in the fourth message. -/
def Shares.cover (S : Shares κ) (sum : F) : Vec 5 Fp :=
  spread fun j => (S.2.2 j).2 + extend sum (point j) • (S.2.2 j).1

/-! ## The long-term MAC on the key -/
/-- The value that loading tests at place `j`, for the key vector `k` under the MAC key `χ`, when the coordinator adds
`a`, `e` and `t` to the opened differences of key vector, MAC key and tags from their masks. -/
def loadError {ι : Type} (k : ι → F) (χ : F) (a : ι → F) (e : F) (t : ι → F) (j : ι) : F :=
  (χ + e) * (k j + a j) - (χ * k j + t j)
end Moulin
