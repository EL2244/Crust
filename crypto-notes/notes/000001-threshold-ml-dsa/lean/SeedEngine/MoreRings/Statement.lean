import SeedEngine.Statement.Figures
import SeedEngine.OnFamily.Statement
import SeedEngine.Specified.Statement.Whole

/-! # The engine on seeds: the figures with several further rings

`Setting.Rings` allows one further check ring. Serac and Frazil each test values modulo two powers of 2 in two Galois rings, and
residues modulo a prime `P` of 49 bits in a field of `P⁶` elements. Frazil's batches have no link and so no modulus of ties.
The figures hold with up to eight further rings of `2²⁵⁶` residues or more, and with two moduli, one or none. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common Setting

/-- The rings in `S`, for `l = 256` or `l = 260`: `K`, the rings of the moduli, and at most eight further rings with `2²⁵⁶` residues or more. -/
def Setting.FewRings (G : Setting) (l : ℕ) (S : Finset G.Rg) : Prop :=
  (l = 256 ∨ l = 260) ∧ (∀ r, .more r ∈ S → 2 ^ 256 ≤ residues (G.more r).Λ) ∧ #{r | Ring3.more r ∈ S} ≤ 8

/-- The sizes of `Sized` for a setting with no modulus of ties. -/
structure Setting.Untied (G : Setting) (l : ℕ) : Prop where
  two : residues G.K.Λ = 2 ^ l
  none : IsEmpty G.Mod
  digest : Fintype.card G.Dg = 2 ^ 512
  mac : Fintype.card G.Mac = 2 ^ 256

/-- The sizes with the modulus `q`, with `q` and 1021, or with none. -/
def Setting.Measured (G : Setting) (l : ℕ) : Prop := G.Sized l ∨ G.Paired l ∨ G.Untied l

namespace MoreRings

/-- **The whole bound** at the capped counts is under `2⁻¹²⁰`. Each call adds under `241 · 2⁻²⁵⁶`. -/
def WholeBound : Prop := ∀ (G : Setting) (X : G.Profile) (l : ℕ), G.Measured l → G.FewRings l X.rowed →
  X.perCall < 241 / 2 ^ 256 ∧ ∀ (N : Counts) (link : ℕ), link ≤ 1 → N.Capped X → bound X N (q ^ 11) link < 1 / 2 ^ 120

/-- **Theorem 1 at these sizes,** as in `SeedEngine.AtSize` and `SeedEngine.AtSizePaired`. -/
def AtSize : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M →
  ∀ l, G.Measured l → G.FewRings l X.used → ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Counts), N.Bound A → N.Capped X →
    statDist ((real X).law A) ((ideal X M).law A) < 1 / 2 ^ 120

/-- **On a family,** as in `SeedEngine.CoveredAtSize`. -/
def CoveredAtSize : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (𝒰 : Finset G.Sets) (z : G.Stream) (Φ : Finset (Finset G.H)), G.plus ∈ 𝒰 →
  ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M → Anchored Φ X → ∀ l, G.Measured l → G.FewRings l X.used →
  ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Counts), N.Bound A → N.Capped X →
    statDist ((realOn 𝒰 z Φ X).law A) ((ideal X M).law (A.via (onMembers 𝒰 z Φ))) < 1 / 2 ^ 120

open Specified in
/-- **The price of the specified form,** as in `Specified.PriceAtSize`. It meets the premise of `Specified.WholeAtSize` on the price. -/
def PriceAtSize : Prop := ∀ (E : Setting) [E.Chosen] (Y : Specified.Hashing E) (X : E.Profile) (l : ℕ), E.Measured l → E.FewRings l X.rowed →
  ∀ (z : Specified.Sizes) (N : Counts) (p m : ℕ), z.k = q ^ 11 → z.link ≤ 1 → z.apart ≤ 1 → z.most ≤ 3 → z.η ≤ 1 / 2 ^ 260 →
  E.perStep * m * z.δ ≤ 1 / 2 ^ 129 → Counts.Capped { N with hashes := N.hashes + p + N.steps } X → m ≤ 2 ^ 128 →
  Fintype.card Y.Fresh = 2 ^ 512 → Y.first.keys ≤ 2 → Fintype.card E.Sets ≤ 2 ^ 31 →
  price Y X z N p m < 1 / 2 ^ 120 + 1 / 2 ^ 128

/-- **One further ring is a case of it.** -/
def Widens : Prop := ∀ (G : Setting) (l : ℕ) (S : Finset G.Rg), G.Rings l S → G.FewRings l S

open Setup Setup.Setting in
/-- **From fresh bytes to the functionality,** as in `Setup.FreshAtSize`. -/
def FreshAtSize : Prop := ∀ (E : SeedEngine.Setting) [E.Chosen] (K : E.Keying) (P : Setup.Setting), P.Ok → ∀ (T : Serves E K P)
  (X : E.Profile) (F : P.Dg → K.Fn) (C : Finset E.Sets) (M l δ), E.Measured l → E.FewRings l X.used → Premises K X C M (q ^ 11) 1 1 δ →
  Fintype.card P.K = 2 ^ 256 → Fintype.card P.Dg = 2 ^ 512 → Fintype.card P.Id ≤ 2 ^ 64 → Fintype.card P.H ≤ 32 →
  ∀ (W : P.Wiring) (D : Hedging W), W.κ.failure ≤ 1 / 2 ^ 174 → Fintype.card D.Fresh = 2 ^ 512 →
  ∀ (A : Joint K P (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) Prop) (N m), Setup.Setting.Counted A N m → N.Capped X →
  E.perStep * m * δ ≤ 1 / 2 ^ 129 → A.Calls (fun | .inl (.inl (.inl (.hash _))) | .inl (.inl (.inr _)) => true | _ => false) (2 ^ 128) →
  let A' := (above T X F A).via (reorder D)
  Setup.Setting.hedged D A' < goal T X F (freshOpens D) (freshSimulator D) C M A + wiredTerms (unhedged D A') +
    |setTerms T X F (freshOpens D) (freshSimulator D) C A| + 1 / 2 ^ 119 + Fintype.card P.Id / 2 ^ 169

end MoreRings
end SeedEngine
