import MoulinMajority.Adaptive.OnBytes.Counted.Kem
/-! # The counted claims on bytes under corruption during the game, joined

The four bounds of MoulinMajority/Adaptive/OnBytes/Counted/Statement keep the term for ML-KEM in its form with an uncounted solver. Here this term holds the advantages of
the counted programs of MoulinMajority/Adaptive/OnBytes/Counted/Kem, so each advantage in the bounds is that of a program with counted steps. The premises, the terms and
the limits are those of both files. One price ζ serves a signature of the stock signer and a call of the game on ML-KEM. No run of a program depends on the prices, so the term for the sampler is read at prices 0. -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Counted.Joined
open Classical Finset Shared.Games Moulin.Proof Common Cost
open MoulinMajority.Counted (Prices Caps)
open MoulinMajority.Adaptive.Counted (Instance Signed Family)
open scoped MoulinMajority.Adaptive.Counted
variable {G : Setup} (k : Kit G) (x : Caps) (E : Library) (c : ℕ → ℕ → ℕ) (c' : ℕ → ℕ) (F : Family) (K : Party G × Party G → Reduction) (A : Adversary G Win)

/-- All prices are 0. -/
def free : Prices := ⟨0, 0, 0, 0, 0⟩
/-- The four bounds for an adversary with n queries, with the programs K against ML-KEM. -/
def Bounds : Prop := Sized G (moves k x.M) → ∀ n ≤ 2 ^ 256, (∀ i, Law.Calls Call.isOra (A i) n) →
  let m := moves k x.M; let n' := 2 * n + 8 * (x.M + 2); let q : ℝ := 2 * n + calls x.M; let e := fixedPoint n' m
  let win (all) := (onBytes k (stock all false)).chance (onWire A)
  let rest := collision n' m + hashTerms k q (calls x.M) + ∑ p ∈ k.pairs, (ManyKeys.cca k.K Unit k.r (Kem.runs E A (K p)) + 4 * q / 2 ^ 256)
  let slack (j : ℕ) : ℝ := 4 * x.ε * spent k x free 0 (c j)
  let forging (all κ) := World.rom.nma65 true (runs E A (F.forger all κ) Instance Hash (Bytes × Sig)) + slack 0
  win false ≤ lossFalls G (fun κ => forging false κ + e) + rest ∧
  win true ≤ lossFalls G (fun κ => forging true κ +
    (World.rom.nma65 true (runs E A (F.signer κ) Instance Hash (Bytes × Sig)) + slack 1 + 1 / 2 ^ 171) + e) + rest ∧
  (∀ L, 814 ≤ L → L ≤ 2 ^ 64 → win false ≤ lossFalls G (fun κ =>
    World.rom.euf65 false L (runs E A (F.stock κ) Instance Signed (Bytes × Sig)) + slack 2 + 1 / 2 ^ 199 + e) + rest) ∧
  win false ≤ lossFalls G (fun κ => World.rom.mlwe65 (fun a t => runs E A (F.mlwe κ) _ Hash _ (a, t)) +
    World.rom.stmsis65 (fun a t => runs E A (F.sis κ) _ Hash _ (a, t)) + 2 * slack 3 + e) + rest
/-- One family of programs for ML-DSA-65 and one program for each pair of hosts serve all prices and all adversaries with at most l logged queries of at
most ℓ bits. The table c serves the family and c' the programs against ML-KEM. -/
def Claims : Prop := ∀ G (k : Kit G) D x pre S, Given k x D pre → ∃ (F : Family) (K : Party G × Party G → Reduction), ∀ y η (A : Adversary G Win) l ℓ,
  Brief x A → Kem.Logs A l ℓ → let E := library k D S y η
  Costed k x y η E c F A ∧ Follows k x free 0 E c F A pre S ∧ (∀ p ∈ k.pairs, Kem.Solves k x y E c' A (Kem.spent k x y η c' l ℓ) (K p) p) ∧ Bounds k x E c F K A
end MoulinMajority.Adaptive.OnBytes.Counted.Joined
