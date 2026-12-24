import MoulinMajority.Live.Hints.Plan
import Moulin.Statement.Verdict
/-! # From the attempt to normal vectors: the parts -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Moulin.Proof Classical Shared.Games MeasureTheory
open Moulin (Fp)
open Moulin.Rejection (noise real)
open scoped ENNReal

/-- The normal law that the nonce plus the noise is close to. -/
def full : Measure Reals := (normal 5 √(Moulin.variance * (161 / 160))).prod (normal 6 √(Moulin.variance * (161 / 160)))
/-- The mean of H over a block's nonce, moved by ν, plus the noise. -/
def shown (β : Moulin.Block) (j : Fin 4) (ν : Reals) (H : Reals → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ ε, H (real (β.nonce j) + ν + ε) ∂noise
/-- The nonce plus the noise is nearly normal. -/
def NormalNonce : Prop := ∀ (j : Fin 4) (H : Reals → ℝ≥0∞), Measurable H → (∀ u, H u ≤ 1) →
  .ofReal 0.999 * ∫⁻ u, H u ∂full ≤ mean (unif Moulin.Block) (fun β => shown β j 0 H) + .ofReal (1 / 2 ^ 56)
/-- The test accepts the attempt. -/
def Passed (s : Pair) (c : Fin 256 → ℤ) (j : Fin 4) (β : Moulin.Block) (u : Moulin.Coin × Fp) : Prop :=
  Moulin.Accepts .small ((Moulin.linearForm c (Moulin.cross .small (β.nonce j) s) (Moulin.gram .small s) : ℤ) + u.1.E + u.2) u.2
/-- An accepted attempt shows the shifted nonce nearly as a simulated one shows the nonce. -/
def RejectStep : Prop := ∀ s, Moulin.KeyTest s → ∀ (c : Moulin.Challenge) (j : Fin 4) (H : Reals → ℝ≥0∞), Measurable H → (∀ u, H u ≤ 1) →
  .ofReal 0.587 * mean (unif Moulin.Block) (fun β => shown β j 0 H) ≤
    mean (unif Moulin.Block) (fun β => mean (unif (Moulin.Coin × Fp)) (fun u => ind (Passed s c.1 j β u)) *
      shown β j ((1 - 1 / (Moulin.P : ℝ))⁻¹ • real (Moulin.shift .small c.1 s)) H) + .ofReal (1 / 2 ^ 60)

/-- The exact normal part of the dither. -/
abbrev plain : PMF Pair := IdealSigner.normal (IdealSigner.dev row.d1) (IdealSigner.dev row.d2)
/-- The nonce modulo q, from the nonce x, the other shares a, the dither d and an integer offset m. -/
def lifted (a : Both Fp) (m x d : Pair) : Both Fq :=
  let r := d + residue row (modP x - a) d; (modq r.1 + modq m.1, modq r.2 + modq m.2)
/-- The centre of z, for the rounding error e. -/
def middle (a : Both Fp) (m : Pair) (e : Both Fp) : Reals :=
  (fun k => m.1 k + (q * (-(row.lift1 * a.1 k)).val + (e.1 k).valMinAbs : ℤ) / Moulin.P,
    fun k => m.2 k + (q * (-(row.lift2 * a.2 k)).val + (e.2 k).valMinAbs : ℤ) / Moulin.P)
/-- **One challenge.** Acceptance with the event S on the nonce, against its weight on normal vectors. -/
def Core : Prop := ∀ s, Moulin.KeyTest s → ∀ (c : Moulin.Challenge) (j : Fin 4) (a : Both Fp) (m : Pair) (S : Both Fq → Prop),
  .ofReal 0.586 * mean (unif (Both Fp)) (fun e => ideal (middle a m e) fun z => ind (S (nonceOf s c.1 z))) ≤
    mean (unif Moulin.Block) (fun β => mean (unif (Moulin.Coin × Fp)) (fun u => ind (Passed s c.1 j β u)) *
      mean plain fun d => ind (S (lifted a m (β.nonce j) d))) + .ofReal (1 / 2 ^ 55)
/-- The whole weight is near 1. -/
def Mass : Prop := ∀ κ, ideal κ (fun _ => 1) ≤ 2

/-- An excess of typical size. -/
def Tame (e : Pair) : Prop := (∀ k, |(e.1 k : ℝ)| ≤ 4030 * Moulin.P) ∧ (∀ k, |(e.2 k : ℝ)| ≤ 700 * Moulin.P) ∧
  ∑ k, (e.2 k : ℝ) ^ 2 ≤ 1536 * (135 * Moulin.P) ^ 2
/-- Normal vectors with at most 0.004 of the variance of the row's chains are tame but for 0.001. -/
def TameOften : Prop := ∀ b₁ b₂ : ℝ, 0 ≤ b₁ → 0 ≤ b₂ → b₁ ^ 2 ≤ 0.004 * IdealSigner.dev row.d1 ^ 2 → b₂ ^ 2 ≤ 0.004 * IdealSigner.dev row.d2 ^ 2 →
  .ofReal 0.999 ≤ mean (IdealSigner.normal b₁ b₂) fun e => ind (Tame e)
/-- If the nonce at the dither -ρ - e lies near x / (2 g), for typical ρ and tame e, then the part C has a small integer form. -/
def Offset : Prop := ∀ (a : Both Fp) (C : Both Fq) (ρ e : Pair) (n : ℕ) (β : Moulin.Block) (i : Fin 4) (y : Pair), Typical ρ → Tame e → n ≤ 128 →
  (let r := (-ρ - e) + residue row (modP (β.nonce i) - a) (-ρ - e); (modq r.1 + C.1, modq r.2 + C.2) = (modq y.1, modq y.2)) →
  Correct.Near row.sc1 n (β.nonce i).1 0 y.1 → Correct.Near row.sc2 n (β.nonce i).2 0 y.2 →
  ∃ m : Pair, C = (modq m.1, modq m.2) ∧ ∀ e', Small (middle a m e')
end MoulinMajority.Live.Hints
