import Ogive.Statement.Pairs.Front
/-! # Theorem 2, for an ideal key, and the steps that lead to it -/
noncomputable section
namespace Ogive.Pairs
open Classical Finset Function Common Real
open Rime.Constants (ec fR fF gb Shape)

/-- The rows 13 to 16, each with the number K of Rime's row. -/
def rows : List (Row × ℕ) := [
  (⟨.uniform, 222800000, 21372, 0, 0, 0, 0, 0, 0, 0, 6652000000, 18950000, 32, -32711544669, 5⟩, 12),
  (⟨.gauss 14689 557, 210000000, 20765, 0, 0, 0, 0, 0, 0, 0, 4565000000, 8840000, 36, -40888982674, 6⟩, 9),
  (⟨.uniform, 222800000, 21109, 22, 11728001769879543431, 0, 0, 0, 0, 0, 6652000000, 18950000, 32, -32711544669, 5⟩, 12),
  (⟨.gauss 14689 557, 210000000, 20494, 24, 11079237579241571114, 0, 0, 0, 0, 0, 4565000000, 8840000, 36, -40888982674, 6⟩, 9)]
/-- The loss Λ of ideal rejection at the order α over m attempts of one honest signer, from the figures of Rime's lemmas on one attempt: the mean charge of a
release at a pick, the charge of a flag, and the smoothing error. -/
def loss (ρ : Row) (α : ℝ) (m : ℕ) : ℝ := let s : Shape := ⟨ρ.V, 64 * ρ.V, ρ.lnMZ, ρ.nom, ρ.tilt, ρ.off⟩
  m * (ec ^ α * exp (fR s α s.bmax) * gb s α + (fF s α + α * log ec))

/-! ## The terms -/
section
variable (Γ : Setting) (α δp δn : ℝ) (Qh n : ℕ)
/-- Equal fresh bytes among at most n pools, collisions and late preimages, guesses of sd, and guesses of hidden keys and values. -/
def frontTerm : ℝ := n ^ 2 / 2 ^ 385 + 7 * Qh ^ 2 / 2 ^ 513 + Qh / 2 ^ 384 + 8 * Qh / 2 ^ 256
def εA : ℝ := 1 / 2 ^ 219 + 1 / 2 ^ 250
def ε₂ : ℝ := Γ.Qa * (Qh + 2 ^ 12 * Γ.Qa) / 2 ^ 830
def ε₃ : ℝ := Γ.Qa / 2 ^ 400
def coreTerm (key target : ℝ) : ℝ := ε₂ Γ Qh + ec ^ Γ.Qa * exp (loss Γ.ρ α Γ.Qa / α) * (ec ^ (2 * Γ.Qa) * (key + target + ε₃ Γ)) ^ (1 - 1 / α)
def coreBound (key target : ℝ) : ℝ := εA + exp (δp + Γ.Qa * δn) * coreTerm Γ α Qh key target ^ (1 - 1 / 2 ^ 14 : ℝ)
variable {Γ} {slots : Bool} (B : Core.Caller (model slots Γ))
/-- The advantages of the two reductions. On stock pieces both are instances of ML-DSA-65. -/
def keyTerm : ℝ := World.rom.mlwe Γ.ρ.dist.exact (Core.toKey B)
def targetTerm : ℝ := World.rom.stmsis65 (Core.toTarget B)
end

/-! ## The claims -/
/-- **Lemma 1 (a, b) and what shows.** A win is a win of the front against the core. -/
def FrontStep : Prop := ∀ slots (Γ : Setting) (𝒜 : Adversary slots Γ) q n, Counted 𝒜 q n →
  (game Unopened).chance 𝒜 ≤ frontTerm (hashes q n) n + (Core.game (sampled slots Γ)).chance (front 𝒜)
/-- **Games 4 and 6 to 12, and the end.** -/
def CoreStep : Prop := ∀ slots (Γ : Setting) K α δp δn, (Γ.ρ, K) ∈ rows → 2 ≤ α → Γ.D.Near Γ.ρ δp δn →
  ∀ (B : Core.Caller (model slots Γ)) Qh, (∀ a, Law.Calls Core.Call.isHash (B a) Qh) →
    (Core.game (sampled slots Γ)).chance B ≤ coreBound Γ α δp δn Qh (keyTerm B) (targetTerm B)
/-- **Theorem 2,** in both forms, for static corruption, with Lemma 5 for the rows on a grid. -/
def Unforgeable : Prop := ∀ slots (Γ : Setting) K α δp δn, (Γ.ρ, K) ∈ rows → 2 ≤ α → Γ.D.Near Γ.ρ δp δn →
  ∀ (𝒜 : Adversary slots Γ) q n, Counted 𝒜 q n → (game Unopened).chance 𝒜 ≤
    frontTerm (hashes q n) n + coreBound Γ α δp δn (hashes q n) (keyTerm (front 𝒜)) (targetTerm (front 𝒜))
/-- A forgery with fewer than T corrupt or approving parties is a win. -/
def Approvals : Prop := ∀ slots (Γ : Setting) (𝒜 : Adversary slots Γ), (game Unapproved).chance 𝒜 ≤ (game Unopened).chance 𝒜
/-- The calls of the hash of FIPS 204 by the front and by both reductions. Work is not counted. -/
def Hosts : Prop := ∀ slots (Γ : Setting),
  (∀ (𝒜 : Adversary slots Γ) q n, Counted 𝒜 q n → ∀ a, Law.Calls Core.Call.isHash (front 𝒜 a) (hashes q n)) ∧
  ∀ (B : Core.Caller (model slots Γ)) Qh, (∀ a, Law.Calls Core.Call.isHash (B a) Qh) → ∀ a t,
    Law.Calls (fun _ => true) (Core.toKey B a t) (Qh + 2 ^ 16 * Γ.Qa + 8) ∧ Law.Calls (fun _ => true) (Core.toTarget B a t) (Qh + 2 ^ 16 * Γ.Qa + 8)
end Ogive.Pairs
