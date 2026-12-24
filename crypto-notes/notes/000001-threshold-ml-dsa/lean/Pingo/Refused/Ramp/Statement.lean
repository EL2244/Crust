import Pingo.Refused.Statement
import Pingo.Statement.Sized
import Pingo.Statement.Written
/-! # Pingo: the middle step and the figures on a ramp, when commands to reshare count for nothing

Pingo's steps ignore a command to move the key, and T such commands, the corrupt parties counted, make the key count as
lost in the common game. As in Refused/Statement, the win is read on the log in which each such command names a void
committee, and the bounds are read at the adversary behind the swap, which keeps no state and keeps the counts (Meets).
Nothing is left of the loss by commands: by SwapPlain, a key is protected exactly if it was born and the model bears the
corrupt parties of its committee. Only the three claims below are restated, counted at approval and with the
limits of the claims that they restate. Their forms at complete contents and the figures for stock pieces and for continuous
errors are not restated. -/
noncomputable section
namespace Pingo.Refused.Ramp
open Classical Finset Real
open Common Common.Threshold Coin JointTest Looped Rate
variable {Γ : Family}
/-- The stricter chance against the protocol with its engine, at level 4, counted at approval. -/
def strictAtApproval (κ : Arith Γ) (C : Finset (Party Γ)) (A : Adversary (whole κ) (Forgery (types Γ))) : ℝ :=
  let M : Model (whole κ) := .static fun _ => Γ.row.f
  M.adv κ.rom C (M.unapproved 4).voided A
/-- **The bound of Middle.** -/
def Middle : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active) (deal : PMF (Dealt Γ × Pair))
  (A : Adversary (scheme Γ) (Forgery (types Γ))) (N : Budget) (L : ℕ) (α : ℝ), Γ.Proper C h deal → N.Holds A → 2 ≤ α → α ≤ 2 ^ 12 →
  strict Γ C A ≤ N.small + exp (N.masks Γ.row α) *
    (test Γ C h some).forgery ⟨N.a, N.r, L⟩ deal (reduction C h some ((scheme Γ).swap.run A)) ^ (1 - 1 / α)
/-- **The figures of RampSized.** -/
def RampSized : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (shape : Shape) (C U : Finset (Fin ρ.N))
  (some : 0 < ρ.active) (R : ℝ) (N : Budget), let K := rampOf ρ
  ρ ∈ rows → ρ.key = .ramp → C ⊆ U → #U = ρ.f → ((K.deal ρ shape).toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 →
  let Γ := design ρ h Scores.printed Pair ((given (K.deal ρ shape) (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := forger C (K.handed shape U C) some (relay C ((whole κ).swap.run A)) N.relayed (2 ^ 18)
  N.relayed.Figures ρ R (strictAtApproval κ C A - 1 / 2 ^ 122) ((1 + 2⁻¹ ^ 200) * (mlweR 7.2 1.475 (K.rounded U (7.2, 1.475) (accepting B)) +
    World.rom.stmsis65 (solving ((K.deal ρ shape).map fun d => K.seen U d.1) B)))
/-- **The figures of RampLooped.** -/
def RampLooped : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (shape : Shape) (C U : Finset (Fin ρ.N))
  (some : 0 < ρ.active) (R : ℝ) (N : Budget) (k n : ℕ), let K := rampOf ρ
  Ample ρ k n → ρ.key = .ramp → C ⊆ U → #U = ρ.f → ((K.deal ρ shape).toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 →
  let Γ := design ρ h Scores.printed Pair ((given (K.deal ρ shape) (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := forgerLooped C (K.handed shape U C) some (relay C ((whole κ).swap.run A)) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ R (strictAtApproval κ C A - 1 / 2 ^ 122) ((1 + 2⁻¹ ^ 200) * (mlweR 7.2 1.475 (K.rounded U (7.2, 1.475) (accepting B)) +
    World.rom.stmsis65 (solving ((K.deal ρ shape).map fun d => K.seen U d.1) B)))
end Pingo.Refused.Ramp
