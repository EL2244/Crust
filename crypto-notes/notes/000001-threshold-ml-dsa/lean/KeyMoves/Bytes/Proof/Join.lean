import KeyMoves.Bytes.Proof.Hops
import KeyMoves.Bytes.Statement.Weight

/-! # The claims on bytes follow from the hops and from the step between strings and symbols -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical

/-- The terms that are left for the step between strings and symbols. -/
def coreTerms {T : Sorts} (F : Frame T) (γ : ℝ) (calls made held : ℕ) : ℝ := F.n ^ 2 * (twice F.suite.keygen + twice F.suite.linkgen) +
  4 * (made + Fintype.card F.Slot) * (calls + held + Fintype.card F.Slot) * γ + 15 * (calls + held : ℝ) ^ 2 / 2 ^ F.bits + 4 * (calls + held) / 2 ^ 256
/-- With uniform secrets and strict signatures the real code realizes the ideal code. -/
def CoreRealizes : Prop := ∀ (T : Sorts) (F : Frame T) (C : Public → Picks (On T)) (A : @Network T Prop) (e₁ e₂ e₃ γ : ℝ)
  (calls made held q₁ q₂ q₃ : ℕ), Countable T.Prof → F.suite.Spread γ → (∀ π, (F.rings π).Ok e₁ e₂ e₃) → (∀ P, PicksOk F P (C P)) →
  Counted (realCode (F := F) C A) calls made → Counted (idealCode (F := F) C A) calls made →
  (∀ P, Weighs Move.weight (A P) held ∧ (A P).Calls (Move.marks Act.opensCoin) q₁ ∧ (A P).Calls Move.weighs q₂ ∧ (A P).Calls (Move.marks Act.tests) q₃) →
  idealChance (realCode (F := F) C A) ≤ idealChance (idealCode (F := F) C A) + coreTerms F γ calls made held + (q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃)
/-- With uniform secrets and strict signatures a loss is rare. -/
def CoreNotLost : Prop := ∀ (T : Sorts) (F : Frame T) (C : Public → Picks (On T)) (A : @Network T Unit) (γ : ℝ) (calls made held : ℕ),
  Countable T.Prof → F.suite.Spread γ → Counted (lostCode (F := F) C A) calls made → (∀ P, Weighs Move.weight (A P) held) →
  idealChance (lostCode (F := F) C A) ≤ coreTerms F γ calls made held

theorem hops_terms {T : Sorts} {F : Frame T} {code : Public → Prog (Call F) Call.Ans Prop} {calls made : ℕ} (hc : Obeying code)
    (hq : Counted code calls made) (γ : ℝ) (held : ℕ) :
    realChance code + coreTerms F γ calls made held ≤ idealChance code + terms code γ calls made held := by
  have a := hops hc fun P => (hq P).1
  have b : (calls : ℝ) ^ 2 / 2 ^ F.bits ≤ (calls + held : ℝ) ^ 2 / 2 ^ F.bits := by gcongr; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  rw [coreTerms, terms, mul_div_assoc 15, mul_div_assoc 16]; linarith
theorem realizes_of (h : CoreRealizes) : Realizes := fun T F C A e₁ e₂ e₃ γ calls made held q₁ q₂ q₃ h₀ h₁ h₂ h₃ h₄ h₅ h₆ => by
  have a := h T F C A e₁ e₂ e₃ γ calls made held q₁ q₂ q₃ h₀ h₁ h₂ h₃ h₄ h₅ h₆
  have b := hops_terms (obeying_real C A) h₄ γ held
  linarith
theorem notLost_of (h : CoreNotLost) : NotLost := fun T F C A γ calls made held h₀ h₁ h₂ h₃ => by
  have a := h T F C A γ calls made held h₀ h₁ h₂ h₃
  have b := hops_terms (obeying_lost C A) h₂ γ held
  linarith

end KeyMoves.Bytes
