import Glaze.Game.OnCalls.Statement
import Glaze.Game.Quantum.Statement.Closed
import Glaze.Game.Quantum.At228.Quantum.Statement.Closed

/-! # Calls in superposition: the term for collisions at single calls of the hash

The bounds against calls in superposition hold the term `onWhole` of `Glaze/Game/OnCalls/Statement`, at the program that the adversary plays. Its moves on the engine's messages are classical. If they
are in form on each branch, the term is at most `onCalls`. The test of forms is not written as a layer around a quantum adversary, so here the form is a premise. -/
noncomputable section
namespace Glaze.Game.Quantum.OnCalls
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest _root_.Quantum OnEngine Function Classical
open Moulin.Engine (Setup Face After Piece)
open MoulinUnaided.EngineWire (Suite)
open MoulinUnaided.EngineWire.Bytes (Format toCalls moves onWhole onCalls swapped)

section
variable {G : Setup} {α X B : Type} {F : Face G} (Φ : Suite G) (K : After F α) (V : Format G X B) (h : B → Piece)
/-- The code of `toCalls`. -/
def calling : _root_.Quantum.Code Unit (Unhashed Φ K) Prop Unit K.V (B × B) where
  σ := _
  first _ := pure ((), fun _ => none)
  host := keeps fun _ => Common.unif _
  last _ T := let Met b := ∃ y x, T x ≠ none ∧ Φ.Hashes y x.2 ∧ V.Calls h y b; let b₀ := V.whole ⟨{}, fun _ => .inr 0, fun _ => [], 0⟩
    pure (if e : ∃ p : B × B, Met p.1 ∧ Met p.2 ∧ p.1 ≠ p.2 ∧ h p.1 = h p.2 then e.choose else (b₀, b₀))
end
/-- A claim for all protocols over the ideal coins, digests with a format and adversaries. -/
def Each (claim : ∀ (Γ : Setting) (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) (_r : ℕ) (Z : Type) (O : Z → Type) (_ : (z : Z) → PMF (O z))
    (_ : Networked M Φ O) (X B : Type) (_ : Format (setup Γ C R) X B) (_ : B → Piece), Prop) : Prop :=
  ∀ Γ P M C R Φ r Z O ν 𝒜 X B V h, claim Γ P M C R Φ r Z O ν 𝒜 X B V h
/-- **The term at single calls.** -/
def Term : Prop := Each fun _ _ M C R Φ r _ _ ν 𝒜 _ _ V h => Φ.hash = h ∘ V.outer h → (∀ x, (moves V.writing).InForm (Networked.plays 𝒜 ν x)) →
  let K := (rest C R M).after layout; let D := OnWire.openGame (rules r) K (𝒜.plays ν); onWhole K D ≤ onCalls K V h D
/-- **The solver keeps the adversary's slots and layers**, with `G` classical and with `G` in superposition. -/
def Solver : Prop := Each fun _ _ M C R Φ r _ _ ν 𝒜 _ _ V h => let K := (rest C R M).after layout
  let L := (plain (opened Φ (rules r) K)).comp (plain (calling Φ K V h)); let L' := (Tossing.unrolledGame Φ (rules r) K).comp (plain (calling Φ K V h))
  (∀ A, L.run A () = toCalls K V h (OnWire.openGame (rules r) K A) ∧ Same (L'.run A ()) (toCalls K V h (OnWire.openGame (rules r) K A))) ∧ ∀ q d c l,
    (𝒜.Counts q d c l → 𝒜.Runs ν L (fun _ => true) q d) ∧ (Tossing.AllCounts 𝒜 q d c l → Tossing.RunsWith 𝒜 ν 1 L' (fun _ => true) q d)
/-- **Each classical network behind the test is such an adversary.** -/
def Met : Prop := ∀ Γ (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) (A : OnWire.Attacker M Φ) (X B : Type) (V : Format _ X B) c l,
  (∀ x, Law.Calls Tossing.isHashed (A x) c ∧ Law.Calls OnWire.isMove (A x) l) → ∃ 𝒜 : Networked M Φ Nothing,
    𝒜.plays (fun _ => .pure ()) = MoulinUnaided.EngineWire.Bytes.behind V.writing A ∧ Tossing.AllCounts 𝒜 0 0 c l ∧
    ∀ x, (moves V.writing).InForm (𝒜.plays (fun _ => .pure ()) x)
open Tossing in
/-- **`ClosedSummed` at single calls.** -/
def ClosedSummed : Prop := ∀ reciprocal root, Starts reciprocal root → ∀ ρ ∈ rows, ∀ L Qa Qs, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 →
  let Γ := ρ.written L; let n := Numbers.proved Qa Qs 0 0; let P : Routine Γ.ρ Γ.R := programs ρ (.printed ρ reciprocal root)
  ∀ oneKey C R Qr (Φ : Suite (setup Γ C R)) r (U : PieceSet Γ.ρ) j (Z : Type) (O : Z → Type) [∀ z, Countable (O z)] ν
    (𝒜 : Networked (All.model P.draws oneKey 256 n Qr) Φ O) q d c l m (X B : Type) (V : Format _ X B) h,
  Φ.hash = h ∘ V.outer h → (∀ x, (moves V.writing).InForm (Networked.plays 𝒜 ν x)) → C ⊆ U.1 → AllCounts 𝒜 q d c l → Mailed (Networked.plays 𝒜 ν) m →
  q ≤ 2 ^ 96 → d ≤ 2 ^ 64 → c + 520 * l ≤ 2 ^ 96 → l ≤ 2 ^ 72 → m ≤ 2 ^ 72 → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → Fintype.card Φ.Tag = 2 ^ 256 →
  let A := Networked.plays 𝒜 ν; let K := (rest C R (All.model P.draws oneKey 256 n Qr)).after layout
  Summed (OnWire.forgery r A) (swapped K V h (OnWire.openGame (rules r) K A) (allAdvantages r A))
    (advantageRoot n (hardnessBy U (wholeCircuit n Qr C U j (strippedShortLaw (Φ := Φ) r ν) (strippedShort r 𝒜 ν) (2 * l)))) (1.32 / 2 ^ 15) (2 ^ (-29.2 : ℝ))

end Glaze.Game.Quantum.OnCalls
namespace Glaze.Game.At228.Quantum.Tossing.OnCalls
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest _root_.Quantum OnEngine Function
open MoulinUnaided.EngineWire (Suite)
open MoulinUnaided.EngineWire.Bytes (Format moves swapped)
/-- **`ClosedSummed` at 228 bits, at single calls.** -/
def ClosedSummed : Prop := ∀ reciprocal root, Starts reciprocal root → ∀ ρ ∈ rows, ∀ L Qa Qs, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 →
  let Γ := ρ.written L; let n := Numbers.proved Qa Qs 0 0; let P : Routine Γ.ρ Γ.R := programs ρ (.printed ρ reciprocal root)
  ∀ oneKey C R Qr (Φ : Suite (setup Γ C R)) r (U : PieceSet Γ.ρ) j (Z : Type) (O : Z → Type) [∀ z, Countable (O z)] ν
    (𝒜 : Networked (All.model P.draws oneKey 256 n Qr) Φ O) q d c l m (X B : Type) (V : Format _ X B) h,
  Φ.hash = h ∘ V.outer h → (∀ x, (moves V.writing).InForm (Networked.plays 𝒜 ν x)) → C ⊆ U.1 → AllCounts 𝒜 q d c l → Mailed (Networked.plays 𝒜 ν) m →
  q ≤ 2 ^ 128 → d ≤ 2 ^ 64 → c + 520 * l ≤ 2 ^ 96 → l ≤ 2 ^ 72 → m ≤ 2 ^ 72 → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → Fintype.card Φ.Tag = 2 ^ 256 →
  let A := Networked.plays 𝒜 ν; let K := (rest C R (All.model P.draws oneKey 256 n Qr)).after layout
  Summed (OnWire.forgery r A) (swapped K V h (OnWire.openGame (rules r) K A) (allAdvantages r A))
    (advantageRoot n (hardnessBy U (wholeCircuit n Qr C U j (strippedShortLaw (Φ := Φ) r ν) (strippedShort r 𝒜 ν) (2 * l)))) (3.25 / 2 ^ 18) (2 ^ (-32.6 : ℝ))

end Glaze.Game.At228.Quantum.Tossing.OnCalls
