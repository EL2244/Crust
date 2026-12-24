-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.GameSteps`.
import MoulinHelped.Adaptive.Counted.Proof.Code.LateAll
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

theorem flowAt_made : Made (2 ^ 24) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : OutputShares)
    (s : Start) (wt wo ws : Val), task t wt → i ∈ seats t → keep o wo → start β t s ws →
    PlaysLate β E t o (tuple [wt, code i, wo, ws]) (s.flow t i) (maybe pool) c (1416 * 2 ^ 38 + 2976 * π) := late_made k
theorem shortFlow_made : Made (2 ^ 19) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : OutputShares) p ts m wt wo wp wts wm,
    task t wt → i ∈ seats t → keep o wo → pool p wp → tries ts wts → sized β m wm →
    PlaysLate β E t o (tuple [wt, code i, wo, tuple [wp, wts, wm]]) (fastSigning t i p ts m) any c (6 * 2 ^ 38 + 140 * π) :=
  ⟨_, fun E β π _ t i o p ts m wt wo wp wts wm a b c d e f => ((short_made k).spec E β π t i o p ts m wt wo wp wts wm a b c d e f).le (by omega), Sized.out⟩
theorem termAt_made : Made (2 ^ 17) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) p (o : OutputShares) wt wp wo,
    task t wt → i ∈ seats t → pool p wp → keep o wo → Ev E (tuple [wt, code i, wp, wo]) (depositShare t i p o) vals c (7 * 2 ^ 38 + 400 * π) :=
  ⟨_, fun E β π _ t i p o wt wp wo a b c d => ((term_made k).spec E β π t i p o wt wp wo a b c d).le (by omega), Sized.out⟩
theorem sharesAt_made : Made (2 ^ 15) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : OutputShares) wt wo,
    task t wt → i ∈ seats t → keep o wo → Ev E (tuple [wt, code i, wo]) (additiveShares t i o) keep c (16 * 2 ^ 38 + 2 ^ 27 + 400 * π) :=
  ⟨_, fun E β π _ t i o wt wo a b c => ((shares_made k).spec E β π t i o wt wo a b c).le (by omega), Sized.out⟩
end MoulinHelped.Adaptive.Code
