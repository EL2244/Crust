-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.SimStub`.
import MoulinHelped.Adaptive.Counted.Proof.Code.SimStreams
open Cost MoulinHelped.Adaptive.Code.Simulator
noncomputable section
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {Q : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library} {v : Val}

theorem diths_made : Made (2 ^ 18 + 2 ^ 8) fun g => ∀ (E : Library) [Flips E] (Q : Type) (R : Q → Type) δ (J : Port Q R) (r : Row) w,
    thin r w → _root_.Cost.Ex E δ J w (sample (each 64 fun _ => dither r)) (fun d => diths (nth d)) g (2 ^ 40 + 2 ^ 15) := diths_proved
def wideDraw : Prog Q R MoulinMajority.Vals := (fun v k => (nth v k : ℤ)) <$> sample (each 1301 fun _ => Moulin.Sampler.wide (13, 0))
theorem wide_made : Made (2 ^ 17) fun g => ∀ (E : Library) [Flips E] (Q : Type) (R : Q → Type) δ (J : Port Q R) w,
    _root_.Cost.Ex E δ J w wideDraw vals g (2 ^ 33) := wide_proved
def streams (t : Task G) : _root_.Cost.Rep (Table G) := atSeats t (atSeats t arc)
def streamSteps : ℕ := 3992 * 2 ^ 38
theorem streamsAt_made (G : Setup) : Made (2 ^ 12) fun g => ∀ (E : Library) [Dice E] (Q : Type) (R : Q → Type) δ (J : Port Q R)
    (t : Task G) w, many (cnt (α := Party G)) 256 (seats t) w → _root_.Cost.Ex E δ J w (sample (unif (Table G))) (streams t) g streamSteps := streams_proved G
end MoulinHelped.Adaptive.Code
