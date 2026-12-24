import MoulinMajority.Counted.Proof.Programs.EarlyStub
import MoulinMajority.Counted.Proof.Programs.SimStub
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

def earlySteps : ℕ := 99 * 2 ^ 42
def earlyBoxes : ℕ := 2 ^ 9
theorem early_made : Made (2 ^ 24) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : PartyState G)
    (wt wo : Val), task t wt → i ∈ seats t → own t o wo →
    PlaysEarly β E t o (tuple [wt, code i, wo]) (t.plan.party t i) (keptAt i o) c (earlySteps + earlyBoxes * π) :=
  ⟨_, fun E β π _ t i o wt wo h e g => ((memberAt_made k).spec E β π t i o wt wo h e g).le (by unfold earlySteps earlyBoxes; omega),
    Sized.out.trans (by decide +kernel)⟩
theorem latePad_made (G : Setup) : Made (2 ^ 14) fun c => ∀ (E : Library) [Fair G] (t : Task G) (i : Party G) (s : Finset (Party G))
    (keys : Party G → PairStreams × PairStreams) (u : Use) (ws wk : Val), seatSet s ws → (∀ j ∈ s, j ∈ seats t) → atSeats t arcs keys wk →
    Ev E (tuple [code i, ws, wk, code u]) (padOver i s keys u) vals c (33 * 2 ^ 34) :=
  ⟨_, fun E _ t i s keys u ws wk h e g => ((padOverAt_made G).spec E t i s keys u ws wk h e g).le (by omega), Sized.out.trans (by decide +kernel)⟩
def tableSteps : ℕ := streamSteps
theorem table_made (G : Setup) : Made (2 ^ 12) fun g => ∀ (E : Library) [Dice E] (Q : Type) (R : Q → Type) δ (J : Port Q R)
    (t : Task G) w, many (cnt (α := Party G)) 256 (seats t) w → _root_.Cost.Ex E δ J w (sample (unif (Table G))) (streams t) g tableSteps := streamsAt_made G
omit k in
theorem early_within (hG : G.Ok) {t : Task G} (ht : t.Ok) (i : Party G) : Within (t.plan.party t i) 30 := member_within hG ht i
end MoulinMajority.Counted.Programs
