import MoulinHelped.Counted.Proof.Programs.GameLMore
open Cost MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

theorem lateAt_made : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] b (l : List (OnlineRun G)) (i : ℕ) wl wi,
    lates β l wl → sized b i wi → Ev E (pair wl wi) l[i]? (maybe (lateRun β)) c (46 * 2 ^ 33 + π + 2 * b) :=
  lateAt_proved k
theorem lateSet_made : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] (l : List (OnlineRun G)) (i : ℕ) a wl wi wa,
    lates β l wl → cnt i wi → lateRun β a wa → (∃ a₀ ∈ l[i]?, placeOf a = placeOf a₀) →
    Ev E (tuple [wl, wi, wa]) (l.set i a) (lates β) c (47 * 2 ^ 33 + π) :=
  lateSet_proved k
theorem latePush_made : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] (l : List (OnlineRun G)) a wl wa,
    lates β l wl → lateRun β a wa → l.length < 2 ^ 300 → Ev E (pair wl wa) (l ++ [a]) (lates β) c (47 * 2 ^ 33 + π) :=
  latePush_proved k
theorem ownAt_made : Made (2 ^ 17) fun c => ∀ E β π [Lends E G k β π] n (s : State G) (j : Party G) (no : ℕ) ws wn,
    state β n s ws → cnt no wn → Ev E (tuple [ws, code j, wn])
      ((s.runs.find? fun b => b.party = j ∧ b.own.1 = no).elim 0 (·.own.2)) keep c (46 * 2 ^ 33 + 2 ^ 13 + π) :=
  ownAt_proved k
theorem shift_made : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] n (s : State G) (no : ℕ) g ws wn wg,
    state β n s ws → cnt no wn → lower 129 keep g wg →
    Ev E (tuple [ws, wn, wg]) (shifted s no g) (fun s' w => state β n s' w ∧ Kin s s') c (23 * 2 ^ 41) :=
  shift_proved k
theorem retest_made (G : Setup) : Made (2 ^ 12) fun c => ∀ E [Fair G] β n (s : State G) (no : ℕ) S g ws wn wS wg,
    state β n s ws → cnt no wn → seatSet S wS → (∀ j ∈ S, vals (g j) (wg.get (code j).path)) →
    Ev E (pair (pair ws wn) (pair wS wg)) (retested s no S g) (fun s' w => state β n s' w ∧ Kin s s') c (2 ^ 40) :=
  retest_proved G

theorem recAt_made (G : Setup) : Made (2 ^ 8) fun c => ∀ E b (l : List (Party G × KeyInfo × Vals)) (i : ℕ) wl wi,
    recorded l wl → sized b i wi → l.length < 2 ^ 300 → Ev E (pair wl wi) l[i]? (maybe stored) c (2 ^ 12 + 4 * b) :=
  recAt_proved G
theorem recPush_made (G : Setup) : Made (2 ^ 8) fun c => ∀ E (l : List (Party G × KeyInfo × Vals)) x wl wx,
    recorded l wl → stored x wx → l.length < 2 ^ 300 → Ev E (pair wl wx) (x :: l) recorded c (2 ^ 18) :=
  recPush_proved G
theorem recShare_made : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] n (s : State G) t (j : Party G) ws wt,
    state β n s ws → task t wt → Ev E (tuple [ws, wt, code j]) (s.share t j) (maybe vals) c (2 ^ 24 + 2 ^ 4 * π) :=
  recShare_proved k

theorem earlySet_made (G : Setup) : Made (2 ^ 8) fun c => ∀ E β (l : List (PrepRun G)) (i : ℕ) a wl wi wa,
    earlies β l wl → cnt i wi → earlyRun β a wa → (∃ a₀ ∈ l[i]?, a.party = a₀.party ∧ a.transcript.task = a₀.transcript.task) →
    Ev E (tuple [wl, wi, wa]) (l.set i a) (earlies β) c (2 ^ 12) :=
  earlySet_proved G
theorem earlyPush_made : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] (l : List (PrepRun G)) a wl wa,
    earlies β l wl → earlyRun β a wa → l.length + 1 < 2 ^ 300 → Ev E (pair wl wa) (l ++ [a]) (earlies β) c (2 ^ 29 + 2 ^ 10 * π) :=
  earlyPush_proved k
theorem passPush_made (G : Setup) : Made (2 ^ 8) fun c => ∀ E [Fair G] (l : List (SessionId G × (Party G → OutputShares))) I x wl wI wx,
    passes l wl → rid I wI → atSeats I.1 keep x wx → l.lookup I = none → l.length < 2 ^ 300 →
    Ev E (tuple [wl, wI, wx]) (l ++ [(I, x)]) passes c (2 ^ 33) :=
  passPush_proved G
theorem reply_made (G : Setup) : Made (2 ^ 10) fun c => ∀ E β (d : Transcript G) (n : ℕ) wd wn, 2 ≤ β → digest β d wd → upto 128 n wn →
    Ev E (pair wd wn) (d.reply n) (common β) c (2 ^ 16) :=
  reply_proved G
theorem pastAt_made (G : Setup) : Made (2 ^ 10) fun c => ∀ E β (d : Transcript G) (n : ℕ) wd wn, 2 ≤ β → digest β d wd → upto 128 n wn →
    Ev E (pair wd wn) (d.past.getD n {}) (common β) c (2 ^ 16) :=
  pastAt_proved G
end MoulinHelped.Counted.Programs
