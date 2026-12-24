import Refine.MoulinHelped.Proof.Sign.Flow
open Common MoulinMajority MoulinHelped MoulinHelped.MacField
/-! # The short phase, round by round

The steps of the short phase, cut at each reply. The number a is the place of the own verdicts among the signers. -/
noncomputable section
namespace Refine.Helped.Short
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Shared.Gauss (Chal)
open Refine.Helped.Sign (imageIn chosen liveOf)
variable {G : Setup} (t : MoulinHelped.Task G) (a : ℕ) (p : ReadyBatch) (ts : List ℕ) (mu : Bytes)

/-- What a signer does with a reply. -/
abbrev Rest (G : Setup) := Broadcast G → (Party G → Vals) → PostCommit G Unit
/-- The values x of each attempt of l in a row, n.1 mod P and n.2 mod q for each. -/
def inRow (l : List ℕ) (n : ℕ × ℕ) (x : ℕ → Vals) : Vals :=
  cut (n.1 * l.length, n.2 * l.length) fun k => (byAttempt l n.1 (fun τ g => (x τ g).1) k, byAttempt l n.2 (fun τ g => (x τ g).2) k)
/-- The message of a round, with 0 at the places own mod q. -/
def rowSent (l : List ℕ) (n : ℕ × ℕ) (x : OutputShares → ℕ → Vals) (step : Step) (own : ℕ → Prop) (holds : Vals → Prop) : Outgoing G OutputShares :=
  { body := fun o => { sum := inRow l n (x o) }, step := step, holds := holds
    shown := fun v => cut (n.1 * l.length, n.2 * l.length) fun k => ((v k).1, if own k then 0 else (v k).2) }
/-- The shares of each round. -/
def wShare (o : OutputShares) (τ : ℕ) : Vals := ofQ (imaged p.A τ o)
def gvShare (c : ℕ → Option Chal) (w : Vals) (o : OutputShares) (τ : ℕ) : Vals := ofP (fun _ => testShare t p.maskedKey ((c τ).getD 0) τ o) +
  ofQ fun k => (depositOf t τ o k - MoulinHelped.inner (o .macKeys) (skip (0, 1536 * ts.idxOf τ) w) k - macOf t τ o k).2
def gapShare (live : List ℕ) (c : ℕ → Option Chal) (x : Vals) (o : OutputShares) (τ : ℕ) : Vals :=
  MacField.narrow (testGap t ((c τ).getD 0) ((Sign.gvOf live x τ).getD 0) τ o - (MacField.wide (macOf t τ o)).1, 0) +
    ofQ fun k => (depositOf t τ o (8 + k) + macTimes t τ o (MacField.element x (live.idxOf τ)) k).2
def zShare (live : List ℕ) (c : ℕ → Option Chal) (y : Vals) (o : OutputShares) (τ : ℕ) : Vals :=
  lifted ((c τ).getD 0) τ o + skip (1508, 0) (depositOf t τ o) + macTimes t τ o (MacField.element y (live.idxOf τ))
/-- The places of the own verdicts, and the test on them. -/
def Own (live k : ℕ) : Prop := k < 8 * #t.signers * live ∧ k % #t.signers = a
def Passes (live : ℕ) (y v : Vals) : Prop := ∀ k, Own t a live k → (y k).2 + (v k).2 = 0

def fourth (live : List ℕ) (c : ℕ → Option Chal) (x y : Vals) : Outgoing G OutputShares :=
  rowSent live (1280, 0) (zShare t live c y) (.release (Sign.gvOf live x)) (fun _ => False) (Passes t a live.length y)
def after3 (live : List ℕ) (c : ℕ → Option Chal) (x : Vals) : Rest G := fun r _ => .send (fourth t a live c x r.sum) fun _ _ => .fail
def third (live : List ℕ) (c : ℕ → Option Chal) (x : Vals) : Outgoing G OutputShares :=
  rowSent live (4, 8 * #t.signers) (gapShare t live c x) (.accept (Sign.gvOf live x)) (Own t a live.length) fun _ => True
def after2 (live : List ℕ) (c : ℕ → Option Chal) : Rest G := fun r _ => .send (third t a live c r.sum) (after3 t a live c r.sum)
def second (live : List ℕ) (c : ℕ → Option Chal) (w : Vals) : Outgoing G OutputShares :=
  rowSent live (1, 8) (gvShare t p ts c w) (.testValue c) (fun _ => False) fun _ => True
/-- The digits of each attempt on the opened w. -/
def digits (w : Vals) (τ : ℕ) : Option Digits := (ts.idxOf? τ).map fun n => enc' 14 fun k => (w (1536 * n + k)).2 + imageIn p ts τ k
def onPicks (w : Vals) (pick : ℕ → Option Pick) : PostCommit G Unit := if liveOf ts pick = [] then .fail else
  .send (second t p ts (liveOf ts pick) (chosen pick) w) (after2 t a (liveOf ts pick) (chosen pick))
def after1 : Rest G := fun r _ => .ask (.offsets t.row p.A mu (digits p ts r.sum)) (onPicks t a p ts r.sum)
def first : Outgoing G OutputShares := rowSent ts (0, 1536) (wShare p) (.w p.A (imageIn p ts)) (fun _ => False) fun _ => True

/-- The short phase is these rounds in a row. -/
theorem short_eq (i : Party G) (m : Bytes) : fastSigning t i p ts m = .ask (.spend p.key p.A m) fun mu =>
    .send (first p ts) (after1 t ((t.signers.sort (· ≤ ·)).idxOf i) p ts mu) := by
  unfold fastSigning
  show PartySteps.ask _ _ = _
  congr 1; funext mu
  show PartySteps.send _ _ = _
  congr 1; funext r l
  show PartySteps.ask _ _ = PartySteps.ask _ _
  congr 1; funext pick
  unfold onPicks
  show (require (liveOf ts pick ≠ []) >>= _) = _
  unfold require
  by_cases c : liveOf ts pick = []
  · rw [if_neg (not_not.2 c), if_pos c]; rfl
  · rw [if_pos c, if_neg c]; rfl
end Refine.Helped.Short
