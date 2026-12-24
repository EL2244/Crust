-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TidyPieces`.
import MoulinHelped.Adaptive.Static.Model.Fast
open Common Moulin MoulinMajority MoulinMajority.Check MoulinHelped.MacField
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Shared.Gauss (Chal)
variable {G : Setup} (t : Task G) (i : Party G)

def ReadyBatch.on (p : ReadyBatch) (ts : List ℕ) (τ : ℕ) : Vec 6 Fq := if τ ∈ ts then (p.image τ).getD 0 else 0
def tildes (p : ReadyBatch) (ts : List ℕ) (w : Vals) (τ : ℕ) : Option Digits :=
  (ts.idxOf? τ).map fun n => enc' 14 fun k => (w (1536 * n + k)).2 + p.on ts τ k
def gvOf (live : List ℕ) (v : Vals) (τ : ℕ) : Option Fp := (live.idxOf? τ).map fun n => (v n).1
def briefSent (l : List ℕ) (n : ℕ × ℕ) (x : OutputShares → ℕ → Vals) (step : Step) (own : ℕ → Prop) (holds : Vals → Prop) : Outgoing G OutputShares :=
  let all := cut (n.1 * l.length, n.2 * l.length)
  { body := fun o => { sum := all fun k => (byAttempt l n.1 (fun τ g => (x o τ g).1) k, byAttempt l n.2 (fun τ g => (x o τ g).2) k) }
    step := step, holds := holds, shown := fun v => all fun k => ((v k).1, if own k then 0 else (v k).2) }
def fieldW (A : Mat) (o : OutputShares) (τ : ℕ) : Vals := ofQ (imaged A τ o)
def fieldGv (d : ℕ → Fp) (c : ℕ → Option Chal) (ts : List ℕ) (w : Vals) (o : OutputShares) (τ : ℕ) : Vals :=
  ofP (fun _ => testShare t d ((c τ).getD 0) τ o) +
    ofQ fun k => (depositOf t τ o k - inner (o .macKeys) (skip (0, 1536 * ts.idxOf τ) w) k - macOf t τ o k).2
def fieldAcc (c : ℕ → Option Chal) (live : List ℕ) (x : Vals) (o : OutputShares) (τ : ℕ) : Vals :=
  MacField.narrow (testGap t ((c τ).getD 0) ((gvOf live x τ).getD 0) τ o - (MacField.wide (macOf t τ o)).1, 0) +
    ofQ fun k => (depositOf t τ o (8 + k) + macTimes t τ o (MacField.element x (live.idxOf τ)) k).2
def fieldShut (c : ℕ → Option Chal) (live : List ℕ) (y : Vals) (o : OutputShares) (τ : ℕ) : Vals :=
  lifted ((c τ).getD 0) τ o + skip (1508, 0) (depositOf t τ o) + macTimes t τ o (MacField.element y (live.idxOf τ))
def ownAt (live : List ℕ) (k : ℕ) : Prop := k < 8 * #t.signers * live.length ∧ k % #t.signers = (t.signers.sort (· ≤ ·)).idxOf i
def sentW (A : Mat) (ts : List ℕ) (image : ℕ → Vec 6 Fq) : Outgoing G OutputShares :=
  briefSent ts (0, 1536) (fieldW A) (.w A image) (fun _ => False) fun _ => True
def sentGv (d : ℕ → Fp) (c : ℕ → Option Chal) (ts live : List ℕ) (w : Vals) : Outgoing G OutputShares :=
  briefSent live (1, 8) (fieldGv t d c ts w) (.testValue c) (fun _ => False) fun _ => True
def sentAcc (c : ℕ → Option Chal) (live : List ℕ) (x : Vals) : Outgoing G OutputShares :=
  briefSent live (4, 8 * #t.signers) (fieldAcc t c live x) (.accept (gvOf live x)) (ownAt t i live) fun _ => True
def sentShut (c : ℕ → Option Chal) (live : List ℕ) (x y : Vals) : Outgoing G OutputShares :=
  briefSent live (1280, 0) (fieldShut t c live y) (.release (gvOf live x)) (fun _ => False)
    fun v => ∀ k, ownAt t i live k → (y k).2 + (v k).2 = 0
def shortShut (c : ℕ → Option Chal) (live : List ℕ) (x y : Vals) : PostCommit G Unit := .send (sentShut t i c live x y) fun _ _ => .fail
def shortAcc (c : ℕ → Option Chal) (live : List ℕ) (x : Vals) : PostCommit G Unit :=
  .send (sentAcc t i c live x) fun r _ => shortShut t i c live x r.sum
def shortGv (p : ReadyBatch) (ts : List ℕ) (mu : Bytes) (w : Vals) : PostCommit G Unit := .ask (.offsets t.row p.A mu (tildes p ts w)) fun pick =>
  let c (τ : ℕ) : Option Chal := (pick τ).map (·.c); let live := ts.filter (c · ≠ none)
  if live ≠ [] then .send (sentGv t p.maskedKey c ts live w) fun r _ => shortAcc t i c live r.sum else .fail
theorem short_eq (p : ReadyBatch) (ts : List ℕ) (m : Bytes) : fastSigning t i p ts m = .ask (.spend p.key p.A m) fun mu =>
    .send (sentW p.A ts (p.on ts)) fun r _ => shortGv t i p ts mu r.sum := by
  refine congrArg (PartySteps.ask _) (funext fun mu => congrArg (PartySteps.send _) (funext₂ fun r _ =>
    congrArg (PartySteps.ask _) (funext fun pick => ?_)))
  show (require _).bind _ = _
  unfold require; dsimp only; split_ifs <;> rfl

def entryCoin (n : ℕ) (o : OutputShares) : Vals := MoulinMajority.narrow (element (o .tagTest) n)
def entryKey (x : OutputShares → Vals) (more : Kp × MoulinMajority.Kq → OutputShares → Vals) (r : Kp × MoulinMajority.Kq) (o : OutputShares) : Vals :=
  cat (8, 16) (MoulinMajority.narrow (tagKey (x o) - element (o .tagTest) 0))
    (cat (8, 16) (MoulinMajority.narrow (combineBy r (shareBlock (x o)) - element (o .tagTest) 1)) (more r o))
def entryGap (x : OutputShares → Vals) (s : Vals) (r : Kp × MoulinMajority.Kq) (l : Vals) (o : OutputShares) : Vals := let e := element (o .tagTest)
  MoulinMajority.narrow (element l 0 * (element l 1 + e 1) + element l 1 * e 0 + (e 2 + element s 0) - combineBy r (tagAt (x o)) - e 4)
def entryTest (s : Vals) (y : Kp × MoulinMajority.Kq) (o : OutputShares) : Vals := let e := element (o .tagTest); MoulinMajority.narrow (y * e 3 + (e 5 + element s 1))
def tagList (k of : ℕ) (x : OutputShares → Vals) (s : Vals) (y : OutputShares → Vals) : PostCommit G Vals := do
  pure ((← fitted t.testers (t.degree true) (← listing i t.testers t.testers y (.tag k of x s))) 0)
variable (of : ℕ) (x : OutputShares → Vals) (s : Vals)
def testedTest (y : Kp × MoulinMajority.Kq) : PostCommit G Unit := do require (MoulinMajority.wide (← tagList t i 5 of x s (entryTest s y)) = 0)
def testedGap (r : Kp × MoulinMajority.Kq) (l : Vals) : PostCommit G Unit := do testedTest t i of x s (MoulinMajority.wide (← tagList t i 4 of x s (entryGap x s r l)))
def testedKey (more : Kp × MoulinMajority.Kq → OutputShares → Vals) (r : Kp × MoulinMajority.Kq) : PostCommit G Unit := do
  testedGap t i of x s r (← tagList t i 3 of x s (entryKey x more r))
theorem tested_eq (n : ℕ) (more : Kp × MoulinMajority.Kq → OutputShares → Vals) :
    tagTest t i of n x s more = tagList t i 2 of x s (entryCoin n) >>= fun v => testedKey t i of x s more (MoulinMajority.wide v) := rfl
end MoulinHelped.Adaptive
