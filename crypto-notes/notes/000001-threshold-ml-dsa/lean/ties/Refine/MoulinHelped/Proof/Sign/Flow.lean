import Refine.MoulinHelped.Core.Proof.Encode.Math
import Refine.MoulinHelped.Core.Proof.Field.Fp
import Refine.MoulinHelped.Core.Proof.Field.Fq
import Refine.MoulinHelped.Core.Proof.Fips.BitsMath
import Refine.MoulinHelped.Core.Proof.Stream.Kept
import Refine.MoulinHelped.Statement.Sessions
import MoulinHelped.Proof.Packed.Base
open Common Moulin MoulinMajority MoulinHelped
/-! # The online phase, round by round

The steps of the online phase, cut at each reply. -/
noncomputable section
namespace Refine.Helped.Sign
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Shared.Gauss (Chal)
variable {G : Setup} (t : MoulinHelped.Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (mu : Bytes)

/-- What a party does with a reply. -/
abbrev Rest (G : Setup) := Broadcast G → (Party G → Vals) → PostCommit G Bool
/-- The public image of each attempt of the phase, and a party's points of the secret images. -/
def imageIn (τ : ℕ) : Vec 6 Fq := if τ ∈ ts then (p.image τ).getD 0 else 0
def wPoints (o : OutputShares) : Vals := ofQ (byAttempt ts 1536 fun τ => nth (imageOf p.A fun k => (o (.nonce τ) k).2))
/-- A party's points of the statistic, of the accept bit and of the response, attempt by attempt. -/
def gvPoints (live : List ℕ) (c : ℕ → Option Chal) (o : OutputShares) : Vals :=
  ofP (byAttempt live 1 fun τ _ => testShare t p.maskedKey ((c τ).getD 0) τ o)
def gvOf (live : List ℕ) (v : Vals) (τ : ℕ) : Option Fp := (live.idxOf? τ).map fun n => (v n).1
def accPoint (r : Row) (v : Fp) (τ : ℕ) (o : OutputShares) : Fp := ∑ j ∈ range 120 with Admitted r v j, (o (.noise τ) (1 + j)).1
def accPoints (live : List ℕ) (v : Vals) (o : OutputShares) : Vals := ofP (byAttempt live 1 fun τ _ => accPoint t.row ((gvOf live v τ).getD 0) τ o)
def zPoint (c : Chal) (τ : ℕ) (o : OutputShares) : Vec 5 Fq := fun k => (o (.nonce τ) k).2 + scale c (fun k => (o .key k).2) k
def zPoints (taken : List ℕ) (c : ℕ → Option Chal) (o : OutputShares) : Vals := ofQ (byAttempt taken 1280 fun τ => nth (zPoint ((c τ).getD 0) τ o))
/-- The attempts whose accept bit opened as 1. -/
def takenOf (live : List ℕ) (accept : Vals) : List ℕ := live.filter fun τ => (accept (live.idxOf τ)).1 = 1
/-- The message of a list from all parties of the set. -/
def listSent (x : OutputShares → Vals) (step : Step) : Outgoing G OutputShares :=
  { body := fun o => { entry := fun _ => if i ∈ t.parties then x o else 0 }, echo := t.parties, lists := i ∈ t.parties, step := step }

def sixth (taken : List ℕ) (c : ℕ → Option Chal) : PostCommit G Bool := .send { body := fun o => { toCoordinator := zPoints taken c o } } fun _ _ => .fail
def after5 (live : List ℕ) (c : ℕ → Option Chal) : Rest G := fun _ l => (fit G.point t.parties t.f l).elim .fail fun a =>
  if takenOf live (a 0) = [] then .done false else sixth (takenOf live (a 0)) c
def after4 (live : List ℕ) (c : ℕ → Option Chal) : Rest G := fun _ l => (fit G.point t.parties t.f l).elim .fail fun v =>
  .send (listSent t i (accPoints t live (v 0)) (.accept (gvOf live (v 0)))) (after5 t live c)
/-- The opened w from the coefficients a, the digits of each attempt, and the challenges. -/
def wOf (a : ℕ → Vals) : Vals := cut (0, 1536 * ts.length) fun k => a (k % (t.f + 1)) (k / (t.f + 1))
def digitsOf (a : ℕ → Vals) (τ : ℕ) : Option Digits :=
  (ts.idxOf? τ).map fun n => enc' 14 fun k => (wOf t ts a (1536 * n + k)).2 + imageIn p ts τ k
def chosen (pick : ℕ → Option Pick) (τ : ℕ) : Option Chal := (pick τ).map (·.c)
def liveOf (pick : ℕ → Option Pick) : List ℕ := ts.filter (chosen pick · ≠ none)
def fourth (pick : ℕ → Option Pick) : PostCommit G Bool := if liveOf ts pick = [] then .done false else
  .send (listSent t i (gvPoints t p (liveOf ts pick) (chosen pick)) (.testValue (chosen pick))) (after4 t i (liveOf ts pick) (chosen pick))
def after3 : Rest G := fun _ l => (fit G.point t.parties t.f l).elim .fail fun a =>
  .ask (.offsets t.row p.A mu (digitsOf t p ts a)) (fourth t i p ts)
def after2 : Rest G := fun _ l => (fit G.point t.parties t.f l).elim .fail fun own =>
  .send (listSent t i (fun _ => cat (Check.ceilDiv 0 (t.f + 1), t.groups (1536 * ts.length)) (own 0) 0) .other) (after3 t i p ts mu)
def spreadSent : Outgoing G OutputShares := let n := (0, 1536 * ts.length)
  { echo := t.parties, lists := true, spread := true, step := .w p.A (imageIn p ts), body := fun o =>
    { toCoordinator := cut n (wPoints p ts o), entry := fun j => if j ∈ t.parties then codeword t.f (cut n (wPoints p ts o)) (G.point j) else 0 } }
def after1 : Rest G := fun _ _ => .send (spreadSent t p ts) (after2 t i p ts mu)

/-- The online phase is these rounds in a row. -/
theorem signingHere_eq (m : Bytes) : signingHere t i p ts m =
    .ask (.spend p.key p.A m) fun mu => .send { echo := t.parties } (after1 t i p ts mu) := by
  unfold signingHere
  show PartySteps.ask _ _ = _
  congr 1; funext mu
  show PartySteps.send _ _ = _
  congr 1; funext r l
  show PartySteps.send _ _ = PartySteps.send _ _
  congr 1; funext r l
  unfold after2
  show ((fitted t.parties t.f l >>= _) >>= _) = _
  simp only [fitted]
  cases fit G.point t.parties t.f l with
  | none => rfl
  | some own =>
    show PartySteps.send _ _ = PartySteps.send _ _
    congr 1; funext r l
    unfold after3
    show (((fitted t.parties t.f l >>= _) : PostCommit G _) >>= _) = _
    simp only [fitted]
    cases fit G.point t.parties t.f l with
    | none => rfl
    | some a =>
      show PartySteps.ask _ _ = PartySteps.ask _ _
      congr 1; funext pick
      unfold fourth
      show (if liveOf ts pick = [] then _ else _) = _
      split
      · rfl
      · show PartySteps.send _ _ = PartySteps.send _ _
        congr 1; funext r l
        unfold after4
        show ((fitted t.parties t.f l >>= _) >>= _) = _
        simp only [fitted]
        cases fit G.point t.parties t.f l with
        | none => rfl
        | some v =>
          show PartySteps.send _ _ = PartySteps.send _ _
          congr 1; funext r l
          unfold after5
          show ((fitted t.parties t.f l >>= _) >>= _) = _
          simp only [fitted]
          cases fit G.point t.parties t.f l with
          | none => rfl
          | some a => rfl
end Refine.Helped.Sign
