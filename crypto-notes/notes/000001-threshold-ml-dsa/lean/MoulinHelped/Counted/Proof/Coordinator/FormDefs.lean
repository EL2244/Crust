import MoulinHelped.Model.Bytes.Approvals
import MoulinHelped.Model.Bytes.Coordinator
open MoulinMajority MoulinHelped.Approvals MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.Counted.Cheaters
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Common
open Moulin.Engine (nth)
open MoulinHelped.ByteBlame (Parts parts)
open Moulin.Proof.Box (Ora)
variable {G : Setup} (l : Link G)

def messages (w : Party G → Option Bytes) (j : Party G) : Parts G := ((w j).bind (parts l j)).getD []
def First (h : ByteBlame.RoundLog G) : Prop := ∀ y ∈ h[0]?, ∀ j, ∀ x ∈ (y.2.1 j)[0]?, x.1 = .nonces
def heard (w : Party G → Option Bytes) (S : List (Party G) := l.task.partyList) : Finding G × (Party G → Parts G) :=
  (ByteBlame.sortMessages l w (fun j d => (parts l j d).isSome) S, messages l w)
def Shows (j : Party G) (d : Bytes) : Prop := d.length = 64 * ((if j ∈ l.task.rounders then l.task.candidates else 0) + (l.task.partners j).length)
def typed (t : Task G) (h : ByteBlame.RoundLog G) : RoundLog G := { rounds := h.map fun y => (fun j => (y.2.1 j).body t j, { broadcast := y.2.2.2 }) }
def bodies (m : Party G → Parts G) (j : Party G) : Message G := (m j).body l.task j
def answer (h : ByteBlame.RoundLog G) (m : Party G → Parts G) (word : Bytes) : ByteBlame.View G :=
  ByteBlame.formReply l m word ((typed l.task h).gives l.task (l.n + 1) (bodies l m))
def Squares (h : ByteBlame.RoundLog G) (m : Party G → Parts G) : Prop := (typed l.task h).SquaresOk l.task (bodies l m)
def imageWord (h : ByteBlame.RoundLog G) (r : Broadcast G) (A : Mat) : Bytes := pack [(true, 1536 * l.task.attempts)]
  (if l.task.slots ≠ 0 then (typed l.task h).word l.task A else ofQ fun k =>
    nth (imageOf A (after (2816 * candidateOf l.task r (k / 1536)) ((typed l.task h).roundingSum l.task))) (k % 1536))
def clearWord (h : ByteBlame.RoundLog G) (m : Party G → Parts G) : Bytes :=
  pack [(false, l.task.slots * Packed.openedIn l.task 11)] ((typed l.task h).clear l.task (bodies l m))
def Audits (h : ByteBlame.RoundLog G) (r : Broadcast G) (m : Party G → Parts G) (d : List (Party G × List (ℕ × Pair))) : Prop :=
  ((typed l.task h).audit l.task r fun i => { toCoordinator := (m i).toCoordinator, seeds := fun c => ((d.lookup i).getD []).lookup c }).2
def points (told : Prop) (m : Party G → Parts G) (j : Party G) : Vals := if told then (m j).toCoordinator else (m j).values fun f => some (f.entry l.task j)
def tested' (spread lists : Bool) (quiet : Prop) (m : Party G → Parts G) (due : Option Vals) : Finding G ⊕ Vals × ℕ × (Party G → Vals) :=
  let p := points l (spread ∨ quiet) m
  let names := l.task.partyList.filter fun j => ∃ d ∈ due, p j ≠ codeword l.task.f d (G.point j)
  if names ≠ [] then .inl { blamed := names } else
  (if lists ∨ quiet then fit G.point l.task.parties l.task.f p else some 0).elim (.inl { misfit := p }) fun f =>
    .inr (f 0, (List.range l.live).countP fun n => (f 0 n).1 = 1, fun j => codeword l.task.f (p j) (G.point l.party))
def summed (x : Vals) : ByteBlame.View G := { common := l.fields.flatMap fun | .sum _ f => pack f x | _ => [] }
def fittedAt (j : Party G) (n : ℕ) (common private' : Bytes) : ℕ → Vals :=
  Trace.fitted ⟨j, [], ⟨[], [], 0, 0, []⟩, [], true, true, n, [], true⟩ common private'
theorem fitted_eq (τ : Trace G) : τ.fitted = fittedAt τ.party τ.n := rfl
def keyAt (x : Party G × Bytes × Bytes) : Shared.Gauss.Key := rhoOf fun l => (fittedAt x.1 24 x.2.1 x.2.2 0 l).1
def vectorAt (x : Party G × Bytes × Bytes) : Vec 6 Fq := let w := G.f (G.committee x.1) + 1
  Moulin.Proof.reduced fun c => (fittedAt x.1 26 x.2.1 x.2.2 (c % w) (c / w)).1
end MoulinHelped.Counted.Cheaters
