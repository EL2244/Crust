import Common.Threshold.Refused.Statement
import Graupel.Statement.Resharing.Game
/-! # Graupel across resharing: a refusal can be told from the public log

A machine refuses a request to reshare if the request does not name two committees of the line, fails the tests on its
signers, or gives the machine no role. The role reads the machine's state in one place: whether it holds a share, and the
name of that share's group key. Both follow from the messages, since each name is a hash of public values.

These are the refusals of the model. The specification has further tests at admission (see Statement/Resharing/Game), which
the model leaves out. A request that only these tests refuse is taken up here, and it counts as consent.

A program that keeps the values of Shown follows them with at most two hashes for each message, beside one hash for each
committee and one for the first name. As written, shown folds the whole log again at each request. No claim counts the
hashes or the time of the forecast. -/
noncomputable section
namespace Graupel.Reshare.Refused
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT)

/-- What the messages show of one machine: the name of the group key of its share, if it holds one, and for each run the
new committee with the latest name of the run (of the request, then of the run, then of the view). -/
structure Shown (L : Line) where (name : Option Digest) (run : ℕ → L.Place × Digest)
/-- The request that a command names. -/
def request (h : Threshold.Holding (types L kem.EK)) (new : Committee (types L kem.EK)) (S : Finset Party) (d : Digest) :
    Request L := ⟨.ofNat _ h.com.label, d, S, .ofNat _ new.label⟩
/-- One step of the machine in run r, read from its input and its reply. -/
def follow (pub : Table × (Seat L → kem.EK)) (r : ℕ) (k : Shown L) :
    Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT → Output ⊕ Reply kem.CT → Shown L :=
  let hash (x : RunInput L) := F.hash (.inr x); let next (new d) : Shown L := ⟨k.name, update k.run r (new, d)⟩
  let new := (k.run r).1; let d := (k.run r).2
  fun
  | .inl (.reshare h c (.inr (S, d))), .inr (.greeting ..) => let q := request h c S d
      next q.new (hash (q.task fun r => hash (roster pub.2 r)))
  | .inr (.inr (.greetings u _)), .inr (.tags _) => next new (hash (.run d u))
  | .inr (.inr (.bytes x)), .inr (.tags _) => next new (hash (.view d x))
  | .inr (.inr (.lists l)), .inr (.stored _) =>
      ⟨some (hash (.group pub.1.toPublished (L.t new) (L.n new) (hash (.handle d l)))), k.run⟩
  | _, _ => k
variable {F}
/-- What the log shows of machine i, where the machines of committee 0 start with the name first. -/
def shown (first : Digest) (w : Log (scheme F)) (i : Seat L) : Shown L := w.events.foldr
  (fun e k => match e with
    | .step j r x y _ => if j = i then follow F w.pub r k x y else k
    | .corrupt _ => k)
  ⟨if i.1 = 0 then some first else none, fun _ => (0, 0)⟩
/-- Machine i takes up the command: it names two committees of the line and passes the tests on its signers, and the
machine is an old signer whose share has the name in the request, or a new party that holds no share. -/
def Willing (first : Digest) (w : Log (scheme F)) (i : Seat L) (h : Threshold.Holding (types L kem.EK))
    (new : Committee (types L kem.EK)) : (types L kem.EK).Aux → Prop
  | .inl _ => False
  | .inr (S, d) => let q := request h new S d
    (h = ⟨w.pub.1.pk, committee q.old⟩ ∧ new = committee q.new) ∧ q.Admits ∧
      (i.1 = q.old ∧ i.2 ∈ q.signers ∧ (shown first w i).name = some q.handle ∨
        i.1 = q.new ∧ i.2.val < L.n q.new ∧ (shown first w i).name = none)
variable (F)
/-- The reply refused, forecast for each command that the machine does not take up, where first gives the first name. -/
def refusalFrom (first : Table → Digest) : Refusal (scheme F) :=
  ⟨.inr .refused, fun w i _ h new aux => ¬ Willing (first w.pub.1) w i h new aux⟩
/-- With the name of a dealt key. -/
def refusal : Refusal (scheme F) := refusalFrom F fun t => F.hash (.inl (.sharing t.toPublished (L.t 0) (L.n 0)))
/-- **The forecast is right.** For each line, hash, PRF, KEM and set of corrupt machines, the game across resharing meets
the condition of Common.Threshold.Refused: in each state that a play can reach, an honest machine refuses a request to
reshare exactly if the forecast says so, it then keeps its state, and the caps forbid no more once refused requests are
left out of the log. -/
def Foretold : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)),
  (model F).Foretold (refusal F) C
/-- **What is left of the loss.** A request toward a committee off the line is forecast as refused, so by Foretold it gets
the reply refused. At the end of each play, each request to reshare that was not refused names two committees of the line
under the dealt key. If each committee of the line has fewer corrupt members than its threshold, the key is protected on
the log without refused requests, whatever the adversary sent. -/
def Left : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)),
  (∀ w i run h new aux, (∀ r, new ≠ committee r) → (refusal F).told w i run h new aux) ∧
  ∀ (α : Type) (A : Threshold.Adversary (scheme F) α), Leaves (fun y => let w := y.2.log.heeded (Sum.inr Reply.refused)
    (∀ i run h new aux, w.Started i run (.reshare h new aux) → ∃ r r', h = ⟨w.pub.1.pk, committee r⟩ ∧ new = committee r') ∧
    ((∀ r : L.Place, #{s ∈ C | s.1 = r ∧ s.2.val < L.n r} < L.t r) → (model F).Protects w true ⟨w.pub.1.pk, committee 0⟩))
    ((model F).play C A)
end Graupel.Reshare.Refused
