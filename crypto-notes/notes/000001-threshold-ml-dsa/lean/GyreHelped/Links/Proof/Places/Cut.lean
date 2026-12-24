import GyreHelped.Links.Statement.Places
import GyreHelped.Engine.Proof.Lazy.Near
/-! # Streams cut to their near places, in moves, signals and states -/
noncomputable section
namespace GyreHelped.Links.Places
open Classical Finset Function Common Common.Channels GyreHelped.Engine
open GyreHelped.Engine.Lazy (Near Few)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}

/-- A family of streams, zero at places that are not near. -/
def cutNamed (p : Setup) {ι : Type} (nm : ι → ℕ → Fq) : ι → ℕ → Fq := fun a x => if Near p x then nm a x else 0
/-- A whole stream, zero at places that are not near. -/
def cutVec (v : Fin p.len → Fq) : Fin p.len → Fq := fun i => if Near p i then v i else 0
/-- The value of an entry, cut if the entry is a stream. -/
def cutOut {Z : Type} {V : Z → Type} (st : Streams p V) (z : Z) (v : V z) : V z := (st z).elim v fun e => e.symm (cutVec (e v))

/-! ## The ideal game -/

/-- Two processes on two tables differ only in streams that agree at near places, for the dealing `d`. -/
structure Twin {k : ℕ} (d : Dealing p) (ω : Table p L) (x : Engine.Proc p k) (ω' : Table p L) (x' : Engine.Proc p k) : Prop where
  (party : x.party = x'.party) (run : x.run = x'.run) (counts : x.counts = x'.counts) (got : x.got = x'.got)
  (stream : ∀ j a b i, Near p i → x.stream ω d j a b i = x'.stream ω' d j a b i)
def cutProc {k : ℕ} (x : Engine.Proc p k) : Engine.Proc p k :=
  { x with dealNamed := x.dealNamed.map (cutNamed p), takeNamed := x.takeNamed.map (cutNamed p) }
def cutState (s : Engine.State p L) : Engine.State p L :=
  { s with batches := s.batches.map cutProc, keys := s.keys.map cutProc
           accepted := s.accepted.map fun y => (y.1, y.2.1, { y.2.2 with named := cutNamed p y.2.2.named }) }
/-- A move with the streams that it names cut. -/
def cutMove : (mv : Engine.Move p L) → Prog (Engine.Move p L) Engine.Move.Reply mv.Reply
  | .deal n nm => call (R := Engine.Move.Reply) (.deal n (cutNamed p nm))
  | .take n nm got => call (R := Engine.Move.Reply) (.take n (cutNamed p nm) got)
  | .receive i r rc => call (R := Engine.Move.Reply) (.receive i r { rc with named := cutNamed p rc.named })
  | mv => call mv
/-- **The ideal game reads named streams at near places alone.** -/
def EngineCut : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (E : Rho → Mat)
    (A : Engine.Adversary p L) (count n : ℕ), p.Ok → L.ℓ * sl.d ≤ 3124 →
  (Layer.W H E).Pr (Engine.game H E sl count n (A.via cutMove)) = (Layer.W H E).Pr (Engine.game H E sl count n A)

/-! ## The parties' code -/

def cutLink {k : ℕ} (x : Links.Proc p L k) : Links.Proc p L k := { x with core := cutProc x.core }
def cutParties (s : State p L) : State p L := { s with batches := s.batches.map cutLink, keys := s.keys.map cutLink }
/-- A call with the streams that a signal names cut. -/
def cutSignal : (x : Call p L κ) → Code p L κ x.Reply
  | .inr (.inr (.values n st nm own)) => signal (.values n st (cutNamed p nm) own)
  | .inr (.inr (.moved n st nm)) => signal (.moved n st (cutNamed p nm))
  | .inr (.inr (.receive i r y m nm)) => signal (.receive i r y m (cutNamed p nm))
  | x => call x
/-- A reply of the links, cut if it is a stream. -/
def cutAsk : (x : (net p L).Ask κ) → x.Reply → x.Reply
  | .use _ _ _ _ y, v => cutOut ofValue y v
  | .raw x, v => cutOut ofRaw x v
  | _, v => v
/-- A call whose reply is cut if it is a stream. -/
def cutUse : (x : Call p L κ) → Code p L κ x.Reply
  | .inl a => cutAsk a <$> links a
  | .inr x => call (R := Call.Reply) (.inr x)
/-- The processes dealt small counts. -/
structure Neat (s : State p L) : Prop where
  (batches : ∀ x ∈ s.batches, Few x.core) (keys : ∀ x ∈ s.keys, Few x.core)
/-- **The parties read streams at near places alone.** -/
def PartiesCut : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (κ : Capsule Key) (sees : Role p → Prop) (cap : ℕ)
    (H : Bytes → Out) (E : Rho → Mat) (mv : Move p L κ) (s : State p L), p.Ok → L.ℓ * sl.d ≤ 3124 → whole mv = false → Neat s →
  (fun r => (r.1, cutParties r.2)) <$> (answerWith sees cap H E sl mv s).via cutSignal =
    (answerWith sees cap H E sl mv (cutParties s)).via cutUse
/-- **The parties' code keeps the state neat.** -/
def PartiesNeat : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (κ : Capsule Key) (sees : Role p → Prop) (cap : ℕ)
    (H : Bytes → Out) (E : Rho → Mat) (mv : Move p L κ) (s : State p L), p.Ok → L.ℓ * sl.d ≤ 3124 → Neat s →
  Leaves (fun r => Neat r.2) (answerWith sees cap H E sl mv s)
/-- **The rule at the end reads streams at near places alone.** -/
def RuleCut : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (E : Rho → Mat) (count n : ℕ) y
    (s : State p L), p.Ok → L.ℓ * sl.d ≤ 3124 → (HeldWins H E sl count n y (cutParties s) ↔ HeldWins H E sl count n y s)
end GyreHelped.Links.Places
