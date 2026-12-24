import MoulinHelped.Model.Coordinator
import MoulinHelped.Proof.FlowStageDefs
import MoulinHelped.Proof.Packed.SizeForms
open MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (eval)
variable {G : Setup} {α β γ : Type} {U : Above G}

abbrev St (U : Above G) := World G × U.σ
variable (μ : Mode G (Laws U))
def Free (m : CoordRuns G) : St U → St U → Prop :=
  Relation.ReflTransGen fun z z' => ∃ x, ¬ m.Holds x ∧ ∃ y, (y, z') ∈ (step Task.plan μ x z).support
def Wp : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α → St U → (α → St U → Prop) → Prop
  | .ret a, z, Q => Q a z
  | .draw p k, z, Q => ∀ b ∈ p.support, Wp (k b) z Q
  | .ask (.inl x) k, z, Q => ∀ r ∈ (step Task.plan μ x z).support, Wp (k r.1) r.2 Q
  | .ask (.inr x) k, z, Q => ∀ a z', Free μ x.1 z z' → Wp (k a) z' Q
def Gives (p : Coordinator G α) (m : CoordRuns G) (z : St U) (Q : α → CoordRuns G → St U → Prop) : Prop := Wp μ (p m) z fun r => Q r.1 r.2
def Steady (I : St U → Prop) : Prop := ∀ x z, I z → ∀ r ∈ (step Task.plan μ x z).support, I r.2
def CoordRuns.Le (m m' : CoordRuns G) : Prop := m.prep ⊆ m'.prep ∧ m.online ⊆ m'.online ∧ m.missed ⊆ m'.missed
variable (t : Task G)
def visit (x : Coordinator G (Response G)) : Coordinator G (Response G × ℕ × ℕ) := do
  let c := ((← move .look).2, (← move (.online .look)).2.1.length); let w ← x
  let c' := ((← move .look).2, (← move (.online .look)).2.1.length)
  modify fun s => { s with prep := s.prep ++ List.Ico c.1 c'.1, online := s.online ++ List.Ico c.2 c'.2 }
  pure (w, c)
def Heard (opens : Bool) (y : CorruptReply G × (Party G → Response G) × (Party G → ℕ × ℕ)) (x : Party G → Response G) (m : CoordRuns G) : Prop :=
  (∀ j, y.2.1 j = if j ∈ y.1.mute then .quiet else if j ∈ G.corrupt then y.1.said j else x j) ∧ y.1.mute ⊆ m.missed ∧
    ∀ j ∈ t.parties, opens → x j = .quiet → j ∈ m.missed
def Finding.Holds (y : Finding G) (m : CoordRuns G) : Prop := y.Sound t.committee G.corrupt (G.corrupt ∪ m.missed) t.sortedParties
def Blames (j : Party G) (x : Response G) (S : Finset (Party G) := t.parties) : Prop := ∃ i ∈ S.erase j ∩ G.corrupt, x = .complaint i

def RoundLog.gots (h : RoundLog G) : List (Got G) := h.rounds.map fun y => (y.2.broadcast, y.2.broadcast.list)
def RoundLog.digest (h : RoundLog G) : Transcript G := ⟨t, (h.rounds.dropLast.map (·.2.broadcast)).reverse⟩
def Formed (h : RoundLog G) (y : (Party G → Message G) × View G) : Prop := ∃ a, y.2.broadcast = (formReply t false a y.1 y.2.broadcast).broadcast ∧
  y.2.priv = (fun j => if t.slots = 0 then (formReply t false a y.1 y.2.broadcast).priv j
    else { (formReply t false a y.1 y.2.broadcast).priv j with received := fun d _ => h.gives t (h.rounds.length + 1) y.1 d j }) ∧
  (t.slots ≠ 0 → h.rounds.length = 10 → y.2.broadcast.word = h.clear t y.1)
def Waits (h : RoundLog G) (c : ℕ) (j : Party G) (m : CoordRuns G) (w : World G) : Prop := c ∈ m.prep ∧ ∃ a, w.runs[c]? = some a ∧
  a.party = j ∧ a.transcript = h.digest t ∧ a.wait.isSome ∧ a.log.reverse.map (·.2) = h.rounds.map (·.1 j) ∧
  (∀ y ∈ h.rounds[0]?, 2 ≤ h.rounds.length → a.own.1.named = (y.2.priv j).named) ∧
  a.own.1.received = h.rounds.dropLast.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv j).received) 0
structure Tied (h : RoundLog G) (c : Party G → ℕ) (m : CoordRuns G) (w : World G) : Prop where
  some : h.rounds ≠ []
  formed : ∀ n y, h.rounds[n]? = .some y → Formed t { h with rounds := h.rounds.take n } y
  nonces : ∀ y ∈ h.rounds[0]?, y.2.broadcast.nonces = fun j => if j ∈ t.parties \ G.corrupt then .inl (c j) else .inr 0
  runs : ∀ j ∈ t.parties \ G.corrupt, Waits t h (c j) j m w
def RoundLog.last (h : RoundLog G) : View G := h.rounds.getLast?.elim {} (·.2)
def Task.Batch : Prop := t.Ok ∧ ∃ S key K, t = .batch S key K

variable (g : Oracles)
def strict (G : Setup) (g : Oracles) : Mode G (Laws (later G g)) := mode' Task.plan (later G g) true World.ideal 0
def Reached (z : St (later G g)) : Prop := Free (strict G g) {} (.empty, GameState.init.2, false) z
structure Glob (z : St (later G g)) : Prop where
  sane : z.1.Sane Task.plan
  zero : ∀ y ∈ z.1.committed, y.2 = 0
  shares : ∀ a ∈ z.1.runs, (z.2.1.share a.transcript.task a.party).isSome
  firm : z.2.2 = false → ∀ a ∈ z.1.runs, a.result.isSome → a.transcript.task.receivers = ∅ → a.transcript.task.slots = 0 →
    ∃ c, ∀ j ∈ a.transcript.task.parties \ G.corrupt, z.1.points Task.plan a.transcript true j = curve a.transcript.task.f c (G.point j)
  single : ∀ j key y y', (j, key, y) ∈ z.2.1.stored → (j, key, y') ∈ z.2.1.stored → y = y'
  packed : z.2.2 = false → ∀ a ∈ z.1.runs, a.result.isSome → a.transcript.task.slots ≠ 0 → ∃ c, ∀ j ∈ a.transcript.task.holders \ G.corrupt,
    cut (Packed.place a.transcript.task true 11, (Packed.count a.transcript.task true).2 - 16) (z.1.pointsK a.transcript true j) = curve a.transcript.task.f c (G.point j)
def Bad (key : KeyInfo) (c : ℕ → Vals) (z : St (later G g)) : Prop :=
  z.2.2 = true ∨ ∃ j ∈ G.members key.committee \ G.corrupt, ∃ y, (j, key, y) ∈ z.2.1.stored ∧ y ≠ curve (G.f key.committee) c (G.point j)
def Ask.code : (x : Ask) → X x.Ans
  | .matrix rho => call (Ora.a rho)
  | .weights rid ω => call (Ora.tie rid ω)
  | .spend key A msg => digest hash (key.pk A) msg
  | .offsets r A mu wt => (fun v τ => if h : τ < 32 then v ⟨τ, h⟩ else none) <$> each 32 fun τ => (wt τ).elim (pure none) (pickOffset r hash A mu)
  | .store .. => pure ()
  | .report _ => pure ()
def Ask.at (x : Ask) : x.Ans := eval g x.code
def PartySteps.run : PostCommit G β → PostCommit G β | .ask x k => (k (x.at g)).run | p => p

def shownAt (s : Outgoing G OutputShares) (b : Party G → Message G) (j : Party G) : Vals := if s.spread ∨ s.echo = ∅ then (b j).toCoordinator else (b j).entry j
def tested (s : Outgoing G OutputShares) (b : Party G → Message G) : Option (ℕ → Vals) :=
  if s.lists ∨ s.echo = ∅ then fit G.point t.parties t.f (shownAt s b) else some 0
def hubEntries (s : Outgoing G OutputShares) (v : View G) (j : Party G) : Party G → Vals := if s.spread then (v.priv j).received false else v.broadcast.list
def Shaped (s s' : Outgoing G OutputShares) (j : Party G) (b : Message G) : Prop := s'.echo = s.echo ∧ s'.spread = s.spread ∧
  ∀ i ∈ t.parties, b.entry i = if s.spread then codeword t.f b.toCoordinator (G.point i) else b.entry j
variable (i : Party G) (o : Party G → OutputShares)
def Alike (φ : β → γ) : PostCommit G β → (Party G → PostCommit G γ) → Option Vals → Prop
  | .ask x k, q, due => Alike φ (k (x.at g)) q due
  | .send s k, q, due => s.echo ⊆ t.parties ∧ ∃ (s' : Party G → Outgoing G OutputShares) (k' : Party G → Broadcast G → (Party G → Vals) → PostCommit G γ), (∀ j ∈ t.parties \ G.corrupt, (q j).run g = .send (s' j) (k' j) ∧
      Shaped t s (s' j) j ((s' j).body (o j))) ∧ ∀ b, (∀ j ∈ t.parties \ G.corrupt, b j = (s' j).body (o j)) →
      (∀ j ∈ t.parties \ G.corrupt, ∀ d ∈ due, shownAt s b j = codeword t.f d (G.point j)) ∧
      (s.lists ∨ s.echo = ∅ → (fit G.point (t.parties \ G.corrupt) t.f (shownAt s b)).isSome) ∧
      ∀ a f, tested t s b = some f → s.echo ≠ ∅ → let v := formReply t s.spread a b {}
        Alike φ (k v.broadcast (hubEntries s v i)) (fun j => k' j v.broadcast (hubEntries s v j)) (if s.spread then some (f 0) else none)
  | .done b, q, _ => ∀ j ∈ t.parties \ G.corrupt, (q j).run g = .done (φ b)
  | .fail, _, _ => True
def Lined : Prop := ∃ c : ℕ → OutputShares, ∀ j ∈ t.parties \ G.corrupt, Function.update (o j) .pad 0 = curve t.f c (G.point j)

variable (d : Transcript G) (j : Party G) (c : ℕ)
def ReadyBatch.Covers (p q : ReadyBatch) : Prop := q.key = p.key ∧ q.A = p.A ∧ q.maskedKey = p.maskedKey ∧ ∀ τ, p.image τ ≠ none → q.image τ = p.image τ
def Rests (b : Option ReadyBatch) (m : CoordRuns G) (s : State G) : Prop := c ∈ m.online ∧ ∃ a, s.runs[c]? = some a ∧ a.party = j ∧ a.transcript = d ∧
  a.own.2 = o j ∧ (a.result = none ∨ a.result = some b ∨ ∃ p q, b = some p ∧ a.result = some (some q) ∧ p.Covers q)
def PostCommit.points (p : PostCommit G (Option ReadyBatch)) : OutputShares := match p with
  | .done (some b) => Function.update (o j) .part (depositShare d.task j b (o j))
  | _ => o j
def Settled (p : PostCommit G (Option ReadyBatch)) (x : Response G) (m : CoordRuns G) (s : State G) : Prop := c ∈ m.online ∧ ∃ a, s.runs[c]? = some a ∧
  a.party = j ∧ a.transcript = d ∧ a.own.2 = PostCommit.points o d j p ∧ match p with
  | .send f k => x = .sent (f.body (o j)) ∧ a.log.head? = some (f, f.body (o j)) ∧ a.wait = some k ∧ a.result = none ∧
      (j ∈ f.echo → (j, d, (f.body (o j)).entry) ∈ s.tags)
  | .done b => x = (if b.isSome ∧ j ∉ d.task.signers then .sent { sum := PostCommit.points o d j (.done b) .part } else .quiet) ∧
      a.result = b.map some
  | _ => x = .quiet ∧ a.result = none
abbrev Frame (G : Setup) := Option ((Party G → ℕ) × Transcript G × ReadyBatch)
def Framed (fr : Frame G) (m : CoordRuns G) (s : State G) : Prop := ∀ y ∈ fr, Rests o y.2.1 j (y.1 j) (some y.2.2) m s
def Raw (new opens : Bool) (fr : Frame G) (P : Prop) (p : PostCommit G (Option ReadyBatch)) (x : Response G) (m : CoordRuns G) (s : State G)
    (S : Finset (Party G) := t.parties) : Prop :=
  (opens ∧ x = .quiet) ∨ (Blames t j x S ∧ (new = false → P ∧ Framed o j fr m s ∧ Rests o d j c none m s)) ∨
    (P ∧ Framed o j fr m s ∧ Settled o d j c (p.run g) x m s)
def Door (key : KeyInfo) (u : ℕ → Vals) (v : View G) (x : Party G → Coordinator G (Response G)) (new opens : Bool) (c : Party G → ℕ) (fr : Frame G)
    (P : Prop) (q : Party G → PostCommit G (Option ReadyBatch)) (m : CoordRuns G) (z : St (later G g)) (S : Finset (Party G) := t.parties) : Prop :=
  Gives (strict G g) (gather t v opens x) m z fun y m' z' => m.Le m' ∧ (Bad g key u z' ∨ ∃ said, Heard t opens y said m' ∧
    ∀ j ∈ t.parties \ G.corrupt, Raw t g o d j (if new then (y.2.2 j).2 else c j) new opens fr P (q j) (said j) m' z'.2.1 S)

abbrev Sends (x : Response G) : Prop := x matches .sent _
def bodies (w : Party G → Response G) (j : Party G) : Message G := (w j).body
def OnBatch (p : ∀ (G : Setup) (U : Above G), Mode G (Laws U) → Task G → CoordRuns G → St U → Prop) : Prop :=
  ∀ G U μ t m z, G.Ok → Fitting (G := G) Task.plan → t.Batch → z.1.Sane Task.plan → p G U μ t m z
def StartStep : Prop := OnBatch fun G _ μ t m z => Gives μ (gather t {} true fun j => move (.start j t)) m z fun y m' z' =>
  m.Le m' ∧ (sortMessages t y.2.1 Sends).Holds t m' ∧ (¬ (sortMessages t y.2.1 Sends).Nonempty → ∀ (h : RoundLog G) v, h.rounds = [(bodies y.2.1, v)] →
    Formed t {} (bodies y.2.1, v) → v.broadcast.nonces = (fun j => if j ∈ t.parties \ G.corrupt then .inl (y.2.2 j).1 else .inr 0) →
    Tied t h (fun j => (y.2.2 j).1) m' z'.1)
def ReplyStep : Prop := OnBatch fun G _ μ t m z => ∀ h c i, Tied t h c m z.1 → (∃ s k, (t.plan.party t i).after h.gots = .send s k) →
  Gives μ (gather t h.last false fun j => move (.reply (c j) h.last.broadcast (h.last.priv j))) m z fun y m' z' =>
    m.Le m' ∧ (sortMessages t y.2.1 Sends).Holds t m' ∧ (¬ (sortMessages t y.2.1 Sends).Nonempty → ∀ (h' : RoundLog G) v,
      h'.rounds = h.rounds ++ [(bodies y.2.1, v)] → Formed t h (bodies y.2.1, v) → Tied t h' c m' z'.1)
def ShowStep : Prop := OnBatch fun G _ μ t m z => ∀ h c, Tied t h c m z.1 → 2 ≤ h.rounds.length →
  (t.slots = 0 → ∀ echo κ, t.plan.stage t h.gots.dropLast ≠ some (.inl (.lock echo κ))) → (t.slots ≠ 0 → h.rounds.length ≤ 17) →
  Gives μ (gather t {} false fun j => move (.abort (c j))) m z fun y m' _ => m.Le m' ∧ ∃ said, Heard t false y said m' ∧
    ∀ j ∈ t.parties \ G.corrupt, ∃ a ∈ z.1.runs[c j]?, said j = .disclosed (z.1.own a).streams a.own.2
def EarlyAll : Prop := OnBatch fun _ _ μ t m z => ∀ key i, (t.slots ≠ 0 → i ∈ t.holders) →
  Gives μ (coordBeforeCommit t key (t.plan.party t i) {} {} 0) m z fun y m' z' =>
  m.Le m' ∧ match y with
    | .inl y => y.Holds t m'
    | .inr (κ, h, c) => Tied t h c m' z'.1 ∧ (t.plan.party t i).after h.gots = .done κ
end MoulinHelped
