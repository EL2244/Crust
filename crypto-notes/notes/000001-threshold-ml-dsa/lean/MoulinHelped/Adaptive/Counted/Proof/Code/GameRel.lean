-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.GameRel`.
import Cost.Proof.EachServe
import Moulin.Counted.ShapeSetLedger
import MoulinHelped.Adaptive.Counted.Proof.Code.LateStub
import MoulinHelped.Adaptive.Counted.Proof.Code.Plan
import MoulinHelped.Adaptive.Counted.Proof.Stored
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatHands
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatKey
import MoulinHelped.Adaptive.Counted.Proof.Code.SimStub
import MoulinHelped.Counted.Proof.Programs.AlgVals
open Cost MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α γ H O Q A : Type} {R : Q → Type} (β : ℕ)

def asKey (key : α → Val) (b : ℕ) : _root_.Cost.Rep α := fun x u => u = key x ∧ u.size ≤ b
def keyedBy (P : α → Prop) (key : α → Val) (r : α → _root_.Cost.Rep γ) : _root_.Cost.Rep (α → γ) := fun f w => ∀ x, P x → r x (f x) (w.get (key x).path)
def KeyFn (G : Setup) (f : Broadcast G → Val) (c : Code) : Prop :=
  (∀ β β' r r' w w', common β r w → common β' r' w' → f r = f r' → r = r') ∧
  ∀ E β r w, common β r w → Ev E w r (asKey f (236 * 2 ^ 30 + 2 * β)) c (2 ^ 41)
def ckey : Broadcast G → Val := Counted.written
theorem ckey_made (G : Setup) : Made (2 ^ 14) fun c => Fair G → KeyFn G ckey c := written_made G
def dkey (d : Transcript G) : Val := pair (code d.task) (spine (d.past.map ckey))
def Fine (d : Transcript G) : Prop := ∀ r ∈ d.past, ∃ β w, common β r w
def keyBits : ℕ := 10385 * 2 ^ 30 + 88 * β
def digest : _root_.Cost.Rep (Transcript G) := fun d w => task d.task (place 0 w) ∧ many (common β) 44 d.past (place 1 w) ∧ place 2 w = dkey d
def Brief (x : Vals) : Prop := ∀ i, long ≤ i → x i = 0
def ekey (x : Party G × Party G × Vals) : Val := pair (code x.1) (pair (code x.2.1) (canon long x.2.2))
def tagParts (tags : List (Tag G)) (d : Transcript G) : (Party G → Prop) × (Party G × Party G × Vals → Prop) :=
  (fun j => ∃ τ ∈ tags, τ.1 = j ∧ τ.2.1 = d, fun x => ∃ τ ∈ tags, τ.1 = x.1 ∧ τ.2.1 = d ∧ τ.2.2 x.2.1 = x.2.2)
def tagsAt (d : Transcript G) : _root_.Cost.Rep ((Party G → Prop) × (Party G × Party G × Vals → Prop)) :=
  _root_.Cost.both (table (sized 2)) (keyedBy (fun x => x.2.1 ∈ seats d.task ∧ Brief x.2.2) ekey fun _ => sized 2)
def tagBits : ℕ := 2 ^ 44 + 2 ^ 7 * β
/-- The index of the tags, and the log as the adversary reads it. -/
def tagged : _root_.Cost.Rep (List (Tag G)) := fun l w => keyedBy Fine dkey tagsAt (tagParts l) w.fst ∧
  w.snd = spine (l.map Counted.tagged) ∧ ∀ τ ∈ l, (Counted.tagged τ).size ≤ tagBits β
def Seated (I : SessionId G) : Prop := ∀ j, (I.2.1 j).isSome ↔ j ∈ seats I.1
def ncode (x : ℕ ⊕ ℕ) : Val := x.elim (fun i => pair (num 1) (num i)) num
def rkey (I : SessionId G) : Val := pair (code I.1) (pair (code I.2.2) (spine ((seats I.1).map fun j => (I.2.1 j).elim (num 0) ncode)))
def rid : _root_.Cost.Rep (SessionId G) := fun I w => Seated I ∧ asKey rkey (2 ^ 30) I w ∧ task I.1 w.fst

def Closes (ok : Q → Prop) (P : γ → Prop) : PartySteps G O Q R γ → Prop
  | .done b => P b | .fail => True | .send _ k => ∀ r l, Closes ok P (k r l) | .ask x k => ok x ∧ ∀ y, Closes ok P (k y)
structure Kind (G : Setup) (O Q : Type) (R : Q → Type) (γ A : Type) where
  (get : (x : Q) → A → R x) (rA : _root_.Cost.Rep A) (starts : Task G → Party G → _root_.Cost.Rep (PartySteps G O Q R γ)) (ok : Q → Prop) (P : ℕ → γ → Prop)
  (idle : Option γ → Prop)
variable (K : Kind G O Q R γ A)
def going (d : Transcript G) (j : Party G) (n : ℕ) : _root_.Cost.Rep (PartySteps G O Q R γ) := fun p w => ∃ p₀ h m lim, K.starts d.task j p₀ w.fst ∧
  events β K.rA h w.snd ∧ play K.get h p₀ = (p, []) ∧ Within p m ∧ h.length + m ≤ 64 ∧ d.past.length + m ≤ lim ∧ lim ≤ 44 ∧
  Closes K.ok (K.P lim) p ∧ Asks 3 p n
def flown (t : Task G) : _root_.Cost.Rep (Outgoing G O × Message G) := fun x =>
  sent t () ⟨fun _ => x.2, x.1.echo, x.1.lists, x.1.spread, x.1.step, x.1.holds, x.1.shown⟩
def waiting (a : Run G H O Q R γ) : Option (PartySteps G O Q R γ) := a.wait.bind fun k => a.log.head?.map fun y => .send y.1 k
def running (rH : Task G → _root_.Cost.Rep H) (rK : Transcript G → _root_.Cost.Rep (Option γ)) : _root_.Cost.Rep (Run G H O Q R γ) := fun a w =>
  (a.party ∈ seats a.transcript.task ∧ (a.wait.isSome → a.log ≠ [] ∧ K.idle a.result)) ∧ cnt a.party (place 0 w) ∧ digest β a.transcript (place 1 w) ∧
  rH a.transcript.task a.own (place 2 w) ∧ maybe (flown a.transcript.task) a.log.head? (place 3 w) ∧
  maybe (going β K a.transcript a.party 3) (waiting a) (place 4 w) ∧ rK a.transcript a.result (place 5 w)
def earlyKind (G : Setup) : Kind G (PartyState G) Empty (fun _ => Unit) (PrepResult G) Empty :=
  ⟨fun x _ => x.elim, never, fun t j p _ => p = t.plan.party t j, fun _ => True, fun lim _ => lim ≤ 31, fun _ => True⟩
def lateKind (G : Setup) : Kind G OutputShares Ask Ask.Ans (Option ReadyBatch) Answer :=
  ⟨Answer.get, answer, fun t j p w => ∃ s : Start, p = s.flow t j ∧ start β t s w,
    fun | .report key => (G.members key.committee).Nonempty | _ => True, fun lim b => b.isSome → lim ≤ 35, fun b => b.join = none⟩
def holding (t : Task G) : _root_.Cost.Rep (Private G × (ℕ → Pair)) := fun x =>
  _root_.Cost.both (atSeats t (maybe arcs)) (_root_.Cost.both (handedAt t) diths) (x.1.named, x.1.received, x.2)
def ready (d : Transcript G) : _root_.Cost.Rep (Option (Option ReadyBatch)) := fun b w => maybe (maybe pool) b w ∧ (b.join.isSome → d.past.length ≤ 35)
abbrev earlyRun : _root_.Cost.Rep (PrepRun G) := running β (earlyKind G) holding fun _ o w => w = code o.isSome
abbrev lateRun : _root_.Cost.Rep (OnlineRun G) := running β (lateKind β G) (fun _ => _root_.Cost.both (cnt (α := ℕ)) keep) ready
def passedBy (a : PrepRun G) : _root_.Cost.Rep (PrepResult G) := fun κ => going β (earlyKind G) a.transcript a.party 0 (.done κ)

def less (adds : ℕ → ℕ → OutputShares) (a : OnlineRun G) : OnlineRun G := { a with own := (a.own.1, a.own.2 - adds a.own.1 (G.point a.party)) }
def lastStep (a : OnlineRun G) : Step := a.log.head?.elim .other (·.1.step)
def placeOf (a : OnlineRun G) : Party G × ℕ := (a.party, a.own.1)
/-- The places of the members of l that meet p, the last first. -/
def numbers (p : α → Prop) (l : List α) : List ℕ := ((List.range l.length).filter fun c => ∃ a ∈ l[c]?, p a).reverse
def lates : _root_.Cost.Rep (List (OnlineRun G)) := fun l w => ∃ adds, place 0 w = num l.length ∧
  table (maybe (lateRun β)) (fun c : ℕ => l[c]?.map (less adds)) (place 1 w) ∧ table (many cnt l.length) (fun x : ℕ × ℕ => numbers (fun b => (b.own.1, G.committee b.party) = x) l) (place 2 w) ∧
  table (table keep) adds (place 3 w) ∧ table step (fun c : ℕ => l[c]?.elim .other lastStep) (place 4 w) ∧
  table (many cnt l.length) (fun j => numbers (·.party = j) l) (place 5 w) ∧ table (maybe cnt) (firstAt' placeOf l) (place 6 w)
abbrev stored : _root_.Cost.Rep (Party G × KeyInfo × Vals) := _root_.Cost.both cnt (_root_.Cost.both record vals)
def shareAt (l : List (Party G × KeyInfo × Vals)) (x : Party G × KeyInfo) : Option Vals := (l.find? fun y => y.1 = x.1 ∧ y.2.1 = x.2).map (·.2.2)
def recorded : _root_.Cost.Rep (List (Party G × KeyInfo × Vals)) := fun l w => place 0 w = num l.length ∧
  table (maybe stored) (fun i : ℕ => l.reverse[i]?) (place 1 w) ∧ table (maybe vals) (shareAt l) (place 2 w) ∧
  (place 3 w = code (l.map fun y => (y.1, y.2.1)) ∧ (place 3 w).size ≤ l.length * 2 ^ 17 + 1) ∧
  table (many stored l.length) (fun j => l.filter (·.1 = j)) (place 4 w)
def reported : _root_.Cost.Rep (Party G × KeyInfo) := fun x w => _root_.Cost.both cnt record x w ∧ (G.members x.2.committee).Nonempty
abbrev spent : _root_.Cost.Rep (ℕ × Transcript G × Bytes × Bytes) := _root_.Cost.both cnt (_root_.Cost.both (digest β) (_root_.Cost.both (sized β) (sized 520)))
def shortKind (G : Setup) : Kind G OutputShares Ask Ask.Ans Unit Answer :=
  ⟨Answer.get, answer, fun t j p w => ∃ pl ts m a b c, p = fastSigning t j pl ts m ∧ w = tuple [a, b, c] ∧ pool pl a ∧ tries ts b ∧ sized β m c,
    (lateKind β G).ok, fun _ _ => True, fun _ => True⟩
abbrev ShortWaits (G : Setup) := List (ℕ × (Broadcast G → (Party G → Vals) → PostCommit G Unit))
def paused (l : List (OnlineRun G)) (x : ShortWaits G) (c : ℕ) : Option (Transcript G × Party G × (Broadcast G → (Party G → Vals) → PostCommit G Unit) × ℕ) :=
  (x.lookup c).bind fun k => l[c]?.map fun a => (a.transcript, a.party, k, a.log.length)
def pauses (l : List (OnlineRun G)) : _root_.Cost.Rep (ShortWaits G) := fun x w => (∀ c, (x.lookup c).isSome → ∃ a ∈ l[c]?, a.wait = none ∧ a.result.join = none) ∧
  table (maybe fun y u => (∃ f, going β (shortKind β G) y.1 y.2.1 3 (.send f y.2.2.1) u.fst) ∧ u.snd = num y.2.2.2 ∧ y.2.2.2 ≤ y.1.past.length) (paused l x) w
/-- The padded messages, by transcript and party, and for each party with their transcripts. -/
def formedBy : _root_.Cost.Rep (List ((Party G × Transcript G) × Vals)) := fun l w =>
  keyedBy Fine dkey (fun _ => table (maybe vals)) (fun d j => l.lookup (j, d)) w.fst ∧
  table (many (_root_.Cost.both (digest β) vals) l.length) (fun j => (l.filter (·.1.1 = j)).map fun y => (y.1.2, y.2)) w.snd
def sideHeld (l : List (OnlineRun G)) : _root_.Cost.Rep (FastState G) := fun x w => pauses β l x.waits w.fst ∧ formedBy β x.marks w.snd
def state [Bad] (n : ℕ) : _root_.Cost.Rep (State G) := fun s w => (s.runs.length ≤ n ∧ s.stored.length ≤ n) ∧ lates β s.runs (place 0 w) ∧
  tagged β s.tags (place 1 w) ∧ recorded s.stored (place 2 w) ∧ many reported n s.reports (place 3 w) ∧
  many (spent β) n s.sessions (place 4 w) ∧ flags G.corrupt (place 5 w) ∧ sideHeld β s.runs s.fast (place 6 w)

def Numbered (l : List (PrepRun G)) : Prop :=
  ∀ (c : ℕ) (a : PrepRun G), l[c]? = some a → ∀ r ∈ a.transcript.past.getLast?, r.nonces a.party = .inl c
def earlies : _root_.Cost.Rep (List (PrepRun G)) := fun l w => place 0 w = num l.length ∧
  table (maybe (earlyRun β)) (fun c : ℕ => l[c]?) (place 1 w) ∧ table (many cnt l.length) (fun j => numbers (·.party = j) l) (place 2 w)
def makes (l : List (SessionId G × (Party G → OutputShares))) : ℕ := l.countP (·.1.1 matches .keygen _)
def passedAt (l : List (SessionId G × (Party G → OutputShares))) (I : SessionId G) : Option (ℕ × ℕ × (Party G → OutputShares)) :=
  (l.lookup I).map fun v => ((l.map (·.1)).idxOf I, makes (l.take ((l.map (·.1)).idxOf I)), v)
def passes : _root_.Cost.Rep (List (SessionId G × (Party G → OutputShares))) := fun l w => place 0 w = num l.length ∧ place 1 w = num (makes l) ∧
  keyedBy Seated rkey (fun I => maybe (_root_.Cost.both cnt (_root_.Cost.both cnt (atSeats I.1 keep)))) (passedAt l) (place 2 w) ∧
  table (many (_root_.Cost.both cnt rid) l.length) (fun ρ => (Stored.due l ρ).reverse) (place 3 w) ∧
  table (maybe rid) (fun no : ℕ => l[no]?.map (·.1)) (place 4 w)
def drawnBy : _root_.Cost.Rep (List (SessionId G × Table G)) := fun l w => keyedBy Seated rkey (fun I => maybe (streams I.1)) (fun I => l.lookup I) w.fst ∧
  table (many rid l.length) (fun j => (l.filter fun y => j ∈ seats y.1.1).map (·.1)) w.snd
def world [Bad] (n : ℕ) : _root_.Cost.Rep (World G) := fun z w => (Numbered z.runs ∧ z.runs.length ≤ n ∧ z.committed.length ≤ n) ∧
  earlies β z.runs (place 0 w) ∧ tagged β z.tags (place 1 w) ∧ drawnBy z.tables (place 2 w) ∧ passes z.committed (place 3 w) ∧
  flags G.corrupt (place 4 w)
abbrev opener : _root_.Cost.Rep (Party G × Task G × ℕ) := _root_.Cost.both cnt (_root_.Cost.both task (upto 32))
/-- The streams for pads by transcript, and for each party the transcripts on which it signs, the last first. -/
def linkedBy : _root_.Cost.Rep (Stored.Links G) := fun l w =>
  keyedBy Fine dkey (fun d => maybe fun T => streams d.task (lateOf T)) (fun d => l.lookup d) w.fst ∧
  table (many (digest β) l.length) (fun j => (Stored.linked l j).reverse) w.snd
/-- The run and the step behind a message of party j on d. -/
def spokeAt (d : Transcript G) (j : Party G) : _root_.Cost.Rep (ℕ × Outgoing G OutputShares) := fun y w => cnt y.1 w.fst ∧ j ∈ seats d.task ∧
  ∃ k i, going β (shortKind β G) d j i (.send y.2 k) w.snd
def sideCell (d : Transcript G) : _root_.Cost.Rep (Vals × Vals × (Party G → Vals) × (Party G → Option (ℕ × Outgoing G OutputShares))) := fun y w =>
  vals y.1 (place 0 w) ∧ vals y.2.1 (place 1 w) ∧ atSeats d.task vals y.2.2.1 (place 2 w) ∧
  ∀ j, maybe (spokeAt β d j) (y.2.2.2 j) ((place 3 w).get (code j).path)
/-- The noise of attempts from number 32 on does not move. -/
def Quiet (v : OutputShares) : Prop := ∀ τ, 32 ≤ τ → v (.noise τ) = 0
/-- The tables for rounds of four. -/
def aside : _root_.Cost.Rep (Stored.Side G) := fun y w =>
  keyedBy Fine dkey (sideCell β) (fun d => (y.masks d, y.sums d, y.sent d, y.spoke d)) (place 0 w) ∧ table keep y.extra (place 1 w) ∧
  table (_root_.Cost.both (sized 2) (sized 2)) y.used (place 2 w) ∧ ∀ no, Quiet (y.extra no)
/-- The state of the game with falls: both parts, the number of falls in each committee, the openings, the last first, and the streams for pads. -/
def stand (n : ℕ) : _root_.Cost.Rep (Stand G) := fun z w => letI := Bad.of z.fallen
  world β n z.w (place 0 w) ∧ state β n z.s (place 1 w) ∧ table (upto 64) (fun ρ : ℕ => #(G.members ρ ∩ z.fallen)) (place 2 w) ∧
  many opener n z.opened.reverse (place 3 w) ∧ linkedBy β z.links (place 4 w)
def entered : _root_.Cost.Rep (Entry G) := fun e w => (e.party ∈ seats e.transcript.task ∧ e.transcript.past.length ≤ 31 ∧ ∀ τ, 32 ≤ τ → e.revealed τ = none) ∧
  cnt e.party (place 0 w) ∧ digest β e.transcript (place 1 w) ∧ cnt e.runNo (place 2 w) ∧ cnt e.keyNo (place 3 w) ∧
  table (maybe vecP) e.revealed (place 4 w) ∧ keep e.out (place 5 w)

def Kin (s s' : State G) : Prop := s'.runs.map (fun a => (a.party, a.transcript, a.wait, a.result, a.log)) =
    s.runs.map (fun a => (a.party, a.transcript, a.wait, a.result, a.log)) ∧
  s'.fast.waits = s.fast.waits
def logged (n : ℕ) : _root_.Cost.Rep (List (Tag G)) := fun l w => w = spine (l.map Counted.tagged) ∧ l.length ≤ n ∧ ∀ τ ∈ l, (Counted.tagged τ).size ≤ tagBits β
def watched (n : ℕ) : _root_.Cost.Rep (List (Tag G) × List Step × List (Party G × KeyInfo)) := fun y w => logged β n y.1 (place 0 w) ∧
  cnt y.2.1.length (place 1 w) ∧ (∀ i : ℕ, ∀ s ∈ y.2.1[i]?, step s ((place 2 w).get (code i).path)) ∧
  place 3 w = code y.2.2 ∧ (place 3 w).size ≤ n * 2 ^ 17 + 1
/-- The reply to a move in the state z. -/
def heard (n : ℕ) (z : GameState G) : (x : Move G) → _root_.Cost.Rep x.Reply
  | .start .. => said | .reply .. => said | .abort c => fun y => said (masked (.abort c) z y) | .look => _root_.Cost.both (logged β n) cnt
  | .online (.ora _) => never | .online (.next ..) => said | .online (.sign ..) => said | .online .look => watched β n
  | .online (.fastSign ..) => said | .online (.fastNext ..) => said | .online (.peek ..) => step
/-- The logs of tags, the streams for pads and the padded messages are few, and no transcript has two tables of streams. -/
def Few (n : ℕ) (z : Stand G) : Prop := z.w.tags.length ≤ n ∧ z.s.tags.length ≤ n ∧ z.links.length ≤ n ∧ z.s.fast.marks.length ≤ n ∧
  (z.links.map (·.1)).Nodup
/-- The hooks, and for each session the draw of streams, the dithers, the first commit and the change of an entry. -/
structure Aids (G : Setup) (Q : Type) (R : Q → Type) where
  (η : Hooks G (Prog Q R)) (tab : SessionId G → Prog Q R (Table G)) (dit : SessionId G → Party G → Prog Q R (ℕ → Pair))
  (first : SessionId G → World G → PrepRun G → PrepResult G → Prog Q R (Party G → OutputShares)) (add : SessionId G → Entry G → Prog Q R (Entry G))
def Aids.mode [Bad] (Y : Aids G Q R) (I : SessionId G) : Mode G (StateT (State G) (Prog Q R)) where
  table _ s := (·, s) <$> Y.tab I
  dither _ a s := (·, s) <$> Y.dit I a.party
  takes t j s := pure ((s.share t j).isSome, s)
  firstCommit w a κ s := (·, s) <$> Y.first I w a κ
  enter e s := do State.enter Y.η (← Y.add I e) s
  online := State.answer Y.η
/-- The codes and the counts of the aids: oracle calls, wide masks, the step before a message, streams, dithers, first commit, entry. -/
structure Codes where (H W B T D F A : Code)
def Codes.size (C : Codes) : ℕ := C.H.size + C.W.size + C.B.size + C.T.size + C.D.size + C.F.size + C.A.size
structure Counts where (f W B T D F A : ℕ)
structure Hooked [Bad] (E : Library) (δ : ℝ≥0∞) (J : Port Q R) (Y : Aids G Q R) (C : Codes) (N : Counts) : Prop where
  lift : ∀ {α : Type} (p : X α) v r c n, _root_.Cost.Ex E δ (oraPort β N.f) v p r c n → _root_.Cost.Ex E δ J v (Y.η.lift p) r (viaCode c .id C.H) (n + 7)
  wide : ∀ (h : Bool) w, _root_.Cost.Ex E δ J w (Y.η.wideMask h) vals C.W N.W
  before : ∀ n < 2 ^ 299, ∀ a x s wa wx ws, lateRun β a wa → step x wx → state β n s ws →
    _root_.Cost.Ex E δ J (tuple [wa, wx, ws]) (Y.η.before a x s) (fun s' w => state β n s' w ∧ Kin s s') C.B N.B
  tab : ∀ I wI, rid I wI → _root_.Cost.Ex E δ J wI (Y.tab I) (streams I.1) C.T N.T
  dit : ∀ I j wI, rid I wI → j ∈ seats I.1 → _root_.Cost.Ex E δ J (pair wI (code j)) (Y.dit I j) diths C.D N.D
  first : ∀ n < 2 ^ 299, ∀ I z a κ wz wa wκ wI, world β n z wz → earlyRun β a wa → passedBy β a κ wκ → rid I wI → a.transcript.sid = some I →
    _root_.Cost.Ex E δ J (tuple [wz, wa, wκ, wI]) (Y.first I z a κ) (atSeats a.transcript.task keep) C.F N.F
  add : ∀ I e wI we wF, rid I wI → entered β e we → flags G.corrupt wF → e.party ∈ seats I.1 →
    _root_.Cost.Ex E δ J (tuple [wI, we, wF]) (Y.add I e) (entered β) C.A N.A
theorem lift_via {E δ} {J : Port Q R} {g : (z : Ora) → Prog Q R z.Ans} {H : Code} {f : ℕ} (h : ∀ t, Vias E δ (oraPort β f) J t g H)
    {α : Type} (p : X α) (v r c n) (e : _root_.Cost.Ex E δ (oraPort β f) v p r c n) : _root_.Cost.Ex E δ J v (p.via g) r (viaCode c .id H) (n + 7) :=
  Ex.via (H := ⟨v, 1, rfl, le_rfl, h v⟩) (h := e)
end MoulinHelped.Adaptive.Code
