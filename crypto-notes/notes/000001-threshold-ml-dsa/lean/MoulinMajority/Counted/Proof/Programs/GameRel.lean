import Cost.Proof.EachServe
import Moulin.Counted.ShapeSetLedger
import MoulinMajority.Counted.Proof.Programs.AlgVals
import MoulinMajority.Counted.Proof.Programs.LateStub
import MoulinMajority.Counted.Proof.Programs.Plan
import MoulinMajority.Counted.Proof.Programs.SeatHands
import MoulinMajority.Counted.Proof.Programs.SeatKey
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
variable {G : Setup} {α γ H O Q A : Type} {R : Q → Type} (β : ℕ)

def asKey (key : α → Val) (b : ℕ) : _root_.Cost.Rep α := fun x u => u = key x ∧ u.size ≤ b
def keyedBy (P : α → Prop) (key : α → Val) (r : α → _root_.Cost.Rep γ) : _root_.Cost.Rep (α → γ) := fun f w => ∀ x, P x → r x (f x) (w.get (key x).path)
def KeyFn (G : Setup) (f : Broadcast G → Val) (c : Code) : Prop :=
  (∀ β β' r r' w w', common β r w → common β' r' w' → f r = f r' → r = r') ∧
  ∀ E β r w, common β r w → Ev E w r (asKey f (236 * 2 ^ 30 + 2 * β)) c (2 ^ 41)
theorem ckey_exists (G : Setup) : ∃ f, Made (2 ^ 14) fun c => Fair G → KeyFn G f c := commonKey_exists G
def ckey : Broadcast G → Val := (ckey_exists G).choose
theorem ckey_made (G : Setup) : Made (2 ^ 14) fun c => Fair G → KeyFn G ckey c := (ckey_exists G).choose_spec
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
def tagged : _root_.Cost.Rep (List (Tag G)) := fun l => keyedBy Fine dkey tagsAt (tagParts l)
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
def flown (t : Task G) : _root_.Cost.Rep (Outgoing G O × Message G) := fun x w => ∃ o, sent t o x.1 w ∧ x.2 = x.1.body o
def waiting (a : Run G H O Q R γ) : Option (PartySteps G O Q R γ) := a.wait.bind fun k => a.log.head?.map fun y => .send y.1 k
def running (rH : Task G → _root_.Cost.Rep H) (rK : Transcript G → _root_.Cost.Rep (Option γ)) : _root_.Cost.Rep (Run G H O Q R γ) := fun a w =>
  (a.party ∈ seats a.transcript.task ∧ (a.wait.isSome → a.log ≠ [] ∧ K.idle a.result)) ∧ cnt a.party (place 0 w) ∧ digest β a.transcript (place 1 w) ∧
  rH a.transcript.task a.own (place 2 w) ∧ maybe (flown a.transcript.task) a.log.head? (place 3 w) ∧
  maybe (going β K a.transcript a.party 3) (waiting a) (place 4 w) ∧ rK a.transcript a.result (place 5 w)
def earlyKind (G : Setup) : Kind G (PartyState G) Empty (fun _ => Unit) (PrepResult G) Empty :=
  ⟨fun x _ => x.elim, never, fun t j p _ => p = t.plan.party t j, fun _ => True, fun lim _ => lim ≤ 32, fun _ => True⟩
def lateKind (G : Setup) : Kind G OutputShares Ask Ask.Ans (Option ReadyBatch) Answer :=
  ⟨Answer.get, answer, fun t j p w => ∃ s : Start, p = s.flow t j ∧ start β t s w,
    fun | .report key => (G.members key.committee).Nonempty | _ => True, fun lim b => b.isSome → lim ≤ 35, fun b => b.join = none⟩
def holding (t : Task G) : _root_.Cost.Rep (Private G × (ℕ → Pair)) := fun x =>
  _root_.Cost.both (atSeats t (maybe arcs)) (_root_.Cost.both (handedAt t) diths) (x.1.named, x.1.received, x.2)
def ready (d : Transcript G) : _root_.Cost.Rep (Option (Option ReadyBatch)) := fun b w => maybe (maybe pool) b w ∧ (b.join.isSome → d.past.length ≤ 35)
abbrev earlyRun : _root_.Cost.Rep (PrepRun G) := running β (earlyKind G) holding fun _ => any
abbrev lateRun : _root_.Cost.Rep (OnlineRun G) := running β (lateKind β G) (fun _ => _root_.Cost.both (cnt (α := ℕ)) keep) ready
def passedBy (a : PrepRun G) : _root_.Cost.Rep (PrepResult G) := fun κ => going β (earlyKind G) a.transcript a.party 0 (.done κ)

def less (adds : ℕ → ℕ → OutputShares) (a : OnlineRun G) : OnlineRun G := { a with own := (a.own.1, a.own.2 - adds a.own.1 (G.point a.party)) }
def lastStep (a : OnlineRun G) : Step := a.log.head?.elim .other (·.1.step)
def placeOf (a : OnlineRun G) : Party G × ℕ := (a.party, a.own.1)
def lates : _root_.Cost.Rep (List (OnlineRun G)) := fun l w => ∃ adds, place 0 w = num l.length ∧
  table (maybe (lateRun β)) (fun c : ℕ => l[c]?.map (less adds)) (place 1 w) ∧ table (maybe cnt) (firstAt' placeOf l) (place 2 w) ∧
  table (table keep) adds (place 3 w) ∧ table step (fun c : ℕ => l[c]?.elim .other lastStep) (place 4 w)
abbrev stored : _root_.Cost.Rep (Party G × KeyInfo × Vals) := _root_.Cost.both cnt (_root_.Cost.both record vals)
def shareAt (l : List (Party G × KeyInfo × Vals)) (x : Party G × KeyInfo) : Option Vals := (l.find? fun y => y.1 = x.1 ∧ y.2.1 = x.2).map (·.2.2)
def recorded : _root_.Cost.Rep (List (Party G × KeyInfo × Vals)) := fun l w => place 0 w = num l.length ∧
  table (maybe stored) (fun i : ℕ => l.reverse[i]?) (place 1 w) ∧ table (maybe vals) (shareAt l) (place 2 w)
def reported : _root_.Cost.Rep (Party G × KeyInfo) := fun x w => _root_.Cost.both cnt record x w ∧ (G.members x.2.committee).Nonempty
abbrev spent : _root_.Cost.Rep (ℕ × Transcript G × Bytes × Bytes) := _root_.Cost.both cnt (_root_.Cost.both (digest β) (_root_.Cost.both (sized β) (sized 520)))
def state (n : ℕ) : _root_.Cost.Rep (State G) := fun s w => (s.runs.length ≤ n ∧ s.stored.length ≤ n) ∧ lates β s.runs (place 0 w) ∧
  tagged s.tags (place 1 w) ∧ recorded s.stored (place 2 w) ∧ many reported n s.reports (place 3 w) ∧
  many (spent β) n s.sessions (place 4 w) ∧ upto (2 ^ 256) s.attemptsSpent (place 5 w)

def Numbered (ideal : Bool) (l : List (PrepRun G)) : Prop :=
  ideal → ∀ (c : ℕ) (a : PrepRun G), l[c]? = some a → ∀ r ∈ a.transcript.past.getLast?, r.nonces a.party = .inl c
def led (l : List (PrepRun G)) (k : ℕ) : ℕ := l.countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = k
def earlies : _root_.Cost.Rep (List (PrepRun G)) := fun l w => place 0 w = num l.length ∧
  table (maybe (earlyRun β)) (fun c : ℕ => l[c]?) (place 1 w) ∧ table cnt (led l) (place 2 w)
def makes (l : List (SessionId G × (Party G → OutputShares))) : ℕ := l.countP (·.1.1 matches .keygen _)
def passedAt (l : List (SessionId G × (Party G → OutputShares))) (I : SessionId G) : Option (ℕ × ℕ × (Party G → OutputShares)) :=
  (l.lookup I).map fun v => ((l.map (·.1)).idxOf I, makes (l.take ((l.map (·.1)).idxOf I)), v)
def passes : _root_.Cost.Rep (List (SessionId G × (Party G → OutputShares))) := fun l w => place 0 w = num l.length ∧ place 1 w = num (makes l) ∧
  keyedBy Seated rkey (fun I => maybe (_root_.Cost.both cnt (_root_.Cost.both cnt (atSeats I.1 keep)))) (passedAt l) (place 2 w)
def drawnBy : _root_.Cost.Rep (List (SessionId G × Table G)) := fun l => keyedBy Seated rkey (fun I => maybe (streams I.1)) fun I => l.lookup I
def world (ideal : Bool) (n : ℕ) : _root_.Cost.Rep (World G) := fun z w => (Numbered ideal z.runs ∧ z.runs.length ≤ n ∧ z.committed.length ≤ n) ∧
  earlies β z.runs (place 0 w) ∧ tagged z.tags (place 1 w) ∧ drawnBy z.tables (place 2 w) ∧ passes z.committed (place 3 w)
abbrev wholly (ideal : Bool) (n : ℕ) : _root_.Cost.Rep (GameState G) := _root_.Cost.both (world β ideal n) (state β n)

def Kin (s s' : State G) : Prop := s'.runs.map (fun a => (a.party, a.transcript, a.wait, a.result)) = s.runs.map fun a => (a.party, a.transcript, a.wait, a.result)
structure Hooked (E : Library) (δ : ℝ≥0∞) (J : Port Q R) (ideal : Bool) (η : Hooks G (Prog Q R))
    (first : World G → PrepRun G → PrepResult G → Prog Q R (Party G → OutputShares)) (u : Val) (H W B F : Code) (f nW nB : ℕ) (nF : Task G → ℕ) : Prop where
  lift : ∀ {α : Type} (p : X α) v r c n, _root_.Cost.Ex E δ (oraPort β f) v p r c n → _root_.Cost.Ex E δ J v (η.lift p) r (viaCode c .id H) (n + 7)
  wide : ∀ h : Bool, _root_.Cost.Ex E δ J (pair u (code h)) (η.wideMask h) vals W nW
  before : ∀ n < 2 ^ 299, ∀ a x s wa wx ws, lateRun β a wa → step x wx → state β n s ws →
    _root_.Cost.Ex E δ J (tuple [wa, wx, ws]) (η.before a x s) (fun s' w => state β n s' w ∧ Kin s s') B nB
  first : ∀ n < 2 ^ 299, ∀ z a κ wz wa wκ, world β ideal n z wz → earlyRun β a wa → passedBy β a κ wκ →
    _root_.Cost.Ex E δ J (tuple [wz, wa, wκ]) (first z a κ) (atSeats a.transcript.task keep) F (nF a.transcript.task)
theorem lift_via {E δ} {J : Port Q R} {g : (z : Ora) → Prog Q R z.Ans} {H : Code} {f : ℕ} (h : ∀ t, Vias E δ (oraPort β f) J t g H)
    {α : Type} (p : X α) (v r c n) (e : _root_.Cost.Ex E δ (oraPort β f) v p r c n) : _root_.Cost.Ex E δ J v (p.via g) r (viaCode c .id H) (n + 7) :=
  Ex.via (H := ⟨v, 1, rfl, le_rfl, h v⟩) (h := e)
end MoulinMajority.Counted.Programs
