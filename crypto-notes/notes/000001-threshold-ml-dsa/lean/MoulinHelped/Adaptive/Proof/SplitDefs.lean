import MoulinHelped.Adaptive.Proof.WrapWent
import MoulinHelped.Adaptive.Proof.BriefFactor
import MoulinHelped.Adaptive.Proof.BriefBuffer
import MoulinHelped.Adaptive.Proof.CheckDefs
/-! # A false share passes the tag test: the events

The events read the logs and the points of the runs. A test misses at step 2 if the coin is a root of the errors or hides rows that do
not fit. It misses at step 4 of a resharing if the tag key was opened falsely and the gap is 0, with the key or with 0 in its place. It
misses at step 5 if the errors are not 0 and the gap or its random multiple is 0. -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Tags (Fit Root Hidden dealt errors Dirty4 Dirty8)
open scoped ENNReal
variable {G : Setup} (g : Oracles)

abbrev Rec := OutputShares → Vals
/-- A run with its reply. -/
abbrev Shot (G : Setup) := ℕ × Broadcast G × Private G
/-- The run has sent step k of the tag test, for the record x and the sums sm. -/
def Sent (b : OnlineRun G) (k of : ℕ) (x : Rec) (sm : Vals) : Prop := ∃ y ∈ b.log, y.1.step = .tag k of x sm
def Testing (a : OnlineRun G) : Prop := ¬ a.transcript.task matches .batch ..
/-- The outputs that the test reads. -/
def strip (o : OutputShares) : OutputShares := fun y => if y ∈ [Output.key, .tieMask, .macKeys, .tagTest, .keyMask] then o y else 0
def points (s : State G) (no : ℕ) (j : Party G) : OutputShares := strip (s.sharesOf no j)
def Has (s : State G) (no : ℕ) (j : Party G) : Prop := ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = no
def crowd (t : Task G) (E : Party G → OutputShares) : Crowd G := ⟨0, 0, ⟨t, []⟩, fun _ => none, E⟩
/-- The record v with true tags. -/
def whole (v : Vals) : Vals := withTags v (shareBlock v 0) (tagKey v)
/-- The key in the record v, with its values mod q read from those mod P. -/
def keyOf (v : Vals) : Vals := cut (2944, 1280) fun k => ((v k).1, ((v k).1.valMinAbs : Fq))
/-- The step that all testers have sent when a miss at step k shows. -/
def need (k : ℕ) : ℕ := if k = 2 then 2 else k - 1
/-- Two gaps differ, and one of them is 0. -/
def Either (x y : Tags.Elt) : Prop := x.1 ≠ y.1 ∧ (x.1 = 0 ∨ y.1 = 0) ∨ x.2 ≠ y.2 ∧ (x.2 = 0 ∨ y.2 = 0)
/-- Runs go on, and points stay. -/
structure Grows (s s' : State G) : Prop where
  runs : ∀ a ∈ s.runs, ∃ a' ∈ s'.runs, a'.party = a.party ∧ a'.own.1 = a.own.1 ∧ a'.transcript.task = a.transcript.task ∧ a.log ⊆ a'.log
  points : ∀ no j, Has s no j → points s' no j = points s no j
/-- The step that follows on the reply if all tests pass. -/
def would (a : OnlineRun G) (r : Broadcast G) (p : Private G) : Option Step := a.wait.bind fun k => a.log.head?.bind fun y =>
  match (k r (if y.1.spread then p.received false else r.list)).head g with | .send f _ => some f.step | _ => none
/-- The move m would bring step k of a test in the session I, at a run that has not sent it. -/
def Tries (s : State G) (k : ℕ) (I : SessionId G) (m : Shot G) : Prop := ∃ a ∈ s.runs[m.1]?, Testing a ∧ a.transcript.sid = some I ∧
  (∀ of x sm, ¬ Sent a k of x sm) ∧ ∃ of x sm, would g a m.2.1 m.2.2 = some (.tag k of x sm)

section
variable [Bad]
def All (s : State G) (no : ℕ) (t : Task G) (k of : ℕ) (x : Rec) (sm : Vals) : Prop :=
  ∀ j ∈ t.testers \ G.corrupt, ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = no ∧ b.transcript.task = t ∧ Sent b k of x sm
/-- v is the record that the generation of key number of has tested. -/
def Born (s : State G) (of : ℕ) (v : Vals) : Prop := ∃ no ρ x sm, (G.members ρ).Nonempty ∧ All s no (.keygen ρ) 4 of x sm ∧
  v = x (crowd (.keygen ρ) (points s no)).totT
/-- The errors of the record and of the first product, against the record v. -/
def flaw (t : Task G) (E : Party G → OutputShares) (x : Rec) (sm v : Vals) : Vals := let tot := (crowd t E).totT
  errors (x tot) (whole v) (element sm 0 - element (triples tot) 0)
def Misses (k : ℕ) (t : Task G) (E : Party G → OutputShares) (x : Rec) (sm v : Vals) : Prop :=
  let C := crowd t E; let e := flaw t E x sm v
  if k = 2 then Fit C ∧ Root e C.r ∨ t.receivers ≠ ∅ ∧ Hidden G.point (t.testers \ G.corrupt) (t.degree true) (dealt C) C.r else
  let X := wide (skip (5912, 2608) e) + tagGap C.r (x C.totT)
  if k = 4 then t.receivers ≠ ∅ ∧ Either X (X - (tagKey (x C.totT) - tagKey v) * combineBy C.r (shareBlock (keyOf v))) else
  let z := element (C.totT .tagTest) 3 * X + (element sm 1 - element (triples C.totT) 1)
  Dirty4 e ∧ (X.1 = 0 ∨ z.1 = 0) ∨ Dirty8 e ∧ (X.2 = 0 ∨ z.2 = 0)
end
def BornAt (D : Finset (Party G)) (s : State G) (of : ℕ) (v : Vals) : Prop := @Born G (Bad.of D) s of v
section
variable [Bad]
/-- The test misses against some record of the key. -/
def Some (s : State G) (k : ℕ) (t : Task G) (E : Party G → OutputShares) (of : ℕ) (x : Rec) (sm : Vals) : Prop :=
  if t.receivers = ∅ then Misses k t E x sm (x (crowd t E).totT)
  else ∃ D, G.corrupt ⊆ D ∧ G.Bears D ∧ ∃ v, BornAt D s of v ∧ Misses k t E x sm v
/-- The test misses against each record of the key. -/
def Each (s : State G) (k : ℕ) (t : Task G) (E : Party G → OutputShares) (of : ℕ) (x : Rec) (sm : Vals) : Prop :=
  if t.receivers = ∅ then Misses k t E x sm (x (crowd t E).totT)
  else ∃ D, G.corrupt ⊆ D ∧ G.Bears D ∧ ∀ v, BornAt D s of v → Misses k t E x sm v
/-- A miss shows in the state. -/
def Broken (s : State G) : Prop := ∃ a ∈ s.runs, a.party ∈ a.transcript.task.testers \ G.corrupt ∧ Testing a ∧ ∃ k ∈ [2, 4, 5], ∃ of x sm, Sent a k of x sm ∧
  All s a.own.1 a.transcript.task (need k) of x sm ∧ Some s k a.transcript.task (points s a.own.1) of x sm
/-- The run and the step that it sends on the reply. -/
def coming (s : State G) (m : Shot G) : Option (OnlineRun G × Step) := s.runs[m.1]?.bind fun a =>
  match a.take s.tags (fun _ => False) m.2.1 m.2.2 with
  | some (.inr P) => (match P.head g with | .send f _ => some (a, f.step) | _ => none)
  | _ => none
/-- No honest tester has sent step k in session number no. -/
def Unsent (s : State G) (no : ℕ) (t : Task G) (k : ℕ) : Prop :=
  ∀ b ∈ s.runs, b.party ∈ t.testers \ G.corrupt → b.own.1 = no → ∀ of x sm, ¬ Sent b k of x sm
/-- The move m brings the first message of step k in the session I, and the test misses. -/
def Strikes (s : State G) (k : ℕ) (I : SessionId G) (m : Shot G) : Prop := ∃ a of x sm, coming g s m = some (a, .tag k of x sm) ∧
  a.party ∈ a.transcript.task.testers \ G.corrupt ∧ Testing a ∧ a.transcript.sid = some I ∧ Unsent s a.own.1 a.transcript.task k ∧
  (∀ j ∈ a.transcript.task.testers \ G.corrupt, Has s a.own.1 j) ∧ Each s k a.transcript.task (points s a.own.1) of x sm
/-- What the static proof gives of a state. -/
structure Nice (s : State G) : Prop where
  same : ∀ a ∈ s.runs, ∀ b ∈ s.runs, a.party ∉ G.corrupt → b.party ∈ a.transcript.task.testers \ G.corrupt → Testing a → b.own.1 = a.own.1 →
    ∀ k ∈ [2, 4, 5], ∀ of x sm of' x' sm', All s a.own.1 a.transcript.task (need k) of x sm → Sent b k of' x' sm' → (of', x', sm') = (of, x, sm)
  came : ∀ a ∈ s.runs, a.party ∉ G.corrupt → Testing a → a.transcript.task.receivers = ∅ → ∀ k of x sm, Sent a k of x sm →
    ∀ j ∈ a.transcript.task.testers \ G.corrupt, Has s a.own.1 j
  born : ∀ D, G.corrupt ⊆ D → G.Bears D → ∀ of v v', BornAt D s of v → BornAt D s of v' → v = v'
end
def BrokenAt (D : Finset (Party G)) (s : State G) : Prop := @Broken G (Bad.of D) s
def NiceAt (D : Finset (Party G)) (s : State G) : Prop := @Nice G (Bad.of D) s
def StrikesAt (D : Finset (Party G)) (s : State G) (k : ℕ) (I : SessionId G) (m : Shot G) : Prop := @Strikes G g (Bad.of D) s k I m
/-- Shares disagree, or a blinding value was guessed. -/
def Spoilt [Bad] (s : State G) : Prop := s.Torn ∨ s.Guessed
def SpoiltAt (D : Finset (Party G)) (s : State G) : Prop := @Spoilt G (Bad.of D) (s.outside D)

/-! ## The game with falls -/
variable (z : Stand G)
/-- The masks that party j got in the deal of session number no. -/
def masks (no : ℕ) (j : Party G) : Vals := letI := Bad.of z.fallen; z.w.committed[no]?.elim 0 fun y =>
  (z.w.runs.find? fun b => b.party = j ∧ b.transcript.sid = some y.1).elim 0 fun b => y.1.1.plan.points y.1.1 j (z.w.own b) true
/-- The points that j holds, or will hold when it passes the commit point of a resharing. -/
def soon (no : ℕ) (j : Party G) : OutputShares := if Has z.s no j then points z.s no j else
  Pi.single .keyMask (cut (5912, 2608) (masks z no j)) + Pi.single .tagTest (skip (5912, 2608) (masks z no j))
def Owed (no : ℕ) (t : Task G) (j : Party G) : Prop := Has z.s no j ∨ t.receivers ≠ ∅ ∧
  ∃ y ∈ z.w.committed[no]?, ∃ b ∈ z.w.runs, b.party = j ∧ b.transcript.sid = some y.1 ∧ b.wait.isSome
def CapsAt (D : Finset (Party G)) : Prop := letI := Bad.of D
  (∀ t : Task G, z.w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) ≤ t.cap.2) ∧
  ((z.opened.filter fun y => y.2.1.IsSpender y.1).map (·.2.2)).sum ≤ G.maxAttempts
/-- The set D may still become the set of fallen parties. -/
def Open (D : Finset (Party G)) : Prop := z.fallen ⊆ D ∧ G.Bears D ∧ ∀ D' ⊆ D, CapsAt z D'
/-- Step k has gone out at a party outside D, and the test misses on the points of the parties outside D. -/
def Latent (D : Finset (Party G)) (k : ℕ) : Prop := letI := Bad.of D
  ∃ a ∈ z.s.runs, a.party ∈ a.transcript.task.testers \ D ∧ Testing a ∧ ∃ of x sm, Sent a k of x sm ∧
    (∀ b ∈ z.s.runs, b.party ∈ a.transcript.task.testers \ D → b.own.1 = a.own.1 → ∀ of' x' sm', Sent b k of' x' sm' → (of', x', sm') = (of, x, sm)) ∧
    (∀ j ∈ a.transcript.task.testers \ D, Owed z a.own.1 a.transcript.task j) ∧ Each z.s k a.transcript.task (soon z a.own.1) of x sm
/-- The move m sends the first such step, in the session I. -/
def Fires (D : Finset (Party G)) (k : ℕ) (I : SessionId G) (m : Shot G) : Prop :=
  ∃ a of x sm, @coming G g (Bad.of z.fallen) z.s m = some (a, .tag k of x sm) ∧ a.party ∈ a.transcript.task.testers \ D ∧ Testing a ∧
    a.transcript.sid = some I ∧ letI := Bad.of D; Unsent z.s a.own.1 a.transcript.task k ∧
    (∀ j ∈ a.transcript.task.testers \ D, Owed z a.own.1 a.transcript.task j) ∧ Each z.s k a.transcript.task (soon z a.own.1) of x sm
def shotOf : Act G → Option (Shot G) | .move (.online (.next c r p)) => some (c, r, p) | _ => none
/-- The parties of l fall. -/
def fell (l : List (Party G)) : Prog (Act G) Act.Reply Unit := l.foldr (fun j k => .ask (.fall j) fun _ => k) (.ret ())
/-- The parties of l get an empty reply at their runs in the session I. -/
def pass (I : SessionId G) (l : List (Party G)) : Prog (Act G) Act.Reply Unit := l.foldr (fun j k => match I.2.1 j with
  | some (.inl c) => .ask (.move (.reply c {} ⟨fun _ => none, 0, ∅⟩)) fun _ => k | _ => k) (.ret ())
abbrev Flagged (G : Setup) := (Stand G × Unit) × Bool
abbrev flags : Falling G (Flagged G) := flagged (realHost g)
end MoulinHelped.Adaptive.Rift
