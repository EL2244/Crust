import MoulinHelped.Adaptive.Witness.Copy
/-! # The translation of programs, steps and states -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Common Moulin.Proof
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {C : Finset (Party G)} {S α α' β β' H H' O O' Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

def upShares (o : MoulinHelped.OutputShares) : OutputShares := fun x => o x.down
def downShares (o : OutputShares) : MoulinHelped.OutputShares := fun x => o x.up
def _root_.MoulinHelped.Relation.up (c : MoulinHelped.Relation S) : Relation S := ⟨c.pairs, c.v, c.mask⟩
def _root_.MoulinHelped.Program.up (f : β → β') : MoulinHelped.Program S β → Program S β'
  | .done b => .done (f b)
  | .fail => .fail
  | .step c k => .step (c.map (·.up)) fun r => (k r).up f
def _root_.MoulinHelped.Outputs.up (x : MoulinHelped.Outputs S) : Outputs S := ⟨x.revealed, fun y => x.shared y.down⟩
def _root_.MoulinHelped.Plan.up (P : MoulinHelped.Plan) : Plan :=
  ⟨P.signs, P.masks, P.kept, P.keptModQ, P.products, P.firstKeptMask, fun e l => (P.program e l).up (·.up)⟩
def _root_.MoulinHelped.PartyState.up (o : MoulinHelped.PartyState (G.static C)) : PartyState G := ⟨fun j => upPair (o.streams j), o.received, o.dither⟩
def PartyState.down (C : Finset (Party G)) (o : PartyState G) : MoulinHelped.PartyState (G.static C) := ⟨fun j => downPair (o.streams j), o.received, o.dither⟩
def _root_.MoulinHelped.Outgoing.up (d : O' → O) (m : MoulinHelped.Outgoing (G.static C) O) : Outgoing G O' :=
  ⟨fun o => (m.body (d o)).up, m.echo, m.lists, m.spread, m.step.up, m.holds, m.shown⟩
/-- d reads what the party holds, q and r translate services and their answers, and f translates the result. -/
def _root_.MoulinHelped.PartySteps.up (d : O' → O) (q : Q → Q') (r : ∀ x, R' (q x) → R x) (f : β → β') :
    MoulinHelped.PartySteps (G.static C) O Q R β → PartySteps G O' Q' R' β'
  | .done b => .done (f b)
  | .fail => .fail
  | .send m k => .send (m.up d) fun y l => (k (y.down C) l).up d q r f
  | .ask x k => .ask (q x) fun y => (k (r x y)).up d q r f
def _root_.MoulinHelped.PrepResult.up (κ : MoulinHelped.PrepResult (G.static C)) : PrepResult G :=
  ⟨κ.revealed, fun i o => upShares (κ.out i (o.down C))⟩
/-- Steps before the commit point. -/
abbrev upPre (f : β → β') (p : MoulinHelped.PreCommit (G.static C) β) : PreCommit G β' := p.up (PartyState.down C) id (fun _ => id) f
def _root_.MoulinHelped.Ask.up : MoulinHelped.Ask → Ask
  | .matrix rho => .matrix rho | .weights sid ω => .weights sid ω | .spend key A m => .spend key.up A m
  | .offsets r A mu wt => .offsets r A mu wt | .store key share => .store key.up fun o => share (downShares o) | .report key => .report key.up
def downAns : (x : MoulinHelped.Ask) → x.up.Ans → x.Ans
  | .matrix _, y | .weights .., y | .spend .., y | .offsets .., y | .store .., y | .report _, y => y
/-- Steps after the commit point. -/
abbrev upPost (f : β → β') (p : MoulinHelped.PostCommit (G.static C) β) : PostCommit G β' := p.up downShares MoulinHelped.Ask.up downAns f
def _root_.MoulinHelped.ReadyBatch.up (p : MoulinHelped.ReadyBatch) : ReadyBatch := ⟨p.key.up, p.A, p.maskedKey, p.image⟩
def _root_.MoulinHelped.Run.up (h : H → H') (d : O' → O) (q : Q → Q') (r : ∀ x, R' (q x) → R x) (f : β → β')
    (a : MoulinHelped.Run (G.static C) H O Q R β) : Run G H' O' Q' R' β' :=
  ⟨a.party, a.transcript.up, h a.own, a.log.map fun y => (y.1.up d, y.2.up), a.wait.map fun k y l => (k (y.down C) l).up d q r f, a.result.map f⟩
def upOnline (a : MoulinHelped.OnlineRun (G.static C)) : OnlineRun G :=
  a.up (fun o => (o.1, upShares o.2)) downShares MoulinHelped.Ask.up downAns (Option.map (·.up))
def upPrep (a : MoulinHelped.PrepRun (G.static C)) : PrepRun G :=
  a.up (fun o => (o.1.up, o.2)) (PartyState.down C) id (fun _ => id) (·.up)
def _root_.MoulinHelped.FastState.up (x : MoulinHelped.FastState (G.static C)) : FastState G where
  waits := x.waits.map fun y => (y.1, fun r l => upPost id (y.2 (r.down C) l))
  pads := x.pads.map fun y => (y.1.up, y.2)
  marks := x.marks.map fun y => ((y.1.1, y.1.2.up), y.2)
  notes := x.notes.map fun y => (y.1.up, y.2)
  drawn := x.drawn
  extra n := upShares (x.extra n)
def _root_.MoulinHelped.State.up (s : MoulinHelped.State (G.static C)) : State G where
  runs := s.runs.map upOnline
  tags := s.tags.map upTag
  stored := s.stored.map fun y => (y.1, y.2.1.up, y.2.2)
  reports := s.reports.map fun y => (y.1, y.2.up)
  sessions := s.sessions.map fun y => (y.1, y.2.1.up, y.2.2)
  attemptsSpent := s.attemptsSpent
  fast := s.fast.up
def upSid (I : MoulinHelped.SessionId (G.static C)) : SessionId G := (I.1.up, I.2)
def upTable (T : MoulinHelped.Table (G.static C)) : Table G := fun i j u => T i j u.down
def downTable (C : Finset (Party G)) (T : Table G) : MoulinHelped.Table (G.static C) := fun i j u => T i j u.up
def _root_.MoulinHelped.World.up (w : MoulinHelped.World (G.static C)) : World G where
  runs := w.runs.map upPrep
  tags := w.tags.map upTag
  tables := w.tables.map fun y => (upSid y.1, upTable y.2)
  committed := w.committed.map fun y => (upSid y.1, fun j => upShares (y.2 j))
def _root_.MoulinHelped.Entry.up (e : MoulinHelped.Entry (G.static C)) : Entry G := ⟨e.party, e.transcript.up, e.runNo, e.keyNo, e.revealed, upShares e.out⟩
/-- Both states. -/
def upGame (z : MoulinHelped.GameState (G.static C)) : GameState G := (z.1.up, z.2.up)

/-! ## Each map has an inverse -/
@[simp] theorem key_down_up (k : MoulinHelped.KeyInfo) : k.up.down = k := rfl
@[simp] theorem key_up_down (k : KeyInfo) : k.down.up = k := rfl
@[simp] theorem task_down_up (t : MoulinHelped.Task (G.static C)) : t.up.down C = t := by cases t <;> rfl
@[simp] theorem task_up_down (t : Task G) : (t.down C).up = t := by cases t <;> rfl
@[simp] theorem use_down_up (u : MoulinHelped.Use) : u.up.down = u := by cases u <;> rfl
@[simp] theorem use_up_down (u : Use) : u.down.up = u := by cases u <;> rfl
@[simp] theorem pair_down_up (p) : downPair (upPair p) = p := by simp [downPair, upPair]
@[simp] theorem pair_up_down (p) : upPair (downPair p) = p := by simp [downPair, upPair]
@[simp] theorem output_down_up (u : MoulinHelped.Output) : u.up.down = u := by cases u <;> rfl
@[simp] theorem output_up_down (u : Output) : u.down.up = u := by cases u <;> rfl
@[simp] theorem shares_down_up (o) : downShares (upShares o) = o := by funext x; simp [downShares, upShares]
@[simp] theorem shares_up_down (o) : upShares (downShares o) = o := by funext x; simp [downShares, upShares]
@[simp] theorem message_down_up (b : MoulinHelped.Message (G.static C)) : b.up.down C = b := rfl
@[simp] theorem broadcast_down_up (r : MoulinHelped.Broadcast (G.static C)) : r.up.down C = r := rfl
@[simp] theorem broadcast_up_down (r : Broadcast G) : (r.down C).up = r := rfl
@[simp] theorem step_down_up (u : MoulinHelped.Step) : u.up.down = u := by cases u <;> simp [MoulinHelped.Step.up, Step.down]
@[simp] theorem step_up_down (u : Step) : u.down.up = u := by cases u <;> simp [MoulinHelped.Step.up, Step.down]
@[simp] theorem transcript_down_up (d : MoulinHelped.Transcript (G.static C)) : d.up.down C = d := by
  cases d; simp [Transcript.down, MoulinHelped.Transcript.up, Function.comp_def]
@[simp] theorem tag_down_up (τ : MoulinHelped.Tag (G.static C)) : downTag C (upTag τ) = τ := by simp [downTag, upTag]
@[simp] theorem response_down_up (r : MoulinHelped.Response (G.static C)) : r.up.down C = r := by
  cases r <;> simp [Response.down, MoulinHelped.Response.up]
@[simp] theorem state_down_up (o : MoulinHelped.PartyState (G.static C)) : o.up.down C = o := by simp [PartyState.down, MoulinHelped.PartyState.up]
@[simp] theorem state_up_down (o : PartyState G) : (o.down C).up = o := by simp [PartyState.down, MoulinHelped.PartyState.up]
@[simp] theorem table_up_down (T : Table G) : upTable (downTable C T) = T := by funext i j u; simp [upTable, downTable]
@[simp] theorem table_down_up (T : MoulinHelped.Table (G.static C)) : downTable C (upTable T) = T := by funext i j u; simp [upTable, downTable]
theorem reply_down_up (x : MoulinHelped.Move (G.static C)) (r : x.Reply) : downReply x (upReply x r) = r := by
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> simp [downReply, upReply, Function.comp_def]
@[simp] theorem key_up_inj {k k' : MoulinHelped.KeyInfo} : k.up = k'.up ↔ k = k' :=
  ⟨fun h => by simpa using congrArg KeyInfo.down h, congrArg _⟩
@[simp] theorem task_up_inj {t t' : MoulinHelped.Task (G.static C)} : t.up = t'.up ↔ t = t' :=
  ⟨fun h => by simpa using congrArg (Task.down C) h, congrArg _⟩
@[simp] theorem transcript_up_inj {d d' : MoulinHelped.Transcript (G.static C)} : d.up = d'.up ↔ d = d' :=
  ⟨fun h => by simpa using congrArg (Transcript.down C) h, congrArg _⟩
@[simp] theorem sid_up_inj {I I' : MoulinHelped.SessionId (G.static C)} : upSid I = upSid I' ↔ I = I' := by
  simp [upSid, Prod.ext_iff]
theorem corrupt_copy (C : Finset (Party G)) : @Setup.corrupt (Bad.of C) G = C := by
  ext j; simp only [Setup.corrupt, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi, e⟩ => Fin.ext e ▸ hi, fun h => ⟨j, h, rfl⟩⟩

/-! ## Fields -/
@[simp] theorem up_init : upGame (C := C) MoulinHelped.GameState.init = GameState.init := rfl
@[simp] theorem up_stored (s : MoulinHelped.State (G.static C)) : s.up.stored = s.stored.map fun y => (y.1, y.2.1.up, y.2.2) := rfl
@[simp] theorem up_sessions (s : MoulinHelped.State (G.static C)) : s.up.sessions = s.sessions.map fun y => (y.1, y.2.1.up, y.2.2) := rfl
@[simp] theorem up_tags (s : MoulinHelped.State (G.static C)) : s.up.tags = s.tags.map upTag := rfl
@[simp] theorem up_reports (s : MoulinHelped.State (G.static C)) : s.up.reports = s.reports.map fun y => (y.1, y.2.up) := rfl
@[simp] theorem up_runs (s : MoulinHelped.State (G.static C)) : s.up.runs = s.runs.map upOnline := rfl
@[simp] theorem up_spent (s : MoulinHelped.State (G.static C)) : s.up.attemptsSpent = s.attemptsSpent := rfl
@[simp] theorem up_side (s : MoulinHelped.State (G.static C)) : s.up.fast = s.fast.up := rfl
@[simp] theorem up_marks (x : MoulinHelped.FastState (G.static C)) : x.up.marks = x.marks.map fun y => ((y.1.1, y.1.2.up), y.2) := rfl
@[simp] theorem up_pads (x : MoulinHelped.FastState (G.static C)) : x.up.pads = x.pads.map fun y => (y.1.up, y.2) := rfl
@[simp] theorem up_waits (x : MoulinHelped.FastState (G.static C)) : x.up.waits = x.waits.map fun y => (y.1, fun r l => upPost id (y.2 (r.down C) l)) := rfl
theorem up_side_init : MoulinHelped.FastState.up (C := C) {} = {} := rfl
@[simp] theorem up_prepRuns (w : MoulinHelped.World (G.static C)) : w.up.runs = w.runs.map upPrep := rfl
@[simp] theorem up_prepTags (w : MoulinHelped.World (G.static C)) : w.up.tags = w.tags.map upTag := rfl

/-! ## Steps in sequence -/
variable {d : O' → O} {q : Q → Q'} {r : ∀ x, R' (q x) → R x}
theorem steps_bind {f : β → β'} (g : α → α') {k : α → MoulinHelped.PartySteps (G.static C) O Q R β} {k' : α' → PartySteps G O' Q' R' β'}
    (hk : ∀ a, (k a).up d q r f = k' (g a)) : ∀ p : MoulinHelped.PartySteps (G.static C) O Q R α, (p >>= k).up d q r f = p.up d q r g >>= k'
  | .done a => hk a
  | .fail => rfl
  | .send _ _ => congrArg (PartySteps.send _) (funext₂ fun _ _ => steps_bind g hk _)
  | .ask _ _ => congrArg (PartySteps.ask _) (funext fun _ => steps_bind g hk _)
/-- The rule for a step p and its translation p', followed by k and k'. -/
theorem steps_then {f : β → β'} {g : α → α'} {p : MoulinHelped.PartySteps (G.static C) O Q R α} {p' : PartySteps G O' Q' R' α'}
    {k : α → MoulinHelped.PartySteps (G.static C) O Q R β} {k' : α' → PartySteps G O' Q' R' β'} (hp : p.up d q r g = p')
    (hk : ∀ a, (k a).up d q r f = k' (g a)) : (p >>= k).up d q r f = p' >>= k' := hp ▸ steps_bind g hk p
theorem steps_map {f : β → β'} {g : α → α'} {p : MoulinHelped.PartySteps (G.static C) O Q R α} {p' : PartySteps G O' Q' R' α'}
    {k : α → β} {k' : α' → β'} (hp : p.up d q r g = p') (hk : ∀ a, f (k a) = k' (g a)) : (k <$> p).up d q r f = k' <$> p' :=
  steps_then hp fun a => congrArg PartySteps.done (hk a)
theorem steps_pure {f : β → β'} {b : β} {b' : β'} (h : f b = b') : (pure b : MoulinHelped.PartySteps (G.static C) O Q R β).up d q r f = pure b' :=
  congrArg PartySteps.done h
theorem steps_send {f : β → β'} {m : MoulinHelped.Outgoing (G.static C) O} {m' : Outgoing G O'} {k} {k' : Broadcast G → (Party G → Vals) → PartySteps G O' Q' R' β'}
    (hm : m.up d = m') (hk : ∀ y l, (k y l).up d q r f = k' y.up l) : (MoulinHelped.PartySteps.send m k).up d q r f = .send m' k' :=
  hm ▸ congrArg (PartySteps.send _) (funext₂ fun y l => hk (y.down C) l)
theorem steps_exchange {m : MoulinHelped.Outgoing (G.static C) O} {m' : Outgoing G O'} (h : m.up d = m') :
    (MoulinHelped.exchange m : MoulinHelped.PartySteps _ O Q R _).up d q r (fun y => (y.1.up, y.2)) = exchange m' := h ▸ rfl
theorem steps_require {p p' : Prop} (h : p ↔ p') : (MoulinHelped.require p : MoulinHelped.PartySteps (G.static C) O Q R _).up d q r id = require p' := by
  obtain rfl := propext h
  unfold MoulinHelped.require require; split_ifs <;> rfl
theorem steps_fitted {s s' f f' l l'} (hs : s = s') (hf : f = f') (hl : l = l') :
    (MoulinHelped.fitted s f l : MoulinHelped.PartySteps (G.static C) O Q R _).up d q r id = fitted s' f' l' := by
  subst hs hf hl
  unfold MoulinHelped.fitted fitted; cases fit G.point s f l <;> rfl
theorem steps_listing (i : Party G) {s s' e e' : Finset (Party G)} {x : O → Vals} {x' : O' → Vals} {y y'} (hs : s = s') (he : e = e')
    (hx : ∀ o, x (d o) = x' o) (hy : y.up = y') :
    (MoulinHelped.listing (G := G.static C) i s e x y : MoulinHelped.PartySteps _ O Q R _).up d q r id = listing i s' e' x' y' := by
  obtain rfl : (fun o => x (d o)) = x' := funext hx
  subst hs he hy; rfl
theorem program_bind {f : β → β'} (g : α → α') {k : α → MoulinHelped.Program S β} {k' : α' → Program S β'}
    (hk : ∀ a, (k a).up f = k' (g a)) : ∀ p : MoulinHelped.Program S α, (p >>= k).up f = p.up g >>= k'
  | .done a => hk a
  | .fail => rfl
  | .step _ _ => congrArg (Program.step _) (funext fun _ => program_bind g hk _)
theorem program_then {f : β → β'} {g : α → α'} {p : MoulinHelped.Program S α} {p' : Program S α'} {k : α → MoulinHelped.Program S β}
    {k' : α' → Program S β'} (hp : p.up g = p') (hk : ∀ a, (k a).up f = k' (g a)) : (p >>= k).up f = p' >>= k' := hp ▸ program_bind g hk p
end MoulinHelped.Adaptive
