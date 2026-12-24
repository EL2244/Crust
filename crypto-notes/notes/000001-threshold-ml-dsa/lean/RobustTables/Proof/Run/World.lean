import RobustTables.Proof.Run.Values

/-! # The run for `u`: the inner game

A caller passes the record of the batches, the values under the points and a move of a run. The public steps keep views, tables and seats, and hand three acts on: new
masks, a message under words and an entry of a tally. These acts are answered by the simulated tools on values, or from opened values alone. -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
variable {p : Profile} {X : Firm p} (Y : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party)

/-- A call of the inner game. -/
structure Ask where (F : X.Front) (v : Under) (x : Y.Turn C)
/-- The party, the batch and the view of a pass. -/
abbrev Passed := Option (p.Party × Name × Y.Sight)
variable {Y C} in
abbrev Ask.Ans (c : Ask Y C) : Type := c.x.Reply × Passed Y
abbrev Caller := Prog (Ask Y C) Ask.Ans
abbrev ChainTab := Proof.Chain.Tb (Name × Bytes) Y.Dg Y.Reply Y.Coins
abbrev HashTab := Tab fun _ : (Y.tallying C).commits.Hash => Y.Dg
abbrev Seats := (Y.tallying C).commits.State
/-- The public state. An offer keeps the values and names that stood when it was made. -/
structure Pub where
  known : Option Y.Known := none
  offers : Name → Option (Y.Offer × Under × (Name → Named X.R)) := fun _ => none
  string : Name → Option Bytes := fun _ => none
  runs : p.Party → Name → Option (Y.Sight × Phase) := fun _ _ => none
  ch : ChainTab Y := fun _ => none
  hs : HashTab Y C := fun _ => none
  cs : Seats Y C := .start _
  passes : Set (Name × Y.Sight) := ∅
/-- The acts that read values. -/
inductive Op
  | fresh (b : Name) | say (G : Y.Ground) (b : Name) (j : p.Party) (u : Y.Sight) | enter (G : Y.Ground) (b : Name) (j : p.Party) (u : Y.Sight) (cs : Seats Y C)
variable {Y C}
/-- An entry comes with the flag that tells whether it fixes the honest sum. -/
abbrev Op.Ans : Op Y C → Type | .fresh _ => Unit | .say .. => Y.Msg | .enter .. => (Y.tallying C).Entry × Prop
/-- All that a batch stands on, with masks of zero. -/
def Pub.ground (P : Pub Y C) (b : Name) : Option Y.Ground := match P.known, P.offers b with
  | some k, some o => some ⟨o.2.1, k, o.1, 0, o.2.2⟩
  | _, _ => none
def Pub.put (P : Pub Y C) (j : p.Party) (b : Name) (u : Y.Sight) (x : Phase) : Pub Y C :=
  { P with runs := update P.runs j (update (P.runs j) b (some (u, x))) }
def chainRo (z : SeedEngine.Hashing (Name × Bytes) Y.Dg Y.Reply) (T : ChainTab Y) : PMF (SeedEngine.Hashing.Ans Y.Coins z × ChainTab Y) :=
  ro (Proof.Chain.answer Y.Coins) z T
def hashRo (z : (Y.tallying C).commits.Hash) (T : HashTab Y C) : PMF (Y.Dg × HashTab Y C) := ro (fun _ => unif Y.Dg) z T
/-- The frame of the tally on a view. -/
def tallyFrame (C : Finset p.Party) (b : Name) (u : Y.Sight) : (Y.tallying C).Frame := ⟨X.crew b, univ, u.name⟩
/-- An honest preparer that is ready. -/
def Ready (C : Finset p.Party) (F : X.Front) (j : p.Party) (b : Name) : Prop := F.stage j b = .ready ∧ j ∈ X.crew b \ C
abbrev Code := Prog (Op Y C) Op.Ans
def act (o : Op Y C) : Code (Y := Y) (C := C) o.Ans := call (R := Op.Ans) o
/-- What a party does on the view `u`, which its last reply has made. -/
def onward (G : Y.Ground) (j : p.Party) (b : Name) (u : Y.Sight) (P : Pub Y C) : Code (Y := Y) (C := C) ((Option (Y.Msg ⊕ Y.Dg) × Passed Y) × Pub Y C) :=
  if u.said.length < Sight.rounds Y b then (fun m : Y.Msg => ((some (.inl m), none), P.put j b u .talking)) <$> act (.say G b j u)
  else if P.cs.Open u.last j (tallyFrame C b u) then do
    let y : (Y.tallying C).Entry × Prop ← act (.enter G b j u P.cs)
    let salt ← sample (unif Salt)
    let h ← sample (hashRo (.commit u.last j y.1 salt) P.hs)
    pure ((some (.inr h.1), none), { P.put j b u .committed with
      hs := h.2
      cs := Committing.State.put { P.cs with tight := update P.cs.tight u.last y.2 } u.last j ⟨tallyFrame C b u, y.1, salt, none, False, False, False⟩ })
  else pure ((none, none), P.put j b u .over)
/-- The public steps. -/
def steps (F : X.Front) (v : Under) : (x : Y.Turn C) → Pub Y C → Code (Y := Y) (C := C) ((x.Reply × Passed Y) × Pub Y C)
  | .ask (.inl z), P => if ∃ b x, z = .name (b, x) ∧ P.offers b = none then pure ((none, none), P)
      else (fun r => ((some r.1, none), { P with ch := r.2 })) <$> sample (chainRo z P.ch)
  | .ask (.inr z), P => (fun r => ((some r.1, none), { P with hs := r.2 })) <$> sample (hashRo z P.hs)
  | .fix k, P => pure (((), none), { P with known := some (P.known.getD k) })
  | .offer b o, P => if P.known ≠ none ∧ P.offers b = none ∧ ∀ a ∈ X.attempts b, F.names (some (.attempt a)) ≠ none then
      (fun _ => (((), none), { P with offers := update P.offers b (some (o, v, fun a => F.at' (some (.attempt a)))) })) <$> act (.fresh b)
    else pure (((), none), P)
  | .start j b x, P => match P.ground b with
    | some G => if Ready C F j b ∧ P.runs j b = none ∧ ∀ y ∈ P.string b, y = x then do
        let g ← sample (chainRo (.name (b, x)) P.ch)
        let u : Y.Sight := ⟨g.1, g.1, []⟩
        let m : Y.Msg ← act (.say G b j u)
        pure ((some m, none), { P.put j b u .talking with string := update P.string b (some x), ch := g.2 })
      else pure ((none, none), P)
    | none => pure ((none, none), P)
  | .reply j b y, P => match P.ground b, P.runs j b with
    | some G, some (u, .talking) => if Ready C F j b ∧ u.Takes b y then do
        let a ← sample (chainRo (.step (u.said.length + 1) u.last y) P.ch)
        let u : Y.Sight := { u with last := a.1.1, said := u.said ++ [(y, a.1.2)] }
        if (∃ g, y = .level g) ∧ SeedEngine.Meets Y.node a.1.2.2 then pure ((none, none), { P.put j b u .over with ch := a.2 })
        else onward G j b u { P with ch := a.2 }
      else pure ((none, none), P)
    | _, _ => pure ((none, none), P)
  | .root j b ρ, P => match P.ground b, P.runs j b with
    | some _, some (u, .committed) => if Ready C F j b then let r := P.cs.reveal u.last j ρ; pure ((r.1, none), { P with cs := r.2 })
      else pure ((none, none), P)
    | _, _ => pure ((none, none), P)
  | .list j b E, P => match P.ground b, P.runs j b with
    | some _, some (u, .committed) => if Ready C F j b then
        (fun r => ((r.1.1, if r.1.1 = some True then some (j, b, u) else none), { (if r.1.1 = none then P else P.put j b u .over) with
          cs := r.1.2, hs := r.2, passes := if r.1.1 = some True then insert (b, u) P.passes else P.passes })) <$>
          sample (lawWith hashRo (P.cs.test u.last True j E) P.hs)
      else pure ((none, none), P)
    | _, _ => pure ((none, none), P)
def front (c : Ask Y C) (P : Pub Y C) : Code (Y := Y) (C := C) (c.Ans × Pub Y C) := steps c.F c.v c.x P

/-! ## The simulated tools on values -/
variable (Y C) in
/-- The masks of each batch and the logs of the simulated tools. -/
structure Priv where
  masks : Name → Y.Masks := 0
  wl : (Y.words C).Log := .start _
  tl : (Y.tallying C).Log := .start
variable (U : Sets p.Party p.f) (val : Under → Under)
/-- The values `val` makes of those of the offer, with the masks of the batch. -/
def Priv.fill (S : Priv Y C) (b : Name) (G : Y.Ground) : Y.Ground := { G with under := val G.under, masks := S.masks b }
def valued : (o : Op Y C) → Priv Y C → PMF (o.Ans × Priv Y C)
  | .fresh b, S => (unif Y.Masks).map fun μ => ((), { S with masks := update S.masks b μ })
  | .say G b j u, S => (Wording.ideal (u.sending C U.1 (S.fill val b G) b j) S.wl).map fun r => (r.1, { S with wl := r.2 })
  | .enter G b j u _, S => let a := tallyFrame C b u; let d := u.entering C (S.fill val b G) b j U
    (Tallying.ideal (.enter u.last j a d) S.tl).map fun r =>
      ((r.1, S.tl.Others u.last a.P j ∧ (S.tl.goal u.last a d).Tight a.rings), { S with tl := r.2 })
/-- The inner game on the values that `val` gives. -/
def world : (c : Ask Y C) → Pub Y C × Priv Y C → PMF (c.Ans × Pub Y C × Priv Y C) := under (valued U val) front

/-! ## The same acts from opened values alone -/
section
variable {H : Type} [Fintype H] {f : ℕ} (G : Wording H f)
def drawMsg : PMF G.Msg := unif G.Msg
def orZero (m : Option G.Msg) : G.Msg := m.getD 0
/-- The uniform values `w` while fewer than the free number have sent, and else the values `late`. -/
def chosenMsg (frame : G.Pos → RobustTools.Shape H G.S) (j : H) (E : Finset H) (w late : G.Msg) : G.Msg := fun x =>
  let a := frame x; if j ∈ a.P then (if #E < room a.P a.σ G.corrupt then w x else late x) else 0
end
variable (Y C) in
/-- The messages so far, and the values that levels and Open have shown. -/
structure Notes where
  msgs : (Y.words C).Label → p.Party → Option (Y.words C).Msg := fun _ _ => none
  shown : Name → Y.Masks := 0
variable (Y) in
abbrev Look := Cell Name (Option ℕ) (Under × Name × Y.Sight)
/-- The named points alone. -/
def plain (G : Y.Ground) : Y.Ground := { G with under := ⟨0, 0, 0⟩, masks := 0 }
/-- The message from uniform values `w`, the earlier messages, the terms of `C` and the values `o` that this round shows. -/
def bareMsg (N : Notes Y C) (G : Y.Ground) (b : Name) (j : p.Party) (u : Y.Sight) (w : (Y.words C).Msg) (o : Y.Masks) : (Y.words C).Msg :=
  let E : Finset p.Party := {l ∈ X.crew b \ C | N.msgs u.label l ≠ none}
  let t (l : p.Party) : (Y.words C).Msg := (u.sending C U.1 (plain G) b l).t
  let m (l : p.Party) : (Y.words C).Msg := orZero (Y.words C) (N.msgs u.label l)
  let late : (Y.words C).Msg := fun
    | .inl y => extend Y.slots₁ (Y.zone b) (slotted Y (reply G.under) b y) (C ∩ X.crew b ∪ E) (fun l => if l ∈ C then t l (.inl y) else m l (.inl y)) j
    | .inr (.inl k) => maskAt o (u.said.length - 1) k - ∑ l ∈ C ∩ X.crew b, t l (.inr (.inl k)) - ∑ l ∈ E, m l (.inr (.inl k))
    | .inr (.inr s) => o.2 s - ∑ l ∈ C ∩ X.crew b, t l (.inr (.inr s)) - ∑ l ∈ E, m l (.inr (.inr s))
  chosenMsg (Y.words C) (u.frame b) j E w late
/-- What the last entry makes of the honest sum. -/
def bareGoal (N : Notes Y C) (G : Y.Ground) (b : Name) (u : Y.Sight) : (Y.tallying C).commits.Goal := fun _ =>
  some (-∑ l ∈ C ∩ X.crew b, (u.entering C (plain G) b l U).t (), (Ideal.span (Set.range (gens u b (reply G.under) (N.shown b)))).toAddSubgroup)
def bared : (o : Op Y C) → Notes Y C → Prog (Look Y) (Cell.Val Y.Masks) (o.Ans × Notes Y C)
  | .fresh b, N => (fun _ => ((), N)) <$> call (R := Cell.Val Y.Masks) (.fresh b)
  | .say G b j u, N => do
    let w ← sample (drawMsg (Y.words C))
    let last := u.said ≠ [] ∧ ∀ l ∈ (X.crew b \ C).erase j, N.msgs u.label l ≠ none
    let o : Y.Masks ← if last then call (R := Cell.Val Y.Masks) (.read b (cell u b) (G.under, b, u)) else pure 0
    let m := bareMsg U N G b j u w o
    pure (m, ⟨update N.msgs u.label (update (N.msgs u.label) j (some m)),
      if last then update N.shown b (N.shown b - part Y (cell u b) (N.shown b) + o) else N.shown⟩)
  | .enter G b j u cs, N => let y := bareGoal U N G b u; let last := cs.Others u.last (X.crew b) j
    (fun w => ((y.entry univ last (cs.total u.last (X.crew b) j) w, last ∧ y.Tight univ), N)) <$> sample (unif (Y.tallying C).Entry)
/-- The value under the masks that a look reads. -/
def looked (d : Under × Name × Y.Sight) (μ : Y.Masks) : Y.Masks := opens d.2.2 (val d.1) μ d.2.1
variable (Y) in
abbrev Stock := (Name → Y.Masks) × Set (Name × Option ℕ)
/-- The inner game from opened values, which are read under masks that were drawn at the offer. -/
def bareWorld : (c : Ask Y C) → Pub Y C × Notes Y C × Stock Y → PMF (c.Ans × Pub Y C × Notes Y C × Stock Y) :=
  under (under (eager (part Y) (looked val)) (bared U)) front

end RobustTables.Run
