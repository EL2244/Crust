import MoulinCores.Statement.Engine.Joined
import MoulinCores.Proof.Engine.Depth
import MoulinCores.Proof.Cells
import SeedEngine.Statement.Plain

/-! # From the functionality to ideal batches: four hosts on one family of oracles, and the steps between them -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame
/-- The call is no entry. -/
def NoEntry {p : Profile} : MoulinCores.Call p → Prop | .act _ (.enter ..) => False | _ => True
/-- How signers draw their noise, with the host of the game on ideal batches that draws it so at an entry with no move. -/
class Draws where
  law : Profile → Vec 5 Short → PMF Pair
  move : ∀ {p : Profile} {R : Rings p} (_ _ : Finset p.Party) (_ : Counts) (_ : Key) (x : Wire.Move R),
    State (R := R) → With (R := R) Bytes (fun _ => Out) (x.Reply × State (R := R))
  hash : ∀ {p : Profile} {R : Rings p} C C' N key (z : Wire.Hash R) s, move C C' N key (.hash z) s = Wire.move C C' N key (.hash z) s
  other : ∀ {p : Profile} {R : Rings p} C C' N key x (a : ℕ → R.Holds) b s, NoEntry x →
    move C C' N key (.call x a b) s = Wire.move C C' N key (.call x a b) s
  enter : ∀ {p : Profile} {R : Rings p} C C' N key n i j E (a : ℕ → R.Holds) b s, move C C' N key (.call (.act n (.enter i j E 0)) a b) s =
    moveWith (law p) C C' N key (.call (.act n (.enter i j E 0)) a b) s
  /-- The values that loose places show, for each name. -/
  tau : ∀ {p : Profile} (F : Frame p), F.Dg → F.Values
variable [D : Draws]
namespace Over
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C') {α : Type}

/-! ## Oracles and calls -/
variable (F C C') in
/-- Code that calls the engine's hash, `H` and the oracles after the message. -/
abbrev O := F.Code (F.setting C C').Hash (Hash.Ans _)
variable (F C C') in
abbrev Z := ((F.setting C C').Hash ⊕ Bytes) ⊕ Wire.Table F.rings
variable (F C C') in
abbrev ZV : Z F C C' → Type := Two (Two (Hash.Ans (F.setting C C')) fun _ => Out) Table.Val
/-- All oracles are random. -/
def ν : (z : Z F C C') → PMF (ZV F C C' z) | .inl (.inl z) => Setting.Hash.law _ z | .inl (.inr _) => unif Out | .inr z => z.law
variable (F C C') in
/-- The calls of the adversary, and one more that shows the key and the signed messages. -/
abbrev Q := (Bytes ⊕ F.Turn (F.setting C C').Adv) ⊕ Unit
variable (F C C') in
abbrev QV : Q F C C' → Type :=
  Two (Two (fun _ => Out) (Turn.Reply (F.Dg × ℕ) (Adv.Ans (F.setting C C')))) fun _ => Option Public × List Bytes
/-- The adversary with the last test. -/
def judged (P : F.RunPlayer C C' (Bytes × Sig)) (pk : PK) : Prog (Q F C C') (QV F C C') Prop := do
  let (msg, σ) ← P.via fun x => call (R := QV F C C') (.inl x)
  let (k, signed) : Option Public × List Bytes ← call (R := QV F C C') (.inr ())
  pure ((← accepts (fun z => call (R := QV F C C') (.inl (.inl z))) 55 pk msg σ) ∧ k ≠ none ∧ msg ∉ signed)
/-- A host from its code for the moves and the book that it shows. -/
def host {σ : Type} (k : (x : F.Turn (F.setting C C').Adv) → σ → O F C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _) × σ)) (book : σ → Book p) :
    (x : Q F C C') → σ × Tab (ZV F C C') → PMF (QV F C C' x × σ × Tab (ZV F C C')) :=
  under (ro ν) fun
    | .inl (.inl z), s => (·, s) <$> hashed z
    | .inl (.inr x), s => k x s
    | .inr _, s => pure (((book s).key, (book s).signed), s)

/-! ## The functionality with fixed values at loose places -/
/-- The hidden stream, with the pieces of loose masks set so that these places show `τ`. -/
def loosened (f : (F.setting C C').Func) (rid : F.Dg) (τ : F.Values) : F.Sources × F.Values := match f.records rid with
  | some r => let t := f.streams r.req.prog rid
    ((t C').1, fun y => if r.req.prog.Loose y then (t C').2 y + r.req.prog.truth (r.hand t) 0 (r.run t 0) y - τ y else (t C').2 y)
  | none => f.hid rid
/-- The state in which the masks of the run `(i, n)` fit. -/
def fitted (f : (F.setting C C').Func) (i : p.Party) (n : ℕ) : (F.setting C C').Func := match f.stand i n with
  | .going rid _ => { f with hid := update f.hid rid (loosened f rid (D.tau F rid)) }
  | _ => f
/-- The adversary's side, where loose places show `D.tau`. A pass fits the masks first. The hidden streams in the state stay as they were. -/
def adv : (z : (F.setting C C').Adv) → (F.setting C C').Func → Prog (F.setting C C').Hash (Hash.Ans _) (Adv.Ans _ z × (F.setting C C').Func)
  | .show rid places, f => (·.1, f) <$> adversary X.matching (.show rid places) { f with hid := update f.hid rid (loosened f rid (D.tau F rid)) }
  | .judge i n o, f => (fun r => (r.1, { r.2 with hid := f.hid })) <$> adversary X.matching (.judge i n o) (fitted f i n)
  | z, f => adversary X.matching z f

/-! ## The left side: honest code and the functionality -/
variable (F C C') in
abbrev Left := F.Home C C' × (F.setting C C').Func
/-- The functionality answers its two sides. -/
def serveRuns (c : F.Code (F.setting C C').Both (Both.Ans _) α) (f : (F.setting C C').Func) : O F C C' (α × (F.setting C C').Func) :=
  c.serve (fun
    | .inl (.inl (.inl u)), f => port (user X.profile u f)
    | .inl (.inl (.inr z)), f => port (adv X z f)
    | .inl (.inr z), f => (·, f) <$> hashed z
    | .inr z, f => (·, f) <$> look z) f
def left (key : Key) (x : F.Turn (F.setting C C').Adv) (s : Left F C C') : O F C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _) × Left F C C') :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> serveRuns X (turnWith (D.law p) N (F.runPorts C C') key x s.1) s.2
/-- The first state of the functionality. -/
def first (t : F.Dg → F.Sources × F.Values) : (F.setting C C').Func :=
  ⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none, fun _ => none, fun _ => none,
    fun _ _ => False, fun _ _ _ => none⟩
/-- A new hidden stream for the name. -/
def redraw (f : (F.setting C C').Func) (rid : F.Dg) : PMF (F.setting C C').Func :=
  (unif (F.Sources × F.Values)).map fun a => { f with hid := update f.hid rid a }
/-- The stream of a batch of nonces or kits is drawn when the last honest party joins. -/
def atJoin (f : (F.setting C C').Func) (o : F.Order) (rid : F.Dg) : PMF (F.setting C C').Func :=
  if (∃ B, f.records rid = some B ∧ B.Joined) ∧ o.program ≠ .attempts then redraw f rid else pure f
/-- `Copy.Enters`, on a state of the functionality. -/
def Next (f : (F.setting C C').Func) (j : p.Party) (m : ℕ) (y : F.Dg × (F.setting C C').Record × F.Order) : Prop :=
  f.stand j m = .going y.1 y.2.2.sends ∧ f.records y.1 = some y.2.1 ∧ y.2.1.x = .inl y.2.2 ∧ y.2.2.program = .attempts ∧
  j ∈ p.signers y.2.2.crew ∧ y.2.2.sends ≤ y.2.1.stage + 1
/-- No signer has sent its terms. -/
def Unsent (B : (F.setting C C').Record) (o : F.Order) : Prop := ∀ l ∈ p.signers o.crew, B.given l o.sends = none
/-- The stream of a batch of attempts is drawn when the first signer sends its terms. -/
def atTerms (f : (F.setting C C').Func) (y : F.Dg × (F.setting C C').Record × F.Order) : PMF (F.setting C C').Func :=
  if Unsent y.2.1 y.2.2 then redraw f y.1 else pure f
/-- The noise of signer `j` for a batch. -/
def noiseOf (s : F.Home C C') (j : p.Party) (o : F.Order) : PMF (F.Index → Pair) :=
  let r := s.desk.book.requests[s.number o]?.getD (s.request o)
  each F.most fun a => if o.Has .attempts a then D.law p (s.share j (p.signers o.crew) (r.nonce a)) else pure 0
/-- The left side with late draws. -/
def lateLeft (key : Key) : (x : F.Turn (F.setting C C').Adv) → Left F C C' → O F C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _) × Left F C C')
  | .start j (.inl o), (s, f) =>
    let go (s' : F.Front) : O F C C' (Option (F.Dg × ℕ) × Left F C C') := do
      match (← port (user X.profile (.start j (.inl o) 0) f) : Option (F.Dg × ℕ) × _) with
      | (none, f) => pure (none, s, f)
      | (some b, f) => (fun f => (some b, { s with toFront := s' }, f)) <$> sample (atJoin f o b.1)
    if j ∈ p.signers o.crew then (s.join N C j o).elim (pure (none, s, f)) go else go s.toFront
  | .engine (.enter j m e offset), (s, f) =>
    if h : ∃ y, Next f j m y then do
      let rid := h.choose.1; let B := h.choose.2.1; let o := h.choose.2.2
      let f ← sample (atTerms f h.choose)
      let y ← sample (noiseOf s j o)
      let f := f.note rid { B with priv := update B.priv j (some fun a => image key.1.2 (y a)) }
      let r ← port (adversary X.matching (.enter j m e offset) { f with entry := put f.entry j m (some fun _ => ()) })
      pure (r.1, { s with
        noise := fun a => if h : a.1 = s.number o ∧ a.2 < F.most then update (s.noise a) j (modq (y ⟨a.2, h.2⟩).1) else s.noise a }, r.2)
    else left N X key (.engine (.enter j m e offset)) (s, f)
  | x, s => left N X key x s

/-! ## The right side: the translator and the game on ideal batches -/
variable (F C C') in
abbrev Right := F.Copy C C' × Wire.State (R := F.rings)
/-- The game on ideal batches answers the translator. -/
def serveWire (key : Key) (c : F.Relay C C' α) (w : Wire.State (R := F.rings)) : O F C C' (α × Wire.State (R := F.rings)) :=
  c.serve (fun
    | .inl (.inl z), w => (·, w) <$> hashed z
    | .inl (.inr x), w => (D.move C C'.1 N key x w).via fun | .inl z => hashed z | .inr z => look z
    | .inr z, w => (·, w) <$> port (call z)) w
/-- A translator, served by the game. -/
def served (key : Key) (k : (x : F.Turn (F.setting C C').Adv) → F.Copy C C' → F.Relay C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _) × F.Copy C C'))
    (x : F.Turn (F.setting C C').Adv) (s : Right F C C') : O F C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _) × Right F C C') :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> serveWire N key (k x s.1) s.2
/-- The translator, on a copy whose loose places show `D.tau`. -/
def starMove : (x : F.Turn (F.setting C C').Adv) → F.Copy C C' → F.Relay C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _) × F.Copy C C')
  | .engine (.enter j m e offset), s => Copy.move N X (.engine (.enter j m e offset)) s
  | .engine z, s => (fun r => (r.1, { s with func := r.2 })) <$> inner (adv X z s.func)
  | x, s => Copy.move N X x s
/-- The translator with late draws of its own streams. -/
def lateMove : (x : F.Turn (F.setting C C').Adv) → F.Copy C C' → F.Relay C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _) × F.Copy C C')
  | .start j (.inl o), s =>
    let go (before : F.Relay C C' Unit) (s' : F.Front) (name : F.Dg → ℕ → Option F.Dg) : F.Relay C C' (Option (F.Dg × ℕ) × F.Copy C C') := do
      match (← inner (user X.profile (.start j (.inl o) 0) s.func) : Option (F.Dg × ℕ) × _) with
      | (none, f) => pure (none, { s with func := f })
      | (some b, f) => do
        before
        let f ← sample (atJoin f o b.1)
        (some b, ·) <$> Copy.make ⟨s', f, name b.1⟩ o b.1
    if j ∈ p.signers o.crew then (s.join N C j o).elim (pure (none, s)) fun s' => go (do
        if o ∉ s.orders then ideal' (.propose (s.request o))
        let _ ← ideal' (.act (s.number o) (.join j))) s' fun rid => update s.name (s.number o) (some rid)
    else go (pure ()) s.toFront fun _ => s.name
  | .engine (.enter j m e offset), s =>
    if h : ∃ y, Next s.func j m y then do
      let f ← sample (atTerms s.func h.choose)
      Copy.enter { s with func := f } j m h.choose.1 h.choose.2.1 h.choose.2.2 e offset
    else Copy.move N X (.engine (.enter j m e offset)) s
  | x, s => starMove N X x s
def firstRight : Right F C C' := ({ func := first fun _ => (default, 0) }, {}, {}, 0)

/-- The four hosts. -/
abbrev hostL (key : Key) := host (left N X key) (·.1.desk.book)
abbrev hostLL (key : Key) := host (lateLeft N X key) (·.1.desk.book)
abbrev hostRL (key : Key) := host (served N key (lateMove N X)) (·.2.1.book)
abbrev hostR (key : Key) := host (served N key (starMove N X)) (·.2.1.book)
/-- The chance that the adversary wins beside a host. -/
def chance {σ : Type} (P : F.RunPlayer C C' (Bytes × Sig)) (key : Key) (h : (x : Q F C C') → σ → PMF (QV F C C' x × σ)) (s : σ) : ENNReal :=
  mean (lawWith h (judged P key.pub.pk) s) fun r => ind r.1
end Over
open Over

/-- What the steps may take for granted: bounds and the rules of the engine for each program. The steps hold for any key. -/
structure Given {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C') : Prop where
  (profile : p.Ok) (frame : F.Ok) (setting : (F.setting C C').Ok) (rules : X.Ok) (good : X.profile.Ok X.matching)
  sealed : ∀ o : F.Order, (o.program' (X.layout o)).Sealed

/-- Streams and noise are drawn late on the left. -/
def StepLeft : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts)
  (P : F.RunPlayer C C' (Bytes × Sig)) (key : Key), Given X →
  (mean (unif _) fun t => chance P key (hostL N X key) (({}, first t), fun _ => none)) ≤
    chance P key (hostLL N X key) (({}, first fun _ => (default, 0)), fun _ => none)
/-- The translator's streams are drawn late on the right. -/
def StepRight : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts)
  (key : Key), Given X → Under (hostRL N X key) (firstRight, fun _ => none) (hostR N X key) (firstRight, fun _ => none)
/-- The two sides with late draws agree. -/
def StepSim : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts)
  (key : Key), Given X →
  Under (hostLL N X key) (({}, first fun _ => (default, 0)), fun _ => none) (hostRL N X key) (firstRight, fun _ => none)

theorem chance_le (b : StepLeft) (c : StepSim) (d : StepRight) {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}
    {X : F.Rules C C'} (N : Counts) (P : F.RunPlayer C C' (Bytes × Sig)) (key : Key) (g : Given X) :
    (mean (unif _) fun t => chance P key (hostL N X key) (({}, first t), fun _ => none)) ≤ chance P key (hostR N X key) (firstRight, fun _ => none) :=
  (b p F C C' X N P key g).trans (((c p F C C' X N key g).trans (d p F C C' X N key g)) Prop _ ind ind_le_one)

end MoulinCores.Run
