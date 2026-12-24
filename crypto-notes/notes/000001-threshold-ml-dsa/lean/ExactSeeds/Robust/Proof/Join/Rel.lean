import ExactSeeds.Robust.Proof.Join.RelDesk
import Common.Tools.Coupled
import ExactSeeds.Robust.Proof.Base
/-! # The game over the world with true values, beside the reduction over the game with ideal batches -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup
open RobustTools (Extra)
open Shares (Rg Wire)
open Engine (front parties memory wires)
open LowerBounds.Exact (law)

variable {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (H : Bytes → Out) (E : Rho → Mat)
  (cap : ℕ) (a : Rho × Mat) (s : Pair) (hid : G.Streams)

/-- The table of the oracle of runs, and the table of the oracles of runs and accounts. -/
abbrev Tape (G : Engine Γ) := (z : G.Hash) → Option z.Ans
abbrev Tapes (J : Setup Γ G) := (z : G.Hash ⊕ J.Hash) → Option (Two Engine.Hash.Ans Setup.Hash.Ans z)
abbrev Left := Quiet (J a.2) × Tapes (J a.2) × (J a.2).Inner' (h a.2) × Flags (J a.2)
abbrev Right := Clerk J h a.2 × Ideal J h × Tape G × Unit
/-- The parties over the world with true values, with hidden masks under last digests. -/
def left : (c : (J a.2).Calls) → Left J h a → PMF ((J a.2).Answers c × Left J h a) :=
  under (under (watched (J a.2) (h a.2)).answer (keeps (J a.2).laws)) (quiet H a s (moved hid))
/-- The game with ideal batches. -/
def below : (c : ((World.plain H E).Q ⊕ G.Hash) ⊕ G.Ask (rule J h)) → Ideal J h × Tape G × Unit →
    PMF (Heard J h (.plain H E) c × Ideal J h × Tape G × Unit) :=
  let W : World := .plain H E
  let up (y : W.Q) := call (R := Two W.R (Engine.Hash.Ans (G := G))) (Sum.inl y)
  let oracle (z : G.Hash) := call (R := Two W.R Engine.Hash.Ans) (Sum.inr z)
  let hash (x : Bytes) := (W.hash x).via up
  under (under Env.closed.answer (keeps G.uniform))
    (front up oracle hash (a, image a.2 s) (parties (rule J h) cap oracle hash a s hid))
/-- The reduction over it. -/
def right : (c : (J a.2).Calls) → Right J h a → PMF ((J a.2).Answers c × Right J h a) :=
  under (below J h H E cap a s hid) (clerk (.plain H E) (a, image a.2 s))
def Left.start : Left J h a := (Quiet.start _, fun _ => none, first _ _)
def Right.start : Right J h a :=
  (⟨Inner'.start, none, [], 0, fun _ => [], fun _ _ => false, fun _ => Notes.start, .start _, fun _ _ _ => none, fun _ => none⟩,
    (Engine.Mem.start G _, Robust.State.start (Held.empty _), .start _), fun _ => none, ())

variable {J h a}
/-- A mark is set, or more than `cap` attempts went on. -/
def Bad (u : Left J h a) : Prop := u.2.2.2.clash ∨ u.2.2.2.missed ∨ cap < u.1.st.attempts

/-- Party `i` with the memory `p`, beside its books and notes at the reduction and its memory in the ideal game. -/
structure Beside (d : (J a.2).Desk (h a.2)) (k : Clerk J h a.2) (x : Ideal J h) (i : G.H) (p : (J a.2).Party) : Prop where
  salts : k.salts i = p.salts ∧ d.state.1.count ((J a.2).holder i) = p.salts
  waits : ∀ n, k.waits i n = true ↔ p.mind.joined n = some true
  books : List.Forall₂ (fun B B' : (J a.2).Book => B'.x = B.x ∧ B'.run = B.run ∧ B'.rid = B.rid ∧ B'.said = B.said ∧
    B'.out.map hollowOut = B.out.map hollowOut ∧ B'.req = B.req) p.books (k.books i)
  notes : k.notes i = p.notes
  record : ∀ (n : ℕ) (B : (J a.2).Book), p.books[n]? = some B → i ∉ G.corrupt ∧
    (∃ R ∈ d.state.1.records B.rid, R.x = B.x ∧ R.priv ((J a.2).holder i) ≠ none) ∧
    (∃ T ∈ x.2.1.batches[k.number i n]?, T.req = onBatch (k.number i) B.req) ∧ RunsOn d ((J a.2).holder i) B.run B.rid ∧
    (∀ o ∈ B.out, PassedOn d ((J a.2).holder i) B.rid o) ∧
    (p.mind.joined n = some true → ∀ o, d.state.1.stand ((J a.2).holder i) B.run ≠ .passed o) ∧
    ∀ (n' : ℕ) (B' : (J a.2).Book), p.books[n']? = some B' → B'.run = B.run → n' = n
  joined : ∀ rid R, d.state.1.records rid = some R → R.priv ((J a.2).holder i) ≠ none → ∃ B ∈ p.books, B.rid = rid
  minds : Minds (k.number i) p.books.length p.mind (x.2.1.party i)
  tasks : ∀ au, List.Forall₂ (fun u u' : Option G.Sight => match u, u' with
    | some u, some u' => Sights (k.number i) (mem p.books p.notes) u u'
    | none, none => True
    | _, _ => False) (p.notes.tasks au) (x.1.tasks au i)
  ended : List.Forall₂ (fun y y' : Refusal Γ × G.Dg × G.Seen => y'.1 = onRefusal (k.number i) y.1 ∧ y'.2.1 = y.2.1 ∧
    Seens (k.number i) (mem p.books p.notes) y.1.req y.1.name y.2.2 y'.2.2) p.notes.ended (x.1.ended i)
  usable : Usable p
/-- The seats `t'` follow the seats `t`, with entries and salts once these have shown. -/
def Seats (t t' : G.tallies.State) : Prop := ∀ g j, match t.seat g j, t'.seat g j with
  | some x, some x' => x'.frame = x.frame ∧ x'.root = x.root ∧ (x'.listed ↔ x.listed) ∧ ¬ x.gone ∧ ¬ x'.gone ∧
      (x.root ≠ none → x'.m = x.m ∧ x'.salt = x.salt)
  | none, none => True
  | _, _ => False

variable (a) in
/-- A run that has entered Release is closed. -/
def Closed (p : (J a.2).Party) : Prop := ∀ u ∈ p.mind.runs, u.live = true → ∀ c b,
  challenges (LowerBounds.Exact.fixedHash H) (a, image a.2 s) u.req u.view = pure c →
    u.req.step (fun b => scale (c b).2 (low (image a.2 s))) u.view ≠ .release b
/-- The state `st'` keeps the requests and results in the books of `st`, the requests of its runs, and its closed runs. -/
structure Grows (st st' : (J a.2).State) : Prop where
  known : st.known ≠ none → st'.known = st.known
  books : ∀ i (n : ℕ) (B : (J a.2).Book), (st.party i).books[n]? = some B →
    ∃ B' ∈ (st'.party i).books[n]?, B'.x = B.x ∧ B'.req = B.req ∧ (B.out ≠ none → B'.out = B.out)
  runs : ∀ i, ∀ u ∈ (st.party i).mind.runs, ∃ u' ∈ (st'.party i).mind.runs, u'.req = u.req ∧ (u.live = false → u' = u)

variable (a) in
/-- The view stays open, and a path from a first view reaches it. -/
def Walked (u : G.Sight) : Prop := u.Goes (image a.2 s) ∧ ∀ f : G.Fits, (⟨H, Γ, G, noRule, 0, a, s, f⟩ : Robust.Proof.Setup).Grown u

variable (a) in
/-- A path from a first view of a run leaves the entry. -/
def Ending (z : Refusal Γ × G.Dg × G.Seen) : Prop := ∀ f : G.Fits, let X : Robust.Proof.Setup := ⟨H, Γ, G, noRule, 0, a, s, f⟩
  ∃ u₀ u e y, X.Opening u₀ ∧ X.After u₀ u ∧ X.Takes u e y ∧ X.Shuts u e y z

/-- The two games stand side by side. -/
structure Rel (u : Left J h a) (v : Right J h a) : Prop where
  tape : v.2.2.1 = (fun z => u.2.1 (.inl z)) ∧ v.1.table = fun z => u.2.1 (.inr z)
  tidy : Tidy u.2.2.1 u.2.2.2
  desks : Desks u.2.2.1 v.1 v.2.1
  known : v.1.known = (u.1.st.known.bind fun k => u.1.known.map fun z => ((z.1, z.2, k.1), k.2)) ∧ (u.1.st.known = none ↔ u.1.known = none)
  said : v.1.said = u.1.said
  tally : v.2.1.2.2 = u.1.st.tally ∧ Seats u.1.st.tally v.1.tally
  party : ∀ i, Beside u.2.2.1.desk v.1 v.2.1 i (u.1.st.party i)
  key : ∀ l c w, Shares.Wire.batch c w = none → v.2.1.1.named l c w = u.1.st.known.elim 0 (·.2) l c w
  named : ∀ rid B g y, u.2.2.1.desk.state.1.records rid = some B → B.first = some (g, y) →
    v.2.1.1.passed (v.1.names.idxOf B.x) ∧ ∀ l c w, Shares.Wire.batch c w = some (v.1.names.idxOf B.x) →
      v.2.1.1.named l c w = (J a.2).spread (fun s o => y s o ((J a.2).holder l)) c w
  closed : ∀ i, Closed H a s (u.1.st.party i)
  walked : ∀ i au, (∀ o ∈ (u.1.st.party i).notes.tasks au, ∀ y ∈ o, Walked H a s y) ∧ ∀ o ∈ v.2.1.1.tasks au i, ∀ y ∈ o, Walked H a s y
  signed : ∀ m ∈ v.2.1.2.1.signed, u.1.st.Signed m
  given : ∀ y ∈ v.2.1.2.1.given, u.1.st.Given H a s y.1 y.2
  shut : ∀ i, (∀ z ∈ (u.1.st.party i).notes.ended, Ending H a s z) ∧ ∀ z ∈ v.2.1.1.ended i, Ending H a s z

/-! ## The claims -/

/-- A quantifier over all data of the two games. -/
def ForAll (P : ∀ {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (_ : ∀ A, (J A).D.Sound) (_ : Bytes → Out) (_ : Rho → Mat)
    (_ : ℕ) (_ : Rho × Mat) (_ : Pair) (_ : G.Streams), Prop) : Prop :=
  ∀ (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G) h H E cap a s hid, (J a.2).Fits a.2 → G.Fits → P J h H E cap a s hid

/-- The facts on the world with true values last, and marks stay set. -/
def TidyStays : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (h : J.D.Sound) (A : Mat),
  J.Fits A → ∀ (c : J.extra.Call) (w : J.Inner' h × Flags J), ∀ r ∈ (law (watch c w)).support,
    (w.2.clash → r.2.2.clash) ∧ (w.2.missed → r.2.2.missed) ∧ (Tidy w.1 w.2 → r.2.2.clash ∨ r.2.2.missed ∨
      (Tidy r.2.1 r.2.2 ∧ ((∀ i x p, c ≠ .inr (.start i x p)) → Moves c w.1.desk r.2.1.desk)))
/-- A call of the batches other than a start. -/
def EngineStep : Prop := ForAll fun J h H E cap a s hid =>
  ∀ (c : (J a.2).extra.Call) (w : (J a.2).Inner' (h a.2) × Flags (J a.2)) (k : Clerk J h a.2) (x : Ideal J h) (T : Tape _),
    (∀ i y p, c ≠ .inr (.start i y p)) → (∀ t t', c = .inr (.fix t t') → k.known ≠ none) → Tidy w.1 w.2 → Desks w.1 k x → Room cap w.1 k x →
    Coupled (fun r r' => r.2.2.clash ∨ r.2.2.missed ∨ (Alike c r.1 r'.1.1 ∧ Desks r.2.1 r'.1.2 r'.2.1 ∧ Still x r'.2.1 ∧
        r'.2.2.1 = T ∧ r'.1.2 = { k with inner := r'.1.2.inner })) 1 0
      (law (watch c w)) (lawWith (below J h H E cap a s hid) (k.engine (.plain H E) c) (x, T, ()))
/-- The party holds the sharing of the wire in the slot. -/
def Holds {J : Setup Γ G} (books : List J.Book) (c : Rg) (w : Wire c) (t : G.Sl) : Prop := ∀ b ∈ Shares.Wire.batch c w,
  ∃ B ∈ books[b]?, ∃ o ∈ B.out, ∃ y ∈ J.address c w, o.held (Setup.ring c) (y, J.slot t) ≠ none
/-- A party holds true points on its sharings of the wires that gave output, and reads the same streams at the labels of its batches. -/
def PointsTrue : Prop := ForAll fun J h H _ _ a s hid => ∀ (u : Left J h a) (v : Right J h a), Rel H s u v → ∀ i,
  let books := (u.1.st.party i).books
  let t := moved hid u.1.st i
  let t' := hid.mix v.2.1.1.streams
  (∀ c w n, Sure books c w → Holds books c w n → points books (u.1.st.key a s i) c w n =
    wires (Shares.Wire.value a.2 s v.2.1.2.1.values) v.2.1.1.named i c (onWire (v.1.number i) c w) n) ∧
  (∀ (n : ℕ) (B : (J a.2).Book), books[n]? = some B → B.out ≠ none → ∀ j,
    let x := (mem (ρ := noRule) books Notes.start).tag (n, j)
    v.2.1.1.tag (v.1.number i n, j) = x ∧ t.mask x = t'.mask x ∧ ∀ e, t.blind (x, e) = t'.blind (x, e)) ∧
  (u.1.st.known ≠ none → t.word = t'.word ∧ t.tally = t'.tally) ∧ (books ≠ [] → u.1.st.known ≠ none)
/-- No party is ready on two batches with one last digest. -/
def Once : Prop := ForAll fun J h H _ _ a s _ => ∀ (u : Left J h a) (v : Right J h a), Rel H s u v → ¬ Twice u.1.st
/-- Signed messages and given pairs stay so, and the count of attempts does not fall. -/
def MarksStay : Prop := ForAll fun {_ _} J _ H _ _ a s _ => ∀ st st' : (J a.2).State, Grows st st' →
  st.attempts ≤ st'.attempts ∧ ((∀ i, Usable (st.party i) ∧ Closed H a s (st.party i) ∧
    ((st.party i).books ≠ [] → st.known ≠ none)) → (∀ m, st.Signed m → st'.Signed m) ∧ ∀ m σ, st.Given H a s m σ → st'.Given H a s m σ)
/-- The points of the honest online parties on the response fix its value, the ideal game has room for what was joined, and a start in the ideal
game is a start of the party. -/
def ResponseTrue : Prop := ForAll fun {Γ G} J h H _ cap a s _ => ∀ (u : Left J h a) (v : Right J h a), Rel H s u v →
  (u.1.st.attempts ≤ cap → Room cap u.2.2.1 v.1 v.2.1) ∧
  ∀ (i : G.H) (l : List G.Lay), ∀ y ∈ (u.1.st.party i).mind.runs,
    let r := onRun (v.1.number i) y.req
    let named := (mem (ρ := noRule) (u.1.st.party i).books Notes.start).naming y.req l
    (∀ j ∉ G.corrupt, (∃ z ∈ (v.2.1.2.1.party j).runs, z.req = r) → ∃ x, u.1.st.Ran j named x) ∧
    ∀ (b : ℕ) (c : Chal), b < r.attempts.length → Sent G.corrupt v.2.1.2.1 r [] →
      ∃ x : G.H → Request Γ, (∀ j ∈ r.O \ G.corrupt, u.1.st.Ran j named (x j)) ∧ ∀ k, G.slotsQ.decode (r.O \ G.corrupt)
        (fun j => response (u.1.st.party j).books a.2 (points (u.1.st.party j).books (u.1.st.key a s j)) (x j) b c k) (r.slot b) =
          (modq (v.2.1.2.1.values.nonce (r.name b)) + scale c (modq s.1)) k
/-- One call of the forger, among those that `pick` marks. -/
def StepOn (pick : ∀ {Γ : Profile} {G : Engine Γ} {J : Setup Γ G}, J.Calls → Prop) : Prop := ForAll fun J h H E cap a s hid =>
  ∀ (c : (J a.2).Calls) (u : Left J h a) (v : Right J h a), pick c → Rel H s u v → ¬ Bad cap u →
    Coupled (fun r r' => Bad cap r.2 ∨ (r'.1 = r.1 ∧ Rel H s r.2 r'.2)) 1 0 (left J h H a s hid c u) (right J h H E cap a s hid c v)
/-- The start of a batch. -/
def StepStart : Prop := StepOn fun | .inr (.start ..) => True | _ => False
/-- The oracles, the known streams, salts, and the acts and ends of a batch. -/
def StepBatch : Prop := StepOn fun
  | .inl _ | .inr (.fix ..) | .inr (.draw _) | .inr (.root ..) | .inr (.list ..) | .inr (.round ..) | .inr (.ready ..) | .inr (.opens ..)
  | .inr (.pads ..) | .inr (.entry ..) | .inr (.fail ..) => True
  | _ => False
/-- Asks on items. -/
def StepItem : Prop := StepOn fun
  | .inr (.approve ..) | .inr (.closeRun ..) | .inr (.closeAttempt ..) | .inr (.drop ..) | .inr (.restart _) => True
  | _ => False
/-- The acts of a run or an audit. -/
def StepRun : Prop := StepOn fun | .inr (.run ..) | .inr (.audit ..) | .inr (.reply ..) => True | _ => False
/-- Accounts and answers. -/
def StepAccount : Prop := StepOn fun | .inr (.account ..) | .inr (.answer ..) => True | _ => False
/-- All calls. -/
def Steps : Prop := StepOn fun _ => True
/-- A bad state stays bad. -/
def Stays : Prop := ForAll fun J h H _ cap a s hid => ∀ (c : (J a.2).Calls) (u : Left J h a), Bad cap u →
  ∀ r ∈ (left J h H a s hid c u).support, Bad cap r.2
/-- The first states stand side by side. -/
def Starts : Prop := ForAll fun J h H _ _ a s _ => Rel H s (Left.start J h a) (Right.start J h a)
end ExactSeeds.Robust.Join.Proof
