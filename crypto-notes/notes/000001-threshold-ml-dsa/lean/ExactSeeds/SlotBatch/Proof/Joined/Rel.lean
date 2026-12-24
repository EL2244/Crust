import ExactSeeds.SlotBatch.Proof.Joined.RelDesk
import Common.Tools.Coupled
import ExactSeeds.SlotRuns.Proof.Base
/-! # The game over the world with true values, beside the reduction over the game with ideal batches -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine Rg Wire)
open SlotRuns.Engine (front parties memory wires message toward)
open SeedEngine.Setting (Call)
open LowerBounds.Exact (law)

variable {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (H : Bytes → Out) (E : Rho → Mat)
  (C : Finset G.H) (cap : ℕ) (a : Rho × Mat) (s : Pair) (hid : G.Streams)

/-- The table of the oracle of runs. -/
abbrev Tape (G : Engine Γ) := (z : G.Hash) → Option z.Ans
abbrev Left := (J a.2).State × Tape G × (J a.2).Inner (h a.2) × Flags (J a.2)
abbrev Right := Clerk J h a.2 × Ideal J h × Tape G × Unit
/-- The parties over the world with true values, with hidden masks under last digests. -/
def left : (c : (J a.2).Calls) → Left J h a → PMF ((J a.2).Answers c × Left J h a) :=
  under (under (watched (J a.2) (h a.2)).answer (keeps G.uniform)) (host H C a s (moved C hid))
/-- The game with ideal batches. -/
def below : (c : ((World.plain H E).Q ⊕ G.Hash) ⊕ G.Ask (rule J h)) → Ideal J h × Tape G × Unit →
    PMF (Told J h (.plain H E) c × Ideal J h × Tape G × Unit) :=
  let W : World := .plain H E
  let up (y : W.Q) := call (R := Two W.R (Engine.Hash.Ans (G := G))) (Sum.inl y)
  let hash (x : Bytes) := (W.hash x).via up
  under (under Env.closed.answer (keeps G.uniform))
    (front up (fun z => call (R := Two W.R Engine.Hash.Ans) (Sum.inr z)) hash (a, image a.2 s) (parties (rule J h) C cap hash a s hid))
/-- The reduction over it. -/
def right : (c : (J a.2).Calls) → Right J h a → PMF ((J a.2).Answers c × Right J h a) :=
  under (below J h H E C cap a s hid) (clerk (.plain H E))
def Left.start : Left J h a := (State.start _, fun _ => none, first _ _)
def Right.start : Right J h a :=
  (⟨Inner.start, none, [], 0, fun _ => [], fun _ _ => false⟩, (Engine.Mem.start G _, Protocol.State.start (Held.empty _)), fun _ => none, ())

variable {J h a}
/-- A mark is set, or more than `cap` attempts went on. -/
def Bad (u : Left J h a) : Prop := u.2.2.2.clash ∨ u.2.2.2.missed ∨ cap < u.1.attempts C

/-- Party `i` with the memory `p`, beside its books at the reduction and its memory in the ideal game. -/
structure Beside (t : Vec 6 Fq) (d : (J a.2).Desk (h a.2)) (k : Clerk J h a.2) (x : Ideal J h) (i : G.H) (p : (J a.2).Party) : Prop where
  salts : k.salts i = p.salts ∧ d.state.1.count ((J a.2).holder i) = p.salts
  waits : ∀ n, k.waits i n = true ↔ p.mind.joined n = some true
  books : List.Forall₂ (fun B B' : (J a.2).Book => B'.x = B.x ∧ B'.run = B.run ∧ B'.rid = B.rid ∧
    B'.out.map hollowOut = B.out.map hollowOut ∧ B'.req = onBatch (k.number i) B.req) p.books (k.books i)
  record : ∀ (n : ℕ) (B : (J a.2).Book), p.books[n]? = some B → i ∉ C ∧
    (∃ R ∈ d.state.1.records B.rid, R.x = B.x ∧ R.priv ((J a.2).holder i) ≠ none) ∧
    (∃ T ∈ x.2.batches[k.number i n]?, T.req = onBatch (k.number i) B.req) ∧ RunsOn d ((J a.2).holder i) B.run B.rid ∧
    (∀ o ∈ B.out, PassedOn d ((J a.2).holder i) B.rid o) ∧
    (p.mind.joined n = some true → ∀ o, d.state.1.stand ((J a.2).holder i) B.run ≠ .passed o) ∧
    ∀ (n' : ℕ) (B' : (J a.2).Book), p.books[n']? = some B' → B'.run = B.run → n' = n
  joined : ∀ rid R, d.state.1.records rid = some R → R.priv ((J a.2).holder i) ≠ none → ∃ B ∈ p.books, B.rid = rid
  minds : Minds (k.number i) p.books.length p.mind (x.2.party i)
  sights : List.Forall₂ (fun u u' : Option (Bool × G.Sight) => match u, u' with
    | some u, some u' => u'.1 = u.1 ∧ Sights (k.number i) t p.mem u.2 u'.2
    | none, none => True
    | _, _ => False) p.sights (x.1.runs i)
  usable : Usable p

variable (a) in
/-- A run that has sent Release is closed. -/
def Closed (p : (J a.2).Party) : Prop := ∀ u ∈ p.mind.runs, u.live = true → ∀ c b,
  Protocol.challenges Γ (LowerBounds.Exact.fixedHash H) (a, image a.2 s) u.req u.view = pure c →
    step Γ u.req (fun b => scale (c b).2 (low (image a.2 s))) u.view ≠ .release b
/-- The state `st'` keeps the requests and results in the books of `st`, the requests of its runs, and its closed runs. -/
structure Grows (st st' : (J a.2).State) : Prop where
  known : st.known ≠ none → st'.known = st.known
  books : ∀ i (n : ℕ) (B : (J a.2).Book), (st.party i).books[n]? = some B →
    ∃ B' ∈ (st'.party i).books[n]?, B'.x = B.x ∧ B'.req = B.req ∧ (B.out ≠ none → B'.out = B.out)
  runs : ∀ i, ∀ u ∈ (st.party i).mind.runs, ∃ u' ∈ (st'.party i).mind.runs, u'.req = u.req ∧ (u.live = false → u' = u) ∧
    (u.sent = true → u'.sent = true)

variable (a) in
/-- The view goes on, and a path from a first view reaches it. -/
def Walked (u : G.Sight) : Prop := u.Goes (image a.2 s) ∧
  ∀ (C : Finset G.H) (k : ℕ) (f : G.Fits C k), (⟨H, Γ, G, noRule, C, 0, k, a, s, f⟩ : SlotRuns.Proof.Setup).Grown u

/-- The two games stand side by side. -/
structure Rel (u : Left J h a) (v : Right J h a) : Prop where
  tape : v.2.2.1 = u.2.1
  tidy : Tidy u.2.2.1 u.2.2.2
  desks : Desks u.2.2.1 v.1 v.2.1
  known : v.1.known = u.1.known.map (·.1)
  party : ∀ i, Beside C (image a.2 s) u.2.2.1.desk v.1 v.2.1 i (u.1.party i)
  key : ∀ l c w, Wire.batch c w = none → v.2.1.1.named l c w = u.1.known.elim 0 (·.2) l c w
  named : ∀ rid B g y, u.2.2.1.desk.state.1.records rid = some B → B.first = some (g, y) →
    v.2.1.1.passed (v.1.names.idxOf B.x) ∧ ∀ l c w, Wire.batch c w = some (v.1.names.idxOf B.x) →
      v.2.1.1.named l c w = (J a.2).spread (fun s o => y s o ((J a.2).holder l)) c w
  closed : ∀ i, Closed H a s (u.1.party i)
  walked : ∀ i, (∀ o ∈ (u.1.party i).sights, ∀ y ∈ o, Walked H a s y.2) ∧ ∀ o ∈ v.2.1.1.runs i, ∀ y ∈ o, Walked H a s y.2
  signed : ∀ m ∈ v.2.1.2.signed, u.1.Signed C m
  given : ∀ y ∈ v.2.1.2.given, u.1.Given H C a s y.1 y.2

variable (J h a)
/-- The premises that the steps read. -/
structure Set (k : ℕ) : Prop where
  batches : (J a.2).Fits a.2 C k
  runs : G.Fits C k

/-! ## The claims -/

/-- A quantifier over all data of the two games. -/
def ForAll (P : ∀ {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (_ : ∀ A, (J A).D.Sound) (_ : Bytes → Out) (_ : Rho → Mat)
    (_ : Finset G.H) (_ : ℕ) (_ : Rho × Mat) (_ : Pair) (_ : G.Streams), Prop) : Prop :=
  ∀ (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G) h H E (C : Finset G.H) cap a s hid k, Set J C a k → P J h H E C cap a s hid

/-- The facts on the world with true values last, and marks stay set. -/
def TidyStays : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (h : J.D.Sound) (A : Mat) (C : Finset G.H) (k : ℕ),
  J.Fits A C k → ∀ (c : J.E.Call) (w : J.Inner h × Flags J), ∀ r ∈ (law (watch c w)).support,
    (w.2.clash → r.2.2.clash) ∧ (w.2.missed → r.2.2.missed) ∧ (Tidy w.1 w.2 → r.2.2.clash ∨ r.2.2.missed ∨
      (Tidy r.2.1 r.2.2 ∧ ((∀ i x p, c ≠ .start i x p) → Moves c w.1.desk r.2.1.desk)))
/-- A call of the engine other than a start. -/
def EngineStep : Prop := ForAll fun J h H E C cap a s hid =>
  ∀ (c : (J a.2).E.Call) (w : (J a.2).Inner (h a.2) × Flags (J a.2)) (k : Clerk J h a.2) (x : Ideal J h) (T : Tape _),
    (∀ i y p, c ≠ .start i y p) → (∀ t, c = .fix t → k.known ≠ none) → Tidy w.1 w.2 → Desks w.1 k x → Room C cap w.1 k x →
    Coupled (fun r r' => r.2.2.clash ∨ r.2.2.missed ∨ (Alike c r.1 r'.1.1 ∧ Desks r.2.1 r'.1.2 r'.2.1 ∧ Still x r'.2.1 ∧
        r'.2.2.1 = T ∧ r'.1.2 = { k with inner := r'.1.2.inner })) 1 0
      (law (watch c w)) (lawWith (below J h H E C cap a s hid) (k.engine (.plain H E) c) (x, T, ()))
/-- A party holds true points on its sharings of the wires that gave output, and reads the same streams at the labels of its passes. -/
def PointsTrue : Prop := ForAll fun J h H _ C _ a s hid => ∀ (u : Left J h a) (v : Right J h a), Rel H C s u v → ∀ i,
  (∀ c w n, Sure (u.1.party i).books c w → Holds (u.1.party i).books c w n →
    u.1.points a s i c w n = wires (Wire.value a.2 s v.2.1.2.values) v.2.1.1.named (some i) c (onWire (v.1.number i) c w) n) ∧
  (∀ (n : ℕ) (B : (J a.2).Book), (u.1.party i).books[n]? = some B → B.out ≠ none → ∀ j,
    let x := (u.1.party i).mem.tag (n, j)
    v.2.1.1.tag (v.1.number i n, j) = x ∧ (moved C hid u.1 i).mask x = (hid.mix C v.2.1.1.streams).mask x ∧
      (moved C hid u.1 i).blind x = (hid.mix C v.2.1.1.streams).blind x) ∧
  (u.1.known ≠ none → (moved C hid u.1 i).pad = (hid.mix C v.2.1.1.streams).pad ∧
    (moved C hid u.1 i).verdict = (hid.mix C v.2.1.1.streams).verdict ∧ (moved C hid u.1 i).mac = (hid.mix C v.2.1.1.streams).mac ∧
    (moved C hid u.1 i).cover = (hid.mix C v.2.1.1.streams).cover) ∧
  ((u.1.party i).books ≠ [] → u.1.known ≠ none)
/-- Signed messages and given pairs stay so, and the count of attempts does not fall. -/
def MarksStay : Prop := ForAll fun {_ _} J _ H _ C _ a s _ => ∀ st st' : (J a.2).State, Grows st st' →
  st.attempts C ≤ st'.attempts C ∧ ((∀ i, Usable (st.party i) ∧ Closed H a s (st.party i) ∧
    ((st.party i).books ≠ [] → st.known ≠ none)) → (∀ m, st.Signed C m → st'.Signed C m) ∧
      ∀ m σ, st.Given H C a s m σ → st'.Given H C a s m σ)
/-- The points of the honest online parties on the response fix its value, and the ideal game has room for what was joined. -/
def ResponseTrue : Prop := ForAll fun {Γ G} J h H _ C cap a s _ => ∀ (u : Left J h a) (v : Right J h a), Rel H C s u v →
  (u.1.attempts C ≤ cap → Room C cap u.2.2.1 v.1 v.2.1) ∧
  ∀ (i : G.H) (l : G.Plan) (b : ℕ) (c : Chal), ∀ y ∈ (u.1.party i).mind.runs, Admits (u.1.party i).books y.req l →
    let r := onRun (v.1.number i) y.req
    b < r.attempts.length → Protocol.Started Γ C v.2.1.2 r.O r →
    ∃ x : G.H → RunReq Γ.N, (∀ j ∈ r.O \ C, u.1.Ran j (v.2.1.1.naming r l) (x j) ∧ Admits (u.1.party j).books (x j) l) ∧ ∀ k,
      ∑ n, ∑ j ∈ r.O \ C, G.ptsQ.weight (G.slotsQ.a n) (r.O \ C) j *
          (u.1.party j).response a.2 (u.1.points a s j) (x j) l b c k n =
        (modq (v.2.1.2.values.nonce (r.attempts.getD b default)) + scale c (modq s.1)) k
/-- One call of the forger, among those that `pick` marks. -/
def StepOn (pick : ∀ {Γ : Profile} {G : Engine Γ} {J : Setup Γ G}, J.Calls → Prop) : Prop := ForAll fun J h H E C cap a s hid =>
  ∀ (c : (J a.2).Calls) (u : Left J h a) (v : Right J h a), pick c → Rel H C s u v → ¬ Bad C cap u →
    Coupled (fun r r' => Bad C cap r.2 ∨ (r'.1 = r.1 ∧ Rel H C s r.2 r'.2)) 1 0
      (left J h H C a s hid c u) (right J h H E C cap a s hid c v)
/-- The start of a batch. -/
def StepStart : Prop := StepOn fun | .inr (.start ..) => True | _ => False
/-- The oracles, the known streams, salts, and the rounds and ends of a batch. -/
def StepBatch : Prop := StepOn fun
  | .inl _ | .inr (.fix ..) | .inr (.draw _) | .inr (.join ..) | .inr (.round ..) | .inr (.verdict ..) | .inr (.fail ..) => True
  | _ => False
/-- Asks on items. -/
def StepItem : Prop := StepOn fun
  | .inr (.approve ..) | .inr (.closeRun ..) | .inr (.closeAttempt ..) | .inr (.drop ..) | .inr (.restart _) => True
  | _ => False
/-- The acts of a run. -/
def StepRun : Prop := StepOn fun | .inr (.run ..) | .inr (.approved ..) | .inr (.reply ..) => True | _ => False
/-- All calls. -/
def Steps : Prop := StepOn fun _ => True
/-- A bad state stays bad. -/
def Stays : Prop := ForAll fun J h H _ C cap a s hid => ∀ (c : (J a.2).Calls) (u : Left J h a), Bad C cap u →
  ∀ r ∈ (left J h H C a s hid c u).support, Bad C cap r.2
/-- The first states stand side by side. -/
def Starts : Prop := ForAll fun J h H _ C _ a s _ => Rel H C s (Left.start J h a) (Right.start J h a)
end ExactSeeds.SlotBatch.Joined.Proof
