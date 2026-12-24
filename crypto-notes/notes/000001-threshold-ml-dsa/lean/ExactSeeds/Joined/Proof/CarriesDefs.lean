import ExactSeeds.Joined.Statement.Carries
import ExactSeeds.Joined.Proof.SignsDefs
/-! # A second batch on a carried part: the states between the steps, and the steps of the proof -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry
open Classical Finset Function Common Setup
open Shares (Engine)
open Shares.Proof (signedOnly)
open SeedEngine.Setting (real)
open ExactSeeds.Proof.Runs (Scene laid output)
open LowerBounds.Exact (law)
open scoped ENNReal

section One
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (x : J.Session) (z : J.Second)
/-- The output, with the last digests of the batches. -/
def whole (H : Bytes → Out) (pk : Online.Key) : J.Caller (J.E.Dg × Option J.E.Dg × Option Sig) := do
  let (rid, g) ← x.opening
  let (o, v) ← x.firstRun H pk g
  if v.length = 3 then x.again z rid g >>= fun g' => (fun o => (g, some g', o)) <$> x.secondRun H pk z g g' else pure (g, none, o)
/-- All preparers have taken their batch `b`. -/
def StartedAt (b : ℕ) (st : J.State) : Prop := ∀ j ∈ J.preparers x.y, b < (st.party j).books.length
/-- All preparers have passed their batch `b` with the last digest `g`. -/
def PassedAt (b : ℕ) (g : J.E.Dg) (st : J.State) : Prop :=
  ∀ j ∈ J.preparers x.y, ∃ B ∈ (st.party j).books[b]?, ∃ o ∈ B.out, o.digest = g
/-- The first batch passed, and so did the second one if all took it. -/
def Fine (g : J.E.Dg) (g' : Option J.E.Dg) (st : J.State) : Prop :=
  PassedAt x 0 g st ∧ ∀ d ∈ g', StartedAt x 1 st → PassedAt x 1 d st
/-- The request of the second batch as the rules read it. -/
def secondOf : BatchReq Γ.N :=
  ⟨J.preparers x.y, if Γ.fixed then some x.O else none, z.r.kept, z.r.fresh, z.r.gates, [((0, 0), (1, 0))]⟩
/-- All preparers have passed one batch, with the name `rid` and the last digest `g`. -/
def One (rid g : J.E.Dg) (st : J.State) : Prop :=
  OneInput x st ∧ Passed x g st ∧ ∀ j, ∀ B ∈ (st.party j).books, B.rid = rid
/-- The kept part is bound to the attempt, if this gave output. -/
def Tied (st : J.State) : Prop := ∀ j B, (st.party j).books = [B] → ∀ o ∈ B.out, J.gives B.x o.shown .low 0 →
  (st.party j).mind.hold .kept (0, 0) = .bound (0, 0)
/-- The memories after a first run that closed at its low part. -/
structure Closed (st : J.State) : Prop where
  runs : ∀ j, ∀ w ∈ (st.party j).mind.runs, w.req = x.request ∧ w.live = false ∧ w.view.length = 3
  online : ∀ j ∈ x.O, (st.party j).mind.runs.length = 1 ∧ (st.party j).sights.length = 1 ∧
    (Γ.approval = true → (x.msg, x.O, x.S) ∈ (st.party j).mind.tokens)
  approves : ∀ j ∈ x.S, x.msg ∈ (st.party j).mind.approves
  gates : ∀ j ∈ J.preparers x.y, ∀ i < x.y.r.gates, (st.party j).mind.hold .gate (0, i) = .free
/-- The kept part is free at the online parties, and the other preparers may close the attempt. -/
def Frees (st : J.State) : Prop := ∀ j ∈ J.preparers x.y, (st.party j).mind.joined 1 = none ∧
  (st.party j).mind.joined 0 ≠ some true ∧ if j ∈ x.O then (st.party j).mind.hold .kept (0, 0) = .free
    else (st.party j).mind.ready (0, 0) = true ∧ (st.party j).mind.hold .kept (0, 0) = .bound (0, 0)
/-- The books after the second batch: the first book stands, and all second books hold one input, which names the second order. -/
def Two (rid g : J.E.Dg) (st : J.State) : Prop := ∃ name name', J.order name = some x.y ∧ J.order name' = some (z.y rid) ∧ ∀ j,
  (j ∉ J.preparers x.y → (st.party j).books = []) ∧ (j ∈ J.preparers x.y → ∃ B l, (st.party j).books = B :: l ∧ l.length ≤ 1 ∧
    B.x = name ∧ B.rid = rid ∧ B.req = batchOf x ∧ (∃ o ∈ B.out, o.digest = g) ∧ ∀ B' ∈ l, B'.x = name' ∧ B'.req = secondOf x z ∧
      ∀ o ∈ B'.out, J.gives B'.x o.shown .low 0 → (st.party j).mind.ready (1, 0) = true)
end One

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} (H : Bytes → Out)
  (C : Finset G.H) (cap : ℕ) {a : Rho × Mat} (s : Pair) (x : (J a.2).Session) (z : (J a.2).Second)
/-- Nothing was given, the message alone is signed, no place was read with an error, and late calls of the oracle of runs are new. -/
def Marked (v : Right J h a) : Prop := (v.2.1.2.errors = fun _ _ => none) ∧ v.2.1.2.given = [] ∧ (∀ m ∈ v.2.1.2.signed, m = x.msg) ∧
  x.msg ∈ v.2.1.2.signed ∧ ∀ r g e, 4 < r → v.2.2.1 (.chain r g e) = none
/-- Each preparer holds the outputs under the last digest `g` in the world with true values. -/
def Holding (g : (J a.2).E.Dg) (u : Left J h a) : Prop :=
  ∀ j ∈ (J a.2).preparers x.y, u.2.2.1.desk.state.1.holds ((J a.2).holder j) g
/-- The two games after a first run that closed at its low part, with the values `w`. -/
structure Between (rid g : (J a.2).E.Dg) (w : Held (rule J h)) (u : Left J h a) (v : Right J h a) : Prop where
  rel : Rel H C s u v
  one : One x rid g u.1
  closed : Closed x u.1
  frees : Frees x u.1
  holding : Holding x g u
  batches : ∃ spoiled passed, v.2.1.2.batches = [⟨batchOf x, true, spoiled, passed⟩]
  values : v.2.1.2.values = w
  marked : Marked x v
/-- The ideal game after the second batch, where `w` holds the values after the first. -/
structure Redrawn (w : Held (rule J h)) (v : Right J h a) : Prop where
  batches : ∃ T l, v.2.1.2.batches = T :: l ∧ T.req = batchOf x ∧ T.going = true ∧ l.length ≤ 1 ∧ ∀ T' ∈ l, T'.req = secondOf x z ∧
    (T'.going = true → v.2.1.2.owner (0, 0) = some (1, 0) ∧ ∃ named kp f m ω ζ,
      v.2.1.2.values = laid (scene J h H C cap a s) (secondOf x z) 1 named w kp f m ω ζ)
  marked : Marked x v
/-- The second batch went on and was not spoiled. Then the worth is `V` of the values if its attempt gives output, and else `V₀`. -/
def worthAfter (rid : (J a.2).E.Dg) (V : Held (rule J h) → ℝ≥0∞) (V₀ : ℝ≥0∞) (v : Right J h a) : ℝ≥0∞ :=
  ⨆ (r) (_ : r ≠ rid) (B ∈ v.1.inner.desk.state.1.records r) (y ∈ v.1.inner.desk.state.2 r) (_ : ¬ B.spoiled)
    (_ : ∃ T ∈ v.2.1.2.batches[1]?, T.going = true), if y.2 .low 0 then V v.2.1.2.values else V₀
/-- The values of the first batch, with the slots of its parts. -/
def Laid (w : Held (rule J h)) : Prop := ∃ (named : ℕ → Vec 6 ℤ), ∃ kp f m ω ζ, (∀ g p, 0 ≤ named g p ∧ named g p ≤ Γ.f * 1023) ∧
  w = laid (scene J h H C cap a s) (batchOf x) 0 named (Held.empty _) kp f m ω ζ
/-- The attempt has a mark in its low part. -/
def Early (w : Held (rule J h)) : Prop := unmarked x.request [(scene J h H C cap a s).φ0 x.request w] = []

/-! ## The steps -/

/-- A quantifier over sessions with a second batch. -/
def Both (P : ∀ {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (_ : ∀ A, (J A).D.Sound) (_ : Bytes → Out) (_ : Rho → Mat)
    (_ : Finset G.H) (a : Rho × Mat) (_ : Pair) (_ : G.Streams) (_ : (J a.2).Session) (_ : (J a.2).Second), Prop) : Prop :=
  ForAll fun {Γ _} J h H E C _ a s hid => ∀ (x : (J a.2).Session) (z : (J a.2).Second) l e, x.Fits C 1 → z.Fits x l e → Γ.carry = true →
    P J h H E C a s hid x z

/-- On the real engine both batches pass, but for a coin that meets a node or a digest that meets one of the first batch. -/
def RealCarried : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (C : Finset G.H) (a : Rho × Mat) (s : Pair)
    (x : J.Session) (z : J.Second) (k' l : ℕ) (e : ℝ≥0∞), J.Fits a.2 C k' → G.Fits C k' → x.Fits C 1 → z.Fits x l e →
  mean ((real J.X).law (play H C a s (whole x z H (a, image a.2 s)))) (fun r => ind (¬ Fine x r.1.1 r.1.2.1 r.2)) ≤
    (Prep.Design.program x.y).nodeChance + e + (l + 1 : ℕ) / (Fintype.card J.E.Dg : ℝ≥0∞)
/-- After the first batch all books hold its name, and those that passed hold its outputs. -/
def Opens : Prop := Both fun J h H _ C a s hid x _ =>
  ∀ r ∈ (lawWith (left J h H C a s hid) x.opening (Left.start J h a)).support,
    (∀ j, ∀ B ∈ (r.2.1.party j).books, B.rid = r.1.1) ∧ (Passed x r.1.2 r.2.1 → Holding x r.1.2 r.2)
/-- After the first batch the kept part is bound. -/
def Ties : Prop := Both fun J _ H _ C a s hid x _ =>
  Leaves (fun r => Tied r.2) (x.prepare.serve (host H C a s (moved C hid)) (State.start (J a.2)))
/-- All preparers take the second batch, unless a mark is set. -/
def Takes : Prop := Both fun J h H _ C a s hid x z => ∀ rid g w (u : Left J h a) (v : Right J h a), Between H C s x rid g w u v →
  ¬ Bad C 2 u → ∀ r ∈ (lawWith (left J h H C a s hid) (x.again z rid g) u).support, Bad C 2 r.2 ∨ StartedAt x 1 r.2.1
/-- The memories after the second batch, on all answers of the engine. -/
def Shapes : Prop := Both fun J _ H _ C a s hid x z => ∀ rid g (st : (J a.2).State), One x rid g st → Closed x st → Frees x st →
  Leaves (fun r => Two x z rid g r.2 ∧ Closed x r.2) ((x.again z rid g).serve (host H C a s (moved C hid)) st)
/-- Uniform openings decide whether the second attempt gives output, and the values are drawn afterwards. -/
def PageLater : Prop := Both fun {Γ _} J h H E C a s hid x z => ∀ rid g w (u : Left J h a) (v : Right J h a),
  Between H C s x rid g w u v →
  (∀ r ∈ (lawWith (right J h H E C 2 a s hid) (x.again z rid g) v).support, Redrawn H C 2 s x z w r.2) ∧
  ∀ (V : Held (rule J h) → ℝ≥0∞) (V₀ V₁ : ℝ≥0∞), (∀ y (named : ℕ → Vec 6 ℤ), (∀ g p, 0 ≤ named g p ∧ named g p ≤ Γ.f * 1023) →
    mean (law ((scene J h H C 2 a s).vals.go 1 (secondOf x z) y named w)) V ≤ V₁) →
    mean (lawWith (right J h H E C 2 a s hid) (x.again z rid g) v) (fun r => worthAfter rid V V₀ r.2) ≤
      mean (Batch.openings (J a.2).D.batch z.r) fun o => if o.Gives (J a.2).D.batch 0 z.r .low 0 then V₁ else V₀
/-- The first run gives what the values fix, and it ends after three replies exactly if the low part has a mark. -/
def RunFirst : Prop := Both fun {_ G} J h H _ C a s hid x _ => ∀ rid g (u : Left J h a) (v : Right J h a),
  Rel H C s u v → Prepared x u.1 → (u.2.1 = fun _ => none) → One x rid g u.1 → Holding x g u → AllGive 1 u.1 → Tied u.1 →
  Drawn J h H C 2 s x v.2.1.2 →
  mean (lawWith (left J h H C a s hid) (x.firstRun H (a, image a.2 s) g) u) (fun r => ind (¬ Bad C 2 r.2 ∧ ¬
    if Early H C 2 s x v.2.1.2.values then r.1.2.length = 3 ∧ ∃ v', Between H C s x rid g v.2.1.2.values r.2 v'
    else r.1.2.length ≠ 3 ∧
      result H C a s r.1.1 r.2.1 = signedOnly x.msg (output (E := scene J h H C 2 a s) x.request v.2.1.2.values))) ≤
    if Early H C 2 s x v.2.1.2.values then 0 else .ofReal G.nodeChance
/-- The second run gives what the values fix if its attempt gave output, and else the parties refuse it. -/
def RunSecond : Prop := Both fun {_ G} J h H _ C a s hid x z => ∀ rid g g' w (u : Left J h a) (v : Right J h a),
  Rel H C s u v → Two x z rid g u.1 → Closed x u.1 → PassedAt x 1 g' u.1 → Laid H C 2 s x w → Redrawn H C 2 s x z w v →
  ∀ gives : Prop, (∀ j, ∀ B ∈ (u.1.party j).books[1]?, ∀ o ∈ B.out, (J a.2).gives B.x o.shown .low 0 ↔ gives) →
  mean (lawWith (left J h H C a s hid) (x.secondRun H (a, image a.2 s) z g g') u) (fun r => ind (¬ Bad C 2 r.2 ∧
    result H C a s r.1 r.2.1 ≠ signedOnly x.msg
      (if gives then output (E := scene J h H C 2 a s) x.repeated v.2.1.2.values else none))) ≤ .ofReal G.nodeChance
/-- The outputs on the values of both batches have the law of the steps on true values. -/
def Outputs : Prop := Both fun {Γ _} J h H _ C a s _ x z => size s.1 ≤ 4 → size s.2 ≤ 4 → ∀ φ : Option Sig → ℝ≥0∞,
  let E := scene J h H C 2 a s
  ∃ V₁ : Held (rule J h) → ℝ≥0∞, (∀ w, Laid H C 2 s x w → ∀ y (named : ℕ → Vec 6 ℤ), (∀ g p, 0 ≤ named g p ∧ named g p ≤ Γ.f * 1023) →
      mean (law (E.vals.go 1 (secondOf x z) y named w)) (fun w' => φ (output (E := E) x.repeated w')) ≤ V₁ w) ∧
    ∀ (gives : Prop) y (named : ℕ → Vec 6 ℤ), (∀ g p, 0 ≤ named g p ∧ named g p ≤ Γ.f * 1023) →
      mean (law (E.vals.go 0 (batchOf x) y named (Held.empty _))) (fun w => if Early H C 2 s x w then (if gives then V₁ w else φ none)
        else φ (output (E := E) x.request w)) ≤
      mean (law (if gives then Completes.carried (LowerBounds.Exact.fixedHash H) Γ.σ Γ.setting.B a.2 s (E.mu x.msg) 0
        else Completes.cappedPass (LowerBounds.Exact.fixedHash H) Γ.σ a.2 s (E.mu x.msg))) φ
end ExactSeeds.Joined.Proof.Carry
