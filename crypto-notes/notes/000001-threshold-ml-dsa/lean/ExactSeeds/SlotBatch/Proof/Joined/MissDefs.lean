import ExactSeeds.SlotBatch.Proof.Joined.Plan
/-! # Each pass takes the digest of an offer: the invariants below the simulator of the engine -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Miss
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Adv Both Hash known)
open LowerBounds.Exact (law)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

variable (J h) in
/-- The state below the simulator of the engine. -/
structure Low where (pages : J.Pages h) (desk : J.Desk h) (φ : Flags J)
abbrev Low.s (l : Low J h) : J.E.Func := l.desk.state.1
abbrev Low.T (l : Low J h) : J.Table := l.desk.table
/-- The same as nested pairs. -/
def Low.of (x : J.Pages h × J.Desk h × Flags J) : Low J h := ⟨x.1, x.2.1, x.2.2⟩

/-- The simulator of the preparation, on both sides. -/
def middle : (c : J.E.Both) → J.Pages h →
    Prog (J.E.User ⊕ Prep.Ask J.E (J.ρ h)) (Two (User.Ans J.E) Prep.Ask.Ans) (Both.Ans J.E c × J.Pages h)
  | .inl c, pages => (·, pages) <$> call (R := Two (User.Ans J.E) (Prep.Ask.Ans (ρ := J.ρ h))) (.inl c)
  | .inr c, pages => (Prep.simulator (J.link h) J.π.reading J.D.A J.matching c pages).via fun y =>
      call (R := Two (User.Ans J.E) (Prep.Ask.Ans (ρ := J.ρ h))) (.inr y)
/-- One call of the preparation, in a call of the engine that began at `l₀`. -/
def bottom (l₀ : Low J h) (want : Option J.E.Dg) (c : J.E.User ⊕ Prep.Ask J.E (J.ρ h)) (d : J.Desk h × Flags J) :
    PMF (Two (User.Ans J.E) Prep.Ask.Ans c × J.Desk h × Flags J) := law (marked (Ends l₀.s l₀.pages) want c d)
/-- One call of the engine's functionality. -/
def mid (l₀ : Low J h) (want : Option J.E.Dg) (c : J.E.Both) (l : Low J h) : PMF (Both.Ans J.E c × Low J h) :=
  (under (bottom l₀ want) middle c (l.pages, l.desk, l.φ)).map fun r => (r.1, .of r.2)
/-- One call of the adversary. -/
def adv (l₀ : Low J h) (want : Option J.E.Dg) (c : J.E.Adv) (l : Low J h) : PMF (Adv.Ans J.E c × Low J h) :=
  mid l₀ want (.inr c) l

/-- The offer for the name `rid` with the page `y`, on the named replies `e` through round `r`. -/
def offerOf (s : J.E.Func) (rid : J.E.Dg) (y : Prep.Page (J.link h)) (e : J.E.Replies) (r : ℕ) : J.Offer h :=
  let z := (J.link h).note J.π.reading J.D.A y.R.req.prog (known (s.streams y.R.req.prog rid)) y.ε e r y.o
  ⟨rid, (z, y.o), z.pieces.gates.named⟩
/-- The replies at the places of a program, from the messages of its rounds. -/
def repliesOf (P : J.E.Program) (ms : List J.E.Msg) : J.E.Replies := P.replies (ms.map (⟨·, 0, 0, 0⟩))
/-- A whole view of a batch with a page has no offer under its last digest. -/
def Unoffered (l : Low J h) (rid : J.E.Dg) (ms : List J.E.Msg) (g : J.E.Dg) : Prop :=
  ∃ y, l.pages rid = some y ∧ J.Leads l.T y.R.req.prog rid ms g ∧ ms.length = y.R.req.prog.last ∧
    l.desk.offers g ≠ some (offerOf l.s rid y (repliesOf y.R.req.prog ms) y.R.req.prog.span)
/-- The named replies and the number of named rounds on the page of a name. -/
def Low.seen (l : Low J h) (rid : J.E.Dg) : J.E.Replies × ℕ := (l.pages rid).elim (0, 0) fun y => (y.R.named, y.R.stage)

/-- What holds below the simulator while no value has clashed. -/
structure LowOk (l : Low J h) : Prop where
  inj : ∀ z z' a a' g, l.T z = some a → l.T z' = some a' → outOf z a = some g → outOf z' a' = some g → z = z'
  named : ∀ rid B, l.s.records rid = some B → l.T (.name B.x) = some rid ∧ J.X.parse B.x = some B.req ∧
    B.named = 0 ∧ B.stage = 0 ∧ l.s.known ≠ none
  salt : ∀ i, l.s.salt i ≠ none → l.s.known ≠ none ∧ i ∉ J.E.corrupt
  going : ∀ i n rid r, l.s.stand i n = .going rid r → ∃ B, l.s.records rid = some B ∧ B.Joined
  first : ∀ rid B, l.s.records rid = some B → B.first ≠ none → l.desk.state.2 rid ≠ none
  page : ∀ rid y, l.pages rid = some y → ∃ B, l.s.records rid = some B ∧ B.Joined ∧ y.R.req = B.req ∧ y.R.Joined
  went : ∀ rid, l.desk.state.2 rid = none → l.desk.went rid = none
  gone : ∀ rid, l.desk.state.2 rid ≠ none → (∃ B, l.s.records rid = some B ∧ B.spoiled) ∨
    ∃ y g o, l.pages rid = some y ∧ y.R.first = some (g, o) ∧ l.desk.went rid = some g
  hit : ¬ l.φ.missed

/-- What only grows. -/
structure Grows (l l' : Low J h) : Prop where
  table : ∀ z a, l.T z = some a → l'.T z = some a
  records : ∀ rid B, l.s.records rid = some B → ∃ B', l'.s.records rid = some B' ∧ B'.req = B.req ∧
    ∀ j, (B.priv j).isSome → (B'.priv j).isSome
  known : ∀ k, l.s.known = some k → l'.s.known = some k
  pages : ∀ rid y, l.pages rid = some y → ∃ y', l'.pages rid = some y' ∧ y'.o = y.o ∧ y'.ε = y.ε ∧ y'.R.req = y.R.req
  guessed : l'.φ.guessed = l.φ.guessed
  tested : l'.φ.tested = l.φ.tested

/-- A step that makes no record, in a call of the engine that began at `l₀`. -/
structure Moves (l₀ l l' : Low J h) : Prop extends Grows l l' where
  same : ∀ rid, l.s.records rid = none → l'.s.records rid = none
  priv : ∀ rid B B', l.s.records rid = some B → l'.s.records rid = some B' → ∀ j, (B'.priv j).isSome → (B.priv j).isSome
  joined : ∀ i n rid, l'.s.stand i n = .joined rid → l.s.stand i n = .joined rid
  stays : ∀ i n rid r, l'.s.stand i n = .going rid r → l.s.stand i n = .joined rid ∨ ∃ r', l.s.stand i n = .going rid r'
  offered : ∀ rid ms g, Unoffered l' rid ms g → Unoffered l rid ms g ∨ l₀.pages rid = none
/-- Such a step that names no round. -/
structure Soft (l₀ l l' : Low J h) : Prop extends Moves l₀ l l' where
  seen : ∀ rid, l'.seen rid = l.seen rid

/-- The state `l` is sound and lies after the start `l₀` of the call. -/
structure Fine (l₀ l : Low J h) : Prop where
  start : LowOk l₀
  ok : LowOk l
  grows : Grows l₀ l
/-- After a step from `l`: a value has clashed, or the state is sound and `Q` holds. -/
def After (l₀ l' : Low J h) (Q : Prop) : Prop := l'.φ.clash ∨ (Fine l₀ l' ∧ Q)

/-- Calls of the adversary that need no premise and name no round. -/
def Light : J.E.Adv → Prop
  | .name .. | .judge _ _ (some _) => False
  | _ => True

variable (J h)
/-- A mark of a clash stays, and the mark of a guess does not move. -/
def Stays : Prop := ∀ l₀ want c (l : Low J h), ∀ r ∈ (mid l₀ want c l).support,
  (l.φ.clash → r.2.φ.clash) ∧ r.2.φ.guessed = l.φ.guessed
/-- A call of the oracle. -/
def HashStep : Prop := ∀ (l₀ : Low J h) want z l, Fine l₀ l → ∀ r ∈ (adv l₀ want (.hash z) l).support,
  After l₀ r.2 (Soft l₀ l r.2 ∧ r.2.T z = some r.1)
/-- The other light calls. A call of `show` on a name that all have joined leaves a page. -/
def LightStep : Prop := ∀ (l₀ : Low J h) want c l, Light c → (∀ z, c ≠ .hash z) → Fine l₀ l →
  ∀ r ∈ (adv l₀ want c l).support, After l₀ r.2 (Soft l₀ l r.2 ∧
    ∀ rid S B, c = .show rid S → l.s.records rid = some B → B.Joined → r.2.pages rid ≠ none)
/-- A round is named. -/
def NameStep : Prop := ∀ (l₀ : Low J h) want rid e l B, l.s.records rid = some B → B.Joined → (l.seen rid).2 < B.req.prog.span →
  Fine l₀ l → ∀ r ∈ (adv l₀ want (.name rid e) l).support, After l₀ r.2 (Moves l₀ l r.2 ∧
    (∀ rid' ≠ rid, r.2.seen rid' = l.seen rid') ∧ r.2.seen rid = (fun p =>
      if B.req.prog.round p = (l.seen rid).2 + 1 ∧ B.req.prog.target p = none then e p else (l.seen rid).1 p, (l.seen rid).2 + 1))
/-- A pass is asked for under the digest that is wanted, which holds the right offer. -/
def PassStep : Prop := ∀ (l₀ : Low J h) g i n e got pts l,
  (∀ rid r, l.s.stand i n = .going rid r → ∃ y, l.pages rid = some y ∧
    l.desk.offers g = some (offerOf l.s rid y y.R.named y.R.stage)) → Fine l₀ l →
  ∀ r ∈ (adv l₀ (some g) (.judge i n (some (g, e, got, pts))) l).support, After l₀ r.2 (Soft l₀ l r.2)
/-- Calls of honest parties other than a start. -/
def UserStep : Prop := ∀ (l₀ : Low J h) want c l, (∀ i x p, c ≠ .start i x p) → Fine l₀ l →
  ∀ r ∈ (mid l₀ want (.inl c) l).support, After l₀ r.2 (Soft l₀ l r.2)
/-- A start. -/
def StartStep : Prop := ∀ (l₀ : Low J h) want i x p l, Fine l₀ l → ∀ r ∈ (mid l₀ want (.inl (.start i x p)) l).support,
  After l₀ r.2 (match r.1 with
    | none => Soft l₀ l r.2
    | some (rid, n) => Grows l r.2 ∧ r.2.pages = l.pages ∧ i ∉ J.E.corrupt ∧
      (∀ rid' ms g, Unoffered r.2 rid' ms g → Unoffered l rid' ms g) ∧
      (∀ rid' ≠ rid, r.2.s.records rid' = l.s.records rid') ∧
      (∀ i' n', (i', n') ≠ (i, n) → r.2.s.stand i' n' = l.s.stand i' n') ∧ r.2.s.stand i n = .joined rid ∧
      (∀ B, l.s.records rid = some B → B.priv i = none) ∧
      ∃ B, r.2.s.records rid = some B ∧ J.X.parse x = some B.req ∧ (B.priv i).isSome ∧ i ∈ B.req.prog.targets)
/-- Two walks from names of records to one digest are one walk. -/
def OneWalk : Prop := ∀ (l : Low J h), LowOk l → ∀ rid rid' B B' ms ms' g, l.s.records rid = some B →
  l.s.records rid' = some B' → J.Leads l.T B.req.prog rid ms g → J.Leads l.T B'.req.prog rid' ms' g → rid = rid' ∧ ms = ms'
/-- A call of the engine, as the simulator of the engine over `mid`. -/
def Unfolds : Prop := ∀ (c : J.E.Call) (w : J.Inner h × Flags J), ∀ r ∈ (law (watch c w)).support,
  let l₀ : Low J h := ⟨w.1.pages, w.1.desk, w.2⟩
  ∃ x ∈ (lawWith (mid l₀ (wanted w.1.sim c)) (SeedEngine.Setting.frontBy J.X J.matching J.sampled c w.1.sim) l₀).support,
    r.2.1 = ⟨x.1.2, x.2.pages, x.2.desk⟩ ∧ r.2.2 = x.2.φ.top c w.1 r.2.1
end ExactSeeds.SlotBatch.Joined.Proof.Miss
