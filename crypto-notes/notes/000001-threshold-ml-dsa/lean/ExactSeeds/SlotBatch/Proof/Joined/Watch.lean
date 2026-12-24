import ExactSeeds.SlotBatch.Statement.Claims
/-! # The simulated engine with true values, and marks for the events that the terms pay for -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Hash)
open LowerBounds.Exact (law)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

variable (J h) in
/-- The values of the preparation itself. -/
def truth : J.Back h Empty fun _ => Unit where
  offer _ := sample (unif _)
  go _ y B := (trueValues Γ.N (J.ρ h) J.D.batch.slots J.D.A 0).go 0 (J.π.reading.req B.req.prog) y.z y.named
    (J.π.reading.start (J.ρ h) B.req.prog B.car)
  spoil _ B held := pure (held, B.car)

/-- The name or digest in an answer of the oracle. -/
def outOf : (z : J.E.Hash) → Hash.Ans J.E z → Option J.E.Dg
  | .name _, v => some v
  | .chain .., v => some v.1
  | _, _ => none
/-- The digest in a call of the chain. -/
def fieldOf : J.E.Hash → Option J.E.Dg
  | .chain _ g _ => some g
  | _ => none
/-- The value stands in the table as an answer or in a call of the chain, or a batch went on under it. -/
def Used (d : J.Desk h) (g : J.E.Dg) : Prop :=
  (∃ z v, d.table z = some v ∧ (outOf z v = some g ∨ fieldOf z = some g)) ∨ ∃ rid, d.went rid = some g
/-- The salt that a call draws. -/
def drawn : (c : J.E.User ⊕ Prep.Ask J.E (J.ρ h)) → Two (User.Ans J.E) Prep.Ask.Ans c → Option J.E.Dg
  | .inl (.draw _), a => a
  | _, _ => none

variable (J) in
/-- Marks: a new name, digest or salt met an old value; a party passed under a digest other than the one under which the batch went
on; the first coin of a link was hashed before it was drawn. With them the salts so far, and the rounds and digests at which a coin
was drawn. -/
structure Flags where (clash missed guessed : Prop) (salts : Finset J.E.Dg) (tested : Finset (ℕ × J.E.Dg))

/-- The marks after a call of the preparation that led from `d` to `d'` with the answer `a`. -/
def Flags.low (φ : Flags J) (want : Option J.E.Dg) (c : J.E.User ⊕ Prep.Ask J.E (J.ρ h)) (d : J.Desk h)
    (a : Two (User.Ans J.E) Prep.Ask.Ans c) (d' : J.Desk h) : Flags J :=
  { φ with
    clash := φ.clash ∨
      (∃ z v g, d.table z = none ∧ d'.table z = some v ∧ outOf z v = some g ∧ (Used d g ∨ fieldOf z = some g)) ∨
      (∃ rid g, d.went rid = none ∧ d'.went rid = some g ∧ ¬ (want = some g ∧ d.offers g = d'.offers g) ∧ Used d g) ∨
      ∃ g ∈ drawn c a, g ∈ φ.salts
    salts := φ.salts ∪ (drawn c a).toFinset
    missed := φ.missed ∨ ∃ i n rid r out, d.state.1.stand i n = .going rid r ∧ d'.state.1.stand i n = .passed out ∧
      d.went rid ≠ some out.digest }
/-- The first coin of the link under a name, once the simulator has drawn it. -/
def coinOf (w : J.Inner h) (rid : J.E.Dg) : Option J.E.K.Λ := (w.sim.tracks rid).bind (·.record (.coin false))
/-- The marks after a call of the engine that led from `w` to `w'`. -/
def Flags.top (φ : Flags J) (c : J.E.Call) (w w' : J.Inner h) : Flags J :=
  match c with
  | .reply i n .. =>
    match w'.sim.runs i n with
    | .live L =>
      let P := L.req.prog
      let key := (P.tied + 1, L.view.now)
      if L.view.len = P.tied ∧ coinOf w L.view.rid = none ∧ coinOf w' L.view.rid ≠ none ∧ key ∉ φ.tested then
        { φ with
          tested := insert key φ.tested
          guessed := φ.guessed ∨ ∃ e v m, w'.desk.table (.chain key.1 key.2 e) = some v ∧ J.X.read P key.1 e = some m ∧
            coinOf w' L.view.rid = some (m (.coin false)) }
      else φ
    | _ => φ
  | _ => φ

/-- The preparation with marks. -/
def marked (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop) (want : Option J.E.Dg)
    (c : J.E.User ⊕ Prep.Ask J.E (J.ρ h)) (d : J.Desk h × Flags J) :
    Prog Empty (fun _ => Unit) (Two (User.Ans J.E) Prep.Ask.Ans c × J.Desk h × Flags J) :=
  (fun y => (y.1, y.2, d.2.low want c d.1 y.1 y.2)) <$> base (truth J h) ends want c d.1
/-- The answer to a call of the engine, with marks. -/
def watch (c : J.E.Call) (w : J.Inner h × Flags J) : Prog Empty (fun _ => Unit) (Call.Ans J.E c × J.Inner h × Flags J) :=
  (fun y => let w' : J.Inner h := ⟨y.1.1.2, y.1.2, y.2.1⟩; (y.1.1.1, w', y.2.2.top c w.1 w')) <$>
    (layers c w.1).serve (marked (Ends w.1.desk.state.1 w.1.pages) (wanted w.1.sim c)) (w.1.desk, w.2)
variable (J h)
def first : J.Inner h × Flags J := (Inner.start, ⟨False, False, False, ∅, ∅⟩)
/-- The ideal world of batches, with marks. -/
def watched : Env J.E.Call (Call.Ans J.E) := ⟨J.Inner h × Flags J, .pure (first J h), fun c w => law (watch c w)⟩
/-- The result of a program in this world, with the last state. -/
def ran {α : Type} (E : Prog J.E.Call (Call.Ans J.E) α) : PMF (α × J.Inner h × Flags J) :=
  lawWith (watched J h).answer E (first J h)

variable {J h} (H : Bytes → Out) (C : Finset G.H)
/-- A program against the parties, for any rule on the streams that they read. -/
def plays {α : Type} (a : Rho × Mat) (s : Pair) (streams : J.State → G.H → G.Streams) (B : J.Caller α) :
    Prog J.E.Call (Call.Ans J.E) (α × J.State) := aside G.uniform (B.serve (host H C a s streams) (State.start J))
/-- Hidden masks and blinds under the last digest, and known ones under the name. -/
def moved (hid : G.Streams) (st : J.State) (i : G.H) : G.Streams :=
  hid.mix C (labelled (st.party i).books (st.known.elim hid (·.1)))
end ExactSeeds.SlotBatch.Joined.Proof
