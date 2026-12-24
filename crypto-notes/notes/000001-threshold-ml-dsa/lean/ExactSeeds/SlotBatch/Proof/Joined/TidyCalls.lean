import ExactSeeds.SlotBatch.Proof.Joined.TidySafe
import ExactSeeds.SlotBatch.Proof.Joined.RelDesk
/-! # The calls that the simulator of the engine makes for one call of the environment -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common
open SeedEngine SeedEngine.Setting

variable {E : Setting}
/-- The run that a call is about. -/
def about : E.Call → Option (E.H × ℕ)
  | .join i n .. | .reply i n .. | .aside i n .. | .verdict i n _ => some (i, n)
  | _ => none
/-- The call of the adversary fits the call `c` of the environment. -/
def ForAdv (c : E.Call) : E.Adv → Prop
  | .fix _ => ∃ t, c = .fix t
  | .go i n | .enter i n .. => about c = some (i, n) ∧ ∀ j m y, c ≠ .verdict j m y
  | .judge i n o => about c = some (i, n) ∧ (o ≠ none → ∃ y, c = .verdict i n y)
  | _ => True
/-- The call of an honest party fits the call `c` of the environment. -/
def ForUser (c : E.Call) : E.User → Prop
  | .draw _ => ∃ i, c = .draw i
  | .start i x p => c = .start i x p
  | _ => True
def ForBoth (c : E.Call) : E.Both → Prop := Sum.elim (ForUser c) (ForAdv c)

section
variable {Q : Type} {R : Q → Type} {P : Q → Prop} {ask : (z : E.Hash) → Prog Q R (Hash.Ans E z)}
theorem safe_grow (ha : ∀ z, Safe P (fun _ => True) (ask z)) (g : E.Dg) (j : E.H) {part : ℕ → (ℕ → E.K.Λ) → Prog Q R (E.K.Λ × E.K.Λ)}
    (hp : ∀ i z, Safe P (fun _ => True) (part i z)) (n : ℕ) : Safe P (fun _ => True) (grow ask g j part n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ih.seq fun y => (hp _ _).seq fun b => (ha _).seq fun _ => trivial
theorem safe_trees (ha : ∀ z, Safe P (fun _ => True) (ask z)) (p : E.Program) (g : E.Dg) (m : E.Msg) (l : List E.H) :
    Safe P (fun _ => True) (trees ask p g m l) := by
  induction l with
  | nil => trivial
  | cons j l ih => exact (safe_grow ha _ _ (fun _ _ => Safe.pure trivial) _).seq fun _ => ih.seq fun _ => trivial
theorem safe_advance (ha : ∀ z, Safe P (fun _ => True) (ask z)) (X : E.Profile) (p : E.Program) (j : E.H) (v : E.View)
    (sent : E.Msg) (e : E.Str) : Safe P (fun _ => True) (advance ask X p j v sent e) := by
  unfold advance
  dsimp only
  split
  · trivial
  · refine Safe.ite (fun _ => trivial) fun _ => (ha _).seq fun a => ?_
    split
    · refine (Safe.map (ha (.coin ..))).seq fun o => ?_
      split
      · exact (safe_trees ha ..).seq fun _ => trivial
      · trivial
    · split
      · refine (Safe.map (ha (.coin ..))).seq fun o => ?_
        split
        · exact (safe_trees ha ..).seq fun _ => trivial
        · trivial
      · show Safe _ _ (if _ then _ else _)
        split
        · exact (safe_trees ha ..).seq fun _ => trivial
        · trivial
end

variable {c : E.Call}
theorem safe_hash (z : E.Hash) : Safe (ForAdv c) (fun _ => True) (call (R := Adv.Ans E) (Adv.hash z)) := ⟨trivial, fun _ => trivial⟩
theorem safe_fails (s : E.Sim) {i : E.H} {n : ℕ} (h : about c = some (i, n)) : Safe (ForAdv c) (fun _ => True) (fails s i n) :=
  ⟨⟨h, fun k => (k rfl).elim⟩, fun _ => trivial⟩
set_option linter.unusedSectionVars false
variable [E.Chosen]
theorem safe_spoils (D : E.Draw) (P : E.Program) (t : E.Table) (rid : E.Dg) (T : E.Track) :
    Safe (ForAdv c) (fun _ => True) (spoilsBy D P t rid T) := by
  unfold spoilsBy
  refine Safe.ite (fun _ => ⟨trivial, fun r => ?_⟩) fun _ => trivial
  show Safe _ _ (match r with | none => _ | some (rest, car, priv) => _)
  split
  · trivial
  · split
    · exact fun _ _ => trivial
    · trivial
theorem safe_follows (P : E.Program) (v : E.View) (T : E.Track) : Safe (ForAdv c) (fun _ => True) (follows P v T) := by
  unfold follows
  dsimp only
  split
  · refine ⟨trivial, fun a => fun u _ => ?_⟩
    show Safe _ _ (if _ then _ else _)
    split
    · exact ⟨trivial, fun _ => trivial⟩
    · trivial
  · show Safe _ _ (if _ then _ else _)
    split
    · exact ⟨trivial, fun _ => trivial⟩
    · trivial
theorem safe_sends (X : E.Profile) (M : E.Matching) (s : E.Sim) {j : E.H} {n : ℕ} (L : E.Copy) (T : E.Track)
    (h : about c = some (j, n)) (h' : ∀ j m y, c ≠ .verdict j m y) : Safe (ForAdv c) (fun _ => True) (sends X M s j n L T) := by
  unfold sends
  refine Safe.ite (fun _ => Safe.ite (fun _ => Safe.seq ?_ fun _ => trivial) fun _ => trivial) fun _ =>
    ⟨⟨h, h'⟩, fun _ => ⟨trivial, fun _ _ _ => trivial⟩⟩
  unfold sendsRound
  refine ⟨trivial, fun las => ⟨trivial, fun a u _ u' _ => ⟨⟨h, h'⟩, fun b => ?_⟩⟩⟩
  exact (safe_grow safe_hash _ _ (fun _ _ => Safe.ite (fun _ => Safe.pure trivial) fun _ => Safe.sample fun _ _ => trivial) _).seq fun _ => trivial
theorem safe_acts {α : Type} {p : E.Acts α} (h : Safe (ForAdv c) (fun _ => True) p) : Safe (ForBoth c) (fun _ => True) (acts p) :=
  h.via fun _ hx => ⟨hx, fun _ => trivial⟩
/-- Each call below the simulator fits the call above it. -/
theorem safe_front (X : E.Profile) (M : E.Program → E.Matching) (c : E.Call) (s : E.Sim) {D : E.Draw} :
    Safe (ForBoth c) (fun _ => True) (frontBy X M D c s) := by
  cases c with
  | hash z => exact ⟨trivial, fun _ => trivial⟩
  | fix k => exact ⟨⟨k, rfl⟩, fun _ => trivial⟩
  | store k l v y => exact ⟨trivial, fun _ => trivial⟩
  | draw i => exact ⟨⟨i, rfl⟩, fun _ => trivial⟩
  | result i n => exact ⟨trivial, fun _ => trivial⟩
  | peek i n late => exact ⟨trivial, fun _ => trivial⟩
  | start i x priv =>
    refine ⟨rfl, fun a => ?_⟩
    rcases a with _ | ⟨rid, n⟩
    · trivial
    · refine Safe.map (safe_acts ?_)
      rw [simulator]
      split
      · trivial
      · exact fun _ _ => trivial
  | join i n y entry =>
    refine ⟨trivial, fun _ => safe_acts ?_⟩
    rw [simulator]
    split
    · split
      · exact Safe.ite (fun _ => ⟨⟨rfl, nofun⟩, fun _ => safe_sends _ _ _ _ _ rfl nofun⟩) fun _ => Safe.map (safe_fails _ rfl)
      · trivial
    · trivial
  | reply i n e entry =>
    refine ⟨trivial, fun _ => safe_acts ?_⟩
    rw [simulatorBy]
    split
    · split
      · refine Safe.ite (fun _ => (safe_advance safe_hash ..).seq fun o => ?_) fun _ => Safe.map (safe_fails _ rfl)
        split
        · exact Safe.map (safe_fails _ rfl)
        · dsimp only
          split
          · exact ((safe_follows ..).seq fun _ => safe_spoils ..).seq fun _ => safe_sends _ _ _ _ _ rfl nofun
          · exact safe_sends _ _ _ _ _ rfl nofun
      · trivial
    · trivial
  | aside i n p y =>
    refine safe_acts ?_
    rw [simulator]
    split
    · exact Safe.ite (fun _ => trivial) fun _ => Safe.map (safe_fails _ rfl)
    · trivial
  | verdict i n y =>
    refine safe_acts ?_
    rw [simulator]
    split
    · split
      · exact ⟨trivial, fun _ => Safe.ite (fun _ => ⟨⟨rfl, fun _ => ⟨y, rfl⟩⟩, fun _ => trivial⟩)
          fun _ => Safe.map (safe_fails _ rfl)⟩
      · trivial
    · trivial

/-! ## The simulator of the preparation -/

variable {N : ℕ} {B : Batch.Program N} {Δ : Batch.Dealing B}
/-- The call of the preparation fits the call `c` of the environment. -/
def ForAsk {ρ : Rule} (c : E.Call) : Prep.Ask E ρ → Prop
  | .fix _ => ∃ t, c = .fix t
  | .go i n | .take i n => about c = some (i, n) ∧ ∀ j m y, c ≠ .verdict j m y
  | .judge i n o => about c = some (i, n) ∧ (o ≠ none → ∃ y, c = .verdict i n y)
  | _ => True
theorem safe_mends (K : Prep.Link E Δ) (L : Prep.Reading E N) (A : Mat) (s : E.Func) (rid : E.Dg) (y : Prep.Page K) :
    Safe (ForAsk c) (fun _ => True) (Prep.mends K L A s rid y) := by
  refine ⟨trivial, fun _ => ⟨trivial, fun r => ?_⟩⟩
  rcases r with _ | ⟨⟨_, ζ, _, _, ξ, κ⟩, car, priv⟩ <;> trivial
/-- The pages after a call: the old ones, or one more for a name that all had joined in the state `s`. -/
def Paged {K : Prep.Link E Δ} (s : E.Func) (book book' : E.Dg → Option (Prep.Page K)) : Prop :=
  book' = book ∨ ∃ rid R y, s.records rid = some R ∧ R.Joined ∧ book' = update book rid (some y)
/-- The part of the simulator after its look at the state. -/
theorem safe_rest (K : Prep.Link E Δ) (L : Prep.Reading E N) (A : Mat) (M : E.Program → E.Matching) (x : E.Adv)
    (book : E.Dg → Option (Prep.Page K)) (hx : ForAdv c x) :
    (∃ y, ForAsk c y ∧ ∃ k, Prep.simulator K L A M x book = .ask y k ∧ ∀ r, ∃ a, k r = .ret (a, book)) ∨
    ∃ f, Prep.simulator K L A M x book = .ask .look f ∧ ∀ s, Safe (ForAsk c) (fun r => Paged s book r.2) (f s) := by
  have play (s : E.Func) : Safe (ForAsk (ρ := Δ.rule) c) (fun _ => True)
      ((adversary M x s).via fun z => call (R := Prep.Ask.Ans) (.hash z)) :=
    (Safe.trivial _).via fun _ _ => ⟨trivial, fun _ => trivial⟩
  have draws (s : E.Func) rid (y : Prep.Page K) (t : Prop) (_ : Decidable t) : Safe (ForAsk (ρ := Δ.rule) c) (fun _ => True)
      (if t then pure () else Prep.draws K L A s rid y) := Safe.ite (fun _ => trivial) fun _ => ⟨trivial, fun _ => trivial⟩
  have main (s : E.Func) (verdict : E.Func → Prep.Acts (G := E) Δ Unit → Prep.Acts (G := E) Δ Unit)
      (hv : ∀ s' first, Safe (ForAsk c) (fun _ => True) first → Safe (ForAsk c) (fun _ => True) (verdict s' first)) :
      Safe (ForAsk c) (fun r : Adv.Ans E x × _ => Paged s book r.2)
        (match (Prep.about s x).bind fun rid => (s.records rid).bind fun R => if R.Joined then some (rid, R) else none with
        | none => do
          let (a, s') ← (adversary M x (Prep.mix s book)).via fun z => call (R := Prep.Ask.Ans) (.hash z)
          verdict s' (pure ()); pure (a, book)
        | some (rid, R) => do
          let y ← (book rid).elim (sample (Prep.opens K L A s rid R)) pure
          let y ← if x = .spoil rid ∧ y.R.first = none ∧ !y.mended then Prep.mends K L A s rid y else pure y
          let (a, s') ← (adversary M x (Prep.mix s (update book rid (some y)))).via fun z => call (R := Prep.Ask.Ans) (.hash z)
          let y := { y with R := (s'.records rid).getD y.R }
          verdict s' (if y.drawn then pure () else Prep.draws K L A s rid y)
          let y := { y with drawn := y.drawn || y.R.first.isSome }
          let y ← if ¬ Prep.Ties (y.note K L A s rid) ∧ !y.mended then Prep.mends K L A s rid y else pure y
          pure (a, update book rid (some y))) := by
    split
    · exact (play _).seq fun _ => (hv _ _ (Safe.pure trivial)).seq fun _ => Or.inl rfl
    · rename_i rid R e
      obtain ⟨rid', -, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨R', e₁, e⟩ := Option.bind_eq_some_iff.1 e
      split at e
      · cases e
        rename_i hj
        have done (a : Adv.Ans E x) (y : Prep.Page K) : Paged s book (a, update book rid (some y)).2 := Or.inr ⟨_, _, _, e₁, hj, rfl⟩
        refine Safe.seq (by cases book rid <;> first | trivial | exact fun _ _ => trivial) fun y => ?_
        dsimp only
        split
        all_goals
          first | refine (safe_mends ..).seq fun y => ?_ | refine (Safe.pure trivial).seq fun y => ?_
          refine (play _).seq fun r => (hv _ _ (draws _ _ _ _ _)).seq fun _ => ?_
          split
          · exact (safe_mends ..).seq fun y => done _ y
          · exact done _ _
      · cases e
  cases x with
  | hash z => exact Or.inl ⟨.hash z, trivial, _, rfl, fun r => ⟨r, rfl⟩⟩
  | fix k => exact Or.inl ⟨.fix k, hx, _, rfl, fun r => ⟨r, rfl⟩⟩
  | points => exact Or.inl ⟨.points, trivial, _, rfl, fun r => ⟨r, rfl⟩⟩
  | go i n => exact Or.inl ⟨.go i n, hx, _, rfl, fun r => ⟨r, rfl⟩⟩
  | name rid e => exact Or.inr ⟨_, rfl, fun s => main s (fun _ _ => pure ()) fun _ _ _ => trivial⟩
  | «show» rid e => exact Or.inr ⟨_, rfl, fun s => main s (fun _ _ => pure ()) fun _ _ _ => trivial⟩
  | spoil rid => exact Or.inr ⟨_, rfl, fun s => main s (fun _ _ => pure ()) fun _ _ _ => trivial⟩
  | enter i n e o =>
    exact Or.inr ⟨_, rfl, fun s => main s
      (fun s' _ => if s'.stand i n = s.stand i n then pure () else call (R := Prep.Ask.Ans) (.take i n))
      fun _ _ _ => Safe.ite (fun _ => trivial) fun _ => ⟨hx, fun _ => trivial⟩⟩
  | judge i n o =>
    refine Or.inr ⟨_, rfl, fun s => main s (fun s' first => match (generalizing := false) s'.stand i n, o with
      | .passed out, some (g, _, _, y) => do first; call (R := Prep.Ask.Ans) (.judge i n (some (g, out.shown, y)))
      | _, _ => call (R := Prep.Ask.Ans) (.judge i n none)) fun s' first hf => ?_⟩
    split
    · exact hf.seq fun _ => ⟨⟨hx.1, fun _ => hx.2 nofun⟩, fun _ => trivial⟩
    · exact ⟨⟨hx.1, fun k => (k rfl).elim⟩, fun _ => trivial⟩
end ExactSeeds.SlotBatch.Joined.Proof
