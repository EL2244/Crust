import RobustTables.Statement.Run.Game

/-! # The run for `u` with single rules dropped

`ranBy r` is a copy of the game with the run on messages, in which each field of `r` keeps or drops one rule. With all rules kept it is the game. -/
noncomputable section
namespace RobustTables.Witness.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course
open RobustTools (Wording Tallying Committing holding)
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {Q : Type} {A : Q → Type}

/-- The rules that a control may drop. The value `True` keeps a rule. -/
structure Rules where
  /-- The set `K` enters the chain of digests. -/
  chain : Prop := True
  /-- A party passes only on its pass of the tally. Without this rule it passes when it takes the last reply. -/
  tally : Prop := True
  /-- A message of round 1 holds a word. -/
  word : Prop := True

variable (r : Rules)
/-- The part of a reply that the chain hashes. -/
def hashed : Y.Reply → Y.Reply | .first e K => .first e (if r.chain then K else ∅) | y => y
/-- The message of round 1 with no word: the terms at the places that are in use. -/
def bare (C' : Finset p.Party) (G : Y.Ground) (b : Name) (j : p.Party) (u : Y.Sight) : Y.Msg :=
  fun | .inl x => if j ∈ (u.frame b (.inl x)).P then u.terms C' G b j (.inl x) else 0 | .inr _ => 0
variable (U : Sets p.Party p.f)
/-- `running`, under the rules. -/
def runningBy (F : X.Front) (v : Under) (T : Y.Track) : (x : Y.Turn C) → Y.Over C Q A (x.Reply × Y.Track × Option (p.Party × Name × Y.Sight))
  | .start j b x => onBatch F v T j b (pure (none, T, none)) fun G => if T.runs j b = none ∧ ∀ y ∈ T.string b, y = x then do
      let g : Y.Dg ← extra (.inl (.name (b, x))); let u : Y.Sight := ⟨g, g, []⟩
      let m : Y.Msg ← if r.word then tool (.inl (u.sending C U.1 G b j)) else pure (bare U.1 G b j u)
      pure (some m, { T.put j b u .talking with string := update T.string b (some x) }, none)
    else pure (none, T, none)
  | .reply j b y => onBatch F v T j b (pure (none, T, none)) fun G => match T.runs j b with
    | some (u, .talking) => if u.Takes b y then do
        let a : Y.Dg × Y.Coins ← extra (.inl (.step (u.said.length + 1) u.last (hashed r y)))
        let u : Y.Sight := { u with last := a.1, said := u.said ++ [(y, a.2)] }
        if (∃ g, y = Reply.level g) ∧ SeedEngine.Meets Y.node a.2.2 then pure (none, T.put j b u .over, none)
        else if u.said.length < Sight.rounds Y b then do
          let m : Y.Msg ← tool (.inl (u.sending C U.1 G b j))
          pure (some (Sum.inl m), T.put j b u .talking, none)
        else if r.tally then do
          let h : Option Y.Dg ← tool (.inr (.commit u.last j ⟨X.crew b, univ, u.name⟩ (u.entering C G b j U)))
          pure (h.map Sum.inr, T.put j b u (if h = none then .over else .committed), none)
        else pure (none, T.put j b u .over, some (j, b, u))
      else pure (none, T, none)
    | _ => pure (none, T, none)
  | x => running U F v T x
variable (N : ℕ)
/-- `host`, under the rules. -/
def hostBy (key : Key) : (x : Y.Calls C) → X.State × Y.Track × Prop → Y.Over C (Oracle X) Oracle.Val (x.Reply × X.State × Y.Track × Prop)
  | .inr (.inr x), (s, T, broken) => do
    let (y, T, passed) ← runningBy r U s.1 (trueUnder key s.2.2) T x
    passed.elim (pure (y, s, T, broken)) fun z =>
      (fun t => (y, t.2, T, broken ∨ Breaks s z.2.1 z.2.2)) <$> lift (lift (move C U.1 N key (.pass z.1 z.2.1 z.2.2.first.2) s))
  | x, s => Course.host U N key x s
/-- `ran`, under the rules. -/
def ranBy {α : Type} (key : Key) (P : Y.Player C α) : X.Whole (α × X.State × Y.Track × Prop) := do
  let w ← sample (wordStreams (Y.words C)); let t ← sample (tallyStreams (Y.tallying C))
  tooled (trueTools w t) (.start _, ()) (P.serve (hostBy r U N key) (({}, {}, {}), {}, False))

theorem hashed_all (y : Y.Reply) : hashed {} y = y := by cases y <;> simp [hashed]
theorem runningBy_all (F v T) (x : Y.Turn C) : runningBy (Q := Q) (A := A) {} U F v T x = running U F v T x := by
  cases x <;> simp only [runningBy, running, if_true]
  rw [hashed_all]; rfl
theorem hostBy_all (key : Key) : hostBy (Y := Y) (C := C) {} U N key = Course.host U N key := by
  funext x s
  obtain ⟨s, T, b⟩ := s
  rcases x with x | x | x <;> simp only [hostBy, Course.host, runningBy_all]
/-- **With all rules kept, this is the run of the game.** -/
theorem ranBy_all {α : Type} (key : Key) (P : Y.Player C α) : ranBy {} U N key P = ran U N key P := by
  simp only [ranBy, ran, hostBy_all]

end RobustTables.Witness.Run
