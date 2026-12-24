import Graupel.Proof.Top.MirCells
import Graupel.Turns.Whole.Proof.MirPlan
open Graupel.Proof
/-! Graupel with tokens: the ideal game and the game over the store on one family of tables. -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Function Common Common.Threshold
open Common (Game Layer)
open Graupel.Proof.Two.Whole
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)

/-! ## The cells -/
/-- The family of cells of the game over the store. -/
abbrev Joint := (stored F Z C).Z
variable {F Z C}
def topCell (z : Sign.Top) : Joint F Z C := .inr (.inr (.inr (.inl (.inl (.inl z)))))
def stemCell (st : Up.Stem) (s : Seed) : Joint F Z C := .inr (.inr (.inr (.inl (.inl (.inr (st, s))))))
def spotCell (i j : Party) (n : Up.Tokens.PadName) : Joint F Z C := .inr (.inr (.inr (.inl (.inr (((0, 0), n), i, j)))))
/-- The field of a pad on w, v or the lock. No party of this scheme reads Graupel's pad on z. -/
def fieldOf : Masked → Up.Tokens.Field | .w => .w | .value => .l | .lock => .lock | .response => .z 0
def nameOf (f : Up.Tokens.Field) (x : Context) : Up.Tokens.PadName := (f, x.view, x.attempt, x.ciphertexts)
def padName (m : Masked) (x : Context) : Up.Tokens.PadName := nameOf (fieldOf m) x
/-- The field of a cell of pads that a pad of the value m reads. -/
def readPad : (m : Masked) → Up.Tokens.Pads → m.Pad | .w, p => p.1 | .value, p => p.2.1 | .lock, p => p.2.2.1 | .response, _ => 0
variable (F Z C)
def place : Cell → Joint F Z C
  | .inl (.inl (.H x)) => topCell (.inl (.inl (.inl (.h x))))
  | .inl (.inl (.expandA ρ)) => topCell (.inr (.a ρ))
  | .inl (.inl (.halvesSk s)) => topCell (.inr (.main s))
  | .inl (.inl (.halvesOk s)) => topCell (.inr (.sub s))
  | .inl (.inl (.coinCommit tid i o)) => stemCell (.coin tid i) o
  | .inl (.inl (.coin tid L p)) => topCell (.inl (.inr (.tau (coinPrefix tid L ++ p.flatMap List.ofFn))))
  | .inl (.inl (.blockId c b)) => topCell (.inl (.inr (.name c b)))
  | .inl (.inl (.streams s)) => topCell (.inl (.inr (.gen s)))
  | .inl (.inl (.wCommit rid a i o)) => stemCell (.w rid a i) o
  | .inl (.inl (.lockMatrix rid a c tag)) => topCell (.inl (.inl (.inr ⟨((rid, a), c), tag⟩)))
  | .inr ((i, j), .inl (.pad i' j' m x)) => if i = i' ∧ j = j' ∧ m ≠ .response then spotCell i j (padName m x)
      else .inl (.inr ((i, j), .inl (.pad i' j' m x)))
  | .inr ((i, j), .inr (.pad i' j' g x)) => if i = i' ∧ j = j' then spotCell i j (nameOf (.z g) x)
      else .inl (.inr ((i, j), .inr (.pad i' j' g x)))
  | c => .inl c
def reading : (z : Cell) → (stored F Z C).V (place F Z C z) → Cell.Ans z
  | .inl (.inl (.H _)), y => y
  | .inl (.inl (.expandA _)), y => y
  | .inl (.inl (.halvesSk _)), y => y
  | .inl (.inl (.halvesOk _)), y => y
  | .inl (.inl (.coinCommit ..)), y => (y.1, y.2.1)
  | .inl (.inl (.coin ..)), y => y
  | .inl (.inl (.blockId ..)), y => y
  | .inl (.inl (.streams _)), y => y
  | .inl (.inl (.wCommit ..)), y => (y.1, y.2.2)
  | .inl (.inl (.gate ..)), y => y
  | .inl (.inl (.lockMatrix ..)), y => y
  | .inl (.inl (.zMask ..)), y => y
  | .inl (.inr _), y => y
  | .inr ((i, j), .inl (.pad i' j' m _)), y => if h : i = i' ∧ j = j' ∧ m ≠ .response then
      readPad m (cast (congrArg (stored F Z C).V (if_pos h)) y) else cast (congrArg (stored F Z C).V (if_neg h)) y
  | .inr (_, .inl (.gate ..)), y => y
  | .inr (_, .inl (.coins ..)), y => y
  | .inr (_, .inr (.token ..)), y => y
  | .inr ((i, j), .inr (.pad i' j' g _)), y => if h : i = i' ∧ j = j' then
      (cast (congrArg (stored F Z C).V (if_pos h)) y : Up.Tokens.Pads).2.2.2 g else cast (congrArg (stored F Z C).V (if_neg h)) y
  | .inr (_, .inr (.approvalKey _)), y => y

theorem unif_part (g : Fin 9) : (unif Up.Tokens.Responses).map (· g) = unif (Response g) := by
  rw [show (fun v : Up.Tokens.Responses => v g) = Prod.fst ∘ Equiv.piSplitAt g Response from rfl, ← PMF.map_comp, unif_equiv,
    unif_fst']
set_option maxRecDepth 20000 in
theorem place_law (z : Cell) : ((stored F Z C).ν (place F Z C z)).map (reading F Z C z) = Cell.dist z := by
  rcases z with ((_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) | ⟨⟨i, j⟩, (⟨i', j', m, x⟩ | _ | _) | _ | ⟨i', j', g, x⟩ | _⟩
  all_goals try exact PMF.map_id _
  · show (unif (Digest × Digest × Rounded)).map (fun y => (y.1, y.2.1)) = unif (Digest × Digest)
    rw [show (fun y : Digest × Digest × Rounded => (y.1, y.2.1)) = Prod.fst ∘ (Equiv.prodAssoc _ _ _).symm from rfl,
      ← PMF.map_comp, unif_equiv, unif_fst']
  · show (unif (Digest × Digest × Rounded)).map (fun y => (y.1, y.2.2)) = unif (Digest × Rounded)
    rw [show (fun y : Digest × Digest × Rounded => (y.1, y.2.2)) = Prod.fst ∘
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm) from rfl,
      ← PMF.map_comp, unif_equiv, unif_fst']
  · by_cases h : i = i' ∧ j = j' ∧ m ≠ .response
    · have e : place F Z C (.inr ((i, j), .inl (.pad i' j' m x))) = spotCell i j (padName m x) := if_pos h
      rw [show reading F Z C (.inr ((i, j), .inl (.pad i' j' m x))) = readPad m ∘ cast (congrArg (stored F Z C).V e) from
        funext fun y => dif_pos h, ← PMF.map_comp]
      refine (congrArg (PMF.map (readPad m)) (map_cast (stored F Z C).ν e)).trans ?_
      cases m
      · exact unif_fst'
      · show (unif Up.Tokens.Pads).map (Prod.fst ∘ Prod.snd) = unif ValueShare
        rw [← PMF.map_comp, unif_snd', unif_fst']
      · show (unif Up.Tokens.Pads).map (Prod.fst ∘ Prod.snd ∘ Prod.snd) = unif LockShare
        rw [← PMF.map_comp, ← PMF.map_comp, unif_snd', unif_snd', unif_fst']
      · exact (h.2.2 rfl).elim
    · have e : place F Z C (.inr ((i, j), .inl (.pad i' j' m x))) = .inl (.inr ((i, j), .inl (.pad i' j' m x))) := if_neg h
      rw [show reading F Z C (.inr ((i, j), .inl (.pad i' j' m x))) = cast (congrArg (stored F Z C).V e) from
        funext fun y => dif_neg h]
      exact map_cast (stored F Z C).ν e
  · by_cases h : i = i' ∧ j = j'
    · have e : place F Z C (.inr ((i, j), .inr (.pad i' j' g x))) = spotCell i j (nameOf (.z g) x) := if_pos h
      rw [show reading F Z C (.inr ((i, j), .inr (.pad i' j' g x))) =
        (fun p : Up.Tokens.Pads => p.2.2.2 g) ∘ cast (congrArg (stored F Z C).V e) from funext fun y => dif_pos h, ← PMF.map_comp]
      refine (congrArg (PMF.map fun p : Up.Tokens.Pads => p.2.2.2 g) (map_cast (stored F Z C).ν e)).trans ?_
      show (unif Up.Tokens.Pads).map ((· g) ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) = unif (Response g)
      rw [← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, unif_snd', unif_snd', unif_snd', unif_part]
    · have e : place F Z C (.inr ((i, j), .inr (.pad i' j' g x))) = .inl (.inr ((i, j), .inr (.pad i' j' g x))) := if_neg h
      rw [show reading F Z C (.inr ((i, j), .inr (.pad i' j' g x))) = cast (congrArg (stored F Z C).V e) from
        funext fun y => dif_neg h]
      exact map_cast (stored F Z C).ν e
def padOf (i j : Party) (x : Context) : Up.Tokens.Field → PrfInput ⊕ Keyed
  | .w => .inl (.pad i j .w x) | .l => .inl (.pad i j .value x) | .lock => .inl (.pad i j .lock x) | .z g => .inr (.pad i j g x)
/-- The cell of the ideal game at a cell of the game over the store, if any. -/
def back : Joint F Z C → Option Cell
  | .inl c => some c
  | .inr (.inr (.inr (.inl (.inl (.inl (.inl (.inl (.inl (.h x))))))))) => some (.inl (.inl (.H x)))
  | .inr (.inr (.inr (.inl (.inl (.inl (.inl (.inl (.inr ⟨((rid, a), c), tag⟩)))))))) => some (.inl (.inl (.lockMatrix rid a c tag)))
  | .inr (.inr (.inr (.inl (.inl (.inl (.inl (.inr (.tau y)))))))) =>
      if h : ∃ q : Digest × ByParty Digest × List Digest, y = coinPrefix q.1 q.2.1 ++ q.2.2.flatMap List.ofFn then
        some (.inl (.inl (.coin h.choose.1 h.choose.2.1 h.choose.2.2))) else none
  | .inr (.inr (.inr (.inl (.inl (.inl (.inl (.inr (.name c b)))))))) => some (.inl (.inl (.blockId c b)))
  | .inr (.inr (.inr (.inl (.inl (.inl (.inl (.inr (.gen s)))))))) => some (.inl (.inl (.streams s)))
  | .inr (.inr (.inr (.inl (.inl (.inl (.inr (.a ρ))))))) => some (.inl (.inl (.expandA ρ)))
  | .inr (.inr (.inr (.inl (.inl (.inl (.inr (.main s))))))) => some (.inl (.inl (.halvesSk s)))
  | .inr (.inr (.inr (.inl (.inl (.inl (.inr (.sub s))))))) => some (.inl (.inl (.halvesOk s)))
  | .inr (.inr (.inr (.inl (.inl (.inr (.coin tid i, o)))))) => some (.inl (.inl (.coinCommit tid i o)))
  | .inr (.inr (.inr (.inl (.inl (.inr (.w rid a i, o)))))) => some (.inl (.inl (.wCommit rid a i o)))
  | .inr (.inr (.inr (.inl (.inr ((_, (f, v, a, h)), i, j))))) => some (.inr ((i, j), padOf i j ⟨v, a, h⟩ f))
  | _ => none
theorem back_place (z : Cell) : back F Z C (place F Z C z) = some z := by
  rcases z with ((_ | _ | _ | _ | _ | ⟨tid, L, p⟩ | _ | _ | _ | _ | _ | _) | _) |
    ⟨⟨i, j⟩, (⟨i', j', m, x⟩ | _ | _) | _ | ⟨i', j', g, x⟩ | _⟩
  all_goals try rfl
  · have h : ∃ q : Digest × ByParty Digest × List Digest, coinPrefix tid L ++ p.flatMap List.ofFn =
      coinPrefix q.1 q.2.1 ++ q.2.2.flatMap List.ofFn := ⟨(tid, L, p), rfl⟩
    show (if h : _ then _ else _) = _
    rw [dif_pos h]
    obtain ⟨e1, e2, e3⟩ := tau_inj h.choose_spec
    rw [← e1, ← e2, ← e3]
  · by_cases c : i = i' ∧ j = j' ∧ m ≠ .response
    · have e : place F Z C (.inr ((i, j), .inl (.pad i' j' m x))) = spotCell i j (padName m x) := if_pos c
      obtain ⟨rfl, rfl, c⟩ := c
      rw [e]
      cases m <;> first | exact (c rfl).elim | rfl
    · have e : place F Z C (.inr ((i, j), .inl (.pad i' j' m x))) = .inl (.inr ((i, j), .inl (.pad i' j' m x))) := if_neg c
      rw [e]; rfl
  · by_cases c : i = i' ∧ j = j'
    · have e : place F Z C (.inr ((i, j), .inr (.pad i' j' g x))) = spotCell i j (nameOf (.z g) x) := if_pos c
      obtain ⟨rfl, rfl⟩ := c
      rw [e]; rfl
    · have e : place F Z C (.inr ((i, j), .inr (.pad i' j' g x))) = .inl (.inr ((i, j), .inr (.pad i' j' g x))) := if_neg c
      rw [e]; rfl
theorem place_inj : Injective (place F Z C) := fun a b h =>
  Option.some.inj ((back_place F Z C a).symm.trans (h ▸ back_place F Z C b))

theorem countable_joint : ∀ z : Joint F Z C, Countable ((stored F Z C).V z) := by
  rintro (((z | z) | ⟨_, c | c⟩) | e | e | ((z | c) | c) | c)
  · exact (by cases z <;> infer_instance : Countable (Graupel.Oracle.Ans z))
  · exact (inferInstance : Countable Opener)
  · exact (by rcases c with ⟨_, _, m, _⟩ | _ | ⟨_, _, u, _⟩ <;> (try cases m) <;> (try cases u) <;> infer_instance :
      Countable (PrfInput.Ans c))
  · exact (by cases c <;> infer_instance : Countable (Keyed.Ans c))
  · cases e
  · cases e
  · exact (by rcases z with ((z | z) | z) | z <;> (try cases z) <;> infer_instance : Countable (Sign.Top.Ans engine.toEngine z))
  · exact (inferInstance : Countable (Commit.Value (Up.seals caps engine.toEngine)))
  · exact (inferInstance : Countable Up.Tokens.Pads)
  · exact (inferInstance : Countable (Two.Whole.Point (setup E Z C)))

/-! ## One family for both games -/
def leftPart : Up.Part (ideal F Z C true) (stored F Z C).ν :=
  ⟨place F Z C, reading F Z C, place_inj F Z C, place_law F Z C⟩
/-- The box's own rows are long. -/
def longRows : Prog (Joint F Z C) (stored F Z C).V Bool :=
  (fun κ => decide (¬ (rosters E Z C).Short κ κ.table)) <$>
    (Two.Up.start engine).via fun z => (fun v => v) <$> call (topCell (F := F) (Z := Z) (C := C) z)
theorem longRows_le : (lazy (stored F Z C).ν (longRows F Z C) fun _ => none) true ≤ .ofReal (2 ^ (-1248 : ℝ)) := by
  have e := Hop.Moment.tables.1 _ _ _ _ _ (Sign.Top.dist engine.toEngine) (stored F Z C).ν
    (fun z => topCell (F := F) (Z := Z) (C := C) z) (fun _ v => v) (Two.Up.start engine)
    (fun a b h => by cases h; rfl) fun _ => PMF.map_id _
  refine (congrArg (· true) ((lazy_map ..).trans (congrArg (PMF.map _) e))).trans_le ?_
  refine le_trans (le_of_eq ?_) (Two.Actual.sizes _ _ _ _ (Z.f + 1) Z.N C (rosters E Z C) rfl)
  refine (PMF.map_apply ..).trans ?_
  rw [Graupel.chance, PMF.toOuterMeasure_apply]
  exact tsum_congr fun κ => by by_cases h : (rosters E Z C).Short κ κ.table <;> simp [h, Set.indicator, Two.Actual.keys]
theorem chance_le (A : Adversary F Z (Forgery types))
    (h : ∀ g, ((ideal F Z C true).fix ((leftPart F Z C).pull g)).worth A ≤ ((stored F Z C).fix g).worth A +
      fixed g (longRows F Z C) true) :
    (ideal F Z C true).chance A ≤ (stored F Z C).chance A + 2 ^ (-1248 : ℝ) := by
  have := countable_joint F Z C
  refine (Up.compare (leftPart F Z C) (Up.Part.self _) A A (longRows F Z C) h).trans (add_le_add le_rfl ?_)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (longRows_le F Z C)
end Graupel.Turns.Whole.Mirror
