import Graupel.Proof.HeadPoly
import Graupel.Proof.Resharing.Live
import Graupel.Proof.Top.MirCells
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: the ideal game and the game over the store on one family of tables

The oracles are placed as in the claim on signing. A pad under a stored key reads the cell of pads of its committee and
of the run that made the key, and a stream of points reads the cell under the number of its run's keys. All other cells
are the layer's own. -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common Common.Threshold
open Common (Game Layer)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals fix_comp)
open Graupel.Proof.Two.Up (start)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (moment : Moment)

/-- All layers over the store and its table of streams. -/
def stored : Game (Given F) (Moves F) (Forgery (types L kem.EK)) :=
  (toWide F C).comp ((Reductions.control (rosters E C) (links F C) caps Sign.Output).comp
    ((store caps (rosters E C) (links F C) (2 ^ 32) (fun a _ _ => a) Up.Held.forging).comp (streams' (setup E C) true)))
theorem wide_ge (A : Given F → Prog (Move (scheme F)) (Moves F) (Forgery (types L kem.EK))) :
    (stored F C).chance A ≤ (wideGame F C).chance ((toWide F C).run A) := by
  rw [stored, chance_comp, chance_comp, chance_comp, wideGame, Wide.game,
    chance_comp, composes]
  exact (Moment.renames.1 ..).symm.trans_le (streamed ..)

/-! ## The cells -/
/-- The name of the stream from the old party j to the new party i in the run rid. near holds for a point, and fails for a pad. -/
def streamName (rid : Digest) (near : Prop) (j i : Party) : Keyed' := .inl (Classical.arbitrary _, near, rid, j, i)
theorem under_key (rid : Digest) (near : Prop) (ρ j i) :
    Whole.under ⟨keyNumber rid, near, ρ, j, i⟩ = streamName rid near j i := by
  have h : ∃ y : Whole.Made × Digest, Whole.number (some y.1, y.2) = keyNumber rid := ⟨(_, rid), rfl⟩
  have := (exists_injective_nat (Option Whole.Made × Digest)).choose_spec h.choose_spec
  rw [Whole.under, dif_pos h, Option.some.inj (Prod.mk.inj this).1, (Prod.mk.inj this).2]; rfl
abbrev Joint := (stored F C).Z
variable {F C moment}
def topCell (z : Sign.Top) : Joint F C := .inr (.inr (.inl (.inl (.inl z))))
def stemCell (st : Up.Stem) (s : Seed) : Joint F C := .inr (.inr (.inl (.inl (.inr (st, s)))))
def padCell (r : ℕ) (d : Digest) (i j : Party) (m : Masked) (x : Context) : Joint F C :=
  .inr (.inr (.inl (.inr (((r, d), padName m x), i, j))))
def streamCell (n : Keyed') : Joint F C := .inr (.inr (.inr ((), .inl n)))
variable (F C moment)
def place : Side L kem.CT → Joint F C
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
  | .inl (.inl (.zMask rid a i uk)) => topCell (.inl (.inl (.inl (.hide (rid, a) i uk))))
  | .inr (.inr (some (r, d, i, j)), .base (.pad i' j' m x)) => if i = i' ∧ j = j' then padCell r d i j m x
      else .inl (.inr (.inr (some (r, d, i, j)), .base (.pad i' j' m x)))
  | .inr (.inr none, .point rid lo hi pad) => if lo.val < 128 ∧ 128 ≤ hi.val then
      streamCell (streamName rid (pad = false) lo.party hi.party) else .inl (.inr (.inr none, .point rid lo hi pad))
  | z => .inl z
/-- The three kinds of cells of hidden keys. -/
theorem place_spot (c : Spot L kem.CT) : place F C (.inr c) = .inl (.inr c) ∨
    (∃ r d i j m x, c = (.inr (some (r, d, i, j)), .base (.pad i j m x))) ∨
    ∃ rid lo hi pad, c = (.inr none, .point rid lo hi pad) ∧ lo.val < 128 ∧ 128 ≤ hi.val := by
  rcases c with ⟨n | _ | ⟨r, d, i, j⟩, x⟩
  · exact .inl rfl
  · cases x
    case point rid lo hi pad =>
      by_cases h : lo.val < 128 ∧ 128 ≤ hi.val
      exacts [.inr (.inr ⟨_, _, _, _, rfl, h⟩), .inl (if_neg h)]
    all_goals exact .inl rfl
  · rcases x with (⟨i', j', m, x⟩ | _ | _) | _ | _ | _ | _ | _ | _ | _
    · by_cases h : i = i' ∧ j = j'
      · obtain ⟨rfl, rfl⟩ := h; exact .inr (.inl ⟨_, _, _, _, _, _, rfl⟩)
      · exact .inl (if_neg h)
    all_goals exact .inl rfl
theorem place_pad (r d i j m x) : place F C (.inr (.inr (some (r, d, i, j)), .base (.pad i j m x))) = padCell r d i j m x :=
  if_pos ⟨rfl, rfl⟩
theorem place_point {lo hi : Number} (h : lo.val < 128 ∧ 128 ≤ hi.val) (rid pad) : place F C
    (.inr (.inr none, .point rid lo hi pad)) = streamCell (streamName rid (pad = false) lo.party hi.party) := if_pos h
def reading : (z : Side L kem.CT) → (stored F C).V (place F C z) → z.Ans
  | .inl (.inl (.H _)), y | .inl (.inl (.expandA _)), y | .inl (.inl (.halvesSk _)), y | .inl (.inl (.halvesOk _)), y
  | .inl (.inl (.coin ..)), y | .inl (.inl (.blockId ..)), y | .inl (.inl (.streams _)), y | .inl (.inl (.gate ..)), y
  | .inl (.inl (.lockMatrix ..)), y | .inl (.inl (.zMask ..)), y | .inl (.inr _), y => y
  | .inl (.inl (.coinCommit ..)), y => (y.1, y.2.1)
  | .inl (.inl (.wCommit ..)), y => (y.1, y.2.2)
  | .inr c, y => if h : place F C (.inr c) = .inl (.inr c) then cast (congrArg (stored F C).V h) y else match c, y with
    | (.inr (some (r, d, i, j)), .base (.pad i' j' m x)), y =>
        if h : i = i' ∧ j = j' then m.read (cast (congrArg (stored F C).V (if_pos h)) y) else 0
    | (.inr none, .point _ lo hi _), y =>
        if h : lo.val < 128 ∧ 128 ≤ hi.val then cast (congrArg (stored F C).V (if_pos h)) y else 0
    | c, _ => c.2.dist.support_nonempty.choose
theorem reading_side {c : Spot L kem.CT} (h : place F C (.inr c) = .inl (.inr c)) :
    reading F C (.inr c) = cast (congrArg (stored F C).V h) := funext fun _ => dif_pos h
theorem reading_pad (r d i j m x) : reading F C (.inr (.inr (some (r, d, i, j)), .base (.pad i j m x))) =
    m.read ∘ cast (congrArg (stored F C).V (place_pad F C r d i j m x)) :=
  funext fun _ => (dif_neg (by rw [place_pad]; nofun)).trans (dif_pos ⟨rfl, rfl⟩)
theorem reading_point {lo hi : Number} (h : lo.val < 128 ∧ 128 ≤ hi.val) (rid pad) :
    reading F C (.inr (.inr none, .point rid lo hi pad)) =
      cast (congrArg (stored F C).V (place_point F C h rid pad)) :=
  funext fun _ => (dif_neg (by rw [place_point F C h]; nofun)).trans (dif_pos h)
theorem read_law (m : Masked) (i j x) : (unif Pads).map m.read = PrfInput.dist (.pad i j m x) := by
  cases m
  · exact unif_fst'
  · show (unif Pads).map (Prod.fst ∘ Prod.snd) = unif ValueShare
    rw [← PMF.map_comp, unif_snd', unif_fst']
  · show (unif Pads).map (Prod.fst ∘ Prod.snd ∘ Prod.snd) = unif LockShare
    rw [← PMF.map_comp, ← PMF.map_comp, unif_snd', unif_snd', unif_fst']
  · show (unif Pads).map (Prod.snd ∘ Prod.snd ∘ Prod.snd) = unif ResponseShare
    rw [← PMF.map_comp, ← PMF.map_comp, unif_snd', unif_snd', unif_snd']
set_option maxRecDepth 20000 in
theorem place_law (z : Side L kem.CT) :
    ((stored F C).ν (place F C z)).map (reading F C z) = (Runs.sorted F C moment).ν z := by
  rcases z with ((_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) | c
  case inr =>
    rcases place_spot F C c with h | ⟨r, d, i, j, m, x, rfl⟩ | ⟨rid, lo, hi, pad, rfl, h⟩
    · rw [reading_side F C h]; exact map_cast (stored F C).ν h
    · rw [reading_pad, ← PMF.map_comp]
      exact (congrArg (PMF.map m.read) (map_cast (stored F C).ν (place_pad ..))).trans (read_law ..)
    · rw [reading_point F C h]
      refine (map_cast (stored F C).ν (place_point F C h ..)).trans ?_
      exact congrArg (fun i => @unif Point i _) (Subsingleton.elim ..)
  all_goals try exact PMF.map_id _
  · show (unif (Digest × Digest × Rounded)).map (fun y => (y.1, y.2.1)) = unif (Digest × Digest)
    rw [show (fun y : Digest × Digest × Rounded => (y.1, y.2.1)) = Prod.fst ∘ (Equiv.prodAssoc _ _ _).symm from rfl,
      ← PMF.map_comp, unif_equiv, unif_fst']
  · show (unif (Digest × Digest × Rounded)).map (fun y => (y.1, y.2.2)) = unif (Digest × Rounded)
    rw [show (fun y : Digest × Digest × Rounded => (y.1, y.2.2)) = Prod.fst ∘
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm) from rfl,
      ← PMF.map_comp, unif_equiv, unif_fst']
/-- The cell of the ideal game at a cell of the game over the store, if any. -/
def back : Joint F C → Option (Side L kem.CT)
  | .inl z => some z
  | .inr (.inr (.inl (.inl z))) => (Graupel.back F.base (L.t 0) (L.n 0) (bad C 0) (.inr (.inr (.inl (.inl z))))).bind
      fun c => c.getLeft?.map fun y => .inl (.inl y)
  | .inr (.inr (.inl (.inr (((r, d), (f, v, a, h)), i, j)))) =>
      some (.inr (.inr (some (.ofNat _ r, d, i, j)), .base (.pad i j (Masked.ofField f) ⟨v, a, h⟩)))
  | .inr (.inr (.inr (_, .inl (.inl (_, near, rid, j, i))))) =>
      some (.inr (.inr none, .point rid (oldNo j) (newNo i) (decide ¬ near)))
  | _ => none
theorem back_place (z : Side L kem.CT) : back F C (place F C z) = some z := by
  rcases z with (z | _) | c
  · have := Graupel.back_place F.base (L.t 0) (L.n 0) (bad C 0) (.inl z)
    cases z <;> first | exact congrArg (Option.bind · fun c => c.getLeft?.map fun y => Sum.inl (Sum.inl y)) this | rfl
  · rfl
  rcases place_spot F C c with h | ⟨r, d, i, j, m, x, rfl⟩ | ⟨rid, lo, hi, pad, rfl, h⟩
  · rw [h]; rfl
  · rw [place_pad]
    simp only [padCell, padName, back, ofField_field, Fin.ofNat_val_eq_self]
  · rw [place_point F C h]
    have a : oldNo lo.party = lo := Fin.ext (Nat.mod_eq_of_lt h.1)
    have b : newNo hi.party = hi := Fin.ext (by have := hi.2; simp only [newNo, Number.party, Fin.val_natAdd, Fin.ofNat]; omega)
    simp only [streamCell, streamName, back, a, b]
    cases pad <;> simp
theorem place_inj : Injective (place F C) := fun a b h =>
  Option.some.inj ((back_place F C a).symm.trans (h ▸ back_place F C b))
theorem countable_joint : ∀ z : Joint F C, Countable ((stored F C).V z) := by
  have old := Graupel.countable_joint F.base (L.t 0) (L.n 0) (bad C 0)
  rintro (((z | z) | ⟨_, c⟩) | e | (z | c) | c)
  · exact old (.inl (.inl z))
  · exact (inferInstance : Countable (Fin 40 → Vec 180 (Fin 256)))
  · show Countable c.Ans
    rcases c with c | _ | _ | _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _
    · exact old (.inl (.inr ((0, 0), c)))
    all_goals infer_instance
  · cases e
  · exact old (.inr (.inr (.inl (.inl z))))
  · exact old (.inr (.inr (.inl (.inr c))))
  · exact old (.inr (.inr (.inr c)))

/-! ## One family for both games -/
def leftPart : Up.Part (Runs.sorted F C moment) (stored F C).ν :=
  ⟨place F C, reading F C, place_inj F C, place_law F C moment⟩
/-- The box's own rows are long. -/
def longRows : Prog (Joint F C) (stored F C).V Bool :=
  (fun κ => decide (¬ (rosters E C).Short κ κ.table)) <$>
    (start engine).via fun z => (fun v => v) <$> call (topCell (F := F) (C := C) z)
theorem longRows_le : (lazy (stored F C).ν (longRows F C) fun _ => none) true ≤ .ofReal (2 ^ (-1248 : ℝ)) := by
  have e := Moment.tables.1 _ _ _ _ _ (Sign.Top.dist engine.toEngine) (stored F C).ν
    (fun z => topCell (F := F) (C := C) z) (fun _ v => v) (start engine)
    (fun a b h => by cases h; rfl) fun _ => PMF.map_id _
  refine (congrArg (· true) ((lazy_map ..).trans (congrArg (PMF.map _) e))).trans_le ?_
  refine le_trans (le_of_eq ?_) (Two.Actual.sizes _ _ _ _ (L.t 0) (L.n 0) (bad C 0) (rosters E C) rfl)
  refine (PMF.map_apply ..).trans ?_
  rw [chance, PMF.toOuterMeasure_apply]
  exact tsum_congr fun κ => by by_cases h : (rosters E C).Short κ κ.table <;> simp [h, Set.indicator, Two.Actual.keys]
theorem chance_le (A : Adversary F)
    (h : ∀ g, ((Runs.sorted F C moment).fix ((leftPart F C moment).pull g)).worth A ≤ ((stored F C).fix g).worth A +
      fixed g (longRows F C) true) :
    (Runs.sorted F C moment).chance A ≤ (stored F C).chance A + 2 ^ (-1248 : ℝ) := by
  have := countable_joint F C
  refine (Up.compare (leftPart F C moment) (Up.Part.self _) A A (longRows F C) h).trans (add_le_add le_rfl ?_)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (longRows_le F C)
end Graupel.Reshare.Mirror
