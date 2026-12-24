import Graupel.Turns.Keys.Proof.Box
import Graupel.Turns.Keys.Proof.FormZero.Masks
import Graupel.Turns.Keys.Proof.FormZero.Named
import Graupel.Turns.Keys.Proof.FormZero.Openers
import Graupel.Turns.Keys.Proof.FormZero.Placed
/-! # After key generation, form 0 by turns: the hops on names, masks, openers and places, for any output -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Zero.Hops
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (via_twice)
open Graupel.Turns.Crew (Sizes Aim Cells Spots back rest_eq search)
open Graupel.Turns.Crew.Pass (Noted)
open FormZero
variable {α : Type} {E : Evaluator} {F : Crew.Primitives E} {Z : Sizes} {o : Origin} (C : Finset Party) (aim : Aim F Z (α × Noted))
  (A : Player o (Crew.scheme F Z) Tamper.Change α) {qH M : ℕ}

open Names in
theorem named : (tabled F Z o C aim false).chance A ≤ (tabled F Z o C aim true).chance A := by
  have logs := (reads_whole F Z o C aim A).mono fun _ _ ⟨_, u⟩ => Crew.matched_names u
  have swap := Moment.rename_eq Cells.dist ((played F Z o C aim false A).via Crew.lift) [] (fun _ => none) (fun _ => none)
    ⟨by simp, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  rw [show [] = List.map Crew.tag [] from rfl, rest_eq false _ _ logs, rest_eq true _ _ logs] at swap
  have one := Moment.tables.1 _ Spots _ _ (fun z => z.1.Ans) Cells.dist (fun z => z.1.dist) _ back (played F Z o C aim false A)
    Crew.place_injective Crew.map_back
  have two := Moment.tables.1 _ Spots _ _ (fun z => z.1.Ans) Cells.dist (fun z => z.1.dist) (fun c => (c, .inl ())) (fun _ => id)
    (played F Z o C aim true A) (fun _ _ e => congrArg Prod.fst e) fun _ => PMF.map_id _
  have e : (played F Z o C aim false A).via (Crew.direct true) =
      (played F Z o C aim true A).via fun c => id <$> call (c, .inl ()) := by
    refine Eq.trans ?_ (congrArg (Prog.via _) (whole_byName F Z o C aim A))
    refine Eq.trans ?_ (via_twice Crew.byName (fun c => id <$> call (R := fun z : Spots => z.1.Ans) (c, .inl ())) _).symm
    exact congrArg (Prog.via · (played F Z o C aim false A)) (funext fun c => rfl)
  refine (Runs.chance_gameOf ..).trans_le (le_of_eq (Eq.trans ?_ (Runs.chance_gameOf ..).symm))
  exact congrArg ENNReal.toReal ((congrArg (· true) one).symm.trans (swap.trans ((congrArg (lazy _ · _ true) e).trans
    (congrArg (· true) two))))
variable {A} (h : Bounded o A qH M)
include h
open Masking in
theorem masked : (tabled F Z o C aim true).chance A ≤ (late F Z o C aim false).chance A + qH / 2 ^ 256 := by
  have a := Masking.entry (C := C) aim A
  have b := Box.near (Crew.Masks.box F Z C) (1 / 2 ^ 256) refused (fun _ => (caller C aim A).via passed) qH (by positivity)
    (Crew.Masks.box_fits F Z C) (calls_caller aim A fun x => (h x).1)
  have c := ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    (Proof.Text.lazy_of_fixed Crew.Cells.dist fun g => leave g (caller C aim A) (none, [], []))
  rw [Crew.Masks.flip_eq _ _ _ (fun _ => none) ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, nofun⟩, ← chance_box] at c
  rw [mul_one_div] at b
  exact a.trans (b.trans (add_le_add_left (c.trans (arrive aim A)) _))
open Boxed in
theorem hidden : (late F Z o C aim false).chance A ≤ (late F Z o C aim true).chance A + (qH + 2 ^ 13 * M) / 2 ^ 383 := by
  have := (Crew.Sealed.near (Crew.Hidden.box F Z C) (1 / 2 ^ 384) (holder C aim A) _ (by positivity) Crew.Hidden.fits
    (few_holder aim h)).2
  rw [late_eq aim A, late_eq aim A]
  refine this.trans_eq ?_
  rw [show (2 : ℝ) ^ 384 = 2 ^ 383 * 2 from pow_succ ..]
  generalize (2 : ℝ) ^ 383 = y
  push_cast; ring
/-- The four hops in a row. -/
theorem across : (tabled F Z o C aim false).chance A ≤ (placed F Z o C aim).chance A + search qH M := by
  have a := named C aim A
  have b := masked C aim h
  have c := hidden C aim h
  have d : (late F Z o C aim true).chance A ≤ (placed F Z o C aim).chance A :=
    (Wrap.by_name aim A).trans ((Crew.boxed_eq Cells.dist (fun c : PrfCall => c.2.dist) _).trans_le (Wrap.by_place aim A))
  unfold search
  generalize ((qH : ℝ) + 2 ^ 13 * M) / 2 ^ 383 = x at c ⊢
  linarith
end Graupel.Turns.Keys.Strong.Zero.Hops
