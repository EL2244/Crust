import Graupel.Proof.Resharing.SigCells
import Graupel.Proof.Resharing.SigRel
import Graupel.Proof.Top.MirTop
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: both games at one family of tables -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals fix_comp)
open Graupel.Proof.Two.Up (start)
open Graupel.Mirror (cast_at)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (moment : Moment)

abbrev Base' := Base F.base (L.t 0) (L.n 0) (bad C 0)
abbrev Ground' := Ground F.base (L.t 0) (L.n 0) (bad C 0)
/-- The tables of the game below, and the layer's own cells. -/
structure Tables (F : Prims E L kem.CT) (C : Finset (Seat L)) where
  (below : (z : Commit.Ora (seals caps engine)) → z.Ans) (spot : Place → Pads)
  (stream : Unit × (Keyed' ⊕ Offsets.Cell 128) → Point) (side : (z : Side L kem.CT) → z.Ans)
variable {F C}
namespace Tables
variable (g : Tables F C) (κ : Up.Keys engine) (store : Wide.Store (setup E C))
  (reads : List (Unit × Keyed' × Offsets.Cell 128)) (site : Digest → ℕ × Digest × ℕ)
/-- The tables with the keys, the records, the reads of streams and the places. -/
abbrev base : Base' F C := ⟨rosters E C, 2 ^ 32, g.below, g.spot, g.stream,
  fun v i k a => g.side (.inl (.inl (.gate v i k a))), κ, store, reads, site⟩
/-- The same with nothing stored. -/
abbrev bare : Base' F C := g.base κ (.start, ⟨0, fun _ => .gone, fun _ _ _ => none, fun _ => none⟩) [] 0
/-- The table of the ideal game. It does not read κ. -/
def cells : (z : Side L kem.CT) → z.Ans
  | .inl (.inl z) => (g.bare κ).ora z
  | .inr (.inr (some (r, d, i, j)), .base (.pad i' j' m x)) => if i = i' ∧ j = j' then
      m.read (g.spot (((r, d), padName m x), i', j')) else g.side (.inr (.inr (some (r, d, i, j)), .base (.pad i' j' m x)))
  | .inr (.inr none, .point rid lo hi pad) => if lo.val < 128 ∧ 128 ≤ hi.val then
      g.stream ((), .inl (streamName rid (pad = false) lo.party hi.party)) else g.side (.inr (.inr none, .point rid lo hi pad))
  | z => g.side z
theorem cells_keys (κ') : g.cells κ = g.cells κ' := by
  funext z
  rcases z with (z | _) | ⟨_ | _ | _, (_ | _ | _) | _⟩ <;> first | rfl | (cases z <;> rfl)
theorem cells_ora (κ') (z : Oracle) : g.cells κ' (.inl (.inl z)) = (g.base κ store reads site).ora z := by cases z <;> rfl
/-- The member of committee r whose stored keys are those of the store k. -/
abbrev member (name : Digest) (s : Seat L) (k : Named L kem.CT) : Ground' F C :=
  ⟨g.base κ store reads site, name, fun j => (k.held j).getLeft?,
    fun j x => g.side (.inr (.inr (some (s.1, k.rid, min s.2 j, max s.2 j)), .base x))⟩
/-- The cell of a hidden stored key is the member's cell, if its sharing has the place of the store. -/
theorem cells_member (κ') {name} {s : Seat L} {k : Named L kem.CT} (a : (site name).1 = s.1) (b : (site name).2.1 = k.rid) (j x) :
    g.cells κ' (.inr (.inr (some (s.1, k.rid, min s.2 j, max s.2 j)), .base x)) =
      (g.member κ store reads site name s k).cell s.2 j x := by
  cases x <;> first | rfl | simp only [cells, Ground.cell, Ground.target, Ground.record, a, b]
/-- The stream from an old party to a new party is the cell that the game below reads. -/
theorem cells_stream (κ') (rid : Digest) (j i : Party) (near : Prop) (ρ) :
    g.cells κ' (.inr (.inr none, .point rid (oldNo j) (newNo i) (decide ¬ near))) =
      g.stream ((), .inl (Whole.under ⟨keyNumber rid, near, ρ, j, i⟩)) := by
  have a : (oldNo j).party = j := Fin.ext (Nat.mod_eq_of_lt j.2)
  have b : (newNo i).party = i := Fin.ext (by have := i.2; simp only [newNo, Number.party, Fin.val_natAdd, Fin.ofNat]; omega)
  refine (if_pos ⟨j.2, Nat.le_add_right ..⟩).trans ?_
  rw [under_key, a, b, show ((decide ¬ near) = false) = near by simp]
def leftGame := (Runs.sorted F C moment).fix (g.cells κ)
def rightGame := (g.bare κ).low.beneath.under (toWide F C) g.side
end Tables

variable {moment} (g : (z : Joint F C) → (stored F C).V z)
def tables : Tables F C := ⟨fun z => g (.inr (.inr (.inl (.inl z)))), fun c => g (.inr (.inr (.inl (.inr c)))),
  fun z => g (.inr (.inr (.inr z))), fun c => g (.inl c)⟩
theorem left_fix (κ) : (leftPart F C moment).pull g = (tables g).cells κ := by
  funext z
  rcases z with (z | _) | c
  · cases z <;> rfl
  · rfl
  rcases place_spot F C c with h | ⟨r, d, i, j, m, x, rfl⟩ | ⟨rid, lo, hi, pad, rfl, h⟩
  · refine (congrFun (reading_side F C h) _).trans ((cast_at g h).trans ?_)
    rcases c with ⟨_ | _ | ⟨r, d, i, j⟩, (⟨i', j', m, x⟩ | _ | _) | _ | _ | ⟨rid, lo, hi, pad⟩ | _⟩ <;> try rfl
    · refine (if_neg fun u => ?_).symm
      rw [place_point F C u] at h; cases h
    · refine (if_neg fun ⟨u, v⟩ => ?_).symm
      subst u v; rw [place_pad] at h; cases h
  · exact (congrFun (reading_pad ..) _).trans ((congrArg m.read (cast_at g (place_pad ..))).trans (if_pos ⟨rfl, rfl⟩).symm)
  · exact (congrFun (reading_point F C h ..) _).trans ((cast_at g (place_point F C h ..)).trans (if_pos h).symm)
theorem right_fix (κ) : (stored F C).fix g = (tables g).rightGame κ := by
  refine (fix_comp (toWide F C) _ _).trans (congrArg (fun X => Up.Fix.under X (toWide F C) _) ((fix_comp ..).trans
    (congrArg₂ (fun X h => Up.Fix.under X (Reductions.control (rosters E C) (links F C) caps Sign.Output) h)
      ((fix_comp ..).trans (congrArg (Up.Fix.under _ (Two.Whole.store caps (rosters E C) (links F C) (2 ^ 32)
        (fun (a : Sign.Output) _ _ => a) Up.Held.forging)) (funext fun z => ?_))) (funext fun e => e.elim))))
  cases z <;> rfl
theorem long_fix (κ) : fixed g (longRows F C) true = avg (fixed ((tables g).bare κ).low.top (start engine)) fun κ =>
    indB (decide (¬ (rosters E C).Short κ κ.table)) :=
  (congrArg (· true) ((fixed_map ..).trans (congrArg _ (Up.fixed_via g (fun z => topCell z) (fun _ v => v) _)))).trans
    (map_true ..)
/-- The simulation follows from a bound at each family of tables. -/
theorem mirrors_of (h : ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L))
    (A : Adversary F) (g : Tables F C) κ, Fits C → (g.leftGame .opened κ).worth A ≤ (g.rightGame κ).worth A +
      avg (fixed (g.bare κ).low.top (start engine)) fun κ => indB (decide (¬ (rosters E C).Short κ κ.table)))
    (sorted : Runs.Sorted) : Mirrors := by
  intro E L kem F C _ A fits
  refine (sorted E L kem F C .opened A fits).trans ((chance_le F C .opened A fun g => ?_).trans (add_le_add (wide_ge F C A) le_rfl))
  obtain ⟨κ, -⟩ := (fixed (fun z => g (topCell z)) (start engine)).support_nonempty
  rw [left_fix g κ, right_fix g κ, long_fix g κ]
  exact h E L kem F C A (tables g) κ fits
end Graupel.Reshare.Mirror
