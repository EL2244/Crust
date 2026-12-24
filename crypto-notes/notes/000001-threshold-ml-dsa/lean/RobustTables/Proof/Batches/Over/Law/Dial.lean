import RobustTables.Proof.Batches.Over.Basic

/-! # The stream of the copy, with the bits of its cells set -/
noncomputable section
namespace RobustTables.Batch.Over.Guesses
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
open MoulinTables.Run.Laws
open MoulinTables.Run.Over (rootOf coinBits liftedBit wideBits narrowBits keyed)
open MoulinCores.Circuits (Bit number square bitAt number_bitAt bitAt_number number_lt turn_turn square_turn parity_turn)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f}
variable (k : F.Streams) (h : F.Sources × F.Values) (e : F.Index → Dial)

theorem update_eq : update k C' h = put' C' k h := funext fun U => by
  by_cases c : U = C'
  · subst c; rw [update_self, put_self]
  · rw [update_of_ne c, put', if_neg c]
variable (C') in
/-- The number that the cells must spell. -/
def target (a : F.Index) : Dial := e a + ((F.kit.coin (coinBits (put' C' k h) a)).1 : ℕ) +
  (∑ U, scaled ((put' C' k h U).1.mask a, (put' C' k h U).1.round a) : ℕ)
theorem dialed_root (a b) : (dialed (C' := C') k h e).1.root (.cell a b) = let ρ := rootOf (put' C' k h) (.cell a b)
    h.1.root (.cell a b) + (MoulinCores.Circuits.turn (parity ρ + bitAt (target C' k h e a).val b) ρ - ρ) := by
  have two : ∀ x y : Bit, x + y = 0 ↔ x = y := by decide
  simp only [dialed, update_eq, MoulinCores.Circuits.turn, two]
  refine if_ctx_congr Iff.rfl (fun _ => by simp) (fun _ => ?_) |>.trans (apply_ite (fun x => h.1.root (.cell a b) + (x - _)) _ _ _).symm
  simp only [rootOf]; ring
theorem root_cell (a b) : rootOf (put' C' k (dialed (C' := C') k h e)) (.cell a b) = let ρ := rootOf (put' C' k h) (.cell a b)
    MoulinCores.Circuits.turn (parity ρ + bitAt (target C' k h e a).val b) ρ := by
  rw [root_put, dialed_root]
  simp only [root_put k h]; ring
theorem root_mask (l) : rootOf (put' C' k (dialed (C' := C') k h e)) (.mask l) = rootOf (put' C' k h) (.mask l) := by
  rw [root_put, root_put]; rfl
theorem root_sign (a i) : rootOf (put' C' k (dialed (C' := C') k h e)) (.sign a i) = rootOf (put' C' k h) (.sign a i) := by
  rw [root_put, root_put]; rfl
theorem coin_dialed : coinBits (put' C' k (dialed (C' := C') k h e)) = coinBits (put' C' k h) := funext fun a => by
  rw [coin_put, coin_put]; rfl
theorem scaled_dialed (a) : ∑ U, scaled ((put' C' k (dialed (C' := C') k h e) U).1.mask a, (put' C' k (dialed (C' := C') k h e) U).1.round a) =
    ∑ U, scaled ((put' C' k h U).1.mask a, (put' C' k h U).1.round a) := by
  rw [sum_put _ _ fun t => scaled (t.mask a, t.round a), sum_put _ _ fun t => scaled (t.mask a, t.round a)]; rfl
theorem lifted_dialed : liftedBit (put' C' k (dialed (C' := C') k h e)) = liftedBit (put' C' k h) := by
  have w : wideBits (put' C' k (dialed (C' := C') k h e)) = wideBits (put' C' k h) := by
    funext a i b
    cases b with
    | none => simp only [wideBits, root_sign]
    | some b => simp only [wideBits]; rw [sum_put _ _ (·.wide a i b), sum_put _ _ (·.wide a i b)]; rfl
  have n : narrowBits (put' C' k (dialed (C' := C') k h e)) = narrowBits (put' C' k h) := by
    funext a i b
    cases b with
    | none => simp only [narrowBits, root_sign]
    | some b => simp only [narrowBits]; rw [sum_put _ _ (·.narrow a i b), sum_put _ _ (·.narrow a i b)]; rfl
  funext l; cases l <;> simp only [liftedBit, w, n, coin_dialed]
theorem parity_cell (a b) : parity (rootOf (put' C' k (dialed (C' := C') k h e)) (.cell a b)) = bitAt (target C' k h e a).val b := by
  have two : ∀ x y : Bit, x + (x + y) = y := by decide
  rw [root_cell, parity_turn]; exact two ..
/-- The difference opens as set. -/
theorem shown_difference (a) : shown (put' C' k (dialed (C' := C') k h e)) 0 (.difference a) = e a := by
  simp only [Run.Over.shown, parity_cell, coin_dialed, scaled_dialed]
  rw [number_bitAt (ZMod.val_lt _), ZMod.natCast_zmod_val, target]; ring
theorem shown_square (r) : shown (put' C' k (dialed (C' := C') k h e)) 0 (.square r) = shown (put' C' k h) 0 (.square r) := by
  rcases r with l | ⟨a, i⟩ | ⟨a, b⟩
  · simp only [Run.Over.shown, root_mask]
  · simp only [Run.Over.shown, root_sign]
  · simp only [Run.Over.shown, root_cell, square_turn]
theorem shown_lifted (l) : shown (put' C' k (dialed (C' := C') k h e)) 0 (.lifted l) = shown (put' C' k h) 0 (.lifted l) := by
  simp only [Run.Over.shown, root_mask, lifted_dialed]
/-- Setting the first difference again gives the first stream. -/
theorem dialed_back : dialed (C' := C') k (dialed (C' := C') k h e) (fun a => shown (put' C' k h) 0 (.difference a)) = h := by
  have r : (dialed (C' := C') k (dialed (C' := C') k h e) (fun a => shown (put' C' k h) 0 (.difference a))).1.root = h.1.root := by
    funext r
    rcases r with l | ⟨a, i⟩ | ⟨a, b⟩
    · rfl
    · rfl
    have t : target C' k (dialed (C' := C') k h e) (fun a => shown (put' C' k h) 0 (.difference a)) a =
        ((number fun b => parity (rootOf (put' C' k h) (.cell a b)) : ℕ) : Dial) := by
      simp only [target, Run.Over.shown, coin_dialed, scaled_dialed]; ring
    rw [dialed_root, t, ZMod.val_cast_of_lt (number_lt _), bitAt_number]
    dsimp only
    rw [parity_cell, root_cell, dialed_root]
    dsimp only
    rw [add_comm (bitAt _ _), turn_turn]; ring
  obtain ⟨h, m⟩ := h
  refine Prod.ext ?_ rfl
  show Frame.Sources.mk (dialed (C' := C') k (dialed (C' := C') k (h, m) e) (fun a => shown (put' C' k (h, m)) 0 (.difference a))).1.root
    _ _ _ _ _ _ _ _ _ _ = h
  rw [r]; rfl

end RobustTables.Batch.Over.Guesses
