import RobustTables.Proof.Batches.Program.Values
import MoulinTables.Proof.Engine.Values
import MoulinTables.Proof.Engine.Rules.Shape

/-! # The wires that read the reply to a square: their values on true replies, and properties that sums and maps keep -/
noncomputable section
namespace RobustTables.Batch.Wiring
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain MoulinTables MoulinTables.Run
open MoulinTables.Run.Frame hiding upWire bitWire nonceWire differenceForm matching Rules
open MoulinTables.Run.Over (rootOf nonceX liftedBit shown wideBits narrowBits)
open MoulinTables.Run.Worth (Is Lifts is_root is_draw is_scale two_cancel)
open MoulinTables.Run.Wired (all_scaleTo)
open MoulinCores.Run.Wired (Closed In wire_const wire_times wire_plus wire_total)
open MoulinCores.Circuits (Bit number square root lifted lifted_true)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}

/-- True squares are even. -/
theorem even_square {n : ℕ} (x : ZMod (2 ^ (n + 1))) : even (square x) = square x := by
  have : parity (square x) = 0 := Proof.parity_square x
  rw [parity, ZMod.natCast_eq_zero_iff] at this
  rw [even, Nat.mod_eq_zero_of_dvd this, Nat.cast_zero, sub_zero]

section Values
variable (P : (F.setting C C').Program) (h : (F.setting C C').Hand) {e : F.Values}
theorem is_up {r : F.Root} (he : e (.square r) = square (rootOf h.t r)) :
    Is F.words r.size (P.wire (upWire r) none h e) (((parity (rootOf h.t r)).val : ℤ)) := by
  rw [upWire, wire_times, wire_plus, wire_const]
  refine ((Is.up _).mul ((is_root P h e r).add (Is.up _))).of_eq ?_
  rw [he, even_square, Int.cast_natCast, ← lifted_true, lifted, mul_comm, sub_eq_add_neg (rootOf h.t r)]
theorem is_bit {y} (H : Lifts h.t e y) (l : F.Lifted) (hl : l.item = y) :
    Is F.words (Root.mask l).size (P.wire (bitWire l) none h e) (((liftedBit h.t l).val : ℤ)) := by
  rw [bitWire, wire_plus, wire_const, wire_times]
  refine ((Is.up _).add ((Is.up _).mul (is_up P h (H.1 (.mask l) hl)))).of_eq ?_
  simp only [H.2 l hl]
  rw [Int.cast_natCast, Int.cast_natCast, Proof.xor_val, two_cancel]
theorem shift_dvd {k b : ℕ} (hb : b ≤ k) : (2 : ℤ) ^ (k + 1) ∣ 2 ^ b * 2 ^ (k - b + 1) := by
  rw [← pow_add, show b + (k - b + 1) = k + 1 by omega]
theorem is_wide {a} (H : Lifts h.t e (true, a)) (i) : Is F.words 16 (P.wire (nonceWire a 16 (.inl i)) none h e) ((nonceX h.t a).1 i : ℤ) := by
  rw [nonceWire, wire_total, List.map_cons, List.sum_cons, List.map_map]
  refine ((is_scale P h e 16 (m := (Root.sign a (.inl i)).size) (c := -15) (dvd_mul_left _ _) (is_up P h (H.1 (.sign a (.inl i)) rfl))).add
    (Is.range fun b : Fin 4 => is_scale P h e 16 (m := (Root.mask (.wide a i b)).size) (shift_dvd (k := 16) (by omega))
      (is_bit P h H (.wide a i b) rfl))).of_eq ?_
  rw [← Int.cast_sum, ← Int.cast_add]
  refine congrArg _ ?_
  simp only [nonceX, PlaceCircuit.value, MoulinCores.Circuits.number, liftedBit, wideBits, Nat.cast_sum]
  push_cast
  rw [add_comm, sub_eq_add_neg]
  exact congrArg₂ (· + ·) rfl (by ring)
theorem is_narrow {a} (H : Lifts h.t e (true, a)) (i) : Is F.words 15 (P.wire (nonceWire a 15 (.inr i)) none h e) ((nonceX h.t a).2 i : ℤ) := by
  rw [nonceWire, wire_total, List.map_cons, List.sum_cons, List.map_map]
  refine ((is_scale P h e 15 (m := (Root.sign a (.inr i)).size) (c := -31) (dvd_mul_left _ _) (is_up P h (H.1 (.sign a (.inr i)) rfl))).add
    (Is.range fun b : Fin 5 => is_scale P h e 15 (m := (Root.mask (.narrow a i b)).size) (shift_dvd (k := 15) (by omega))
      (is_bit P h H (.narrow a i b) rfl))).of_eq ?_
  rw [← Int.cast_sum, ← Int.cast_add]
  refine congrArg _ ?_
  simp only [nonceX, PlaceCircuit.value, MoulinCores.Circuits.number, liftedBit, narrowBits, Nat.cast_sum]
  push_cast
  rw [add_comm, sub_eq_add_neg]
  exact congrArg₂ (· + ·) rfl (by ring)
theorem is_difference {a} (H : Lifts h.t e (false, a)) : Is F.words 21 (P.form (differenceForm a) 1 none h e) (shown h.t 0 (.difference a)) := by
  rw [form_one, differenceForm, List.map_nil, List.sum_nil, zero_add, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    List.map_map, List.map_map]
  have d (b : ℕ) (hb : b ≤ 21) (k : ℤ) : (2 : ℤ) ^ ((21 : Fin 22).val + 1) ∣ k * 2 ^ b * 2 ^ (21 - b + 1) := by
    rw [show (21 : Fin 22).val + 1 = 22 from rfl, mul_assoc, ← pow_add, show b + (21 - b + 1) = 22 by omega]; exact dvd_mul_left _ _
  refine (((is_draw P h e (m := 21) _).add (Is.range fun b : Fin 22 => is_scale P h e 21 (m := (Root.cell a b).size)
    (by simpa only [one_mul] using d b (by omega) 1) (is_up P h (H.1 (.cell a b) rfl)))).add
    (Is.range fun b : Fin 15 => is_scale P h e 21 (m := (Root.mask (.low a b)).size)
      (by simpa only [neg_one_mul] using d b (by omega) (-1)) (is_bit P h H (.low a b) rfl))).of_eq ?_
  have n {k : ℕ} (β : Fin k → Bit) : ∑ b : Fin k, ((2 ^ b.val * ((β b).val : ℤ) : ℤ) : Dial) = (number β : ℕ) := by
    simp only [MoulinCores.Circuits.number, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  have n' {k : ℕ} (β : Fin k → Bit) : ∑ b : Fin k, ((-2 ^ b.val * ((β b).val : ℤ) : ℤ) : Dial) = -(number β : ℕ) := by
    rw [← n, ← sum_neg_distrib]; exact sum_congr rfl fun b _ => by rw [neg_mul, Int.cast_neg]
  refine (congrArg₂ (fun u v : Dial => u + v) (congrArg₂ (fun u v : Dial => u + v)
    ((sum_neg_distrib _).trans (congrArg Neg.neg (Nat.cast_sum _ _).symm)) (n _)) (n' _)).trans ?_
  exact (by intros; ring : ∀ a b c : Dial, -a + b + -c = b - c - a) _ _ _
end Values

section Written
variable {view : F.Values → F.Values} {T : {k : Kind p.Party F.R.Slot} → (F.setting C C').Wire k → Prop} (hT : Closed (G := F.setting C C') view T)
  (hm : ∀ {k k' : Kind p.Party F.R.Slot} {w : (F.setting C C').Wire k} (m : k.Map k'), T w → T (w.map fun _ => m))
include hT
theorem all_upWire {r : F.Root} (hr : T (rootWire r)) (hv : ∀ e, view e (.square r) = e (.square r)) :
    In (G := F.setting C C') (slotOf r.item) T (upWire r) :=
  hT.times (MoulinCores.Run.Wired.words_respects F.words _) (fun e => by rw [hv]) (hT.plus ⟨hr, rfl⟩ (hT.const fun e => by rw [hv]))
theorem all_bitWire {l : F.Lifted} (hr : T (rootWire (.mask l))) (hv : ∀ e, view e (.square (.mask l)) = e (.square (.mask l)))
    (hl : ∀ e, view e (.lifted l) = e (.lifted l)) : In (G := F.setting C C') (slotOf l.item) T (bitWire l) :=
  hT.plus (hT.const fun e => by simp only [hl])
    (hT.times (MoulinCores.Run.Wired.words_respects F.words _) (fun e => by simp only [hl]) (all_upWire hT hr hv))
include hm
theorem all_nonceWire {a : F.Index} (hr : ∀ r : F.Root, r.item = (true, a) → T (rootWire r))
    (hv : ∀ e, (∀ r : F.Root, r.item = (true, a) → view e (.square r) = e (.square r)) ∧
      ∀ l : F.Lifted, l.item = (true, a) → view e (.lifted l) = e (.lifted l)) (n i) :
    In (G := F.setting C C') (F.nonceSlot a) T (nonceWire a n i) := by
  rcases i with i | i <;> refine hT.total fun y hy => ?_ <;> rcases List.mem_cons.1 hy with rfl | hy
  · exact all_scaleTo hm _ _ (all_upWire hT (hr _ rfl) fun e => (hv e).1 _ rfl)
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
    exact all_scaleTo hm _ _ (all_bitWire hT (hr _ rfl) (fun e => (hv e).1 _ rfl) fun e => (hv e).2 _ rfl)
  · exact all_scaleTo hm _ _ (all_upWire hT (hr _ rfl) fun e => (hv e).1 _ rfl)
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
    exact all_scaleTo hm _ _ (all_bitWire hT (hr _ rfl) (fun e => (hv e).1 _ rfl) fun e => (hv e).2 _ rfl)
end Written

end RobustTables.Batch.Wiring
