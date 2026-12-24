import OutsideTables.Proof.Engine.Over.Plan
import MoulinTables.Proof.Engine.Values.Wires

/-! # The values of the written wires and forms, on replies that are true where they are read -/
noncomputable section
namespace OutsideTables.Run.Worth
open Common Common.Negacyclic Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain Frame Over
open MoulinTables (Name Item Row Short Dial Fp Nonce Kit prime scaled scaledSum product up widened cross KeyTest gram)
open MoulinCores.Run (Words Lin Quad drawn const times total lin quad squared)
open MoulinCores.Run.Wired (rd rd_mul rd_up rd_alg rd_scale rd_intCast wire_const wire_times wire_draw_none wire_plus wire_total lin_value
  quad_value parity_sum twisted)
open MoulinCores.Circuits (Bit number square root lifted lifted_true)
open MoulinTables.Run (PlaceCircuit)
open MoulinTables.Run.Worth (Is Is.up Is.int Is.sum Is.range two_cancel dvd_shift dvd_neg_factor twisted_cross even_two)

variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h}
  (P : (F.setting C C').Program) (h : (F.setting C C').Hand) (e : F.Values)

/-! ## Bits -/
abbrev upE (F : Frame p) : Bit →+* F.E := ZMod.castHom (dvd_refl 2) F.E
theorem prE_up (b : Bit) : F.prE (upE F b) = b := F.bits.pr_up b
/-- The value of the wire of a kept place. -/
def keptAt (t : F.Streams) (e : F.Values) (x : F.Spot) : (F.kind x.sort).V := ∑ U, (t U).2 x + e x
theorem wire_drawBit {s} (g : F.Sources → Bit) : P.wire (draw s .bit g) none h e = upE F (∑ U, g (h.t U).1) := by
  rw [map_sum]; exact wire_draw_none P h e _
theorem wire_heldAt (x : F.Spot) : P.wire (held x) none h e = (∑ U, (F.kind x.sort).up ((h.t U).2 x)) + (F.kind x.sort).up (e x) := by
  rw [held, wire_held, wire_mask_none]
theorem wire_parity (r : F.Root) : P.wire (parityWire r) none h e = upE F (parity (rootOf h.t r)) :=
  (wire_drawBit P h e _).trans (by rw [rootOf, parity_sum])
def wideAll (t : F.Streams) (e : F.Values) (a : F.Index) (i : Fin (5 * 256)) : Option (Fin F.wide.drawn) ⊕ F.wide.gates.Gate → Bit :=
  Sum.elim (wideBits t a i) fun x => keptAt t e (.wide a i x)
def narrowAll (t : F.Streams) (e : F.Values) (a : F.Index) (i : Fin (6 * 256)) : Option (Fin F.narrow.drawn) ⊕ F.narrow.gates.Gate → Bit :=
  Sum.elim (narrowBits t a i) fun x => keptAt t e (.narrow a i x)
def tossAll (t : F.Streams) (e : F.Values) (a : F.Index) : Fin F.kit.drawn ⊕ F.kit.toss.Gate → Bit :=
  Sum.elim (coinBits t a) fun x => keptAt t e (.toss a x)
/-- The top seven bits of `o`. -/
def topBits (t : F.Streams) (a : F.Index) (b : Fin 7) : Bit := parity (rootOf t (.cell a ⟨15 + b.val, by have := b.2; clear * - this; omega⟩))
def cellsAll (t : F.Streams) (e : F.Values) (a : F.Index) : (Fin 7 ⊕ Fin 123) ⊕ F.kit.cells.Gate → Bit :=
  Sum.elim (Sum.elim (topBits t a) fun i => (F.kit.above i).value () (tossAll t e a)) fun x => keptAt t e (.cells a x)
theorem wire_wide (a i v) : P.wire (wideWire a i v) none h e = upE F (wideAll h.t e a i v) := by
  rcases v with (_ | b) | x
  · exact wire_parity P h e _
  · exact wire_drawBit P h e _
  · exact (wire_heldAt P h e _).trans (by rw [wideAll, Sum.elim_inr, keptAt, map_add, map_sum])
theorem wire_narrow (a i v) : P.wire (narrowWire a i v) none h e = upE F (narrowAll h.t e a i v) := by
  rcases v with (_ | b) | x
  · exact wire_parity P h e _
  · exact wire_drawBit P h e _
  · exact (wire_heldAt P h e _).trans (by rw [narrowAll, Sum.elim_inr, keptAt, map_add, map_sum])
theorem wire_toss (a v) : P.wire (tossWire a v) none h e = upE F (tossAll h.t e a v) := by
  rcases v with b | x
  · exact (wire_drawBit P h e _).trans (by rw [tossAll, Sum.elim_inl, coinBits, Finset.sum_apply])
  · exact (wire_heldAt P h e _).trans (by rw [tossAll, Sum.elim_inr, keptAt, map_add, map_sum])
theorem wire_cells (a v) : P.wire (cellsWire a v) none h e = upE F (cellsAll h.t e a v) := by
  rcases v with (b | b) | x
  · exact wire_parity P h e _
  · exact lin_value P h e _ _ _ _ (Lin.reads_all _) fun v _ => wire_toss P h e a v
  · exact (wire_heldAt P h e _).trans (by rw [cellsAll, Sum.elim_inr, keptAt, map_add, map_sum])
/-- The bit of a lifted place, on any replies. -/
def liftedAt (t : F.Streams) (e : F.Values) : F.Lifted → Bit
  | .wide a i b => (F.wide.out b).value () (wideAll t e a i) | .narrow a i b => (F.narrow.out b).value () (narrowAll t e a i)
  | .low a b => (F.kit.low b).value () (tossAll t e a)
theorem form_lifted (l : F.Lifted) : P.form (liftedForm l) 1 none h e = upE F (liftedAt h.t e l) := by
  cases l
  · exact quad_value P h e _ _ _ _ (Quad.reads_all _) fun v _ => wire_wide P h e _ _ v
  · exact quad_value P h e _ _ _ _ (Quad.reads_all _) fun v _ => wire_narrow P h e _ _ v
  · exact quad_value P h e _ _ _ _ (Quad.reads_all _) fun v _ => wire_toss P h e _ v

/-! ## Values modulo powers of 2 -/
theorem is_draw {s} {m : Fin 22} (g : F.Sources → ZMod (2 ^ (m.val + 1))) :
    Is F.words m (P.wire (draw s (.ring m) g) none h e) (∑ U, g (h.t U).1) :=
  (wire_draw_none P h e (k := F.words.kind m) _).symm ▸ Is.sum univ fun _ => Is.up _
theorem is_root (r : F.Root) : Is F.words r.size (P.wire (rootWire r) none h e) (rootOf h.t r) := is_draw P h e _
theorem is_squared (r : F.Root) : Is F.words r.size (P.form (squared (rootWire r)) 1 none h e) (square (rootOf h.t r)) := by
  rw [form_one]
  simp only [squared, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact (((is_root P h e r).mul (is_root P h e r)).add (is_root P h e r)).of_eq (by rw [MoulinCores.Circuits.square, sq])
theorem is_up {r : F.Root} (he : e (.square r) = square (rootOf h.t r)) :
    Is F.words r.size (P.wire (upWire r) none h e) (((parity (rootOf h.t r)).val : ℤ)) := by
  rw [upWire, wire_times, wire_plus, wire_const]
  refine ((Is.up _).mul ((is_root P h e r).add (Is.up _))).of_eq ?_
  rw [he, Int.cast_natCast, ← lifted_true, lifted, mul_comm, sub_eq_add_neg (rootOf h.t r)]
theorem is_bit {l : F.Lifted} {b : Bit} (he : e (.square (.mask l)) = square (rootOf h.t (.mask l)))
    (hl : e (.lifted l) = b + parity (rootOf h.t (.mask l))) : Is F.words (Root.mask l).size (P.wire (bitWire l) none h e) ((b.val : ℤ)) := by
  rw [bitWire, wire_plus, wire_const, wire_times]
  refine ((Is.up _).add ((Is.up _).mul (is_up P h e he))).of_eq ?_
  simp only [hl]
  rw [Int.cast_natCast, Int.cast_natCast, Proof.xor_val, two_cancel]
theorem is_scale {m : Fin 22} (n : Fin 22) {c z : ℤ} {w : F.Line C C' (.ring m)} (hc : (2 : ℤ) ^ (n.val + 1) ∣ c * 2 ^ (m.val + 1))
    (a : Is F.words m (P.wire w none h e) z) : Is F.words n (P.wire (scaleTo n c w) none h e) (c * z : ℤ) := by
  rw [scaleTo, wire_map]; exact a.scale n hc
/-- The replies of the squares and lifted bits of an item are true. -/
def Lifts (t : F.Streams) (e : F.Values) (y : Bool × F.Index) : Prop :=
  (∀ r : F.Root, r.item = y → e (.square r) = square (rootOf t r)) ∧
    ∀ l : F.Lifted, l.item = y → e (.lifted l) = liftedBit t l + parity (rootOf t (.mask l))
variable {e}
theorem Lifts.bit {y} (H : Lifts h.t e y) (l : F.Lifted) (hl : l.item = y) :
    Is F.words (Root.mask l).size (P.wire (bitWire l) none h e) (((liftedBit h.t l).val : ℤ)) := is_bit P h e (H.1 _ hl) (H.2 _ hl)
theorem is_wide {a} (H : Lifts h.t e (true, a)) (n : Fin 22) {c : ℤ} (hc : (2 : ℤ) ^ (n.val + 1) ∣ c * 2 ^ (16 + 1)) (i) :
    Is F.words n (P.wire (nonceWire a n c (.inl i)) none h e) (c * (nonceX h.t a).1 i : ℤ) := by
  rw [nonceWire, wire_total, List.map_cons, List.sum_cons, List.map_map]
  refine ((is_scale P h e n (m := (Root.sign a (.inl i)).size) (c := -15 * c) (dvd_neg_factor (k := 16) (-15) hc) (is_up P h e (H.1 (.sign a (.inl i)) rfl))).add
    (Is.range fun b : Fin 4 => is_scale P h e n (m := (Root.mask (.wide a i b)).size) (dvd_shift (k := 16) hc (by omega))
      (H.bit P h (.wide a i b) rfl))).of_eq ?_
  rw [← Int.cast_sum, ← Int.cast_add]
  refine congrArg _ ?_
  simp only [nonceX, PlaceCircuit.value, MoulinCores.Circuits.number, liftedBit, wideBits, Nat.cast_sum, mul_sub, mul_sum]
  push_cast
  rw [add_comm, sub_eq_add_neg]
  exact congrArg₂ (· + ·) (sum_congr rfl fun b _ => by ring) (by ring)
theorem is_narrow {a} (H : Lifts h.t e (true, a)) (n : Fin 22) {c : ℤ} (hc : (2 : ℤ) ^ (n.val + 1) ∣ c * 2 ^ (15 + 1)) (i) :
    Is F.words n (P.wire (nonceWire a n c (.inr i)) none h e) (c * (nonceX h.t a).2 i : ℤ) := by
  rw [nonceWire, wire_total, List.map_cons, List.sum_cons, List.map_map]
  refine ((is_scale P h e n (m := (Root.sign a (.inr i)).size) (c := -31 * c) (dvd_neg_factor (k := 15) (-31) hc) (is_up P h e (H.1 (.sign a (.inr i)) rfl))).add
    (Is.range fun b : Fin 5 => is_scale P h e n (m := (Root.mask (.narrow a i b)).size) (dvd_shift (k := 15) hc (by omega))
      (H.bit P h (.narrow a i b) rfl))).of_eq ?_
  rw [← Int.cast_sum, ← Int.cast_add]
  refine congrArg _ ?_
  simp only [nonceX, PlaceCircuit.value, MoulinCores.Circuits.number, liftedBit, narrowBits, Nat.cast_sum, mul_sub, mul_sum]
  push_cast
  rw [add_comm, sub_eq_add_neg]
  exact congrArg₂ (· + ·) (sum_congr rfl fun b _ => by ring) (by ring)
theorem is_key {s : Pair} (hF : Fair s h) (v : ZMod (2 ^ ((16 : Fin 22).val + 1))) (l) : Is F.words 16
    (P.wire (times (fun _ => v) (Wire.last (G := F.setting C C') (.ring 16) l)) none h e) (v * (Sum.elim s.1 s.2 l.2 : ℤ)) := by
  rw [wire_times, wire_last, hF]; exact (Is.up _).mul (Is.int _)
theorem wire_narrow_same (a i) : P.wire (nonceWire a 16 1 (.inr i)) none h e = P.wire (nonceWire a 15 1 (.inr i)) none h e := by
  rw [nonceWire, nonceWire, wire_total, wire_total, List.map_cons, List.map_cons, List.map_map, List.map_map]
  refine congrArg List.sum (congrArg₂ _ ?_ (List.map_congr_left fun b _ => ?_))
  · rw [scaleTo, scaleTo, wire_map, wire_map]; rfl
  · rw [comp_apply, comp_apply, scaleTo, scaleTo, wire_map, wire_map]; rfl
/-- An even multiple of the key, times a value modulo `2^16`. -/
theorem is_twice {s : Pair} (hF : Fair s h) {v : ZMod (2 ^ ((16 : Fin 22).val + 1))} (hv : 2 ∣ v.val) (l) {y : F.words.R} {z : ℤ}
    (hy : Is F.words 15 y z) : Is F.words 16 (P.wire (times (fun _ => v) (Wire.last (G := F.setting C C') (.ring 16) l)) none h e * y)
      (v * (Sum.elim s.1 s.2 l.2 : ℤ) * z) := by
  have k : P.wire (times (fun _ => v) (Wire.last (G := F.setting C C') (.ring 16) l)) none h e = ((v.val * Sum.elim s.1 s.2 l.2 : ℤ) : F.words.R) := by
    rw [wire_times, wire_last, hF, Int.cast_mul, Int.cast_natCast]
    exact congrArg (· * _) (map_natCast F.words.alg _)
  obtain ⟨u, hu⟩ := hv
  rw [k]
  refine (hy.scale 16 ?_).of_eq (by rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val])
  rw [hu, show (16 : Fin 22).val + 1 = 16 + 1 from rfl, show (15 : Fin 22).val + 1 = 16 from rfl, pow_succ']
  exact mul_dvd_mul ((Int.natCast_dvd_natCast.2 (dvd_mul_right 2 u)).mul_right _) dvd_rfl
theorem is_cover {a} {s : Pair} (hF : Fair s h) (H : Lifts h.t e (true, a)) (c) :
    Is F.words 16 (P.form (coverForm a c) 1 none h e) (shown h.t s (.cover a c)) := by
  rw [form_one, coverForm, List.map_append, List.sum_append, List.map_map, List.map_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, wire_times]
  refine (((Is.range fun i => (is_key P h hF _ _).mul (is_wide P h H 16 (c := 1) (by norm_num) i)).add
    (Is.range fun i => is_twice P h hF (even_two _) _ ((wire_narrow_same P h a i).symm ▸ is_narrow P h H 15 (c := 1) (by norm_num) i))).add
    ((Is.up _).mul (is_draw P h e (m := 16) _))).of_eq ?_
  refine Eq.trans (b := ((cross (nonceX h.t a).1 s.1 c : Short) + 2 * (cross (nonceX h.t a).2 s.2 c : Short)) - ∑ U, (h.t U).1.r a c) ?_ ?_
  · rw [← twisted_cross, ← twisted_cross, mul_sum univ _ (2 : Short), sub_eq_add_neg]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_)) ?_
    · rw [one_mul, mul_comm]; rfl
    · rw [one_mul, Sum.elim_inr]
      split_ifs
      · exact (by intros; ring : ∀ u v : Short, 2 * u * v = 2 * (v * (1 * u))) _ _
      · exact (by intros; ring : ∀ u v : Short, -2 * u * v = 2 * (v * (-1 * u))) _ _
    · exact neg_one_mul (α := Short) (∑ U, (h.t U).1.r a c)
  · refine congrArg (· - _) ?_
    rw [product, Pi.add_apply, Pi.mul_apply, Int.cast_add, Int.cast_mul]; rfl
theorem is_difference {a} {s : Pair} (H : Lifts h.t e (false, a)) :
    Is F.words 21 (P.form (differenceForm a) 1 none h e) (shown h.t s (.difference a)) := by
  rw [form_one, differenceForm, List.map_nil, List.sum_nil, zero_add, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    List.map_map, List.map_map]
  have d (b : ℕ) (hb : b ≤ 21) (k : ℤ) : (2 : ℤ) ^ ((21 : Fin 22).val + 1) ∣ k * 2 ^ b * 2 ^ (21 - b + 1) := by
    rw [show (21 : Fin 22).val + 1 = 22 from rfl, mul_assoc, ← pow_add, show b + (21 - b + 1) = 22 by omega]; exact dvd_mul_left _ _
  refine (((is_draw P h e (m := 21) _).add (Is.range fun b : Fin 22 => is_scale P h e 21 (m := (Root.cell a b).size)
    (by simpa only [one_mul] using d b (by omega) 1) (is_up P h e (H.1 (.cell a b) rfl)))).add
    (Is.range fun b : Fin 15 => is_scale P h e 21 (m := (Root.mask (.low a b)).size)
      (by simpa only [neg_one_mul] using d b (by omega) (-1)) (H.bit P h (.low a b) rfl))).of_eq ?_
  have n {k : ℕ} (β : Fin k → Bit) : ∑ b : Fin k, ((2 ^ b.val * ((β b).val : ℤ) : ℤ) : Dial) = (number β : ℕ) := by
    simp only [MoulinCores.Circuits.number, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  have n' {k : ℕ} (β : Fin k → Bit) : ∑ b : Fin k, ((-2 ^ b.val * ((β b).val : ℤ) : ℤ) : Dial) = -(number β : ℕ) := by
    rw [← n, ← sum_neg_distrib]; exact sum_congr rfl fun b _ => by rw [neg_mul, Int.cast_neg]
  refine (congrArg₂ (fun u v : Dial => u + v) (congrArg₂ (fun u v : Dial => u + v) ((sum_neg_distrib _).trans (congrArg Neg.neg (Nat.cast_sum _ _).symm)) (n _)) (n' _)).trans ?_
  exact (by intros; ring : ∀ a b c : Dial, -a + b + -c = b - c - a) _ _ _

end OutsideTables.Run.Worth
