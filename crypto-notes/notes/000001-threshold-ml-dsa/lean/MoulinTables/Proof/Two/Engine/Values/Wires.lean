import MoulinTables.Proof.Two.Engine.Plan
import MoulinCores.Proof.Engine.Values

/-! # The values of the written wires and forms, on replies that are true where they are read -/
noncomputable section
namespace MoulinTables.Two.Run.Worth
open Common Common.Negacyclic Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain
open _root_.MoulinTables.Two.Run.Frame Over
open MoulinCores.Run (Words Lin Quad drawn const times total lin quad squared)
open MoulinCores.Run.Wired (rd rd_mul rd_up rd_alg rd_scale rd_intCast wire_const wire_times wire_draw_none wire_plus wire_total lin_value
  quad_value parity_sum twisted)
open MoulinCores.Circuits (Bit number square root lifted lifted_true)

/-! ## Elements of the ring of points that hold a value -/
section Holds
variable {H σ : Type} {n : ℕ} {w : Words H σ n} {m : Fin (n + 1)} {y y' : w.R} {v v' : ZMod (2 ^ (m.val + 1))}
variable (w m) in
/-- The element is a value, and reads as `v`. -/
def Is (y : w.R) (v : ZMod (2 ^ (m.val + 1))) : Prop := y ∈ w.alg.range ∧ rd w m y = v
theorem Is.up (v : ZMod (2 ^ (m.val + 1))) : Is w m ((w.kind m).up v) v := ⟨(w.kind m).up_mem v, rd_up w m v⟩
theorem Is.int (c : ℤ) : Is w m c c := ⟨intCast_mem _ c, rd_intCast w m c⟩
theorem Is.add (a : Is w m y v) (b : Is w m y' v') : Is w m (y + y') (v + v') :=
  ⟨add_mem a.1 b.1, (map_add (w.kind m).pr y y').trans (congrArg₂ (· + ·) a.2 b.2)⟩
theorem Is.mul (a : Is w m y v) (b : Is w m y' v') : Is w m (y * y') (v * v') :=
  ⟨mul_mem a.1 b.1, (rd_mul w m a.1 b.1).trans (congrArg₂ (· * ·) a.2 b.2)⟩
theorem Is.zero : Is w m 0 0 := ⟨zero_mem _, map_zero (w.kind m).pr⟩
theorem Is.of_eq (a : Is w m y v) (e : v = v') : Is w m y v' := e ▸ a
theorem Is.sum {ι : Type} (s : Finset ι) {f : ι → w.R} {g : ι → ZMod (2 ^ (m.val + 1))} (a : ∀ i, Is w m (f i) (g i)) :
    Is w m (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  ⟨sum_mem fun i _ => (a i).1, (map_sum (w.kind m).pr f s).trans (sum_congr rfl fun i _ => (a i).2)⟩
theorem Is.range {k : ℕ} {f : Fin k → w.R} {g : Fin k → ZMod (2 ^ (m.val + 1))} (a : ∀ i, Is w m (f i) (g i)) :
    Is w m ((List.finRange k).map f).sum (∑ i, g i) := Fin.sum_univ_def f ▸ Is.sum univ a
theorem Is.scale (m' : Fin (n + 1)) {c z : ℤ} (hc : (2 : ℤ) ^ (m'.val + 1) ∣ c * 2 ^ (m.val + 1)) (a : Is w m y z) : Is w m' (c * y) (c * z : ℤ) := by
  refine ⟨mul_mem (intCast_mem _ c) a.1, ?_⟩
  rw [rd_scale w m m' hc a.1, a.2, ← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.val_intCast, ← mul_sub]
  push_cast
  exact hc.trans (mul_dvd_mul_left c (by exact_mod_cast Int.dvd_self_sub_emod))
/-- A ring map that kills `2^(m + 1)` reads the value. -/
theorem Is.down {R : Type} [CommRing R] (d : w.R →+* R) (hd : (2 : R) ^ (m.val + 1) = 0) {z : ℤ} (a : Is w m y z) : d y = z := by
  obtain ⟨⟨c, rfl⟩, e⟩ := a
  rw [rd_alg, ← ZMod.natCast_zmod_val c, map_natCast, ← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub] at e
  obtain ⟨k, hk⟩ := e
  rw [← ZMod.natCast_zmod_val c, map_natCast, map_natCast, show z = c.val + (2 ^ (m.val + 1) : ℕ) * k by omega]
  push_cast
  rw [hd, zero_mul, add_zero]
end Holds

/-! ## The sizes of a row -/
section Sizes
variable (r : Row)
theorem wide_succ : r.wideTop.val = r.narrowTop.val + 1 := by cases r <;> rfl
theorem wide_n : r.wideTop.val + 1 = r.n := by cases r <;> rfl
theorem narrow_n : r.narrowTop.val + 1 = r.n - 1 := by cases r <;> rfl
theorem narrow_ge : 15 ≤ r.narrowTop.val := by cases r <;> decide
theorem low_le : r.lowBits ≤ 21 := by cases r <;> decide
theorem cell_size : 2 ^ 22 / r.cells = 2 ^ r.lowBits := by cases r <;> rfl
/-- The ring of the wide part, under its two names. -/
def word : Ring r →+* ZMod (2 ^ (r.wideTop.val + 1)) := ZMod.castHom (by rw [wide_n]) _
theorem word_val (x : Ring r) : (x.val : ZMod (2 ^ (r.wideTop.val + 1))) = word r x :=
  (map_natCast (word r) _).symm.trans (congrArg _ (ZMod.natCast_zmod_val x))
theorem near_word (b : ℕ) (x : Ring r) : near b (a := 2 ^ (r.wideTop.val + 1)) x.val = near b x := by
  have e : (x.val : ZMod (2 ^ (r.wideTop.val + 1))).val = x.val := ZMod.val_cast_of_lt (by rw [wide_n]; exact x.val_lt)
  rw [near, near, e, wide_n]
theorem even_two (b : Prop) [Decidable b] :
    2 ∣ (if b then ((2 : ℤ) : ZMod (2 ^ (r.wideTop.val + 1))) else -((2 : ℤ) : ZMod (2 ^ (r.wideTop.val + 1)))).val := by
  cases r <;> split_ifs <;> decide +kernel
end Sizes

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}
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
/-- The top bits of `o`. -/
def topBits (t : F.Streams) (a : F.Index) (b : Fin p.row.cellBits) : Bit := parity (rootOf t (.cell a (p.row.topBit b)))
def cellsAll (t : F.Streams) (e : F.Values) (a : F.Index) : (Fin p.row.cellBits ⊕ Fin p.row.top) ⊕ F.kit.cells.Gate → Bit :=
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
theorem two_cancel (u v : Bit) : u + v + v = u := by revert u v; decide
theorem is_bit {l : F.Lifted} {b : Bit} (he : e (.square (.mask l)) = square (rootOf h.t (.mask l)))
    (hl : e (.lifted l) = b + parity (rootOf h.t (.mask l))) : Is F.words (Root.mask l).size (P.wire (bitWire l) none h e) ((b.val : ℤ)) := by
  rw [bitWire, wire_plus, wire_const, wire_times]
  refine ((Is.up _).add ((Is.up _).mul (is_up P h e he))).of_eq ?_
  simp only [hl]
  rw [Int.cast_natCast, Int.cast_natCast, Proof.xor_val, two_cancel]
theorem is_scale {m : Fin 22} (n : Fin 22) {c z : ℤ} {w : F.Line C C' (.ring m)} (hc : (2 : ℤ) ^ (n.val + 1) ∣ c * 2 ^ (m.val + 1))
    (a : Is F.words m (P.wire w none h e) z) : Is F.words n (P.wire (scaleTo n c w) none h e) (c * z : ℤ) := by
  rw [scaleTo, wire_map]; exact a.scale n hc
theorem dvd_shift {n k b : ℕ} {c : ℤ} (hc : (2 : ℤ) ^ n ∣ c * 2 ^ (k + 1)) (hb : b ≤ k) : (2 : ℤ) ^ n ∣ 2 ^ b * c * 2 ^ (k - b + 1) := by
  rwa [mul_right_comm, ← pow_add, show b + (k - b + 1) = k + 1 by omega, mul_comm]
theorem dvd_neg_factor {u c : ℤ} {k : ℕ} (d : ℤ) (hc : u ∣ c * 2 ^ (k + 1)) : u ∣ d * c * 2 ^ (k + 1) := by rw [mul_assoc]; exact hc.mul_left _
/-- The part of an attempt that a value serves: the nonce (`true`) or the kit. -/
def liftedPart : F.Lifted → Bool × F.Index | .wide a .. | .narrow a .. => (true, a) | .low a _ => (false, a)
def rootPart : F.Root → Bool × F.Index | .mask l => liftedPart l | .sign a _ => (true, a) | .cell a _ => (false, a)
theorem liftedPart_index (l : F.Lifted) : (liftedPart l).2 = l.index := by cases l <;> rfl
theorem rootPart_index (r : F.Root) : (rootPart r).2 = r.index := by
  cases r
  exacts [liftedPart_index _, rfl, rfl]
/-- The replies of the squares and lifted bits of a part are true. -/
def Lifts (t : F.Streams) (e : F.Values) (y : Bool × F.Index) : Prop :=
  (∀ r : F.Root, rootPart r = y → e (.square r) = square (rootOf t r)) ∧
    ∀ l : F.Lifted, liftedPart l = y → e (.lifted l) = liftedBit t l + parity (rootOf t (.mask l))
variable {e}
theorem Lifts.bit {y} (H : Lifts h.t e y) (l : F.Lifted) (hl : liftedPart l = y) :
    Is F.words (Root.mask l).size (P.wire (bitWire l) none h e) (((liftedBit h.t l).val : ℤ)) := is_bit P h e (H.1 _ hl) (H.2 _ hl)
theorem is_wide {a} (H : Lifts h.t e (true, a)) (n : Fin 22) {c : ℤ} (hc : (2 : ℤ) ^ (n.val + 1) ∣ c * 2 ^ (p.row.wideTop.val + 1)) (i) :
    Is F.words n (P.wire (nonceWire a n c (.inl i)) none h e) (c * (nonceX h.t a).1 i : ℤ) := by
  rw [nonceWire, wire_total, List.map_cons, List.sum_cons, List.map_map]
  refine ((is_scale P h e n (m := (Root.sign a (.inl i)).size) (c := -15 * c) (dvd_neg_factor (-15) hc) (is_up P h e (H.1 (.sign a (.inl i)) rfl))).add
    (Is.range fun b : Fin 4 => is_scale P h e n (m := (Root.mask (.wide a i b)).size) (dvd_shift hc (by have := narrow_ge p.row; have := wide_succ p.row; omega))
      (H.bit P h (.wide a i b) rfl))).of_eq ?_
  rw [← Int.cast_sum, ← Int.cast_add]
  refine congrArg _ ?_
  simp only [nonceX, MoulinTables.Run.PlaceCircuit.value, MoulinCores.Circuits.number, liftedBit, wideBits, Nat.cast_sum, mul_sub, mul_sum]
  push_cast
  rw [add_comm, sub_eq_add_neg]
  exact congrArg₂ (· + ·) (sum_congr rfl fun b _ => by ring) (by ring)
theorem is_narrow {a} (H : Lifts h.t e (true, a)) (n : Fin 22) {c : ℤ} (hc : (2 : ℤ) ^ (n.val + 1) ∣ c * 2 ^ (p.row.narrowTop.val + 1)) (i) :
    Is F.words n (P.wire (nonceWire a n c (.inr i)) none h e) (c * (nonceX h.t a).2 i : ℤ) := by
  rw [nonceWire, wire_total, List.map_cons, List.sum_cons, List.map_map]
  refine ((is_scale P h e n (m := (Root.sign a (.inr i)).size) (c := -31 * c) (dvd_neg_factor (-31) hc) (is_up P h e (H.1 (.sign a (.inr i)) rfl))).add
    (Is.range fun b : Fin 5 => is_scale P h e n (m := (Root.mask (.narrow a i b)).size) (dvd_shift hc (by have := narrow_ge p.row; omega))
      (H.bit P h (.narrow a i b) rfl))).of_eq ?_
  rw [← Int.cast_sum, ← Int.cast_add]
  refine congrArg _ ?_
  simp only [nonceX, MoulinTables.Run.PlaceCircuit.value, MoulinCores.Circuits.number, liftedBit, narrowBits, Nat.cast_sum, mul_sub, mul_sum]
  push_cast
  rw [add_comm, sub_eq_add_neg]
  exact congrArg₂ (· + ·) (sum_congr rfl fun b _ => by ring) (by ring)
theorem twisted_cross (R : Type) [CommRing R] {k : ℕ} (x s : Vec k ℤ) (c : Fin 256) :
    ∑ i : Fin (k * 256), (x i : R) * ((if c ≤ i.modNat then 1 else -1) * s (finProdFinEquiv (i.divNat, i.modNat - c))) = (cross x s c : R) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, cross, Finset.sum_apply, Int.cast_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul, Int.cast_sum, ← (Equiv.subLeft c).sum_comp]
  refine sum_congr rfl fun e _ => ?_
  simp only [divNat_pair, modNat_pair, Equiv.subLeft_apply, conj, elt, sub_sub_cancel_left]
  by_cases h0 : e = 0
  · subst h0; simp
  · have : e ≤ c ↔ ¬ c ≤ c - e := by
      have : e.val ≠ 0 := fun z => h0 (Fin.ext z)
      have := c.2; have := e.2
      simp only [Fin.le_def, Fin.sub_def]; omega
    by_cases h1 : e ≤ c
    · simp [h0, h1, this.1 h1]
    · simp [h0, h1, not_not.1 (mt this.2 h1)]
theorem is_key {s : Pair} (hF : Fair s h) (v : ZMod (2 ^ (p.row.wideTop.val + 1))) (l) : Is F.words p.row.wideTop
    (P.wire (times (fun _ => v) (Wire.last (G := F.setting C C') (.ring p.row.wideTop) l)) none h e) (v * (Sum.elim s.1 s.2 l.2 : ℤ)) := by
  rw [wire_times, wire_last, hF.1]; exact (Is.up _).mul (Is.int _)
theorem wire_narrow_same (a i) (m n : Fin 22) : P.wire (nonceWire a m 1 (.inr i)) none h e = P.wire (nonceWire a n 1 (.inr i)) none h e := by
  rw [nonceWire, nonceWire, wire_total, wire_total, List.map_cons, List.map_cons, List.map_map, List.map_map]
  refine congrArg List.sum (congrArg₂ _ ?_ (List.map_congr_left fun b _ => ?_))
  · rw [scaleTo, scaleTo, wire_map, wire_map]; rfl
  · rw [comp_apply, comp_apply, scaleTo, scaleTo, wire_map, wire_map]; rfl
/-- An even multiple of the key, times a value modulo `2^(n - 1)`. -/
theorem is_twice {s : Pair} (hF : Fair s h) {v : ZMod (2 ^ (p.row.wideTop.val + 1))} (hv : 2 ∣ v.val) (l) {y : F.words.R} {z : ℤ}
    (hy : Is F.words p.row.narrowTop y z) : Is F.words p.row.wideTop
      (P.wire (times (fun _ => v) (Wire.last (G := F.setting C C') (.ring p.row.wideTop) l)) none h e * y) (v * (Sum.elim s.1 s.2 l.2 : ℤ) * z) := by
  have k : P.wire (times (fun _ => v) (Wire.last (G := F.setting C C') (.ring p.row.wideTop) l)) none h e =
      ((v.val * Sum.elim s.1 s.2 l.2 : ℤ) : F.words.R) := by
    rw [wire_times, wire_last, hF.1, Int.cast_mul, Int.cast_natCast]
    exact congrArg (· * _) (map_natCast F.words.alg _)
  obtain ⟨u, hu⟩ := hv
  rw [k]
  refine (hy.scale p.row.wideTop ?_).of_eq (by rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val])
  rw [hu, wide_succ, pow_succ']
  exact mul_dvd_mul ((Int.natCast_dvd_natCast.2 (dvd_mul_right 2 u)).mul_right _) dvd_rfl
theorem is_cover {a} {s : Pair} (hF : Fair s h) (H : Lifts h.t e (true, a)) (c) :
    Is F.words p.row.wideTop (P.form (coverForm a c) 1 none h e) (shown h.t s (.cover a c)) := by
  rw [form_one, coverForm, List.map_append, List.sum_append, List.map_map, List.map_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, wire_times]
  refine (((Is.range fun i => (is_key P h hF _ _).mul (is_wide P h H _ (c := 1) (by rw [one_mul]) i)).add
    (Is.range fun i => is_twice P h hF (even_two _ _) _ ((wire_narrow_same P h a i _ _).symm ▸ is_narrow P h H _ (c := 1) (by rw [one_mul]) i))).add
    ((Is.up _).mul (is_draw P h e (m := p.row.wideTop) _))).of_eq ?_
  refine Eq.trans (b := ((cross (nonceX h.t a).1 s.1 c : ZMod (2 ^ (p.row.wideTop.val + 1))) + 2 * (cross (nonceX h.t a).2 s.2 c : ZMod _)) -
    ∑ U, ((((h.t U).1.piece a).1 c).val : ZMod _)) ?_ ?_
  · rw [← twisted_cross, ← twisted_cross, mul_sum univ _ (2 : ZMod _), sub_eq_add_neg]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_)) (neg_one_mul _)
    · rw [one_mul, mul_comm, Int.cast_one]; rfl
    · rw [one_mul, Sum.elim_inr, Int.cast_ofNat]
      split_ifs <;> ring
  · refine Eq.trans ?_ (word_val p.row (coverOf h.t s a c)).symm
    rw [coverOf, map_sub, map_sum, map_intCast, product, Pi.add_apply, Pi.mul_apply, Int.cast_add, Int.cast_mul]
    simp only [word_val]
    exact congrArg (fun z => _ + z * _ - _) (Int.cast_ofNat 2).symm
theorem is_difference {a} {s : Pair} (H : Lifts h.t e (false, a)) :
    Is F.words 21 (P.form (differenceForm a) 1 none h e) (shown h.t s (.difference a)) := by
  rw [form_one, differenceForm, List.map_nil, List.sum_nil, zero_add, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    List.map_map, List.map_map]
  have d (b : ℕ) (hb : b ≤ 21) (k : ℤ) : (2 : ℤ) ^ ((21 : Fin 22).val + 1) ∣ k * 2 ^ b * 2 ^ (21 - b + 1) := by
    rw [show (21 : Fin 22).val + 1 = 22 from rfl, mul_assoc, ← pow_add, show b + (21 - b + 1) = 22 by omega]; exact dvd_mul_left _ _
  refine (((is_draw P h e (m := 21) _).add (Is.range fun b : Fin 22 => is_scale P h e 21 (m := (Root.cell a b).size)
    (by simpa only [one_mul] using d b (by omega) 1) (is_up P h e (H.1 (.cell a b) rfl)))).add
    (Is.range fun b : Fin p.row.lowBits => is_scale P h e 21 (m := (Root.mask (.low a b)).size)
      (by simpa only [neg_one_mul] using d b (by have := low_le p.row; omega) (-1)) (H.bit P h (.low a b) rfl))).of_eq ?_
  have n {k : ℕ} (β : Fin k → Bit) : ∑ b : Fin k, ((2 ^ b.val * ((β b).val : ℤ) : ℤ) : Dial) = (number β : ℕ) := by
    simp only [MoulinCores.Circuits.number, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  have n' {k : ℕ} (β : Fin k → Bit) : ∑ b : Fin k, ((-2 ^ b.val * ((β b).val : ℤ) : ℤ) : Dial) = -(number β : ℕ) := by
    rw [← n, ← sum_neg_distrib]; exact sum_congr rfl fun b _ => by rw [neg_mul, Int.cast_neg]
  refine (congrArg₂ (fun u v : Dial => u + v) (congrArg₂ (fun u v : Dial => u + v) (sum_neg_distrib _) (n _)) (n' _)).trans ?_
  exact (by intros; ring : ∀ a b c : Dial, -a + b + -c = b - c - a) _ _ _

/-! ## Residues modulo `P` and modulo the five primes -/
theorem pr_gram {a} {s : Pair} (hF : Fair s h) (i) : F.pr (P.form (gramForm a i) 1 none h e) = shown h.t s (.gram a i) := by
  rw [form_one, gramForm, List.map_nil, List.sum_nil, zero_add, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons,
    List.sum_nil, add_zero, wire_last, hF.2, draw, wire_draw_none]
  refine (congrArg F.pr ((congrArg (_ + ·) (map_sum F.up _ _).symm).trans (map_add F.up _ _).symm)).trans ((F.back _).trans ?_)
  rw [sum_neg_distrib, ← sub_eq_add_neg]; rfl
theorem wire_scaled (i : Fin 5) (piece : F.Sources → ℕ) (reply : F.Values → ℕ) :
    P.wire (scaledWire i piece reply) none h e = ((∑ U, piece (h.t U).1 + reply e : ℕ) : Wire.Res p i) := by
  rw [scaledWire, wire_plus, wire_const, draw, wire_draw_none, Nat.cast_add, Nat.cast_sum]; rfl
/-- A number, read modulo `M₀` and then modulo one of its primes. -/
theorem res_val (i : Fin 5) (n : ℕ) : (((n : Fm p.seeds).val : ℕ) : Wire.Res p i) = n := by
  rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd _ (dvd_prod_of_mem _ (mem_univ i))

end MoulinTables.Two.Run.Worth
