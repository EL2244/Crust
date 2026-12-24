import Refine.Yedoma.Statement.Linked
import Refine.Yedoma.Proof.Layout.Words
import Refine.Yedoma.Proof.Lines.Rows
import Refine.Yedoma.Proof.Deal.Built
/-! # A line is the sum of its residues -/
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Rust yedoma Classical
open _root_.seed_engine.program (Wire)
open _root_.ExactSeeds (Fp)
open _root_.ExactSeeds.Lines (num)
open Common (Fq)
variable {R : Type} [CommRing R] {D : Dealing} {n : Net} {V : Values} {L : Lines} {v : Wire → ℕ → R}

theorem num_congr {c : ℕ} {x y : ℕ → ZMod 2} (h : ∀ d < c, x d = y d) : num c x = num c y :=
  Finset.sum_congr rfl fun d m => by rw [h d (Finset.mem_range.1 m)]
theorem number_eq (l : List Wire) (i : ℕ) : V.number l i = num l.length fun d => V.bit l[d]! i := by
  unfold Values.number num
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, Nat.ofDigits_cons, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    simp [pow_succ, mul_comm, mul_left_comm, mul_assoc]
/-- The number on the digits of a word, run by run. -/
theorem joined_word {c : ℕ} {f : ℕ → ℕ → R} (word : List Lanes) (h : ∀ x ∈ word, ∃ y : ℕ → Run Wire,
    (∀ d < c, D.part d x = some (y d) ∧ (y d).2.2 = x.2.2) ∧ ∀ i < x.2.2, (num c fun d => V.bit (y d).1 ((y d).2.1 + i) : R) = f x.1 (x.2.1 + i))
    (i : ℕ) : (num c fun d => joined V.bit (word.filterMap (D.part d)) i : R) = joined f word i := by
  induction word generalizing i with
  | nil => simp [joined, num]
  | cons x word ih =>
    obtain ⟨y, h1, h2⟩ := h x (by simp)
    rw [joined]
    split
    · rw [← h2 i ‹_›, num_congr fun d hd => by rw [List.filterMap_cons_some (h1 d hd).1, joined, (h1 d hd).2, if_pos ‹_›]]
    · rw [← ih (fun z m => h z (by simp [m])), num_congr fun d hd => by
        rw [List.filterMap_cons_some (h1 d hd).1, joined, (h1 d hd).2, if_neg ‹_›]]
/-- The sides of a bin, end to end. -/
theorem joined_sides (l : List ℕ) (h : ∀ e ∈ l, ∃ w ∈ D.entries[e]!.side, n.count w = D.entries[e]!.count) :
    ((l.filterMap (D.entries[·]!.side)).map n.count).sum = (l.map (D.entries[·]!.count)).sum ∧
    ∀ k e, l[k]? = some e → ∀ j < D.entries[e]!.count, joined v ((l.filterMap (D.entries[·]!.side)).map fun w => (w, 0, n.count w))
      (((l.take k).map (D.entries[·]!.count)).sum + j) = D.entries[e]!.side.elim 0 (v · j) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨w, e1, e2⟩ := h a (by simp)
    have e1 : D.entries[a]!.side = some w := e1
    obtain ⟨i1, i2⟩ := ih fun e m => h e (by simp [m])
    rw [List.filterMap_cons_some (f := fun e : ℕ => D.entries[e]!.side) e1]
    refine ⟨by rw [List.map_cons, List.sum_cons, i1, e2, List.map_cons, List.sum_cons], fun k e m j hj => ?_⟩
    cases k with
    | zero => cases m; rw [e1]; simp only [List.map_cons, joined, e2, List.take_zero, List.map_nil, List.sum_nil, zero_add, if_pos hj]; rfl
    | succ k =>
      rw [List.take_succ_cons, List.map_cons, List.map_cons, List.sum_cons, joined, if_neg (by dsimp only; omega), ← i2 k e m j hj]
      congr 1; dsimp only; omega
/-- An open entry of a dealer has a side in its ring, on its lanes. -/
theorem side_of (h : Dealt D n) (o : ∀ late, ∃ r, Opened D n late r) {e j b a} (he : e < D.entries.length)
    (c : D.entries[e]!.owner = .dealer j b a) :
    ∃ w ∈ D.entries[e]!.side, n.count w = D.entries[e]!.count ∧ n.ring w = ringOf D.entries[e]!.long := by
  obtain ⟨r, o⟩ := o D.entries[e]!.late
  have := o.2.1 _ (get_mem he) rfl
  simp only [c] at this
  have := this.2
  split at this
  · obtain ⟨w, m, y, hy, h1, h2, -⟩ := this
    exact ⟨w, m, (Net.count_of hy).trans h2, (Net.ring_of hy).trans h1⟩
  · obtain ⟨-, -, h3, h4, -⟩ := h.entries e he
    cases s : D.entries[e]!.source with
    | none => exact absurd (h3 s) ‹_›
    | some w =>
      obtain ⟨y, hy, h1, h2, -⟩ := h4 w s
      exact ⟨w, this.trans s, (Net.count_of hy).trans h2, (Net.ring_of hy).trans h1⟩
/-- The numbers of each tie in the ring of long add up to its side under v. -/
def TiedIn (V : Values) (n : Net) (long : Bool) (v : Wire → ℕ → R) : Prop := ∀ t, ∀ x ∈ n.tie t, ∀ i < (x.1.map n.count).sum,
  n.ring x.1.head! = ringOf long → (((x.2.map fun y => V.number y.2 i).sum : ℕ) : R) = joined v (x.1.map fun w => (w, 0, n.count w)) i
theorem run_residue (h : Dealt D n) (o : ∀ late, ∃ r, Opened D n late r) (b : ∀ late, Bound D n late) {long} (T : TiedIn V n long v)
    {x : Lanes} (hx : x.1 < D.entries.length) (hl : D.entries[x.1]!.long = long) (hc : x.2.1 + x.2.2 ≤ D.entries[x.1]!.count) :
    ∃ y : ℕ → Run Wire, (∀ d < width long, D.part d x = some (y d) ∧ (y d).2.2 = x.2.2) ∧
      ∀ i < x.2.2, (num (width long) fun d => V.bit (y d).1 ((y d).2.1 + i) : R) = D.entries[x.1]!.residue V v (x.2.1 + i) := by
  obtain ⟨r, op⟩ := o D.entries[x.1]!.late
  have e := op.2.1 _ (get_mem hx) rfl
  have e0 : D.entries[x.1]? = some D.entries[x.1]! := by simp [hx]
  subst hl
  cases c : D.entries[x.1]!.owner with
  | outside U =>
    simp only [c] at e
    refine ⟨fun d => (D.entries[x.1]!.bits[d]!, x.2), fun d hd => ⟨?_, rfl⟩, fun i _ => by simp only [Entry.residue, c, number_eq, e.2.1]⟩
    have hd : d < D.entries[x.1]!.bits.length := e.2.1 ▸ hd
    simp only [Dealing.part, e0, Option.bind_eq_bind, Option.bind_some, c, List.getElem?_eq_getElem hd]
    rw [getElem!_pos D.entries[x.1]!.bits d hd]; rfl
  | dealer j k a =>
    obtain ⟨a1, a2, a3, a4⟩ := h.fits hx c
    obtain ⟨b1, -⟩ := op.2.2 _ (get_mem a1) a4.symm
    have := h.bin_le a1
    have := h.small.2.2.1
    have e1 : D.bins[k]? = some D.bins[k]! := by simp [a1]
    refine ⟨fun d => (D.bins[k]!.inputs[d]!, a + x.2.1, x.2.2), fun d hd => ⟨?_, rfl⟩, fun i hi => ?_⟩
    · have hd : d < D.bins[k]!.inputs.length := by rw [b1, ← a3]; exact hd
      simp only [Dealing.part, e0, Option.bind_eq_bind, Option.bind_some, c, if_pos (show a + x.2.1 < lanes by omega), e1,
        List.getElem?_eq_getElem hd]
      rw [getElem!_pos D.bins[k]!.inputs d hd]; rfl
    obtain ⟨t, tie⟩ := b _ _ (get_mem a1) rfl
    obtain ⟨-, m, at', rfl⟩ := (h.entries _ hx).2.2.2.2.2 j k a c
    obtain ⟨-, -, c3, -, c5⟩ := h.bins k a1
    have all : ∀ e ∈ D.bins[k]!.entries, ∃ w ∈ D.entries[e]!.side, n.count w = D.entries[e]!.count ∧ n.ring w = ringOf D.bins[k]!.long :=
      fun e m => by obtain ⟨d1, d2, -, _, d4⟩ := c5 e m; exact d2 ▸ side_of h o d1 d4
    obtain ⟨s1, s2⟩ := joined_sides (v := v) _ fun e m => (all e m).imp fun _ h => ⟨h.1, h.2.1⟩
    have := T t _ tie (D.before D.bins[k]! m + (x.2.1 + i)) (by
      rw [Dealing.sides, s1]; rw [Dealing.before, List.take_length] at c3; omega) (by
      rw [Dealing.sides, a3]
      generalize D.bins[k]!.entries = z at at' all
      cases z with
      | nil => simp at at'
      | cons e l =>
        obtain ⟨w, w1, -, w2⟩ := all e (by simp)
        rw [List.filterMap_cons_some (f := fun e : ℕ => D.entries[e]!.side) w1]; exact w2)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, number_eq, b1, Dealing.sides, Dealing.before] at this
    simp only [Entry.residue, c, a3, add_assoc, Dealing.before]
    rw [this, s2 m _ at' _ (by omega)]
theorem word_mem (c : Covers D L) {w} (hw : w < D.code.words) : L.words[w]! ∈ L.words := get_mem (c.2.1 ▸ hw)
theorem line_tied (h : Dealt D n) (o : ∀ late, ∃ r, Opened D n late r) (b : ∀ late, Bound D n late) (c : Covers D L)
    (T : TiedIn V n L.long v) {k} (hk : k < L.count) :
    (V.line D L k : R) = D.row L (Entry.residue V v) k + D.code.offset (width L.long) := by
  have := congrArg (Int.castRingHom R) (Int.toNat_of_nonneg (D.code.row_range L.count (width L.long)
    (fun w i => (num (width L.long) fun d => joined V.bit (L.words[w]!.filterMap (D.part d)) i : ℤ))
    (fun _ _ => ⟨by positivity, by exact_mod_cast num_lt _ _⟩) k).1)
  rw [map_add, Code.row_map] at this
  simp only [eq_intCast, Int.cast_natCast] at this
  rw [Values.line, this, Dealing.row]
  congr 1
  exact Code.row_congr hk fun w hw i _ => joined_word _ (fun x m => have ⟨a1, a2, a3⟩ := (c.2.2.2 _ (word_mem c hw)).2.2 x m
    run_residue h o b T a1 a2 a3) i
theorem joined_congr {f g : ℕ → ℕ → R} (word : List Lanes) (h : ∀ x ∈ word, ∀ i < x.2.2, f x.1 (x.2.1 + i) = g x.1 (x.2.1 + i)) (i : ℕ) :
    joined f word i = joined g word i := by
  induction word generalizing i with
  | nil => rfl
  | cons x word ih =>
    rw [joined, joined, ih fun z m => h z (by simp [m])]
    split
    exacts [h x (by simp) i ‹_›, rfl]
theorem early_row {r} (o : Opened D n false r) (c : Covers D L) (e : Early D L) (g : Entered D L V v) {k} (hk : k < L.count) :
    D.row L (Entry.residue V v) k = D.row L (Entry.drawn v) k :=
  Code.row_congr hk fun w hw i _ => joined_congr _ (fun x m j hj => by
    have mw := word_mem c hw
    obtain ⟨a1, -, a3⟩ := (c.2.2.2 _ mw).2.2 x m
    have := o.2.1 _ (get_mem a1) (e _ mw x m)
    cases z : D.entries[x.1]!.owner with
    | outside U => simp only [Entry.residue, z]; exact g _ mw x m U z _ (by omega)
    | dealer => simp only [z] at this; simp only [Entry.residue, Entry.drawn, z, show _ = _ from this.2]) i

theorem _root_.Refine.Yedoma.Proof.linesTied : LinesTied := fun D n V L r r' h o o' b b' c T k hk => by
  have op : ∀ late, ∃ r, Opened D n late r := fun late => by cases late; exacts [⟨_, o⟩, ⟨_, o'⟩]
  have bd : ∀ late, Bound D n late := fun late => by cases late; exacts [b, b']
  refine ⟨fun l => ⟨?_, fun e g => early_row o c e g hk⟩, fun l => ⟨?_, fun e g => early_row o c e g hk⟩⟩
  · simpa [width, l] using line_tied h op bd c (v := V.long) (fun t x m i hi z => (T t x m i hi).1 (by simpa [ringOf, l] using z)) hk
  · simpa [width, l] using line_tied h op bd c (v := V.short) (fun t x m i hi z => (T t x m i hi).2 (by simpa [ringOf, l] using z)) hk

theorem _root_.Refine.Yedoma.Proof.gatesTied : GatesTied := fun L n U carried V S K T g m k hk => by
  obtain ⟨t, tie⟩ := K.gates g m
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
  obtain ⟨h1, -, h3, -, ⟨x, x1, -, x2, -⟩, -, -, ⟨y, y1, y2, y3, -⟩, -⟩ := S.gates.2 i hi
  have c : n.count L.gates[i].side = n.count L.gates[i].mu := by rw [Net.count_of x1, Net.count_of y1, x2, y3]
  have := (T t _ tie k (by simpa [c] using hk)).1 ((Net.ring_of y1).trans y2)
  simp only [List.map_cons, List.map_nil, joined, c, if_pos hk, zero_add] at this
  rw [← this, ← Nat.cast_sum]
  congr 1
  have len : L.gates[i].senders.length = L.profile.f + 1 := by simp [h1, inTurn]
  rw [Finset.sum_range, ← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
  have : j < L.gates[i].bits.length := by simp at h1; omega
  simp [this]
end Refine.Yedoma.Deal
