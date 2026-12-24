import NistP.Small.Aeneas.Extra.Call
/-! # A run of a program of an Extra, by its items -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
open Isa (W)
variable {C : Curve} {K : Kit C} {L : Usize}
open Dump

omit [Routines] in
/-- A string of n bytes that begins at word a of the input -/
theorem inner_given {X : Format C.p} {ι : ℕ → List ℕ} {pre rest : List W} {b : List U8} {h n a N pos} (hp : pre.length + a = pos) (le : 8 * a + n ≤ N) (lb : N ≤ b.length)
    (e : ι h = values (bl ((b.drop (8 * a)).take n))) : ∀ g ∈ bytesGiven pos h n, g.Holds X ι (pre ++ packed b N ++ rest) := by
  subst hp
  simp only [bytesGiven, List.forall_mem_map, List.mem_range, Given.Holds]
  intro k hk
  have c : a + k < cellsOf N := by unfold cellsOf at *; omega
  rw [Nat.add_assoc, getD_mid _ _ _ (by rwa [packed_length])]
  refine fields_of _ _ fun j hj => ?_
  have lt : 8 * (a + k) + j < (b.take N).length := by simp; omega
  have := packed_byte (b.take N) lt
  rw [show (8 * (a + k) + j) / 8 = a + k by omega, show (8 * (a + k) + j) % 8 = j by omega, show packed (b.take N) (b.take N).length = packed b N by simp [packed, Nat.min_eq_left lb, List.take_take]] at this
  rw [this, e, values_bl]
  simp [show 8 * k + j < n by omega, show 8 * a + (8 * k + j) < b.length by omega, Nat.mul_add, Nat.add_assoc]

/-- The run has these items before and after, no tables, and further givens more. -/
structure Itemized (D : Dump) (r : Run) (bef aft kp : List Item) (more : List Small.Given) : Prop where
  memIn : r.memIn = bef.flatMap D.cells
  memOut : r.memOut = aft.flatMap D.cells
  tables : r.tables = 0
  given : r.given = (D.make 99 bef [] none 0 0 0 false).given ++ more
  want : r.want = (D.make 99 [] aft none 0 0 r.out false).want
  keeps : r.keeps = kp.flatMap D.cells
  secret : r.secret = false

theorem batch_items (f : Fine K) {p words'} (h : Planned K p words') {i} (o : Performs C K.D K.X (system.Field.run K.f) K.free i) {j : Usize} (hj : j.val < 34)
    (pe : (K.D.run i).prog = K.D.extras.getD j.val []) (ne : (K.D.run i).prog ≠ []) {bef aft kp more} (e : Itemized K.D (K.D.run i) bef aft kp more) {m} {tb : Slice U64} {a b out : Slice U8} (ι : ℕ → List ℕ)
    (hc : Constant K.D m K.free) (h0 : (K.D.run i).in0 ≤ a.length) (h1 : (K.D.run i).in1 ≤ b.length) (ho : out.length = (K.D.run i).out) (hb : ∀ x ∈ bef, In K m ι x)
    (hg : ∀ g ∈ more, g.Holds K.X ι (words (wl m.val) (bef.flatMap K.D.cells) ++ packed a.val (K.D.run i).in0 ++ packed b.val (K.D.run i).in1)) (hm : Meets C K.D.consts ι i) :
    curve.public.Plan.run p words' j m tb (a, b) out ⦃ y => y.2.2.length = out.length ∧ Same (kp.flatMap K.D.cells) m y.2.1 ∧ Constant K.D y.2.1 K.free ∧
      ∃ v, Out K y.2.1 aft v ∧ Says C K.D.consts ι i (st y.1 :: shown (bl y.2.2.val) ++ v) ⦄ := by
  refine spec_mono (plan_run f h o hj pe ne ι hc (e.tables ▸ Nat.zero_le _) h0 h1 ho ?_ hm) ?_
  · rw [e.given, argsOf, e.memIn, e.tables, List.take_zero, List.append_nil, List.forall_mem_append]
    refine ⟨?_, hg⟩
    simp only [make, bytesGiven, cellsOf, Option.map_none, Option.getD_none, List.append_nil, Nat.reduceAdd, Nat.reduceDiv, List.range_zero, List.map_nil]
    refine List.forall_mem_flatMap.2 fun x hx => ?_
    obtain ⟨h, w⟩ := placed (wl m.val) bef [] (packed a.val (K.D.run i).in0 ++ packed b.val (K.D.run i).in1) rfl x hx
    have h := hb _ h
    rw [List.nil_append] at w
    obtain ⟨x, l⟩ := x
    cases x <;> simp only [List.forall_mem_singleton, Given.Holds, List.append_assoc, List.not_mem_nil, false_imp_iff, implies_true] <;> rw [w] <;> exact h
  · rintro ⟨y1, y2, y3⟩ ⟨m', rfl : y2 = _, l, k, x, v, sh, sy⟩
    refine ⟨l, fun c hc => (cool_same _ _ c hc).trans (k c (by rwa [e.keeps])), x (by simp [e.secret]), ?_⟩
    rw [e.want] at sh
    obtain ⟨_, v, rfl, h1, h2⟩ := Sh.split (by simpa only [make, resultsOf, e.memOut] using Shows.sh sh)
    rw [← words_same (cool_same (K := K) m' aft)] at h2
    refine ⟨v, out_of _ aft _ (by simp [packed_length]; omega) h2, ?_⟩
    obtain _ | ⟨⟨_, h0⟩, h1⟩ := h1
    obtain rfl : _ = [number _] := h0
    have lo : y3.val.length = (K.D.run i).out := l.trans ho
    rw [← lo] at h1 sy
    rw [Sh.map h1 (g := fun j => [(y3.val[j]!).val]) fun j hj _ d x => ?_] at sy
    · convert sy using 3
      · cases y1 <;> rfl
      · exact List.ext_getElem (by simp [shown, bl]) fun j h _ => by simp only [shown, bl, List.length_map] at h; simp [shown, bl, h]
    · have lt := List.mem_range.1 hj
      rw [show d = _ from x, getElem!_pos y3.val j lt, ← packed_byte _ lt]
      exact congrArg (fun w : W => [w.toNat / _ % _]) (getD_mid [_] (packed _ _) _ (by rw [packed_length, cellsOf]; omega))

end NistP.Small.Aeneas
