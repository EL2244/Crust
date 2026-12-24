import Refine.SeedEngineFirm.Proof.Dispute.RowParts
import Refine.SeedEngineFirm.Proof.Slots.Weights
/-! # The factor of a row, and the list of rows -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

/-- What holds of a line of a test with its weights. -/
structure AtLine (C : Dead R T) (P : Plan) (l : Checks R × Line × List R) : Prop where
  ok : Slots.LineOk P l.2.1
  star : l.2.1.form.star = none
  count : l.2.1.count.val < cap
  kind : l.2.1.ring = C.whole ∧ l.1 = C.toChecks ∧ l.2.1.dot = none ∧ l.2.1.parts.val = [] ∧ l.2.1.count.val ≤ l.2.2.length ∨
    C.narrow l.2.1.ring ∧ l.1 = C.on l.2.1 ∧ l.2.1.slot ≠ none ∧ (l.2.1.dot = none → Slots.Lowered C.toField l.2.1 l.2.2) ∧
      (∀ n, l.2.1.ring = .Z n → l.2.1.wire = none ∧ l.2.1.parts.val = []) ∧
      l.2.1.dot.elim (upto l.2.1.count.val C.pack) (fun d => (asRead d C.pack).rows.val * d.outer.val) ≤ l.2.2.length
theorem lines_length : (lines C v).length = (Slots.order v.t).length := by simp [lines]
theorem lines_at {k : ℕ} (hk : k < (Slots.order v.t).length) : (lines C v)[k]? =
    some (Slots.ringAt C.toField v.P v.t k, line v.P (Slots.order v.t)[k]!, v.w.drop (Slots.before C.toField v.P v.t k)) := by
  simp [lines, hk, Slots.weighed]
theorem order_line (h : OnTest C I u v) {i : ℕ} (hi : i ∈ Slots.order v.t) : i < v.P.lines.val.length ∧ classOf (line v.P i).ring = C.cls := by
  have ht := h.test.test.2.1
  rcases List.mem_append.1 hi with m | m
  · exact ⟨(ht.small i m).1, (h.laws.narrow _ (ht.small i m).2.1).2⟩
  · exact ⟨(ht.whole i m).1, by rw [(ht.whole i m).2.1]; rfl⟩
theorem order_count (h : OnTest C I u v) : ((Slots.order v.t).map fun i => (line v.P i).count.val).sum < cap :=
  lt_of_le_of_lt (List.sum_le_sum fun i _ => by nlinarith) h.test.test.2.1.size
theorem at_line (h : OnTest C I u v) {k : ℕ} {l} (hk : (lines C v)[k]? = some l) : AtLine C v.P l := by
  have lt : k < (Slots.order v.t).length := lines_length (C := C) ▸ (List.getElem?_eq_some_iff.1 hk).1
  obtain rfl := Option.some.inj ((lines_at lt).symm.trans hk)
  have ht := h.test.test.2.1
  have m := Slots.order_mem lt
  obtain ⟨⟨j, e⟩, -⟩ := h.test.drawn
  obtain ⟨-, -, g⟩ := Slots.weights_facts h.laws.toLaws ht e
  obtain ⟨g1, g2⟩ := g k lt
  have f := h.facts.lines _ (order_line h m).1
  refine ⟨f.1, f.2.2.1, lt_of_le_of_lt (List.single_le_sum (by simp) _ (List.mem_map.2 ⟨_, m, rfl⟩)) (order_count h), ?_⟩
  by_cases c : k < v.t.small.val.length
  · have s := ht.small _ (Slots.small_mem c)
    rw [Slots.takes_small c] at g1 g2
    refine .inr ⟨s.2.1, by simp [Slots.ringAt, c], s.2.2, fun d a ha => ?_, f.2.2.2.2.1, by simp only [List.length_drop]; omega⟩
    dsimp only at d ⊢
    rw [getD_drop]
    exact g2 a (by rwa [d])
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
    have hn : n < v.t.whole.val.length := by rw [Slots.order_length] at lt; omega
    have s := ht.whole _ (Slots.whole_mem hn)
    rw [Slots.takes_whole ht h.laws.unshifted.1 hn] at g1
    exact .inl ⟨s.2.1, by simp [Slots.ringAt], s.2.2.1, s.2.2.2, by simp only [List.length_drop]; omega⟩

theorem factor_whole {P : Plan} (A : Laws C P I) {L : Line} (r : L.ring = C.whole) (d : L.dot = none) (w : List R) (i : ℕ) :
    factor C (C.toChecks, L, w) i = w.getD i 0 := by
  simp only [factor, d, Option.elim_none, rowWeight, r, if_neg A.unshifted.1.symm]
theorem factor_small {L : Line} (d : L.dot = none) (w : List R) (i : ℕ) :
    factor C (C.on L, L, w) i = w.getD (i / C.pack) 0 * C.basis ^ (i % C.pack) := by
  simp only [factor, d, Option.elim_none, rowWeight, Field.on, if_true]
theorem div_lt_upto {i n p : ℕ} (h : i < n) (hp : 0 < p) : i / p < upto n p := by
  rw [Nat.div_lt_iff_lt_mul hp, mul_comm]; exact h.trans_le (le_mul_upto n hp)

theorem factor_on {P : Plan} (W : Words64) (A : Laws C P I) {l} (h : AtLine C P l) {w : Slice T} (hw : C.Are w.val l.2.2) (i : Usize)
    (hi : i.val < l.2.1.count.val) : rows.factor I l.2.1 w i ⦃ r => C.Is r (factor C l i.val) ⦄ := by
  obtain ⟨K, L, y⟩ := l
  have big := umax W
  have len : w.val.length = y.length := Are.length hw
  have cnt := h.count
  obtain ⟨⟨pk, hpk, epk⟩, p0, p8⟩ := A.pack
  unfold rows.factor
  simp only [whole_eq, bind_tc_ok, decide_eq_true_eq]
  have kind := h.kind
  dsimp only at kind
  rcases kind with ⟨r, rfl, d, -, n⟩ | ⟨r, rfl, -, -, -, n⟩
  · rw [if_pos (r ▸ A.shape.2.2.2.2.2.2.2.1), factor_whole A r d]
    exact slice_is hw i (by dsimp only at *; omega)
  rw [if_neg (A.narrow _ r).1]
  dsimp only at *
  cases d : L.dot with
  | none =>
    rw [d] at n
    have := div_lt_upto hi p0
    simp only [hpk, bind_tc_ok, factor_small d]
    step as ⟨a, ha⟩
    refine spec_bind (slice_is hw a (by simp at n; rw [ha, epk]; omega)) fun t ht => ?_
    step as ⟨c, hc⟩
    refine spec_bind (A.power c (by rw [hc, epk]; exact Nat.mod_lt _ p0)) fun t1 h1 => ?_
    rw [ha, epk] at ht
    rw [hc, epk] at h1
    exact A.whole.times' ht h1
  | some d' =>
    rw [d] at n
    obtain ⟨fit, -, c, -⟩ := h.ok.2.1 d' d
    have ok := fit.2.1
    obtain ⟨⟨o1, o2⟩, ⟨r1, r2⟩, ⟨c1, c2⟩, -⟩ := ok.sizes
    have cp := A.dots L d' r fit
    have lt := rows_lt ok (c ▸ hi)
    have := Nat.mod_lt (i.val / d'.outer.val) c1
    have := Nat.mod_lt i.val o1
    simp only [hpk, bind_tc_ok, factor, d, Option.elim_some] at n ⊢
    step as ⟨e, he⟩
    step as ⟨o, ho⟩
    refine spec_bind (Check.Proof.Dots.checked_read W d' pk c2) ?_
    rintro ⟨_, own⟩ ⟨rfl, -⟩
    rw [epk]
    refine spec_bind (Pₘ := fun a : Usize × Usize => (a.1.val, a.2.val) = (if Swaps d' C.pack then (e.val % d'.cols.val, e.val / d'.cols.val) else
      (e.val / d'.cols.val, e.val % d'.cols.val)) ∧ a.1.val < (asRead d' C.pack).rows.val ∧ a.2.val < C.pack) ?_ ?_
    · by_cases s : Swaps d' C.pack
      · have : ((asRead d' C.pack).cols != d'.cols) = true := by
          have := s.1
          simp only [asRead, if_pos s, swapped, bne_iff_ne]; intro k; rw [k] at this; omega
        rw [if_pos this]
        step as ⟨a, ha⟩
        step as ⟨c, hc⟩
        have := s.2
        simp only [asRead, if_pos s, swapped, ha, hc, he]
        exact ⟨trivial, by omega, by omega⟩
      · rw [if_neg (by simp [asRead, s])]
        step as ⟨a, ha⟩
        step as ⟨c, hc⟩
        simp only [asRead, if_neg s, ha, hc, he]
        exact ⟨trivial, by omega, by omega⟩
    rintro ⟨a, c⟩ ⟨g1, g2, g3⟩
    have rl := Slots.rows_le h.ok d C.pack
    have : a.val * d'.outer.val + o.val < (asRead d' C.pack).rows.val * d'.outer.val := by dsimp only at g2; nlinarith
    rw [cap_eq] at cnt
    dsimp only at rl ⊢
    step as ⟨x, hx⟩
    step as ⟨x1, hx1⟩
    refine spec_bind (slice_is hw x1 (by omega)) fun t ht => spec_bind (A.power c g3) fun t1 h1 => ?_
    rw [← he, ← g1, ← ho, ← hx, ← hx1]
    exact A.whole.times' ht h1
theorem factor_spec (h : OnTest C I u v) {k : ℕ} {l} (hk : (lines C v)[k]? = some l) {w : Slice T} (hw : C.Are w.val l.2.2) (i : Usize)
    (hi : i.val < l.2.1.count.val) : rows.factor I l.2.1 w i ⦃ r => C.Is r (factor C l i.val) ⦄ :=
  factor_on h.words h.laws (at_line h hk) hw i hi

/-! ## The list of rows -/
/-- The rows before line number k. -/
def rowsTo (v : View R) (k : ℕ) : ℕ := (((Slots.order v.t).take k).map fun i => (line v.P i).count.val).sum
theorem rowsTo_succ {k : ℕ} (hk : k < (Slots.order v.t).length) :
    rowsTo v (k + 1) = rowsTo v k + (line v.P (Slots.order v.t)[k]!).count.val := by
  rw [rowsTo, List.take_succ_eq_append_getElem hk, getElem!_pos _ k hk, List.map_append, List.sum_append, rowsTo]; simp
theorem rowsTo_le {k n : ℕ} (h : k ≤ n) : rowsTo v k ≤ rowsTo v n :=
  ((List.take_sublist_take_left h).map _).sum_le_sum (by simp)
theorem blocks_at (f : ℕ → ℕ) : ∀ (l : List ℕ) (n k i : ℕ) (h : k < l.length), i < f l[k] →
    ((l.zipIdx n).flatMap fun a => (List.range (f a.1)).map (a.2, ·))[((l.take k).map f).sum + i]? = some (n + k, i)
  | a :: l, n, 0, i, _, hi => by simp [List.getElem?_append_left, show i < f a from hi]
  | a :: l, n, k + 1, i, h, hi => by
    have := blocks_at f l (n + 1) k i (by simpa using h) hi
    simp only [List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
    rw [List.getElem?_append_right (by simp; omega)]
    simpa [add_assoc, add_comm 1 k] using this
theorem rows_at {k i : ℕ} (hk : k < (Slots.order v.t).length) (hi : i < (line v.P (Slots.order v.t)[k]!).count.val) :
    (rows v)[rowsTo v k + i]? = some (k, i) := by
  rw [getElem!_pos _ k hk] at hi
  simpa [rows, rowsTo] using blocks_at (fun i => (line v.P i).count.val) _ 0 k i hk hi
theorem rows_length : (rows v).length = rowsTo v (Slots.order v.t).length := by
  simp only [rows, rowsTo, List.take_length, List.length_flatMap, List.length_map, List.length_range]
  conv_rhs => rw [← List.zipIdx_map_fst 0 (Slots.order v.t), List.map_map]
  rfl
theorem before_at {a} (ha : IsPublic C a v) (i : Usize) (hi : i.val ≤ (Slots.order v.t).length) :
    a.rows.before.index_usize i ⦃ x => x.val = rowsTo v i.val ⦄ :=
  spec_mono (nats_at ha.2.2.2.2.1 i (by simp; omega)) fun _ e => by simpa [rowsTo] using e
theorem rows_len (_ : OnTest C I u v) {a} (ha : IsPublic C a v) : rows.Rows.len I a.rows ⦃ r => r.val = (rows v).length ⦄ := by
  have := len_nats ha.2.1
  exact spec_mono (before_at ha _ this.le) fun r e => by rw [e, this, rows_length]
theorem find_on {a} (ha : IsPublic C a v) (n : Usize) (hn : n.val < (rows v).length) :
    rows.Rows.find I a.rows n ⦃ k i => k.val < (Slots.order v.t).length ∧ n.val = rowsTo v k.val + i.val ∧ n.val < rowsTo v (k.val + 1) ⦄ := by
  have e : nats a.rows.before.val = (List.range ((Slots.order v.t).length + 1)).map (rowsTo v) := ha.2.2.2.2.1
  have len : a.rows.before.val.length = (Slots.order v.t).length + 1 := by simpa using congrArg List.length e
  have get (k) (hk : k ≤ (Slots.order v.t).length) : (nats a.rows.before.val)[k]! = rowsTo v k := by
    rw [e, getElem!_pos _ k (by simp; omega)]; simp
  rw [rows_length] at hn
  unfold rows.Rows.find
  refine spec_bind (last_to_spec a.rows.before.deref n ?_ (by simp [← List.length_pos_iff, len]) (by simp [get, rowsTo])) fun k ⟨h1, h2, h3⟩ => ?_
  · rw [deref_val, e, List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => rowsTo_le h.le
  simp only [deref_val, len] at h1 h2 h3
  rw [get _ (by omega)] at h2
  have lt : k.val < (Slots.order v.t).length := by
    by_contra c
    rw [show k.val = (Slots.order v.t).length by omega] at h2; omega
  rw [get _ lt] at h3
  simp only [alloc.vec.Vec.index_slice_index]
  refine spec_bind (before_at ha k lt.le) fun x hx => ?_
  step as ⟨i, hi⟩
  exact ⟨lt, by omega, h3 (by omega)⟩
theorem rows_find (_ : OnTest C I u v) {a} (ha : IsPublic C a v) (n : Usize) (hn : n.val < (rows v).length) :
    rows.Rows.find I a.rows n ⦃ k i => (k.val, i.val) = (rows v)[n.val]! ⦄ := by
  refine spec_mono (find_on ha n hn) ?_
  rintro ⟨k, i⟩ ⟨h1, h2, h3⟩
  rw [rowsTo_succ h1] at h3
  have := rows_at (i := i.val) h1 (by omega)
  rw [← h2] at this
  show _ = _
  rw [getElem!_def, this]

end Refine.SeedEngineFirm.Dispute
