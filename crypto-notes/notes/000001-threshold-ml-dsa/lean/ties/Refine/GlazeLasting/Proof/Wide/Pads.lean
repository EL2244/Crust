import Refine.GlazeLasting.Proof.Use.Streams
import Refine.GlazeLasting.Proof.Use.Arith
import Refine.GlazeProof.Proof.Runs
import Refine.MoulinUnaided.Proof.Engine.Chains
/-! # Shares of zero modulo Q -/
noncomputable section
namespace Refine.GlazeLasting.Pads
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Common (Bytes)
open Glaze (Flow Runs strs)
open Refine.MoulinUnaided.Engine (get_usize)

/-! ## The text, four partners at a time -/
def move (add : Bool) (v x : List ZQ) : List ZQ := List.zipWith (fun a b => if add then a + b else a - b) v x
/-- The place of partner number k. -/
def other (π : Pairs) (k : ℕ) : ℕ := k + if π.place ≤ k then 1 else 0
def flow (π : Pairs) (l : String) (ps : List Bytes) (o : ℕ) : Flow := π.stream o l (min π.party π.set[o]!) (max π.party π.set[o]!) ps
def turn (π : Pairs) (l : String) (ps : List Bytes) (v : List ZQ) (o : ℕ) : Option (List ZQ) :=
  (drawsQ (flow π l ps o) v.length).map (move (π.place < o) v)
theorem erase_range (n p : ℕ) (h : p < n) : (List.range n).erase p = (List.range (n - 1)).map fun k => k + if p ≤ k then 1 else 0 := by
  have e := List.nodup_range.erase_getElem p (show p < (List.range n).length by simpa using h)
  rw [List.getElem_range] at e
  rw [e]
  refine List.ext_getElem (by simp [List.length_eraseIdx, h]) fun i h1 h2 => ?_
  rw [List.getElem_eraseIdx]
  split <;> simp <;> omega
theorem padQ_eq (π : Pairs) (l ps v) (h : π.place < π.set.length) :
    π.padQ l ps v = ((List.range (π.set.length - 1)).map (other π)).foldlM (turn π l ps) v := by
  rw [Pairs.padQ, Pairs.padded, erase_range _ _ h]
  congr 1
  funext v o
  unfold turn move flow
  simp only [decide_eq_true_eq]
theorem drawsQ_length {f n x} (h : drawsQ f n = some x) : x.length = n := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  exact Glaze.draws_length hp
/-- The moves for a list of draws. -/
def moves (adds : List Bool) (y : List (List ZQ)) (v : List ZQ) : List ZQ := (adds.zip y).foldl (fun v x => move x.1 v x.2) v
theorem turns_eq (π : Pairs) (l ps) (os : List ℕ) (v : List ZQ) : os.foldlM (turn π l ps) v =
    ((os.map (flow π l ps)).mapM (drawsQ · v.length)).map fun y => moves (os.map (π.place < ·)) y v := by
  induction os generalizing v with
  | nil => rfl
  | cons o os ih =>
    rw [List.foldlM_cons, List.map_cons (f := flow π l ps), List.mapM_cons, turn]
    cases e : drawsQ (flow π l ps o) v.length with
    | none => rfl
    | some x =>
      have : (move (π.place < o) v x).length = v.length := by simp [move, drawsQ_length e]
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ih, this]
      cases (os.map (flow π l ps)).mapM (drawsQ · v.length) <;> rfl

/-! ## The code -/
variable [A : Arith.Laws]
theorem moved_spec {x y u v} (add : Bool) (hx : IsZ x u) (hy : IsZ y v) : pairs.moved_q add x y ⦃ r => IsZ r (if add then u + v else u - v) ⦄ := by
  unfold pairs.moved_q
  cases add
  · exact A.sub hx hy
  · exact A.add hx hy
theorem lane_spec (adds : alloc.vec.Vec Bool) (x values : Slice zq.Zq) (count k : Usize) {v y} (hk : k.val < adds.val.length)
    (hv : AreZ values.val v) (hc : count.val = v.length) (hy : y.length = v.length) (room : (k.val + 1) * count.val ≤ x.length)
    (hx : ∀ i < count.val, IsZ x.val[k.val * count.val + i]! y[i]!) :
    pairs.Lanes.add_loop0_loop0 ⟨0#usize, count⟩ adds x values count k ⦃ r => AreZ r.val (move adds.val[k.val]! v y) ⦄ := by
  unfold pairs.Lanes.add_loop0_loop0
  have top : x.val.length ≤ Usize.max := x.property
  rw [Nat.succ_mul, Slice.length] at room
  refine index_loop _ (fun j (r : Slice zq.Zq) => r.val.length = v.length ∧ ∀ i < v.length,
    IsZ r.val[i]! (if i < j then (if adds.val[k.val]! then v[i]! + y[i]! else v[i]! - y[i]!) else v[i]!)) _ _ _ _ (by simp)
    ⟨hv.length, fun i hi => hv.get! (hv.length ▸ hi)⟩ ?_ ?_
  · rintro j it it' r hj e ⟨h1, h2⟩
    simp only [pairs.Lanes.add_loop0_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (get_usize adds hk) ?_; rintro _ rfl
    step as ⟨z, hz⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨w, hw⟩
    have a := h2 j (by omega)
    rw [if_neg (Nat.lt_irrefl _), getElem!_pos r.val _ (by omega), ← hz] at a
    have b := hx j hj
    rw [← e1, ← e2, getElem!_pos x.val _ (by omega), ← hw] at b
    refine spec_bind (moved_spec _ a b) fun u hu => ?_
    step as ⟨r', hr⟩
    refine ⟨_, rfl, by simp [hr, h1], fun i hi => ?_⟩
    rw [hr, Slice.set_val_eq, getElem!_pos (r.val.set _ _) _ (by simp; omega), List.getElem_set]
    split
    · next c => rw [← c, if_pos (Nat.lt_succ_self _)]; exact hu
    · next c =>
      rw [← getElem!_pos r.val i (by omega)]
      exact (h2 i hi).congr (if_congr (by omega) rfl rfl)
  · rintro it it' r e ⟨h1, h2⟩
    simp only [pairs.Lanes.add_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, .of_get (by simp [move, h1, hy]) fun i hi => (h2 i (by omega)).congr ?_⟩
    rw [if_pos (by omega), move, getElem!_pos (List.zipWith _ _ _) i (by simp; omega), List.getElem_zipWith, getElem!_pos v i (by omega),
      getElem!_pos y i (by omega)]
omit A in
theorem flat_get {n : ℕ} : ∀ {y : List (List ZQ)} (_ : ∀ v ∈ y, v.length = n) {k i : ℕ} (_ : k < y.length) (_ : i < n),
    y.flatten[k * n + i]! = (y[k]!)[i]!
  | a :: y, h, 0, i, _, hi => by
    have : a.length = n := h a (by simp)
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (this ▸ hi)]
  | a :: y, h, k + 1, i, hk, hi => by
    have : a.length = n := h a (by simp)
    have ih := flat_get (y := y) (fun v hv => h v (by simp [hv])) (k := k) (by simpa using hk) hi
    rw [List.flatten_cons, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by rw [Nat.succ_mul]; omega),
      show (k + 1) * n + i - a.length = k * n + i by rw [Nat.succ_mul]; omega, ← List.getElem!_eq_getElem?_getD, ih]
    rfl
theorem apply_spec (adds : alloc.vec.Vec Bool) (x values : Slice zq.Zq) (count : Usize) {v y} (hv : AreZ values.val v) (hc : count.val = v.length)
    (hn : y.length = adds.val.length) (hy : ∀ u ∈ y, u.length = count.val) (room : adds.val.length * count.val ≤ x.length)
    (hx : AreZ (x.val.take (adds.val.length * count.val)) y.flatten) :
    pairs.Lanes.add_loop0 ⟨0#usize, adds.len⟩ adds x values count ⦃ r => AreZ r.val (moves adds.val y v) ∧ r.length = v.length ⦄ := by
  unfold pairs.Lanes.add_loop0
  refine index_loop _ (fun k (r : Slice zq.Zq) => AreZ r.val (moves (adds.val.take k) (y.take k) v) ∧ r.length = v.length) _ _ _ _ (by simp)
    ⟨hv, hv.length⟩ ?_ ?_
  · rintro k it it' r hk e ⟨h1, h2⟩
    have hk : k.val < adds.val.length := by simpa using hk
    simp only [pairs.Lanes.add_loop0.body, e, bind_tc_ok]
    have up : (k.val + 1) * count.val ≤ adds.val.length * count.val := Nat.mul_le_mul_right _ hk
    have ly : y[k.val]!.length = count.val := by rw [getElem!_pos y _ (by omega)]; exact hy _ (List.getElem_mem _)
    have lm := h1.length
    refine spec_bind (lane_spec adds x r count k (y := y[k.val]!) hk h1 (by rw [← lm, hc]; exact h2.symm) (by rw [← lm, ly, hc]; exact h2.symm)
      (by omega) fun i hi => ?_) fun r' hr => (spec_ok _).2 ⟨_, rfl, hr.congr ?_, ?_⟩
    · rw [Nat.succ_mul] at up
      have := hx.get! (i := k.val * count.val + i) (by rw [List.length_take]; simp only [Slice.length] at room; omega)
      rwa [flat_get hy (by omega : k.val < y.length) hi, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), ← List.getElem!_eq_getElem?_getD] at this
    · rw [List.take_succ_eq_append_getElem hk, List.take_succ_eq_append_getElem (by omega : k.val < y.length), moves, moves,
        List.zip_append (by simp; omega), List.foldl_append, getElem!_pos adds.val _ hk, getElem!_pos y _ (by omega)]
      rfl
    · have := hr.length
      simp only [move, List.length_zipWith, ← lm, ly] at this
      simp only [Slice.length] at h2 ⊢; omega
  · rintro it it' r e ⟨h1, h2⟩
    simp only [pairs.Lanes.add_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, h2⟩
    rwa [List.take_of_length_le (by simp), List.take_of_length_le (by simp [hn])] at h1

variable [M : Many.Laws]
theorem add_runs {fs v} (s : pairs.Lanes) (x values : Slice zq.Zq) (hs : List.Forall₂ IsStart s.starts.val fs) (hn : s.adds.val.length = fs.length)
    (few : fs.length ≤ 4) (hv : AreZ values.val v) (hx : x.length = 4 * v.length) :
    Runs (s.add x values) ((fs.mapM (drawsQ · v.length)).map fun y => moves s.adds.val y v) fun r w =>
      r.1.length = x.length ∧ AreZ r.2.val w ∧ w.length = v.length := by
  unfold pairs.Lanes.add
  have ls := hs.length_eq
  have lc : values.len.val = v.length := by simpa using hv.length
  have room : fs.length * v.length ≤ x.length := hx ▸ Nat.mul_le_mul_right _ few
  have := M.fill (fs := fs) s.starts.deref values.len x (by simpa using hs) (by simp; omega) (by simp only [Slice.length, deref_val, ls, lc]; exact room)
  rw [lc] at this
  refine Runs.map this ?_
  rintro r y hy ⟨h1, h2, h3, -⟩
  have ly : y.length = fs.length := by
    clear * - hy
    induction fs generalizing y with
    | nil => cases hy; rfl
    | cons f fs ih =>
      simp only [List.mapM_cons, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hy
      obtain ⟨a, -, b, hb, rfl⟩ := hy
      simp [ih b hb]
  simp only [Slice.length, deref_val, ls] at h2
  refine spec_bind (apply_spec s.adds r values values.len hv lc (by omega) (lc ▸ h3) (by rw [hn, lc, h1]; exact room) (by rw [hn, lc]; exact h2))
    fun z hz => (spec_ok _).2 ⟨h1, hz.1, hz.1.length.symm.trans hz.2⟩

omit A M in
theorem le_cast (a : Usize) : [byte (UScalar.cast .U8 a)] = le 1 a.val := by
  have e : (UScalar.cast .U8 a).val = a.val % 2 ^ 8 := by simp [UScalar.cast_val_eq]
  simp only [le, List.range_one, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  apply Fin.ext
  simp [e]
variable {p : pairs.Pairs} {π : Pairs} {s l} (hp : PairsIs p π) (hs : Spells s l) {x : Slice (Slice U8)} (hx : Parts 24 x)
include hp hs hx
omit A in
theorem starts_spec (stop : Usize) (hstop : stop.val ≤ 64) : ∀ n (k : Usize) (c : pairs.Lanes) fs, k.val + n = max k.val (min stop.val (π.set.length - 1)) → k.val ≤ stop.val →
    List.Forall₂ IsStart c.starts.val fs → c.starts.val.length ≤ k.val → c.adds.val.length ≤ k.val →
    p.starts k stop s x c ⦃ r => List.Forall₂ IsStart r.starts.val (fs ++ ((List.range' k.val n).map (other π)).map (flow π l (parts x.val))) ∧
      r.adds.val = c.adds.val ++ ((List.range' k.val n).map (other π)).map fun o => decide (π.place < o) ⦄ := by
  obtain ⟨rfl, rise, -, few, own, lk⟩ := hp
  simp only [nats_length, strs, List.length_map] at few own lk
  intro n
  have one (k : Usize) : (UScalar.cast_fromBool .Usize (decide (k ≥ p.place))).val = if p.place.val ≤ k.val then 1 else 0 := by
    by_cases z : p.place.val ≤ k.val
    · rw [if_pos z, decide_eq_true (by scalar_tac)]; simp
    · rw [if_neg z, decide_eq_false (by scalar_tac)]; simp
  induction n with
  | zero =>
    intro k c fs hn hk h1 _ _
    rw [pairs.Pairs.starts]
    have := one k
    simp only [lift, bind_tc_ok, pairs.Pairs.len, nats_length] at hn ⊢
    have : (UScalar.cast_fromBool .Usize (decide (k ≥ p.place))).val ≤ 1 := by split_ifs at this <;> omega
    step as ⟨o, ho⟩
    split
    · rw [if_neg (by simp only [nums] at *; split_ifs at * <;> omega)]
      simpa using h1
    · simpa using h1
  | succ n ih =>
    intro k c fs hn hk h1 h2 h3
    rw [pairs.Pairs.starts]
    have e1 := one k
    simp only [lift, bind_tc_ok, pairs.Pairs.len, nats_length] at hn ⊢
    have : (UScalar.cast_fromBool .Usize (decide (k ≥ p.place))).val ≤ 1 := by split_ifs at e1 <;> omega
    step as ⟨o, ho⟩
    have lo : o.val < p.set.val.length := by omega
    rw [if_pos (by scalar_tac), if_pos (by scalar_tac)]
    simp only [pairs.Pairs.party, alloc.vec.Vec.index_slice_index, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    refine spec_bind (get_usize p.set own) ?_; rintro _ rfl
    refine spec_bind (get_usize p.set lo) ?_; rintro _ rfl
    have eo : other ⟨nats p.set.val, p.place.val, strs p.keys.val.val⟩ k.val = o.val := by rw [other, ho, e1]
    have ne : o.val ≠ p.place.val := by split_ifs at e1 <;> omega
    have na (i) (hi : i < p.set.val.length) : (nats p.set.val)[i]! = p.set.val[i]!.val := by
      rw [getElem!_pos (nats _) i (by simpa using hi), getElem!_pos p.set.val i hi]; simp [nats]
    have lt (i j) (hij : i < j) (hj : j < p.set.val.length) : p.set.val[i]!.val < p.set.val[j]!.val := by
      rw [← na i (by omega), ← na j hj, getElem!_pos (nats _) i (by simp; omega), getElem!_pos (nats _) j (by simpa using hj)]
      exact List.pairwise_iff_getElem.1 rise i j _ _ hij
    refine spec_bind (Pₘ := fun a => bytes a.val = le 1 (min p.set.val[p.place.val]!.val p.set.val[o.val]!.val) ++
      le 1 (max p.set.val[p.place.val]!.val p.set.val[o.val]!.val)) ?_ fun a ha => ?_
    · unfold pairs.ordered
      split
      · have := lt p.place.val o.val (by scalar_tac) lo
        rw [min_eq_left this.le, max_eq_right this.le, ← le_cast, ← le_cast]; exact (spec_ok _).2 rfl
      · have := lt o.val p.place.val (by scalar_tac) own
        rw [min_eq_right this.le, max_eq_left this.le, ← le_cast, ← le_cast]; exact (spec_ok _).2 rfl
    refine spec_bind (get_usize p.keys.val (by omega)) ?_; rintro _ rfl
    refine spec_bind (M.keyed _ a.to_slice x hs (by simp) hx) fun st hst => ?_
    step as ⟨v1, f1⟩
    step as ⟨v2, f2⟩
    step as ⟨k', hk'⟩
    refine spec_mono (ih k' ⟨v1, v2⟩ (fs ++ [flow ⟨nats p.set.val, p.place.val, strs p.keys.val.val⟩ l (parts x.val) o.val])
      (by simp only [nats_length]; omega) (by omega) ?_ (by simp [f1]; omega) (by simp [f2]; omega)) fun r ⟨r1, r2⟩ => ?_
    · rw [f1]
      refine List.rel_append h1 (.cons ?_ .nil)
      rw [to_slice_val, ha] at hst
      rw [flow, Pairs.stream, Pairs.party, na _ own, na _ lo]
      have : (strs p.keys.val.val)[o.val]! = bytes p.keys.val.val[o.val]!.val := by
        rw [getElem!_pos (strs _) _ (by simp [strs]; omega), getElem!_pos p.keys.val.val _ (by omega)]; simp [strs]
      rwa [this]
    · rw [List.range'_succ, List.map_cons, List.map_cons, List.map_cons, eo, ← hk']
      refine ⟨by simpa using r1, ?_⟩
      rw [r2, f2, List.append_assoc]
      rfl
theorem runs_spec : ∀ n (run : Usize) (y values : Slice zq.Zq) v, run.val + n = (π.set.length - 1 + 3) / 4 → AreZ values.val v →
    y.length = 4 * v.length → Runs (p.add_runs run s x y values)
      (((List.range' (4 * run.val) (π.set.length - 1 - 4 * run.val)).map (other π)).foldlM (turn π l (parts x.val)) v)
      fun r w => AreZ r.2.val w ∧ w.length = v.length := by
  have ⟨e, _, _, few, own, _⟩ := hp
  have len : π.set.length = p.set.val.length := by rw [e]; simp
  have four := sponge_lanes_val
  intro n
  induction n with
  | zero =>
    intro run y values v hn hv hy
    rw [pairs.Pairs.add_runs, show π.set.length - 1 - 4 * run.val = 0 by omega]
    simp only [pairs.Pairs.len, bind_tc_ok]
    refine Runs.some ?_
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    rw [if_neg (by simp only [nums, four] at *; omega)]
    exact (spec_ok _).2 hv
  | succ n ih =>
    intro run y values v hn hv hy
    rw [pairs.Pairs.add_runs]
    simp only [pairs.Pairs.len, bind_tc_ok]
    refine Runs.step ?_; step as ⟨i1, h1⟩
    refine Runs.step ?_; step as ⟨i2, h2⟩
    rw [if_pos (by simp only [nums, four] at *; omega)]
    refine Runs.step ?_; step as ⟨i3, h3⟩
    refine Runs.step ?_; step as ⟨i4, h4⟩
    refine Runs.step ?_; step as ⟨i5, h5⟩
    rw [four] at h3 h5
    obtain ⟨m, hm⟩ : ∃ m, m = min 4 (π.set.length - 1 - 4 * run.val) := ⟨_, rfl⟩
    refine Runs.step (spec_mono (starts_spec hp hs hx i5 (by omega) m i3 ⟨_, _⟩ [] (by omega) (by omega) .nil (by simp) (by simp)) fun c ⟨c1, c2⟩ => ?_)
    rw [show π.set.length - 1 - 4 * run.val = m + (π.set.length - 1 - 4 * (run.val + 1)) by omega, ← List.range'_append_1, List.map_append,
      List.foldlM_append, turns_eq]
    rw [List.nil_append, h3] at c1
    rw [with_capacity_val, List.nil_append, h3] at c2
    have := add_runs c y values c1 (by simp [c2]) (by simp; omega) hv hy
    rw [c2] at this
    refine Runs.bind this ?_
    rintro ⟨y', values'⟩ w - ⟨g1, g2, g3⟩
    refine Runs.step ?_; step as ⟨i6, h6⟩
    have := ih i6 y' values' w (by omega) g2 (by rw [g3, ← hy]; exact g1)
    rw [h6, g3] at this
    by_cases z : m = 4
    · rwa [show 4 * run.val + m = 4 * (run.val + 1) by omega]
    · rwa [show π.set.length - 1 - 4 * (run.val + 1) = 0 by omega] at this ⊢
theorem add_zero_q_runs {v} (values : Slice zq.Zq) (hv : AreZ values.val v) (hn : v.length ≤ 2 ^ 24) :
    Runs (p.add_zero_q s x values) (π.padQ l (parts x.val) v) fun r y => AreZ r.val y ∧ y.length = v.length := by
  unfold pairs.Pairs.add_zero_q
  have four := sponge_lanes_val
  have lv := hv.length
  refine Runs.step ?_; step as ⟨i1, h1⟩
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun y hy => ?_)
  simp only [MoulinUnaided.secret_new, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have := runs_spec hp hs hx _ 0#usize y.slice values v (Nat.zero_add _) hv (by show y.val.length = _; simp [hy.1, h1, lv])
  rw [padQ_eq _ _ _ _ hp.2.2.2.2.1, List.range_eq_range', ← Option.map_id' (x := List.foldlM _ _ _)]
  exact Runs.map this fun r w _ h => (spec_ok _).2 h

end Refine.GlazeLasting.Pads
