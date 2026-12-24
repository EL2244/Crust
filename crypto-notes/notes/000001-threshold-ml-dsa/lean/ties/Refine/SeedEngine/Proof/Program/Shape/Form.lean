import Refine.SeedEngine.Proof.Program.Drawn
/-! # Loops on lists, and the shape of a form -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c : Program} {n : ℕ}

theorem Forms.bind_eq {α β : Type} {m : Result α} {a : α} (h : m = ok a) {k : α → Result β} {r : Result β} (h2 : k a = r) : m >>= k = r := by
  rw [h, bind_tc_ok, h2]
/-- A loop over a list whose state is a function of the part that was read. -/
theorem Forms.take_loop {σ β α : Type} [Inhabited α] (l : List α) (body : Span × σ → Result (ControlFlow (Span × σ) β)) (F : List α → σ)
    (out : σ → β) (k : Usize) (hk : k.val = l.length)
    (hs : ∀ (i : Usize) it it', i.val < l.length → nextOf it = ok (some i, it') →
      body (it, F (l.take i.val)) = ok (.cont (it', F (l.take i.val ++ [l[i.val]!]))))
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (.done (out s))) :
    loop body (⟨0#usize, k⟩, F []) = ok (out (F l)) := by
  refine eq_ok (index_loop body (fun j s => s = F (l.take j)) _ _ _ _ (by simp) (by simp) ?_ ?_)
  · rintro i it it' _ hi e rfl
    have hi : i.val < l.length := hk ▸ hi
    refine of_eq (hs i it it' hi e) ⟨_, rfl, ?_⟩
    rw [List.take_add_one, getElem!_pos l _ hi, List.getElem?_eq_getElem hi]; rfl
  · rintro it it' _ e rfl
    exact of_eq (hd it it' _ e) ⟨_, rfl, by rw [hk, List.take_length]⟩
theorem Forms.take_mem {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos l _ h]; exact List.getElem_mem h
theorem Forms.empty_eq {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.is_empty Global v = ok (decide (v.val = [])) := by
  refine eq_ok ?_
  step as ⟨b, hb⟩
  rw [Bool.eq_iff_iff]; simp_all
theorem Forms.toVec_eq {T : Type} (s : Slice T) : alloc.slice.Slice.to_vec (BuiltinClone T) s = ok (vec s.val) :=
  eq_ok (spec_mono (toVec_spec _ (fun _ => rfl) s) fun _ h => vec_eq h)
theorem Forms.most_snoc (l : List ℕ) (x : ℕ) : most (l ++ [x]) = max (most l) x := by rw [most_append, most_cons, most_nil, Nat.max_zero]
theorem Forms.ruled_eq {m : Result U64} {i : ℕ} (h : m ⦃ r => r.val = 2 ^ i ⦄) : m = ok (ruled i) := by
  refine eq_ok (spec_mono h fun r hr => UScalar.eq_of_val_eq ?_)
  show r.val = (BitVec.ofNat _ (2 ^ i)).toNat
  rw [BitVec.toNat_ofNat, ← hr]
  exact (Nat.mod_eq_of_lt r.bv.isLt).symm

/-- The wires of a form exist. -/
def Lies (c : Program) (f : Form) : Prop :=
  formWires f ≠ [] ∧ (∀ w ∈ reads f, w < c.plan.nodes.val.length) ∧ f.products.val.length < 2 ^ 31 - 1
def pairs (l : List (Wire × Wire)) : List Usize := l.flatMap fun p => [p.1, p.2]
def wiresOf (f : Form) : List Usize := pairs f.products.val ++ f.linear.toList
theorem Forms.pairs_length (l : List (Wire × Wire)) : (pairs l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [pairs, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega
theorem Forms.wires_map (f : Form) : formWires f = (wiresOf f).map (·.val) := by
  simp [formWires, wiresOf, pairs, List.map_flatMap]
theorem Forms.wires_length {f : Form} (h : f.products.val.length < 2 ^ 31 - 1) : (wiresOf f).length < 2 ^ 32 - 1 := by
  have : f.linear.toList.length ≤ 1 := by cases f.linear <;> simp
  rw [wiresOf, List.length_append, Forms.pairs_length]; omega
theorem Lies.mem {f : Form} (hf : Lies c f) {w : Usize} (hw : w ∈ wiresOf f) : w.val < c.plan.nodes.val.length :=
  hf.2.1 _ (mem_reads (by rw [Forms.wires_map]; exact List.mem_map_of_mem hw))
theorem Lies.pos {f : Form} (hf : Lies c f) : 0 < (wiresOf f).length := by
  have := hf.1
  rw [Forms.wires_map] at this
  exact List.length_pos_iff.2 fun e => this (by simp [e])
theorem Lies.head {f : Form} (hf : Lies c f) : head c f = wire c (wiresOf f)[0]! := by
  have := hf.pos
  rw [Build.head, Forms.wires_map, wire, getElem!_pos _ 0 (by simpa using this), getElem!_pos _ 0 this, List.getElem_map]
theorem Lies.first {f : Form} (hf : Lies c f) : ((wiresOf f)[0]!).val < c.plan.nodes.val.length := hf.mem (Forms.take_mem hf.pos)
theorem Lies.headFacts (h : Sound c n) {f : Form} (hf : Lies c f) : let x := Build.head c f
    RingOk x.ring ∧ x.count.val ≤ n ∧ x.ready.val ≤ n ∧ x.slot.val < c.plan.terms.slots.val ∧ OpIn c x.op := by
  rw [hf.head]; exact h.wire hf.first
theorem Lies.ready_le (h : Sound c n) {f : Form} (hf : Lies c f) : readyOf c f ≤ n :=
  most_le fun x hx => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact (h.wire (hf.2.1 w hw)).2.2.1

theorem shape_loop0_eq (v : alloc.vec.Vec (Wire × Wire)) (h : v.val.length < 2 ^ 31 - 1) :
    Program.shape_loop0 ⟨0#usize, v.len⟩ v (alloc.vec.Vec.new Wire) = ok (vec (pairs v.val)) := by
  unfold Program.shape_loop0
  rw [new_eq]
  refine Forms.take_loop v.val _ (fun l => vec (pairs l)) id _ (by simp) (fun i it it' hi e => ?_) fun it it' s e => ?_
  · have l1 : (pairs (v.val.take i.val)).length < 2 ^ 32 - 3 := by rw [Forms.pairs_length, List.length_take]; omega
    have e1 := vec_val (l := pairs (v.val.take i.val)) (by omega)
    have e2 := snoc_val (v := vec (pairs (v.val.take i.val))) (v.val[i.val]!).1 (by rw [e1]; omega)
    simp only [Program.shape_loop0.body, e, bind_tc_ok, unc, idx _ _ hi]
    rw [push_eq _ _ (by rw [e1]; omega), bind_tc_ok, push_eq _ _ (by rw [e2, e1]; simp; omega), bind_tc_ok, snoc, e2, e1]
    simp [pairs]
  · simp only [Program.shape_loop0.body, e, bind_tc_ok]; rfl
theorem shape_loop1_eq (h : Sound c n) (l : List Usize) (hl : l.length < 2 ^ 32 - 1) (h0 : 0 < l.length)
    (hw : ∀ w ∈ l, w.val < c.plan.nodes.val.length) (ring : Ring) (count : Usize) {r : ℕ} (hr0 : r ≤ n) :
    Program.shape_loop1 ⟨0#usize, (vec l).len⟩ c (vec l) ring count (word r) = ok (need c (∀ w ∈ l, (wire c w).ring = ring ∧
      (wire c w).count = count ∧ Here c w ∧ (wire c w).slot = (wire c l[0]!).slot ∧ (wire c w).sealed = false),
      word (max r (most (l.map fun w => (wire c w).ready.val)))) := by
  have e0 : (vec l).val = l := vec_val (by omega)
  have hs := h.small
  have hf := h.modes.1
  unfold Program.shape_loop1
  have := Forms.take_loop l (fun (iter1, self1, ready1) => Program.shape_loop1.body (vec l) ring count iter1 self1 ready1)
    (fun t => (need c (∀ w ∈ t, (wire c w).ring = ring ∧ (wire c w).count = count ∧ Here c w ∧ (wire c w).slot = (wire c l[0]!).slot ∧
      (wire c w).sealed = false), word (max r (most (t.map fun w => (wire c w).ready.val))))) id (vec l).len (by simp [e0])
    (fun i it it' hi e => ?_) fun it it' s e => ?_
  · rwa [need_true _ (by simp), List.map_nil, most_nil, Nat.max_zero] at this
  · have hm := hw _ (Forms.take_mem hi)
    have hz := hw _ (Forms.take_mem h0)
    have hr := h.wire hm
    have hb : most ((l.take i.val).map fun w => (wire c w).ready.val) ≤ n := most_le fun x hx => by
      obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hx
      exact (h.wire (hw w (List.mem_of_mem_take hw'))).2.2.1
    have hb' := word_val (show max r (most ((l.take i.val).map fun w => (wire c w).ready.val)) < 2 ^ 32 by omega)
    simp only [Program.shape_loop1.body, e, bind_tc_ok, unc, idx (vec l) i (by rwa [e0]), idx (vec l) 0#usize (by rwa [e0]), e0,
      need_plan, nodeAt c _ hm, ringEq_eq, fun p => count_at (need c p) _ hm, need_eq, fun p => here_eq (c := need c p) hf _ hm hr.1,
      need_need, show (0#usize).val = 0 from rfl, nodeAt c _ hz, fun p => ready_at (need c p) _ hm, larger_eq, need_wire, need_here,
      hb', List.map_append, List.map_singleton, Forms.most_snoc, max_assoc]
    congr 4
    refine need_congr _ ?_
    simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true]
    tauto
  · simp only [Program.shape_loop1.body, e, bind_tc_ok]; rfl
theorem Forms.all_none {f : Form} (e : f.linear = none) : vec (pairs f.products.val) = vec (wiresOf f) := by simp [wiresOf, e]
theorem Forms.all_some {f : Form} {w} (e : f.linear = some w) (h : f.products.val.length < 2 ^ 31 - 1) :
    alloc.vec.Vec.push (vec (pairs f.products.val)) w = ok (vec (wiresOf f)) := by
  have l1 := Forms.pairs_length f.products.val
  rw [push_eq _ _ (by rw [vec_val (by omega)]; omega), snoc, vec_val (by omega), wiresOf, e]; rfl
theorem Forms.multiple_eq (a b : Usize) : core.num.Usize.is_multiple_of a b = ok (decide (b.val ∣ a.val)) := by
  unfold core.num.Usize.is_multiple_of UScalar.is_multiple_of
  exact congrArg ok (Bool.eq_iff_iff.2 (by simp [Nat.dvd_iff_mod_eq_zero]))
theorem starOk_iff {ring : Ring} (hr : RingOk ring) {x s : Usize} (hx : x.val < c.plan.nodes.val.length) (hs : s.val < c.plan.nodes.val.length)
    (k : ℕ) : StarOk c.plan ring k x.val s.val ↔ ((wire c x).ring = ring ∧ (wire c s).ring = ring) ∧
      if ring = .P ∨ ring = .Large then k ≤ 256 ∧ (wire c x).count.val = (wire c s).count.val ∧ 256 ∣ (wire c s).count.val ∧ (wire c s).count.val ≤ 8192
      else ((256 ∣ k ∧ 256 ∣ (wire c s).count.val) ∧ 256 * (wire c x).count.val = (wire c s).count.val * k) ∧ Binary ring := by
  unfold StarOk IsWire
  constructor
  · rintro ⟨p, ⟨-, a, b⟩, ⟨z, d, -, e, f⟩ | ⟨z, d, q, -, e, f⟩⟩
    · obtain ⟨m, rfl⟩ := z
      exact ⟨⟨e, a⟩, by rw [if_neg (by simp)]; exact ⟨⟨⟨d, p, b⟩, by unfold wire; rw [f, b]; ring⟩, m, rfl⟩⟩
    · exact ⟨⟨e, a⟩, by rw [if_pos z]; exact ⟨d, f.trans b.symm, ⟨p, b⟩, by unfold wire; omega⟩⟩
  · rintro ⟨⟨a, b⟩, d⟩
    split at d
    · obtain ⟨d, e, ⟨p, f⟩, g⟩ := d
      exact ⟨p, ⟨hs, b, f⟩, .inr ⟨‹_›, d, by omega, hx, a, e.trans f⟩⟩
    · obtain ⟨⟨⟨d, p, f⟩, g⟩, z⟩ := d
      refine ⟨p, ⟨hs, b, f⟩, .inl ⟨z, d, hx, a, Nat.eq_of_mul_eq_mul_left (show 0 < 256 by norm_num) ?_⟩⟩
      rw [f, Nat.mul_assoc] at g; exact g
theorem starred_eq (W : Words64) (h : Sound c n) {ring : Ring} (hr : RingOk ring) {x s : Usize} (hx : x.val < c.plan.nodes.val.length)
    (hs : s.val < c.plan.nodes.val.length) (count : Usize) (hc : count.val ≤ n) : Program.starred c x s ring count =
      ok (word (max (wire c x).ready.val (wire c s).ready.val),
        need c (StarOk c.plan ring count.val x.val s.val ∧ ∀ w ∈ [x, s], Here c w ∧ (wire c w).sealed = false)) := by
  have small := h.small
  have bx : (wire c x).count.val ≤ n := (h.wire hx).2.1
  have bs : (wire c s).count.val ≤ n := (h.wire hs).2.1
  have m1 : 256#usize * (wire c x).count = ok (word (256 * (wire c x).count.val)) := mul_wide W _ _ (by simp; omega)
  have lt : (wire c s).count.val * count.val < 2 ^ 64 :=
    (Nat.mul_lt_mul'' (show _ < 2 ^ 32 by omega) (show _ < 2 ^ 32 by omega)).trans_eq (by norm_num)
  have m2 := mul_wide W _ _ lt
  have m3 : 32#usize * 256#usize = ok 8192#usize := (mul_wide W _ _ (by simp)).trans (congrArg ok (word_eq (x := 8192#usize) (by simp)).symm)
  unfold Program.starred
  simp only [nodeAt c x hx, nodeAt c s hs, bind_tc_ok, ringEq_eq, Forms.multiple_eq]
  refine Forms.bind_eq (a := (s, decide ((wire c x).ring = ring ∧ (wire c s).ring = ring))) (by split <;> simp_all) ?_
  simp only [unc, count_at c x hx, count_at c s hs, bind_tc_ok, m1, m2, m3]
  refine Forms.bind_eq (a := decide (256 ∣ count.val ∧ 256 ∣ (wire c s).count.val)) (by split <;> simp_all) ?_
  refine Forms.bind_eq (a := decide ((256 ∣ count.val ∧ 256 ∣ (wire c s).count.val) ∧
    256 * (wire c x).count.val = (wire c s).count.val * count.val)) ?_ ?_
  · have : word (256 * (wire c x).count.val) = word ((wire c s).count.val * count.val) ↔
        256 * (wire c x).count.val = (wire c s).count.val * count.val := by
      rw [UScalar.eq_equiv, word_wide W (by omega), word_wide W lt]
    split <;> simp_all
  refine Forms.bind_eq (a := decide (count.val ≤ 256 ∧ (wire c x).count.val = (wire c s).count.val ∧ 256 ∣ (wire c s).count.val ∧
    (wire c s).count.val ≤ 8192)) ?_ ?_
  · simp only [UScalar.le_equiv, UScalar.eq_equiv (x := (wire c x).count)]
    split_ifs <;> simp_all
  simp only [binary_eq, need_eq, bind_tc_ok, need_plan, nodeAt c x hx, nodeAt c s hs, need_need,
    fun p => here_eq (c := need c p) h.modes.1 x hx (h.wire hx).1, fun p => here_eq (c := need c p) h.modes.1 s hs (h.wire hs).1,
    fun p => ready_at (need c p) x hx, fun p => ready_at (need c p) s hs, need_wire, need_here, larger_eq, decide_eq_true_eq, Bool.or_eq_true,
    starOk_iff hr hx hs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  split_ifs <;> refine congrArg (fun y => ok (_, y)) (need_congr _ ?_) <;> simp_all <;> tauto
theorem shape_eq (W : Words64) (h : Sound c n) {f : Form} (hf : Lies c f) :
    Program.shape c f = ok (((head c f).ring, (head c f).count, word (readyOf c f)), need c (Shaped c f ∧ Starred c f)) := by
  have hl := Forms.wires_length hf.2.2
  have e0 : (vec (wiresOf f)).val = wiresOf f := vec_val (by omega)
  have hr : RingOk (wire c (wiresOf f)[0]!).ring := (h.wire hf.first).1
  have hne : wiresOf f ≠ [] := List.length_pos_iff.1 hf.pos
  have e1 (p : Prop) {r : ℕ} (hr : r ≤ n) :=
    shape_loop1_eq (h.need p) _ hl hf.pos (fun w => hf.mem) (wire c (wiresOf f)[0]!).ring (wire c (wiresOf f)[0]!).count hr
  have e3 : Shaped c f ↔ ∀ w ∈ wiresOf f, (wire c w).ring = (wire c (wiresOf f)[0]!).ring ∧ (wire c w).count = (wire c (wiresOf f)[0]!).count ∧
      Here c w ∧ (wire c w).slot = (wire c (wiresOf f)[0]!).slot ∧ (wire c w).sealed = false := by
    simp only [Shaped, Forms.wires_map, List.forall_mem_map, hf.head, word_of_val]
    rfl
  have e4 : ∃ r ≤ n, (match f.star with
      | none => ok (need c (¬ Inner (wire c (wiresOf f)[0]!).ring), 0#usize)
      | some p => do
        let (x, s) := p
        let (ready1, self3) ← Program.starred (need c (¬ Inner (wire c (wiresOf f)[0]!).ring)) x s (wire c (wiresOf f)[0]!).ring
          (wire c (wiresOf f)[0]!).count
        ok (self3, ready1)) = ok (need c (Starred c f), word r) ∧
      readyOf c f = max r (most ((wiresOf f).map fun w => (wire c w).ready.val)) := by
    have ro : readyOf c f = max (most ((starWires f).map fun w => (node c.plan w).ready.val))
        (most ((wiresOf f).map fun w => (wire c w).ready.val)) := by
      rw [readyOf, reads, List.map_append, most_append, max_comm, Forms.wires_map, List.map_map]; rfl
    refine ⟨_, le_trans (ro ▸ le_max_left ..) (hf.ready_le h), ?_, ro⟩
    rw [Starred, hf.head, starWires]
    cases e : f.star with
    | none => simp [zero_word]
    | some a =>
      have hx : a.1.val < c.plan.nodes.val.length := hf.2.1 _ (mem_reads' (by simp [starWires, e]))
      have hs : a.2.val < c.plan.nodes.val.length := hf.2.1 _ (mem_reads' (by simp [starWires, e]))
      refine Forms.bind_eq (starred_eq W (h.need _) hr hx hs _ (h.wire hf.first).2.1) ?_
      simp only [unc, need_need, need_plan, need_wire, need_here]
      simp [most_cons, wire]
  obtain ⟨r, hr0, e4, e5⟩ := e4
  unfold Program.shape
  rw [need_congr c (and_comm.trans (and_congr_right' e3)), e5]
  cases hlin : f.linear
  all_goals
    first | have e := Forms.all_some hlin hf.2.2 | have e := Forms.all_none hlin
    simp only [shape_loop0_eq _ hf.2.2, bind_tc_ok, e, Forms.empty_eq, e0, hne, if_false, unc,
      idx (vec (wiresOf f)) 0#usize (by rw [e0]; exact hf.pos), show (0#usize).val = 0 from rfl, nodeAt c _ hf.first,
      count_at c _ hf.first, checks_eq hr, need_eq, decide_eq_true_eq]
    refine Forms.bind_eq e4 ?_
    simp only [unc, e1 _ hr0, bind_tc_ok, need_need, hf.head, need_wire, need_here]

end Refine.SeedEngine.Batch.Build.Code
