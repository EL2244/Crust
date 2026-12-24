import Refine.MoulinUnaided.Proof.Program.Node
/-! # src/program.rs: lists, nodes and shares -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
variable [X : Ext] {R : Run} {p : program.Program} {ws : program.Wires} {n : ℕ} {x : ℕ → Fp} {A B : ℕ → Val}

theorem append_at {α : Type} [Inhabited α] (l l' : List α) {j : ℕ} (h : j < l'.length) : (l ++ l')[l.length + j]! = l'[j]! := by
  rw [getElem!_pos (l ++ l') _ (by simp; omega), List.getElem_append_right (by omega), getElem!_pos l' j h]; simp
theorem sum_range_list {α M : Type} [Inhabited α] [AddCommMonoid M] (f : α → M) (l : List α) :
    ∑ j ∈ range l.length, f l[j]! = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]; simp
theorem sum_filter_list {α M : Type} [AddCommMonoid M] (f : α → M) (k : α → Bool) (h : ∀ a, k a = false → f a = 0) (l : List α) :
    ((l.filter k).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : k a <;> simp [List.filter_cons, e, ih, h a]
theorem Longer.refl (p : program.Program) : Longer p p :=
  ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, le_rfl⟩

/-- The terms that a sum keeps. -/
def kept (l : List program.Term) : List program.Term := l.filter fun t => t.factor.val != 0
theorem sum_loop_spec (g : Formed R p) {terms : Slice program.Term} (h : ∀ t ∈ terms.val, t.wire.val < p.wires.val)
    (room : p.terms.val.length + terms.val.length < 2 ^ 31) :
    program.Program.sum_loop ⟨0#usize, terms.len⟩ p.layout p.shares p.holds_shares p.wires p.nodes p.terms p.inputs p.lists
      p.greatest p.stored p.opening p.returned p.count p.values p.waiting p.floor p.used p.outside terms false ⦃ r =>
      r.1.val = p.terms.val ++ kept terms.val ∧ (r.2 = false ↔ ∀ t ∈ kept terms.val, Rdy p t.wire.val) ⦄ := by
  unfold program.Program.sum_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec program.Term × Bool) => s.1.val = p.terms.val ++ kept (terms.val.take k) ∧
    (s.2 = false ↔ ∀ t ∈ kept (terms.val.take k), Rdy p t.wire.val)) _ _ _ _ (by simp) (by simp [kept]) ?_ ?_
  · rintro i it it' ⟨v, b⟩ hi e ⟨h1, h2⟩
    have hi : i.val < terms.val.length := by simpa using hi
    have ix : Slice.index_usize terms i = ok terms.val[i.val] := by rw [slice_at _ hi, getElem!_pos terms.val _ hi]
    have next : kept (terms.val.take (i.val + 1)) = kept (terms.val.take i.val) ++ kept [terms.val[i.val]] := by
      rw [List.take_succ_eq_append_getElem hi, kept, List.filter_append]; rfl
    have few : (kept (terms.val.take i.val)).length ≤ i.val := (List.length_filter_le _ _).trans (by simp)
    have zero : moulin_core.field.Fp.ZERO.val = 0 := fp_zero
    dsimp only at h1 h2
    simp only [program.Program.sum_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, ix,
      ne_of_eq moulin_core.field.Fp.Insts.CoreCmpPartialEqFp (c := decide _) rfl, Std.lift]
    split
    · rename_i ne
      have one : kept [terms.val[i.val]] = [terms.val[i.val]] := by
        have : terms.val[i.val].factor.val ≠ 0 := fun z => by
          simp [show terms.val[i.val].factor = moulin_core.field.Fp.ZERO from UScalar.eq_of_val_eq (z.trans zero.symm)] at ne
        simp [kept, this]
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [h1]; simp; scalar_tac)) fun v' hv => ?_
      have grown : v'.val = p.terms.val ++ kept (terms.val.take (i.val + 1)) := by rw [hv, h1, next, one, List.append_assoc]
      split
      · rename_i t
        exact spec.ret ⟨_, rfl, grown, iff_of_false nofun fun r => by
          simp [h2.2 fun t ht => r t (next ▸ List.mem_append_left _ ht)] at t⟩
      · rename_i t
        refine spec_bind (wire_waits_spec g (w := UScalar.cast .Usize terms.val[i.val].wire)
          (by rw [castSize]; exact h _ (List.getElem_mem hi))) fun b' hb => spec.ret ⟨_, rfl, grown, hb.trans ?_⟩
        rw [castSize, next, one, List.forall_mem_append, List.forall_mem_singleton]
        exact (and_iff_right (h2.1 (by simpa using t))).symm
    · rename_i ne
      have none : kept [terms.val[i.val]] = [] := by
        have : terms.val[i.val].factor = moulin_core.field.Fp.ZERO := UScalar.eq_of_val_eq (by simpa using ne)
        simp [kept, this, zero]
      exact spec.ret ⟨_, rfl, by rw [next, none, List.append_nil]; exact ⟨h1, h2⟩⟩
  · rintro it it' ⟨v, b⟩ e hs
    simp only [program.Program.sum_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, by simpa using hs⟩
/-- A sum of terms. It does not wait if no term waits. -/
theorem sum_spec (g : Good R p) {terms : Slice program.Term} (hn : terms.val.length = n)
    (h : ∀ i < n, Word terms.val[i]!.factor (x i) ∧ Is R p terms.val[i]!.wire (A i)) (room : Room p (n + 2)) :
    p.sum terms ⦃ r => Quiet R p r.2 (n + 2) ∧ Is R r.2 r.1 (∑ i ∈ range n, x i • A i) ∧ r.1.val + 1 = r.2.wires.val ∧
      ((∀ i < n, Rdy p terms.val[i]!.wire.val) → Rdy r.2 r.1.val) ⦄ := by
  have big : p.terms.val.length + n < 2 ^ 31 := by unfold Room size at room; omega
  have each (t) (ht : t ∈ terms.val) : t.wire.val < p.wires.val ∧ t.factor.val < Moulin.P := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    have := h i (hn ▸ hi); rw [getElem!_pos terms.val i hi] at this; exact ⟨this.2.1, word_lt this.1⟩
  unfold program.Program.sum
  refine spec_bind (sum_loop_spec g.toFormed (fun t ht => (each t ht).1) (by omega)) ?_
  rintro ⟨v, waits⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  have few : (kept terms.val).length ≤ n := hn ▸ List.length_filter_le _ _
  have vl : v.val.length = p.terms.val.length + (kept terms.val).length := by rw [h1, List.length_append]
  have gr := grows p (t := v) (h1 ▸ List.prefix_append _ _) List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl g.stored
  have sz : size { p with terms := v } = size p + (kept terms.val).length := by simp only [size, vl]; omega
  have q := gr.quiet g sz.le (by unfold Room at room; omega)
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Usize.sub_spec (by simp; omega)) fun c hc => ?_
  have ec : (UScalar.cast .U32 c).val = (kept terms.val).length := by
    have : c.val = (kept terms.val).length := by have := hc.1; simp at this; omega
    rw [cast32 (by omega), this]
  have ef : (UScalar.cast .U32 p.terms.len).val = p.terms.val.length := by rw [cast32 (by simp; omega)]; simp
  have eo := cast32 (x := p.wires) (by have := g.wires_lt; omega)
  have at' (j) (hj : j < (kept terms.val).length) : v.val[p.terms.val.length + j]! = (kept terms.val)[j]! := h1 ▸ append_at _ _ hj
  have mem (j) (hj : j < (kept terms.val).length) : (kept terms.val)[j]! ∈ kept terms.val := by
    rw [getElem!_pos _ j hj]; exact List.getElem_mem hj
  refine spec_bind (node_spec q.good (len := 1#usize) (first := p.terms.len) (count := c) (kind := .Terms) (waits := waits)
    ⟨cast32 (x := 1#usize) (by simp), by simp only [mkNode, ef, ec]; omega, fun j hj => ?_⟩ (by unfold Room at room ⊢; rw [sz]; simp; omega)
    (fun _ => by simp) fun hw => ⟨nofun, ?_⟩) ?_
  · simp only [mkNode, ef, ec, eo] at hj ⊢
    rw [at' j hj]; exact each _ (List.mem_of_mem_filter (mem j hj))
  · rintro _ ⟨j, hj, rfl⟩
    simp only [mkNode, ef, ec] at hj ⊢
    rw [at' j hj, gr.rdy]; exact h2.1 hw _ (mem j hj)
  · rintro ⟨w, p'⟩ ⟨m1, m2, ⟨m3, m4, m5, m6⟩, m7⟩
    have w0 : wireAt p' w 0 = w.at.val := by simp [wireAt, m3]
    have l1 : 0 < w.len.val := by rw [m2.len]; simp
    refine spec.ret ⟨(q.trans m1).weaken (by simp; omega) (by simp), ⟨w0 ▸ m2.valid.below 0 l1, ?_⟩, ?_, fun r => ?_⟩
    · dsimp only
      rw [← w0, m2.den 0 (by simp), gr.den g.toFormed]
      simp only [output, mkNode, ef, ec]
      rw [sum_congr rfl fun j hj => by rw [at' j (mem_range.1 hj)],
        sum_range_list (fun t : program.Term => fp t.factor • den R p t.wire.val), kept,
        sum_filter_list _ _ (fun t ht => by simp [fp, show t.factor.val = 0 by simpa using ht]), ← sum_range_list, hn]
      exact sum_congr rfl fun i hi => by rw [fp_word (h i (mem_range.1 hi)).1, (h i (mem_range.1 hi)).2.2]
    · simpa [m5] using m6.symm
    · refine w0 ▸ m7 (h2.2 fun t ht => ?_) 0 l1
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_filter ht)
      have := r i (hn ▸ hi); rwa [getElem!_pos terms.val i hi] at this
theorem source_reach {s top} {len : Usize} (h : SourceOk p top len.val s) (ht : top < 2 ^ 31) :
    program.Source.reach s len ⦃ r => ∀ m, r.val ≤ m ↔ SourceOk p m len.val s ⦄ := by
  unfold program.Source.reach
  cases s with
  | Nothing _ _ => exact spec.ret fun _ => iff_of_true (by simp) trivial
  | Stored a _ => exact spec.ret fun _ => iff_of_true (by simp) h
  | Opened a b =>
    dsimp only
    split
    · rename_i pos
      have pos : 0 < len.val := pos
      have h : a.val + b.val * (len.val - 1) < top := h pos
      have ea := castSize a; have eb := castSize b
      simp only [Std.lift, bind_tc_ok]
      refine spec_bind (Usize.sub_spec (by simp; omega)) fun d hd => ?_
      have hd : d.val = len.val - 1 := by simpa using hd.1
      refine spec_bind (Usize.mul_spec ?_) fun y hy => ?_
      · rw [eb, hd]; scalar_tac
      rw [eb, hd] at hy
      refine spec_bind (Usize.add_spec ?_) fun z hz => ?_
      · scalar_tac
      refine spec_mono (Usize.add_spec ?_) fun r hr m => ?_
      · scalar_tac
      have hr : r.val = z.val + 1 := by simpa using hr
      exact ⟨fun le _ => by omega, fun k => by have := k pos; omega⟩
    · rename_i pos
      exact spec.ret fun _ => iff_of_true (by simp) fun h => absurd h pos
theorem factor_reach {f top} {len : Usize} (h : FactorOk p top len.val f) (ht : top < 2 ^ 31) :
    program.Factor.reach f len ⦃ r => ∀ m, r.val ≤ m ↔ FactorOk p m len.val f ⦄ := by
  unfold program.Factor.reach
  refine spec_bind (source_reach h.2.1 ht) fun a ha => spec_bind (source_reach h.2.2 ht) fun b hb => ?_
  have key (m) : FactorOk p m len.val f ↔ a.val ≤ m ∧ b.val ≤ m := by rw [ha, hb]; exact and_iff_right h.1
  split
  · rename_i gt; have gt : b.val < a.val := gt
    exact spec.ret fun m => by rw [key]; omega
  · rename_i gt; have gt : ¬ b.val < a.val := gt
    exact spec.ret fun m => by rw [key]; omega
theorem FactorOk.empty {f m m'} (h : FactorOk p m 0 f) : FactorOk p m' 0 f := by
  have ok (s) (hs : SourceOk p m 0 s) : SourceOk p m' 0 s := by
    cases s with
    | Nothing _ _ => trivial
    | Opened a b => exact nofun
    | Stored a _ => exact hs
  exact ⟨h.1, ok _ h.2.1, ok _ h.2.2⟩
/-- A sum lane by lane. It does not wait if its inputs do not and its factors read values that have returned. -/
theorem lanes_spec (g : Good R p) {inputs : Slice program.Input} {m : ℕ} (hm : inputs.val.length = m) (pos : 0 < m)
    {F : ℕ → ℕ → Fp} {Y : ℕ → ℕ → Val} {top : ℕ} (ht : top ≤ p.count.val)
    (h : ∀ j < m, Has R p inputs.val[j]!.wires n (Y j) ∧ Scales R p inputs.val[j]!.factor top n (F j)) (room : Room p (m + n + 1)) :
    p.lanes inputs ⦃ r => Quiet R p r.2 (m + n + 1) ∧ Has R r.2 r.1 n (fun i => ∑ j ∈ range m, F j i • Y j i) ∧
      r.1.listed.val = 0 ∧ r.1.step.val = 1 ∧
      (top ≤ p.values.val.length → (∀ j < m, Rdys p inputs.val[j]!.wires) → Rdys r.2 r.1) ⦄ := by
  have big : p.inputs.val.length + p.count.val + p.wires.val + m + n < 2 ^ 31 := by unfold Room size at room; omega
  unfold program.Program.lanes
  rw [slice_at _ (by simp; omega), bind_tc_ok]
  refine spec_bind (len_spec _) fun len hl => ?_
  obtain rfl : n = len.val := (h 0 pos).1.len.symm.trans hl.symm
  unfold program.Program.lanes_loop
  refine index_loop _ (fun k (b : Bool) => b = false ↔ ∀ j < k,
    FactorOk p p.values.val.length len.val inputs.val[j]!.factor ∧ Rdys p inputs.val[j]!.wires) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' s hj e hs
    have hj : j.val < m := by simpa [hm] using hj
    obtain ⟨a, b⟩ := h j hj
    simp only [program.Program.lanes_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, slice_at inputs (hm ▸ hj)]
    refine spec_bind (factor_reach b.1 (by omega)) fun r hr => spec_bind (len_spec _) fun l2 h2 => ?_
    have m1 : l2 = len := UScalar.eq_of_val_eq (h2.trans a.len)
    have m2 : r ≤ p.count := ((hr top).2 b.1).trans ht
    simp only [massert, m1, m2, if_true, bind_tc_ok]
    split
    · rename_i t
      exact spec.ret ⟨_, rfl, iff_of_false nofun fun r => by simp [hs.2 fun j hj => r j (by omega)] at t⟩
    rename_i t
    split
    · rename_i gt
      have gt : p.values.val.length < r.val := by simpa using gt
      exact spec.ret ⟨_, rfl, iff_of_false nofun fun k => by have := (hr _).2 (k j (by omega)).1; omega⟩
    · rename_i gt
      have le : r.val ≤ p.values.val.length := by simpa using gt
      refine spec_bind (waits_spec g.toFormed a.valid) fun w hw => spec.ret ⟨w, rfl, hw.trans ?_⟩
      rw [Nat.forall_lt_succ_right, and_iff_right (hs.1 (by simpa using t)), and_iff_right ((hr _).1 le)]
  · intro it it' waits e hs
    have hs : waits = false ↔ ∀ j < m,
        FactorOk p p.values.val.length len.val inputs.val[j]!.factor ∧ Rdys p inputs.val[j]!.wires := by simpa only [Slice.len_val, Slice.length, hm] using hs
    simp only [program.Program.lanes_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (extend_spec' _ (fun _ => rfl) p.inputs inputs (by scalar_tac)) fun v hv => ?_
    have gr := grows p (i := v) List.prefix_rfl (hv ▸ List.prefix_append _ _) List.prefix_rfl List.prefix_rfl List.prefix_rfl g.stored
    have sz : size { p with inputs := v } = size p + m := by simp only [size, hv, List.length_append]; omega
    have q := gr.quiet g sz.le (by unfold Room at room; omega)
    have ec : (UScalar.cast .U32 inputs.len).val = m := by rw [cast32 (by simp; omega)]; simp [hm]
    have ef : (UScalar.cast .U32 p.inputs.len).val = p.inputs.val.length := by rw [cast32 (by simp; omega)]; simp
    have eo := cast32 (x := p.wires) (by omega)
    have el := cast32 (x := len) (by omega)
    have at' (j) (hj : j < m) : v.val[p.inputs.val.length + j]! = inputs.val[j]! := hv ▸ append_at _ _ (hm ▸ hj)
    refine spec_bind (node_spec q.good (len := len) (first := p.inputs.len) (count := inputs.len) (kind := .Lanes) (waits := waits)
      ⟨by simp only [mkNode, ef, ec, hv, List.length_append]; omega, fun j hj => ?_⟩ (by unfold Room at room ⊢; rw [sz]; omega)
      (fun t => Nat.pos_of_ne_zero fun z => ?_) fun hw => ⟨fun _ j hj => ?_, ?_⟩) ?_
    · simp only [mkNode, ef, ec, eo, el] at hj ⊢
      rw [at' j hj]
      exact ⟨UScalar.eq_of_val_eq ((h j hj).1.len.trans el.symm), gr.toLonger.under (h j hj).1.valid le_rfl,
        (gr.toLonger.factor (R := R) (h j hj).2.1 ht).1⟩
    · have : waits = false := hs.2 fun j hj => ⟨z ▸ (z ▸ (h j hj).2.1 : FactorOk p top 0 _).empty,
        fun i hi => by rw [(h j hj).1.len] at hi; omega⟩
      simp [this] at t
    · simp only [mkNode, ef, ec, el] at hj ⊢
      rw [at' j hj]; exact (gr.toLonger.factor (R := R) (hs.1 hw j hj).1 le_rfl).1
    · rintro _ ⟨j, hj, i, hi, rfl⟩
      simp only [mkNode, ef, ec, el] at hj hi ⊢
      have hi' : i < inputs.val[j]!.wires.len.val := (h j hj).1.len ▸ hi
      rw [at' j hj, gr.rdy, gr.toLonger.wireAt (h j hj).1.valid hi']; exact (hs.1 hw j hj).2 i hi'
    · rintro ⟨w, p'⟩ ⟨m1, m2, ⟨m3, m4, -⟩, m7⟩
      refine spec.ret ⟨_, rfl, (q.trans m1).weaken (by omega) (by simp), m2.congr fun i hi => ?_, m3, m4, fun k r =>
        m7 (hs.2 fun j hj => ⟨((Longer.refl p).factor (R := R) (h j hj).2.1 k).1, r j hj⟩)⟩
      simp only [output, mkNode, ef, ec]
      refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.1 hj
      rw [at' j hj, ((h j hj).2.mono q.toLater le_rfl).2 i hi, ((h j hj).1.mono q.toLater).den i hi]
theorem combine_spec (g : Good R p) {u v : program.Wires} {a b : U64} {s t : Fp} (hu : Has R p u n A) (hv : Has R p v n B)
    (ha : Word a s) (hb : Word b t) (room : Room p (n + 3)) :
    p.combine u a v b ⦃ r => Quiet R p r.2 (n + 3) ∧ Has R r.2 r.1 n (fun i => s • A i + t • B i) ∧
      (Rdys p u → Rdys p v → Rdys r.2 r.1) ⦄ := by
  unfold program.Program.combine
  refine spec_bind (factor_number R p 0 n ha) fun f hf => spec_bind (factor_number R p 0 n hb) fun f' hf' => ?_
  step as ⟨l, hl⟩
  have e : l.val = [⟨u, f⟩, ⟨v, f'⟩] := by simp [hl]
  refine spec_mono (lanes_spec g (n := n) (m := 2) (by rw [e]; rfl) two_pos (F := fun j _ => if j = 0 then s else t)
    (Y := fun j => if j = 0 then A else B) (top := 0) (Nat.zero_le _) (fun j hj => ?_) (by unfold Room at room ⊢; omega)) ?_
  · rw [e]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact ⟨hu, hf⟩
    · exact ⟨hv, hf'⟩
  · rintro r ⟨h1, h2, -, -, h3⟩
    refine ⟨h1.weaken (by omega) le_rfl, h2.congr fun i _ => by simp [sum_range_succ], fun ru rv => h3 (Nat.zero_le _) fun j hj => ?_⟩
    rw [e]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact ru
    · exact rv
theorem map_spec (g : Good R p) (h : Has R p ws n A) {m : maps.Map} (hm : Fits m n) (room : Room p (n + 2)) :
    p.map ws m ⦃ r => Quiet R p r.2 (n + 2) ∧ Has R r.2 r.1 n (fun i => ∑ j ∈ range n, mat m i j • A j) ∧
      (Rdys p ws → Rdys r.2 r.1) ⦄ := by
  have big : p.inputs.val.length + p.wires.val + n + 2 < 2 ^ 31 := by unfold Room size at room; omega
  unfold program.Program.map
  refine spec_bind (waits_spec g.toFormed h.valid) fun waits hw => spec_bind (factor_one R p 0 0) ?_
  rintro _ ⟨-, rfl⟩
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v hv => spec_bind (len_spec ws) fun len hl => ?_
  obtain rfl : n = len.val := h.len.symm.trans hl.symm
  have gr := grows p (i := v) List.prefix_rfl (hv ▸ List.prefix_append _ _) List.prefix_rfl List.prefix_rfl List.prefix_rfl g.stored
  have sz : size { p with inputs := v } = size p + 1 := by simp only [size, hv, List.length_append, List.length_singleton]; omega
  have q := gr.quiet g sz.le (by unfold Room at room; omega)
  have ef : (UScalar.cast .U32 p.inputs.len).val = p.inputs.val.length := by rw [cast32 (by simp; omega)]; simp
  have eo := cast32 (x := p.wires) (by omega)
  have el := cast32 (x := len) (by omega)
  have at' : v.val[p.inputs.val.length]! = ⟨ws, ⟨1#u64, .Nothing 0#u32 0#u32, .Nothing 0#u32 0#u32⟩⟩ := hv ▸ append_at _ _ (j := 0) (by simp)
  refine spec_mono (node_spec q.good (len := len) (first := p.inputs.len) (count := 1#usize) (kind := .Mapped m) (waits := waits)
    ?_ (by unfold Room at room ⊢; rw [sz]; omega) (fun t => Nat.pos_of_ne_zero fun z => ?_) fun no => ⟨nofun, ?_⟩) ?_
  · simp only [NodeOk, mkNode, ef, eo, el, at']
    exact ⟨by simp [hv], hm, UScalar.eq_of_val_eq (h.len.trans el.symm), gr.toLonger.under h.valid le_rfl, trivial⟩
  · simp [hw.2 fun i hi => by rw [h.len] at hi; omega] at t
  · rintro _ ⟨i, hi, rfl⟩
    simp only [mkNode, ef, el, at'] at hi ⊢
    rw [gr.rdy, gr.toLonger.wireAt h.valid (h.len ▸ hi)]; exact hw.1 no i (h.len ▸ hi)
  · rintro r ⟨m1, m2, -, m7⟩
    refine ⟨(q.trans m1).weaken (by omega) (by simp), m2.congr fun i hi => ?_, fun r => m7 (hw.2 r)⟩
    simp only [output, mkNode, ef, el, at']
    exact sum_congr rfl fun j hj => by rw [(h.mono q.toLater).den j (mem_range.1 hj)]
end Refine.MoulinUnaided.Prog
