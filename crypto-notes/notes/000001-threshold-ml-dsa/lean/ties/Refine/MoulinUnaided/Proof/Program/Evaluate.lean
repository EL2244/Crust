import Refine.MoulinUnaided.Proof.Program.Cells
/-! # src/program.rs: what one node reads and writes -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
variable {R : Run} {p : program.Program} {ws : program.Wires} {n : program.Node} {d d' : ℕ → Val}

/-- Node n reads wire w. -/
def Feeds (p : program.Program) (n : program.Node) (w : ℕ) : Prop := match n.kind with
  | .Terms => ∃ j < n.count.val, p.terms.val[n.first.val + j]!.wire.val = w
  | .Lanes => ∃ j < n.count.val, ∃ i < n.len.val, wireAt p p.inputs.val[n.first.val + j]!.wires i = w
  | .Mapped _ => ∃ i < n.len.val, wireAt p p.inputs.val[n.first.val]!.wires i = w
/-- The factors of node n read opened values that have returned. -/
def Known (p : program.Program) (n : program.Node) : Prop := n.kind = .Lanes → ∀ j < n.count.val,
  FactorOk p p.values.val.length n.len.val p.inputs.val[n.first.val + j]!.factor
/-- The public numbers that factors read. -/
structure Numbers (R : Run) (p : program.Program) : Prop where
  stored : ∀ x ∈ p.stored.val, x.val < Moulin.P
  values : ∀ i < p.values.val.length, Word p.values.val[i]! (R.vals i)
theorem Formed.numbers (g : Formed R p) : Numbers R p := ⟨g.stored, g.values⟩

theorem Feeds.lt (ok : NodeOk p n) {w} (h : Feeds p n w) : w < n.out.val := by
  unfold NodeOk at ok; unfold Feeds at h
  cases e : n.kind <;> simp only [e] at ok h
  · obtain ⟨j, hj, rfl⟩ := h; exact (ok.2.2 j hj).1
  · obtain ⟨j, hj, i, hi, rfl⟩ := h
    obtain ⟨l, u, -⟩ := ok.2 j hj
    exact u.below i (l ▸ hi)
  · obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨-, -, l, u, -⟩ := ok
    exact u.below i (l ▸ hi)
theorem output_congr {i} (hi : i < n.len.val) (e : ∀ w, Feeds p n w → d w = d' w) :
    output R p d n i = output R p d' n i := by
  unfold output; unfold Feeds at e
  cases k : n.kind <;> simp only [k] at e ⊢
  · exact sum_congr rfl fun j hj => by rw [e _ ⟨j, mem_range.1 hj, rfl⟩]
  · exact sum_congr rfl fun j hj => by rw [e _ ⟨j, mem_range.1 hj, i, hi, rfl⟩]
  · exact sum_congr rfl fun j hj => by rw [e _ ⟨j, mem_range.1 hj, rfl⟩]
theorem supplied_congr (g : Formed R p) {i} (e : ∀ w < n.out.val, d w = d' w) : supplied p d n i = supplied p d' n i := by
  unfold supplied
  refine congrArg _ (List.map_congr_left fun o h => ?_)
  split
  · rename_i c
    exact sum_congr rfl fun j hj => by rw [e _ (c ▸ (g.outside o h).input.below j (mem_range.1 hj))]
  · rfl
/-- A wire below the outputs of node k has its value after the first k nodes. -/
theorem den_take {k w} (hw : ∀ j < p.nodes.val.length, k ≤ j → w < p.nodes.val[j]!.out.val) :
    den R p w = after R p (p.nodes.val.take k) w := by
  conv_lhs => rw [den, after, ← List.take_append_drop k p.nodes.val, List.foldl_append]
  refine after_below _ _ fun n hn => ?_
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
  rw [List.length_drop] at hj
  have := hw (k + j) (by omega) (by omega)
  rwa [getElem!_pos p.nodes.val _ (by omega), ← List.getElem_drop] at this
/-- An output of node k denotes what the node makes of the values of all wires. -/
theorem den_node (g : Formed R p) {k i} (hk : k < p.nodes.val.length) (hi : i < p.nodes.val[k]!.len.val) :
    den R p (p.nodes.val[k]!.out.val + i) =
      output R p (den R p) p.nodes.val[k]! i + supplied p (den R p) p.nodes.val[k]! i := by
  have mem : p.nodes.val[k]! ∈ p.nodes.val := by rw [getElem!_pos p.nodes.val _ hk]; exact List.getElem_mem hk
  rw [den_take (k := k + 1) fun j hj h => by have := g.out_lt (j := k) (k := j) (by omega) hj; omega,
    List.take_add_one, List.getElem?_eq_getElem hk, ← getElem!_pos p.nodes.val k hk, after, List.foldl_append]
  simp only [Option.toList_some, List.foldl_cons, List.foldl_nil]
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  have low (w) (hw : w < p.nodes.val[k]!.out.val) : after R p (p.nodes.val.take k) w = den R p w :=
    (den_take fun j hj h => by
      rcases h.eq_or_lt with rfl | h
      · exact hw
      · have := g.out_lt h hj; omega).symm
  exact congrArg₂ (· + ·) (output_congr hi fun w hw => low w (hw.lt (g.nodes _ mem))) (supplied_congr g low)
/-- The same for a node that waits. -/
theorem den_waiting (g : Formed R p) {k : U32} (hk : k ∈ p.waiting.val) {i} (hi : i < p.nodes.val[k.val]!.len.val) :
    den R p (p.nodes.val[k.val]!.out.val + i) = output R p (den R p) p.nodes.val[k.val]! i := by
  have lt := (g.waiting.2 k hk).1
  rw [den_node g lt hi, supplied_zero fun o ho e => ?_, add_zero]
  exact (g.outside o ho).ready k hk (g.node_inj (g.outside o ho).node lt e (by omega)).symm

variable [X : Ext]
theorem wire_under {b} (h : Under p b ws) (hb : b < 2 ^ 31) {i : Usize} (hi : i.val < ws.len.val) :
    ws.wire p.lists.deref i ⦃ r => r.val = wireAt p ws i.val ⦄ := by
  have b32 : ws.len.val < 2 ^ 32 := by scalar_tac
  have e1 := cast32 (x := i) (by omega)
  unfold program.Wires.wire
  split
  · rename_i l'
    have l : ws.listed.val = 0 := by simp [l']
    obtain ⟨r1, r2⟩ := h.run l
    have b1 : ws.step.val * i.val ≤ ws.step.val * ws.len.val := Nat.mul_le_mul_left _ hi.le
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (U32.mul_spec ?_) fun a ha => ?_
    · rw [e1]; scalar_tac
    rw [e1] at ha
    refine spec_bind (U32.add_spec ?_) fun b hb => spec.ret ?_
    · scalar_tac
    rw [castSize, hb, ha, wireAt, if_pos l]
  · rename_i l'
    have l : ws.listed.val ≠ 0 := fun h => l' (UScalar.eq_of_val_eq h)
    obtain ⟨r1, r2, r3⟩ := h.listed l
    have e2 := castSize ws.at
    have : p.lists.val.length ≤ Usize.max := p.lists.property
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (Usize.add_spec (by omega)) fun a ha => ?_
    rw [e2] at ha
    refine spec_bind (slice_read _ (by simp; omega)) fun w hw => spec.ret ?_
    rw [castSize, hw, wireAt, if_neg l, ← ha]; simp
theorem source_times (g : Numbers R p) {s len} (h : SourceOk p p.values.val.length len s) {i : Usize} (hi : i.val < len)
    {a y} (ha : Word a y) :
    program.Source.times s a p.stored.deref p.values.deref i ⦃ r => Word r (y * source R p s i.val) ⦄ := by
  have b1 : p.values.val.length ≤ Usize.max := p.values.property
  have b2 : p.stored.val.length ≤ Usize.max := p.stored.property
  cases s with
  | Nothing _ _ => exact spec.ret (by simpa [source] using ha)
  | Opened first step =>
    have h := h (by omega)
    have : step.val * i.val ≤ step.val * (len - 1) := Nat.mul_le_mul_left _ (by omega)
    simp only [program.Source.times, Std.lift, bind_tc_ok]
    refine spec_bind (Usize.mul_spec (by rw [castSize]; omega)) fun b hb => ?_
    refine spec_bind (Usize.add_spec (by rw [castSize, hb, castSize]; omega)) fun c hc => ?_
    rw [castSize, hb, castSize] at hc
    refine spec_bind (slice_read _ (by simp; omega)) fun f hf => fp_mul ha ?_
    rw [hf, source, ← hc]; simpa using g.values c.val (by omega)
  | Stored first _ =>
    replace h : first.val + len ≤ p.stored.val.length := h
    simp only [program.Source.times, Std.lift, bind_tc_ok]
    refine spec_bind (Usize.add_spec (by rw [castSize]; omega)) fun c hc => ?_
    rw [castSize] at hc
    refine spec_bind (slice_read _ (by simp; omega)) fun f hf => fp_mul ha ?_
    rw [hf, source, ← hc]
    have hc' : c.val < p.stored.val.length := by omega
    simpa using word_fp (g.stored p.stored.val[c.val]! (by rw [getElem!_pos p.stored.val _ hc']; exact List.getElem_mem hc'))
theorem lane_spec (g : Numbers R p) {f len} (h : FactorOk p p.values.val.length len f) {i : Usize} (hi : i.val < len) :
    program.Factor.lane f p.stored.deref p.values.deref i ⦃ r => Word r (lane R p f i.val) ⦄ :=
  spec_bind (source_times g h.2.1 hi (word_fp h.1)) fun _ ha => source_times g h.2.2 hi ha
theorem evaluate_none (h : p.holds_shares = false) : p.evaluate n = ok p := by
  unfold program.Program.evaluate; simp [h]
theorem add_input_spec (g : Numbers R p) {x : program.Input} {out : Usize} {b len} (hl : x.wires.len.val = len)
    (u : Under p b x.wires) (hb : b ≤ out.val) (small : out.val < 2 ^ 31) (f : FactorOk p p.values.val.length len x.factor)
    (room : out.val + len ≤ p.shares.val.length) {y z : ℕ → Fp}
    (inp : ∀ i < len, Word p.shares.val[wireAt p x.wires i]! (y i)) (old : ∀ i < len, Word p.shares.val[out.val + i]! (z i)) :
    p.add_input out x ⦃ p' => ∃ s, p' = { p with shares := s } ∧
      Wrote p.shares.val s.val out.val len fun i => z i + y i * lane R p x.factor i ⦄ := by
  have top : p.shares.val.length ≤ Usize.max := p.shares.property
  unfold program.Program.add_input
  simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
  refine spec_bind (len_spec _) fun m hm => ?_
  refine spec_bind (Pₘ := fun s => Wrote p.shares.val s.val out.val len fun i => z i + y i * lane R p x.factor i) ?_
    fun s hs => spec.ret ⟨⟨s⟩, rfl, hs⟩
  unfold program.Program.add_input_loop
  refine index_loop _ (fun k (s : Slice U64) => Wrote p.shares.val s.val out.val k fun i => z i + y i * lane R p x.factor i)
    _ _ _ _ (by simp) ⟨rfl, fun _ _ => rfl, fun _ h => absurd h (by simp)⟩ ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2, h3⟩
    have hi : i.val < len := by omega
    have lt := u.below i (hl ▸ hi)
    simp only [program.Program.add_input_loop.body, e, bind_tc_ok]
    refine spec_bind (wire_under u (by omega) (hl ▸ hi)) fun w hw => ?_
    refine spec_bind (slice_read _ (by omega)) fun f1 e1 => ?_
    refine spec_bind (lane_spec g f hi) fun f2 e2 => ?_
    have w1 : Word f1 (y i.val) := by rw [e1, h2 _ (by omega), hw]; exact inp _ hi
    refine spec_bind (fp_mul w1 e2) fun t ht => ?_
    refine spec_bind (Usize.add_spec (by omega)) fun j hj => ?_
    refine spec_bind (slice_read _ (by omega)) fun f3 e3 => ?_
    have w3 : Word f3 (z i.val) := by rw [e3, h2 _ (by omega), hj]; exact old _ hi
    refine spec_bind (fp_add w3 ht) fun f4 e4 => ?_
    refine spec_bind (Usize.add_spec (by omega)) fun j' hj' => ?_
    refine spec_bind (slice_set _ (by omega) _) fun s' hs' => spec.ret ⟨s', rfl, ?_⟩
    rw [hs', hj']
    refine ⟨by simp [h1], fun w hw => by rw [get_set, if_neg (by omega), h2 w (by omega)], fun k hk => ?_⟩
    rw [get_set]
    split
    · rwa [show k = i.val by omega]
    · exact h3 k (by omega)
  · rintro it it' s e h
    simp only [program.Program.add_input_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨s, rfl, by rwa [hm, hl] at h⟩
theorem evaluate_spec (g : Numbers R p) (hs : p.holds_shares = true) (ok : NodeOk p n) (known : Known p n)
    (room : n.out.val + n.len.val ≤ p.shares.val.length) (small : n.out.val < 2 ^ 31) {σ}
    (inp : ∀ w, Feeds p n w → Word p.shares.val[w]! (d w σ)) (zero : ∀ i < n.len.val, p.shares.val[n.out.val + i]!.val = 0) :
    p.evaluate n ⦃ p' => ∃ s, p' = { p with shares := s } ∧ s.val.length = p.shares.val.length ∧
      (∀ w, ¬ (n.out.val ≤ w ∧ w < n.out.val + n.len.val) → s.val[w]! = p.shares.val[w]!) ∧
      ∀ i < n.len.val, Word s.val[n.out.val + i]! (output R p d n i σ) ⦄ := by
  show p.evaluate n ⦃ p' => ∃ s, p' = { p with shares := s } ∧
    Wrote p.shares.val s.val n.out.val n.len.val fun i => output R p d n i σ ⦄
  have top : p.shares.val.length ≤ Usize.max := p.shares.property
  have t1 : p.terms.val.length ≤ Usize.max := p.terms.property
  have t2 : p.inputs.val.length ≤ Usize.max := p.inputs.property
  have eo := castSize n.out; have el := castSize n.len; have ef := castSize n.first; have ec := castSize n.count
  unfold program.Program.evaluate
  unfold NodeOk at ok; unfold Feeds at inp; unfold Known at known; unfold output
  rw [if_pos hs]
  simp only [Std.lift, bind_tc_ok]
  cases k : n.kind <;> simp only [k] at ok inp known ⊢
  · obtain ⟨one, fit, ok⟩ := ok
    refine spec_bind (Usize.add_spec (by omega)) fun e he => ?_
    refine spec_bind (Pₘ := fun s => Word s (0 + ∑ j : Fin n.count.val,
      d p.terms.val[n.first.val + j]!.wire.val σ * fp p.terms.val[n.first.val + j]!.factor)) ?_ fun s hs => ?_
    · unfold program.Program.evaluate_loop0
      refine sum_loop Word _ _ ef (by omega) fp_zero (fun i j it it' s y hi e hy => ?_) fun it it' s e => ?_
      · simp only [program.Program.evaluate_loop0.body, e, secret_deref, Std.lift, bind_tc_ok]
        have := j.isLt
        obtain ⟨lt, fac⟩ := ok j j.isLt
        refine spec_bind (vec_read _ (by omega)) fun t ht => ?_
        rw [hi] at ht
        refine spec_bind (vec_read _ (by rw [castSize, ht]; omega)) fun f hf => ?_
        refine spec_bind (vec_read _ (by omega)) fun t1 ht1 => ?_
        rw [hi] at ht1; subst ht1
        have w : Word f (d p.terms.val[n.first.val + j]!.wire.val σ) := by
          rw [hf, castSize, ht]; exact inp _ ⟨j, j.isLt, rfl⟩
        refine spec_bind (fp_mul w (word_fp fac)) fun f1 h1 => ?_
        exact spec_bind (fp_add hy h1) fun s1 h2 => spec.ret ⟨s1, rfl, h2⟩
      · simp only [program.Program.evaluate_loop0.body, e, bind_tc_ok]; rfl
    · simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
      refine spec_bind (vec_cell _ (by omega)) ?_
      rintro ⟨_, back⟩ ⟨-, hb⟩
      refine spec.ret ⟨_, rfl, ?_⟩
      dsimp only at hb ⊢
      rw [hb, eo, one]
      refine ⟨by simp, fun w hw => by rw [get_set, if_neg (by omega)], fun i hi => ?_⟩
      rw [get_set, if_pos (by omega)]
      refine hs.congr ?_
      rw [zero_add, Finset.sum_apply, sum_range]
      exact sum_congr rfl fun j _ => by simp [mul_comm]
  · obtain ⟨fit, ok⟩ := ok
    refine spec_bind (Usize.add_spec (by omega)) fun e he => ?_
    unfold program.Program.evaluate_loop1
    refine index_loop _ (fun j (q : program.Program) => n.first.val ≤ j ∧ ∃ s, q = { p with shares := s } ∧
      Wrote p.shares.val s.val n.out.val n.len.val fun i => ∑ j ∈ range (j - n.first.val),
        d (wireAt p p.inputs.val[n.first.val + j]!.wires i) σ * lane R p p.inputs.val[n.first.val + j]!.factor i)
      _ _ _ _ (by omega) ⟨ef.ge, p.shares, rfl, rfl, fun _ _ => rfl, fun i hi => by simpa [ef] using word_zero (zero i hi)⟩ ?_ ?_
    · rintro j it it' _ hj e ⟨ge, s, rfl, h1, h2, h3⟩
      obtain ⟨c, hc⟩ : ∃ c, j.val = n.first.val + c := ⟨j.val - n.first.val, by omega⟩
      have lt : c < n.count.val := by omega
      obtain ⟨l, u, -⟩ := ok c lt
      simp only [program.Program.evaluate_loop1.body, e, bind_tc_ok]
      refine spec_bind (vec_read _ (by omega)) fun x hx => ?_
      rw [hc] at hx; subst hx
      refine spec_bind (add_input_spec (R := R) (p := { p with shares := s }) ⟨g.stored, g.values⟩ (congrArg (·.val) l)
        ⟨u.below, u.run, u.listed, u.one⟩ eo.ge (by omega) (known trivial c lt) (by dsimp only; omega)
        (y := fun i => d (wireAt p p.inputs.val[n.first.val + c]!.wires i) σ) (fun i hi => ?_) (eo ▸ h3)) ?_
      · have := u.below i (l ▸ hi)
        show Word s.val[wireAt p _ i]! _
        rw [h2 _ (by omega)]; exact inp _ ⟨c, lt, i, hi, rfl⟩
      rintro _ ⟨s', rfl, k1, k2, k3⟩
      rw [eo] at k2 k3
      refine spec.ret ⟨_, rfl, by omega, s', rfl, k1.trans h1, fun w hw => (k2 w hw).trans (h2 w hw), fun i hi => ?_⟩
      refine (k3 i hi).congr ?_
      rw [hc, Nat.add_sub_cancel_left, show n.first.val + c + 1 - n.first.val = c + 1 by omega]
      beta_reduce; rw [sum_range_succ]; rfl
    · rintro it it' _ e ⟨-, s, rfl, h1, h2, h3⟩
      simp only [program.Program.evaluate_loop1.body, e, bind_tc_ok]
      refine spec.ret ⟨_, rfl, s, rfl, h1, h2, fun i hi => (h3 i hi).congr ?_⟩
      beta_reduce; rw [he, ef, ec, Nat.add_sub_cancel_left, Finset.sum_apply]
      exact sum_congr rfl fun j _ => by simp [mul_comm]
  · rename_i m
    obtain ⟨fit, fits, l, u, one⟩ := ok
    refine spec_bind (vec_read _ (by omega)) fun x hx => ?_
    rw [ef] at hx; subst hx
    refine spec_bind (add_input_spec g (congrArg (·.val) l) u eo.ge (by omega) (by rw [one]; exact ⟨by decide, trivial, trivial⟩)
      (by omega) (y := fun i => d (wireAt p p.inputs.val[n.first.val]!.wires i) σ) (z := fun _ => 0)
      (fun i hi => inp _ ⟨i, hi, rfl⟩) fun i hi => word_zero (eo ▸ zero i hi)) ?_
    rintro _ ⟨s, rfl, h1, h2, h3⟩
    rw [eo] at h2 h3
    simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    refine spec_bind (Usize.add_spec (by omega)) fun e he => ?_
    refine spec_bind (alloc.vec.Vec.index_mut_Range_spec s ⟨_, e⟩ (by scalar_tac) (by dsimp only; scalar_tac)) ?_
    rintro ⟨c, back⟩ ⟨c1, c2, c3⟩
    dsimp only at c1 c2 c3 ⊢
    refine spec_bind (apply_spec fits (s := c) (x := fun i => d (wireAt p p.inputs.val[n.first.val]!.wires i) σ)
      ⟨by scalar_tac, fun i hi => ?_⟩) fun c' hc => ?_
    · rw [c1, slice_get (by omega) (by omega), eo]
      refine (h3 i hi).congr ?_
      rw [one]; simp [lane, source, fp]
    have w := Wrote.setSlice (l := s.val) (out := n.out.val) (by omega) hc
    refine spec.ret ⟨_, rfl, ?_⟩
    rw [c3, eo, vec_setSlice]
    refine ⟨w.1.trans h1, fun j hj => (w.2.1 j hj).trans (h2 j hj), fun i hi => (w.2.2 i hi).congr ?_⟩
    beta_reduce; rw [Finset.sum_apply]
    exact sum_congr rfl fun j _ => by simp
end Refine.MoulinUnaided.Prog
