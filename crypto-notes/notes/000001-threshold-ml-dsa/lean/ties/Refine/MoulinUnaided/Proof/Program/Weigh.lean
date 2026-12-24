import Refine.MoulinUnaided.Proof.Program.Openings
import Refine.MoulinUnaided.Proof.CoreDraws
/-! # src/program.rs: the weights of the final check -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
variable [X : Ext] {R : Run} {p : program.Program} {ws u v r r' : program.Wires} {n : ℕ} {x : ℕ → Fp} {A B : ℕ → Val}
  {a b : ℕ → ℕ} {L : layout.Layout} {cts : ℕ} {pairs : List (ℕ × ℕ)} {shown : List ℕ}

omit X in
theorem sum_update {W : ℕ → Fp} {j N : ℕ} (hj : j < N) (t : Fp) (e : ℕ → Fp) :
    ∑ w ∈ range N, Function.update W j (W j + t) w * e w = ∑ w ∈ range N, W w * e w + t * e j := by
  have : ∀ w, Function.update W j (W j + t) w * e w = W w * e w + if w = j then t * e j else 0 := fun w => by
    by_cases c : w = j
    · subst c; simp [add_mul]
    · simp [c]
  simp only [this, sum_add_distrib, sum_ite_eq', mem_range, hj, if_true]
/-- The weights l' add t to the sums of the weights W over the wires below out, and keep W from out on. -/
def Handed (l' : List U64) (N out : ℕ) (W : ℕ → Fp) (t : (ℕ → Fp) → Fp) : Prop := ∃ W', Fps l' N W' ∧
  (∀ w, out ≤ w → W' w = W w) ∧ ∀ e, ∑ w ∈ range out, W' w * e w = ∑ w ∈ range out, W w * e w + t e
omit X in
theorem take_next {α : Type} [Inhabited α] (f : α → ℕ) {l : List α} {j : ℕ} (hj : j < l.length) :
    ((l.take (j + 1)).map f).sum = ((l.take j).map f).sum + f l[j]! := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, getElem!_pos l _ hj, List.map_append, List.sum_append]
  simp only [Option.toList_some, List.map_singleton, List.sum_singleton]

theorem hand_input_spec (g : Numbers R p) {i : program.Input} {out : Usize} {c len N} (hl : i.wires.len.val = len)
    (u : Under p c i.wires) (hc : c ≤ out.val) (small : out.val < 2 ^ 31) (f : FactorOk p p.values.val.length len i.factor)
    (room : out.val + len ≤ N) {l : Slice U64} {W t} (h : Handed l.val N out.val W t) :
    p.hand_input out i l ⦃ l' => Handed l'.val N out.val W fun e =>
      t e + ∑ k ∈ range len, W (out.val + k) * lane R p i.factor k * e (wireAt p i.wires k) ⦄ := by
  unfold program.Program.hand_input
  refine spec_bind (len_spec _) fun m hm => ?_
  unfold program.Program.hand_input_loop
  refine index_loop _ (fun j (l' : Slice U64) => Handed l'.val N out.val W fun e =>
    t e + ∑ k ∈ range j, W (out.val + k) * lane R p i.factor k * e (wireAt p i.wires k)) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro k it it' s hk e hs
    have hk : k.val < len := by omega
    have lt := u.below k (hl ▸ hk)
    obtain ⟨W', h1, h2, h3⟩ := hs
    have len' := h1.1; have top : s.val.length ≤ Usize.max := s.property
    simp only [program.Program.hand_input_loop.body, e, bind_tc_ok]
    refine spec_bind (wire_under u (by omega) (hl ▸ hk)) fun w hw => ?_
    refine spec_bind (slice_read _ (by omega)) fun f1 e1 => ?_
    refine spec_bind (Usize.add_spec (by omega)) fun j hj => ?_
    refine spec_bind (slice_read _ (by omega)) fun f2 e2 => ?_
    refine spec_bind (lane_spec g f hk) fun f3 e3 => ?_
    have w2 : Word f2 (W (out.val + k.val)) := by rw [e2, hj, ← h2 _ (by omega)]; exact h1.2 _ (by omega)
    refine spec_bind (fp_mul w2 e3) fun f4 e4 => ?_
    have w1 : Word f1 (W' (wireAt p i.wires k.val)) := by rw [e1, hw]; exact h1.2 _ (by omega)
    refine spec_bind (fp_add w1 e4) fun f5 e5 => ?_
    refine spec_bind (slice_set _ (by omega) _) fun s' hs' => spec.ret ⟨s', rfl, ?_⟩
    rw [hs', hw]
    exact ⟨_, h1.set (by omega) e5, fun w hw => by rw [Function.update_of_ne (by omega), h2 w hw],
      fun e => by rw [sum_update (by omega), h3]; beta_reduce; rw [sum_range_succ, add_assoc, add_assoc]⟩
  · intro it it' s e hs
    simp only [program.Program.hand_input_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨s, rfl, by rwa [hm, hl] at hs⟩

theorem hand_down_spec (g : Numbers R p) {nd : program.Node} (ok : NodeOk p nd) (known : Known p nd) {N}
    (room : nd.out.val + nd.len.val ≤ N) (small : nd.out.val < 2 ^ 31) {l : Slice U64} {W} (h : Fps l.val N W) :
    p.hand_down nd l ⦃ l' => ∃ W', Fps l'.val N W' ∧ (nd.kind = .Lanes → ∀ w, nd.out.val ≤ w → W' w = W w) ∧
      ∀ (d : ℕ → Val) σ, ∑ w ∈ range nd.out.val, W' w * d w σ =
      ∑ w ∈ range nd.out.val, W w * d w σ + ∑ i ∈ range nd.len.val, W (nd.out.val + i) * output R p d nd i σ ⦄ := by
  have top : l.val.length ≤ Usize.max := l.property
  have t1 : p.terms.val.length ≤ Usize.max := p.terms.property
  have t2 : p.inputs.val.length ≤ Usize.max := p.inputs.property
  have len := h.1
  have eo := castSize nd.out; have el := castSize nd.len; have ef := castSize nd.first; have ec := castSize nd.count
  have start : Handed l.val N nd.out.val W fun _ => 0 := ⟨W, h, fun _ _ => rfl, fun _ => (add_zero _).symm⟩
  unfold program.Program.hand_down
  unfold NodeOk at ok; unfold Known at known; unfold output
  simp only [Std.lift, bind_tc_ok]
  cases k : nd.kind <;> simp only [k] at ok known ⊢
  · obtain ⟨one, fit, ok⟩ := ok
    refine spec_bind (Usize.add_spec (by omega)) fun e he => ?_
    unfold program.Program.hand_down_loop0
    refine index_loop _ (fun j (l' : Slice U64) => nd.first.val ≤ j ∧ Handed l'.val N nd.out.val W fun e =>
      ∑ j ∈ range (j - nd.first.val), W nd.out.val * fp p.terms.val[nd.first.val + j]!.factor *
        e p.terms.val[nd.first.val + j]!.wire.val) _ _ _ _ (by omega) ⟨ef.ge, by simpa [ef] using start⟩ ?_ ?_
    · rintro j it it' s hj e ⟨ge, W', h1, h2, h3⟩
      obtain ⟨c, hc⟩ : ∃ c, j.val = nd.first.val + c := ⟨j.val - nd.first.val, by omega⟩
      obtain ⟨lt, fac⟩ := ok c (by omega)
      have len' := h1.1
      simp only [program.Program.hand_down_loop0.body, e, Std.lift, bind_tc_ok]
      refine spec_bind (vec_read _ (by omega)) fun t ht => ?_
      rw [hc] at ht; subst ht
      have ew := castSize p.terms.val[nd.first.val + c]!.wire
      refine spec_bind (slice_read _ (by omega)) fun f e1 => ?_
      refine spec_bind (slice_read _ (by omega)) fun f1 e2 => ?_
      refine spec_bind (vec_read _ (by omega)) fun t1 ht1 => ?_
      rw [hc] at ht1; subst ht1
      have w1 : Word f1 (W nd.out.val) := by rw [e2, eo, ← h2 _ le_rfl]; exact h1.2 _ (by omega)
      refine spec_bind (fp_mul w1 (word_fp fac)) fun f2 e3 => ?_
      have w0 : Word f (W' p.terms.val[nd.first.val + c]!.wire.val) := by rw [e1, ew]; exact h1.2 _ (by omega)
      refine spec_bind (fp_add w0 e3) fun f3 e4 => ?_
      refine spec_bind (slice_set _ (by omega) _) fun s' hs' => spec.ret ⟨s', rfl, by omega, ?_⟩
      rw [hs', ew]
      refine ⟨_, h1.set (by omega) e4, fun w hw => by rw [Function.update_of_ne (by omega), h2 w hw], fun e => ?_⟩
      rw [sum_update lt, h3, hc, Nat.add_sub_cancel_left, show nd.first.val + c + 1 - nd.first.val = c + 1 by omega]
      beta_reduce; rw [sum_range_succ, add_assoc]
    · rintro it it' s e ⟨-, W', h1, -, h3⟩
      simp only [program.Program.hand_down_loop0.body, e, bind_tc_ok]
      refine spec.ret ⟨s, rfl, W', h1, by simp, fun d σ => (h3 _).trans ?_⟩
      beta_reduce
      rw [he, ef, ec, Nat.add_sub_cancel_left, one, sum_range_one, Finset.sum_apply, mul_sum]
      exact congrArg _ (sum_congr rfl fun j _ => by simp [mul_assoc])
  · obtain ⟨fit, ok⟩ := ok
    refine spec_bind (Usize.add_spec (by omega)) fun e he => ?_
    unfold program.Program.hand_down_loop1
    refine index_loop _ (fun j (l' : Slice U64) => nd.first.val ≤ j ∧ Handed l'.val N nd.out.val W fun e =>
      ∑ j ∈ range (j - nd.first.val), ∑ i ∈ range nd.len.val, W (nd.out.val + i) *
        lane R p p.inputs.val[nd.first.val + j]!.factor i * e (wireAt p p.inputs.val[nd.first.val + j]!.wires i))
      _ _ _ _ (by omega) ⟨ef.ge, by simpa [ef] using start⟩ ?_ ?_
    · rintro j it it' s hj e ⟨ge, hs⟩
      obtain ⟨c, hc⟩ : ∃ c, j.val = nd.first.val + c := ⟨j.val - nd.first.val, by omega⟩
      have lt : c < nd.count.val := by omega
      obtain ⟨l1, u, -⟩ := ok c lt
      simp only [program.Program.hand_down_loop1.body, e, bind_tc_ok]
      refine spec_bind (vec_read _ (by omega)) fun y hy => ?_
      rw [hc] at hy; subst hy
      refine spec_bind (hand_input_spec g (congrArg (·.val) l1) u eo.ge (by omega) (known trivial c lt) (N := N) (by omega)
        (eo.symm ▸ hs)) fun s' hs' => spec.ret ⟨s', rfl, by omega, ?_⟩
      rw [eo, hc, Nat.add_sub_cancel_left] at hs'
      rw [hc, show nd.first.val + c + 1 - nd.first.val = c + 1 by omega]
      simpa only [sum_range_succ] using hs'
    · rintro it it' s e ⟨-, W', h1, h2, h3⟩
      simp only [program.Program.hand_down_loop1.body, e, bind_tc_ok]
      refine spec.ret ⟨s, rfl, W', h1, by simpa using h2, fun d σ => (h3 _).trans ?_⟩
      beta_reduce
      rw [he, ef, ec, Nat.add_sub_cancel_left, sum_comm]
      refine congrArg _ (sum_congr rfl fun i _ => ?_)
      rw [Finset.sum_apply, mul_sum]
      exact sum_congr rfl fun j _ => by simp [mul_assoc]
  · rename_i m
    obtain ⟨fit, fits, l1, u, one⟩ := ok
    refine spec_bind (Usize.add_spec (by omega)) fun e he => ?_
    rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst]
    refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨_, e⟩ l (by scalar_tac)
      (by dsimp only; scalar_tac)) ?_
    rintro ⟨c, back⟩ ⟨c1, c2, c3⟩
    dsimp only at c1 c2 c3 ⊢
    refine spec_bind (transpose_spec fits (s := c) (x := fun i => W (nd.out.val + i)) ⟨by scalar_tac, fun i hi => ?_⟩)
      fun c' hc => ?_
    · rw [c1, slice_get (by omega) (by omega), eo]; exact h.2 _ (by omega)
    refine spec_bind (vec_read _ (by omega)) fun y hy => ?_
    rw [ef] at hy; subst hy
    obtain ⟨w1, w2, w3⟩ := Wrote.setSlice (l := l.val) (out := nd.out.val) (by omega) hc
    let V : ℕ → Fp := fun w => if nd.out.val ≤ w ∧ w < nd.out.val + nd.len.val then
      ∑ i ∈ range nd.len.val, mat m i (w - nd.out.val) * W (nd.out.val + i) else W w
    have hV : Fps (back c').val N V := by
      rw [c3, Slice.setSlice!_val, eo]
      refine ⟨w1.trans len, fun w hw => ?_⟩
      by_cases ins : nd.out.val ≤ w ∧ w < nd.out.val + nd.len.val
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ins.1
        simpa only [V, if_pos ins, Nat.add_sub_cancel_left] using w3 j (by omega)
      · rw [w2 w ins]; simpa only [V, if_neg ins] using h.2 w hw
    refine spec_mono (hand_input_spec g (congrArg (·.val) l1) u eo.ge (by omega)
      (by rw [one]; exact ⟨by decide, trivial, trivial⟩) (N := N) (by omega) (W := V) (t := fun _ => 0)
      ⟨V, hV, fun _ _ => rfl, fun _ => (add_zero _).symm⟩) ?_
    rintro s ⟨W', h1, -, h3⟩
    rw [eo] at h3
    refine ⟨W', h1, by simp, fun d σ => (h3 _).trans ?_⟩
    beta_reduce
    rw [zero_add, one]
    congr 1
    · exact sum_congr rfl fun w hw => by simp only [V]; rw [if_neg (by have := mem_range.1 hw; omega)]
    · simp only [Finset.sum_apply, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      simp only [V]
      rw [if_pos ⟨by omega, by have := mem_range.1 hj; omega⟩, Nat.add_sub_cancel_left]
      simp only [lane, source, fp, show (1#u64).val = 1 from rfl, Nat.cast_one, mul_one, sum_mul]
      exact sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem hand_back {i : program.Wires} {out N : ℕ} (u : Under p out i) (small : out < 2 ^ 31) (room : out ≤ N)
    {back : alloc.vec.Vec U64} {y} (hb : Fps back.val i.len.val y) {e : Usize} (he : e.val = i.len.val) {l : Slice U64} {W t}
    (h : Handed l.val N out W t) :
    program.outside.Program.hand_outside_loop0_loop0 ⟨0#usize, e⟩ p.lists l i back ⦃ l' => Handed l'.val N out W fun d =>
      t d + ∑ k ∈ range i.len.val, y k * d (wireAt p i k) ⦄ := by
  unfold program.outside.Program.hand_outside_loop0_loop0
  refine index_loop _ (fun j (l' : Slice U64) => Handed l'.val N out W fun d =>
    t d + ∑ k ∈ range j, y k * d (wireAt p i k)) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro k it it' s hk e ⟨W', h1, h2, h3⟩
    have hk : k.val < i.len.val := by omega
    have lt := u.below k hk
    have len' := h1.1
    simp only [program.outside.Program.hand_outside_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (wire_under u small hk) fun w hw => ?_
    refine spec_bind (slice_read _ (by omega)) fun f1 e1 => ?_
    refine spec_bind (vec_read _ (by rw [hb.1]; exact hk)) fun f2 e2 => ?_
    have w1 : Word f1 (W' (wireAt p i k.val)) := by rw [e1, hw]; exact h1.2 _ (by omega)
    refine spec_bind (fp_add w1 (e2 ▸ hb.2 _ hk)) fun f5 e5 => ?_
    refine spec_bind (slice_set _ (by omega) _) fun s' hs' => spec.ret ⟨s', rfl, ?_⟩
    rw [hs', hw]
    exact ⟨_, h1.set (by omega) e5, fun w hw => by rw [Function.update_of_ne (by omega), h2 w hw],
      fun e => by rw [sum_update (by omega), h3]; beta_reduce; rw [sum_range_succ, add_assoc, add_assoc]⟩
  · intro it it' s e hs
    simp only [program.outside.Program.hand_outside_loop0_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨s, rfl, he ▸ hs⟩
/-- What the supplied map o hands down from node k, on the values d. -/
def handed (p : program.Program) (k : ℕ) (W d : ℕ → Fp) (o : program.outside.Outside) : Fp :=
  if o.node.val = k then ∑ j ∈ range o.input.len.val, (∑ i ∈ range p.nodes.val[k]!.len.val,
    matOf o.map o.input.len.val p.nodes.val[k]!.len.val i j * W (p.nodes.val[k]!.out.val + i)) * d (wireAt p o.input j) else 0
theorem hand_outside_spec (g : Formed R p) {k : Usize} (hk : k.val < p.nodes.val.length) {l : Slice U64} {W t}
    (h : Handed l.val p.wires.val p.nodes.val[k.val]!.out.val W t) :
    program.outside.Program.hand_outside p k l ⦃ l' => Handed l'.val p.wires.val p.nodes.val[k.val]!.out.val W fun d =>
      t d + (p.outside.val.map (handed p k.val W d)).sum ⦄ := by
  have top := g.out_le hk; have lt := g.wires_lt; have big := usize_big
  unfold program.outside.Program.hand_outside program.outside.Program.hand_outside_loop0
  refine index_loop _ (fun j (l' : Slice U64) => Handed l'.val p.wires.val p.nodes.val[k.val]!.out.val W fun d =>
    t d + ((p.outside.val.take j).map (handed p k.val W d)).sum) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro j it it' s hj e hs
    have hj : j.val < p.outside.val.length := by simpa using hj
    have ok : OutOk p p.outside.val[j.val]! := g.outside _ (by rw [getElem!_pos p.outside.val _ hj]; exact List.getElem_mem hj)
    have next (d) : ((p.outside.val.take (j.val + 1)).map (handed p k.val W d)).sum =
        ((p.outside.val.take j.val).map (handed p k.val W d)).sum + handed p k.val W d p.outside.val[j.val]! := by
      rw [List.take_succ_eq_append_getElem hj, List.map_append, List.sum_append, getElem!_pos p.outside.val _ hj]; simp
    simp only [program.outside.Program.hand_outside_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    simp only [vec_at _ hj, vec_at _ hk, Std.lift, bind_tc_ok]
    generalize p.outside.val[j.val]! = o at ok next
    split
    · rename_i c
      have c' : o.node.val = k.val := by rw [c]
      obtain ⟨-, -, u, act, -⟩ := ok
      rw [c'] at u act
      replace act := Classical.epsilon_spec act
      have eo := castSize p.nodes.val[k.val]!.out; have el := castSize p.nodes.val[k.val]!.len
      obtain ⟨W', h1, h2, h3⟩ := hs
      have len := h1.1
      refine spec_bind (Usize.add_spec (by omega)) fun i hi => ?_
      rw [Slice.index_SliceIndexRangeUsizeSliceInst]
      refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨_, i⟩ s (by scalar_tac)
        (by dsimp only; scalar_tac)) fun y hy => ?_
      refine spec_bind (act.weights y (fun i => W (p.nodes.val[k.val]!.out.val + i)) ⟨by scalar_tac, fun i hi => ?_⟩)
        fun back hb => ?_
      · rw [hy.1, slice_get (by dsimp only; omega) (by dsimp only; omega), eo]
        exact (h1.2 _ (by omega)).congr (h2 _ (Nat.le_add_right _ _))
      refine spec_bind (len_spec _) fun m hm => ?_
      have same : back.len = m := UScalar.eq_of_val_eq (by rw [hm, ← hb.1]; simp)
      simp only [massert, same, if_true, bind_tc_ok]
      refine spec_bind (hand_back u (by omega) (by omega) hb hm ⟨W', h1, h2, h3⟩) fun s' hs' => spec.ret ⟨s', rfl, ?_⟩
      simpa only [next, handed, if_pos c', add_assoc, matOf] using hs'
    · rename_i c
      have c' : ¬ o.node.val = k.val := fun e => c (UScalar.eq_of_val_eq e)
      exact spec.ret ⟨s, rfl, by simpa only [next, handed, if_neg c', add_zero] using hs⟩
  · intro it it' s e hs
    simp only [program.outside.Program.hand_outside_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨s, rfl, by simpa using hs⟩
omit X in
theorem handed_sum (g : Formed R p) {k : ℕ} (hk : k < p.nodes.val.length) (W : ℕ → Fp) (d : ℕ → Val) (σ) :
    (p.outside.val.map (handed p k W fun w => d w σ)).sum =
      ∑ i ∈ range p.nodes.val[k]!.len.val, W (p.nodes.val[k]!.out.val + i) * supplied p d p.nodes.val[k]! i σ := by
  have all := g.outside
  simp only [supplied, list_sum_apply]
  generalize p.outside.val = l at all
  induction l with
  | nil => simp
  | cons o l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib]
    rw [ih fun x hx => all x (.tail _ hx)]
    congr 1
    have ok := all o (.head _)
    unfold handed
    split
    · rename_i e
      simp only [e, if_true, Finset.sum_apply, mul_sum, sum_mul, Pi.smul_apply, smul_eq_mul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    · rename_i e
      exact (sum_eq_zero fun i hi => by
        rw [if_neg fun c => e (g.node_inj ok.node hk c (by have := mem_range.1 hi; omega)), Pi.zero_apply, mul_zero]).symm

/-- The first wire after the first k nodes. -/
def topAt (p : program.Program) (k : ℕ) : ℕ := oneAt p + 1 + ((p.nodes.val.take k).map (·.len.val)).sum
theorem down_loop (g : Formed R p) (all : p.values.val.length = p.count.val) {l : alloc.vec.Vec U64} {W}
    (h : Fps l.val p.wires.val W) {e : Usize} (he : e.val = p.nodes.val.length) :
    program.Program.weigh_loop1 p.layout p.shares p.holds_shares p.wires p.nodes p.terms p.inputs p.lists p.greatest p.stored
      p.opening p.returned p.count p.values p.waiting p.floor p.used p.outside l e ⦃ l' => ∃ W', Fps l'.val p.wires.val W' ∧
      ∀ σ, ∑ w ∈ range (oneAt p + 1), W' w * σ w = ∑ w ∈ range p.wires.val, W w * den R p w σ ⦄ := by
  unfold program.Program.weigh_loop1
  refine loop.spec_decr_nat (fun (y : alloc.vec.Vec U64 × Usize) => y.2.val) (fun y => y.2.val ≤ p.nodes.val.length ∧ ∃ W',
    Fps y.1.val p.wires.val W' ∧ ∀ σ, ∑ w ∈ range (topAt p y.2.val), W' w * den R p w σ =
      ∑ w ∈ range p.wires.val, W w * den R p w σ) _ _ _ ?_
    ⟨he.le, W, h, fun σ => by rw [topAt, he, List.take_length, ← g.wires]⟩
  rintro ⟨s, k⟩ ⟨le, W', h1, h2⟩
  dsimp only at le h1 h2
  simp only [program.Program.weigh_loop1.body]
  split
  · rename_i pos
    have pos : 0 < k.val := by scalar_tac
    refine spec_bind (Usize.sub_spec (by simp; omega)) fun j hj => ?_
    have hj : k.val = j.val + 1 := by have := hj.1; simp at this; omega
    have lt : j.val < p.nodes.val.length := by omega
    refine spec_bind (vec_read _ lt) fun nd hn => ?_
    subst hn
    have ok : NodeOk p p.nodes.val[j.val]! := g.nodes _ (by rw [getElem!_pos p.nodes.val _ lt]; exact List.getElem_mem lt)
    have top := g.out_le lt; have := g.wires_lt
    simp only [alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
    refine spec_bind (hand_down_spec g.numbers ok (fun kind i hi => ?_) top (by omega) (l := s.slice) h1) ?_
    · unfold NodeOk at ok; rw [kind] at ok
      exact all ▸ (ok.2 i hi).2.2
    rintro s' ⟨W'', k1, k0, k2⟩
    refine spec_bind (hand_outside_spec g lt (l := s') (W := W'') (t := fun _ => 0) ⟨W'', k1, fun _ _ => rfl, fun _ => (add_zero _).symm⟩) ?_
    rintro s'' ⟨U, u1, -, u2⟩
    have kept (d) : p.outside.val.map (handed p j.val W'' d) = p.outside.val.map (handed p j.val W' d) :=
      List.map_congr_left fun o ho => if_ctx_congr .rfl (fun c => sum_congr rfl fun _ _ => congrArg (· * _) (sum_congr rfl fun i _ => by
        rw [k0 (c ▸ (g.outside o ho).bare.1) _ (Nat.le_add_right _ _)])) fun _ => rfl
    refine spec.ret ⟨⟨lt.le, U, u1, fun σ => ?_⟩, by dsimp only; omega⟩
    have e1 : topAt p j.val = p.nodes.val[j.val]!.out.val := (g.outs _ lt).symm
    have e2 : topAt p k.val = p.nodes.val[j.val]!.out.val + p.nodes.val[j.val]!.len.val := by
      rw [← e1, topAt, topAt, hj, take_next _ lt, add_assoc _ _ (p.nodes.val[j.val]!.len.val)]
    dsimp only
    rw [e1, u2 fun w => den R p w σ]
    beta_reduce
    rw [zero_add, kept, handed_sum g lt, k2, ← h2, e2, sum_range_add, add_assoc, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun i hi => by rw [den_node g lt (mem_range.1 hi), Pi.add_apply, mul_add])
  · rename_i zero
    have zero : k.val = 0 := by scalar_tac
    refine spec.ret ⟨W', h1, fun σ => ?_⟩
    rw [← h2, zero, show topAt p 0 = oneAt p + 1 from rfl]
    exact sum_congr rfl fun w hw => by rw [(g.den_base (by have := mem_range.1 hw; omega)).1]; rfl

/-- After the first k opened values: the weights of the wires and the weighted sum of the values. -/
def Weighed (R : Run) (p : program.Program) (c : ℕ → Fp) (k : ℕ)
    (y : alloc.vec.Vec U64 × U64 × Usize) : Prop :=
  y.2.2.val = k ∧ Word y.2.1 (∑ i ∈ range k, c i * R.vals i) ∧
    ∃ W, Fps y.1.val p.wires.val W ∧
      ∀ σ, ∑ w ∈ range p.wires.val, W w * den R p w σ = ∑ i ∈ range k, c i * (opens R p)[i]! σ
theorem draw_loop (g : Formed R p) (all : p.values.val.length = p.count.val) {c} {s : alloc.vec.Vec U64}
    (hs : Fps s.val p.count.val c) (hv : Valid p ws) {k : ℕ}
    (hk : k + ws.len.val ≤ p.count.val) (ho : ∀ i < ws.len.val, (opens R p)[k + i]! = den R p (wireAt p ws i))
    {l t pl} (h : Weighed R p c k (l, t, pl)) {e : Usize} (he : e.val = ws.len.val) :
    program.Program.weigh_loop0_loop0 ⟨0#usize, e⟩ p.lists p.values s l t pl ws ⦃ y => Weighed R p c (k + ws.len.val) y ⦄ := by
  unfold program.Program.weigh_loop0_loop0
  refine index_loop _ (fun i y => Weighed R p c (k + i) y) _ _ _ _ (by simp) h ?_ ?_
  · rintro i it it' ⟨l, t, pl⟩ hi e ⟨h1, h3, W, h4, h5⟩
    dsimp only at h1 h3 h4
    have hi : i.val < ws.len.val := by omega
    have lt := hv.below i hi; have len := h4.1
    have : p.count.val ≤ Usize.max := by scalar_tac
    simp only [program.Program.weigh_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (vec_read _ (by rw [hs.1]; omega)) fun wt ew => ?_
    have d1 : Word wt (c (k + i.val)) := by rw [ew, h1]; exact hs.2 _ (by omega)
    refine spec_bind (wire_under hv g.wires_lt hi) fun w hw => ?_
    refine spec_bind (vec_read _ (by omega)) fun f e1 => ?_
    have w1 : Word f (W (wireAt p ws i.val)) := by rw [e1, hw]; exact h4.2 _ lt
    refine spec_bind (fp_add w1 d1) fun f1 e2 => ?_
    refine spec_bind (vec_cell _ (by omega)) ?_
    rintro ⟨_, back⟩ ⟨-, hb⟩
    refine spec_bind (vec_read _ (by omega)) fun f2 e3 => ?_
    have w2 : Word f2 (R.vals (k + i.val)) := by rw [e3, h1]; exact g.values _ (by omega)
    refine spec_bind (fp_mul d1 w2) fun f3 e4 => ?_
    refine spec_bind (fp_add h3 e4) fun t' e5 => ?_
    refine spec_bind (Usize.add_spec (by simp; omega)) fun pl' e6 => spec.ret ⟨_, rfl, by simp at e6; dsimp only; omega, ?_,
      Function.update W (wireAt p ws i.val) (W (wireAt p ws i.val) + c (k + i.val)), ?_, fun σ => ?_⟩
    · rw [← add_assoc, sum_range_succ]; exact e5
    · dsimp only at hb ⊢; rw [hb, hw]; exact h4.set lt e2
    · rw [sum_update lt, h5, ← add_assoc k, sum_range_succ, ho i hi]
  · rintro it it' ⟨l, t, pl⟩ e h
    simp only [program.Program.weigh_loop0_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, he ▸ h⟩
omit X in
theorem opens_at (p : program.Program) {j i : ℕ} (hj : j < p.opening.val.length) (hi : i < p.opening.val[j]!.len.val) :
    (opens R p)[((p.opening.val.take j).map (·.len.val)).sum + i]! = den R p (wireAt p p.opening.val[j]! i) := by
  rw [getElem!_pos p.opening.val _ hj] at hi ⊢
  conv_lhs => rw [opens, ← List.take_append_drop j p.opening.val, List.drop_eq_getElem_cons hj, List.flatMap_append,
    List.flatMap_cons]
  rw [List.take_append_of_le_length (by simp; omega), List.take_take, min_self, List.getElem!_eq_getElem?_getD,
    List.getElem?_append_right (by simp [List.length_flatMap])]
  simp [List.length_flatMap, List.getElem?_append_left, hi]
theorem draws_loop (g : Formed R p) (all : p.values.val.length = p.count.val) {c l t} {s : alloc.vec.Vec U64}
    (hs : Fps s.val p.count.val c) (h : Weighed R p c 0 (l, t, 0#usize))
    {e : Usize} (he : e.val = p.opening.val.length) :
    program.Program.weigh_loop0 ⟨0#usize, e⟩ p.lists p.opening p.values s l t 0#usize ⦃ y =>
      ∃ pl, Weighed R p c p.count.val (y.1, y.2, pl) ⦄ := by
  unfold program.Program.weigh_loop0
  refine index_loop _ (fun j y => Weighed R p c ((p.opening.val.take j).map (·.len.val)).sum y) _ _ _ _ (by simp)
    (by simpa using h) ?_ ?_
  · rintro j it it' ⟨l, t, pl⟩ hj e h
    have hj : j.val < p.opening.val.length := by omega
    have next : ((p.opening.val.take (j.val + 1)).map (·.len.val)).sum =
        ((p.opening.val.take j.val).map (·.len.val)).sum + p.opening.val[j.val]!.len.val := take_next _ hj
    have bound : ((p.opening.val.take (j.val + 1)).map (·.len.val)).sum ≤ p.count.val :=
      g.count ▸ ((List.take_sublist _ _).map _).sum_le_sum (by simp)
    simp only [program.Program.weigh_loop0.body, e, bind_tc_ok]
    refine spec_bind (vec_read _ hj) fun ws hw => ?_
    subst hw
    refine spec_bind (len_spec _) fun m hm => ?_
    refine spec_bind (draw_loop g all hs (g.opening _ (by rw [getElem!_pos p.opening.val _ hj]; exact List.getElem_mem hj)).1
      (next ▸ bound) (fun i hi => opens_at p hj hi) h hm) ?_
    rintro ⟨l', t', pl'⟩ h'
    exact spec.ret ⟨_, rfl, next ▸ h'⟩
  · rintro it it' ⟨l, t, pl⟩ e h
    simp only [program.Program.weigh_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, pl, by rwa [he, List.take_length, ← g.count] at h⟩
omit X in
theorem words_iff {l : List U64} {x : List Fp} : Words l x ↔ Fps l x.length fun i => x.getD i 0 := by
  constructor
  · intro h
    have len : l.length = x.length := by simpa [nats] using congrArg List.length h
    refine ⟨len, fun i hi => ?_⟩
    have := congrArg (·[i]?) h
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (len ▸ hi), Option.map_some,
      Option.some.injEq] at this
    simpa [Word, List.getD, hi, len] using this
  · rintro ⟨len, h⟩
    refine List.ext_getElem (by simp [nats, len]) fun i h1 h2 => ?_
    have hi : i < x.length := by simpa using h2
    simpa [nats, Word, List.getD, hi, len] using h i hi
theorem draw_all (wide : Wire.Wide) (f) {n : Usize} {x : Slice U64} (hx : x.val = List.replicate n.val moulin_core.field.Fp.ZERO)
    (few : n.val ≤ 2 ^ 32) {c : ℕ → Fp} (hc : ∀ i : Fin n.val, c i = Wire.filled P n.val f i) :
    moulin_core.hash.draws_into moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      (alloc.slice.Slice.into_vec (Array.make 1#usize [moulin_core.hash.opened 136#usize f]).to_slice) n x
      (Array.make 1#usize [0#usize]).to_slice (Array.make 1#usize [true]).to_slice ⦃ z => Fps z.val n.val c ⦄ := by
  obtain rfl : x.len = n := UScalar.eq_of_val_eq (by simp [hx])
  have zero : moulin_core.field.Fp.ZERO.val = 0 := fp_zero
  refine spec_mono (Wire.draws_p wide _ [(f, true)] x (List.replicate x.len.val 0) _ _ rfl rfl rfl (by simp)
    (by rw [Wire.Holding, hx, nats]; simp [zero]) (by rwa [List.length_replicate])) fun z hz => ?_
  have := words_iff.1 hz
  simp only [List.length_ofFn, List.length_replicate] at this
  refine this.congr fun i hi => ?_
  rw [hc ⟨i, hi⟩, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn, Fin.getElem_fin, List.getElem_replicate, zero_add]
  simp only [List.map_singleton, List.sum_singleton, if_true, Wire.filled, List.length_replicate]
  rfl
/-- The weights w of the slots and the weight k of the constant give the weighted sum of all that opened. -/
theorem weigh_spec (g : Formed R p) (all : p.values.val.length = p.count.val) (wide : Wire.Wide) (f) {c : ℕ → Fp}
    (hc : ∀ i : Fin p.count.val, c i = Wire.filled P p.count.val f i) :
    p.weigh (moulin_core.hash.opened 136#usize f) ⦃ y => ∃ (w : ℕ → Fp) (k : Fp), Fps y.1.val (oneAt p) w ∧
      Word y.2 (∑ i ∈ range p.count.val, c i * R.vals i - k) ∧
      ∀ σ, ∑ i ∈ range p.count.val, c i * (opens R p)[i]! σ = ∑ j ∈ range (oneAt p), w j * σ j + k * σ (oneAt p) ⦄ := by
  have e : p.count = p.values.len := UScalar.eq_of_val_eq (by simp [all])
  have lt := (g.den_base le_rfl).2.2
  unfold program.Program.weigh
  simp only [massert]
  rw [if_pos e, bind_tc_ok]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun d0 hd => ?_
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (draw_all wide f (x := d0.slice) hd.1 (by have := g.small.2.2; unfold size at this; omega) hc) fun z hz => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun l0 h0 => ?_
  refine spec_bind (draws_loop g all (c := c) (s := ⟨z⟩) hz ⟨rfl, by simpa using fp_zero, 0,
    ⟨by simp [h0.1], fun i hi => ?_⟩, by simp⟩ (by simp)) ?_
  · dsimp only; rw [h0.1, getElem!_pos (List.replicate _ _) i (by simpa using hi), List.getElem_replicate]; exact fp_zero
  rintro ⟨l1, t⟩ ⟨pl, -, h3, W, h4, h5⟩
  refine spec_bind (down_loop g all h4 (by simp)) ?_
  rintro l2 ⟨W', k1, k2⟩
  have len := k1.1
  refine spec_bind (one_spec g) fun w hw => ?_
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.truncate]
  have ew := (castSize w).trans hw
  refine spec_bind (vec_read _ (by omega)) fun k hk => ?_
  refine spec_bind (fp_sub h3 (show Word k (W' (oneAt p)) by rw [hk, ew]; exact k1.2 _ lt)) fun f hf =>
    spec.ret ⟨W', W' (oneAt p), ⟨by simp [ew]; omega, fun i hi => ?_⟩, hf, fun σ => by rw [← h5, ← k2, sum_range_succ]⟩
  have : (List.take (oneAt p) l2.val)[i]! = l2.val[i]! := (prefix_get (List.take_prefix _ _) (by simp; omega)).symm
  simpa [ew, -List.getElem!_eq_getElem?_getD, this] using k1.2 i (by omega)
end Refine.MoulinUnaided.Prog
