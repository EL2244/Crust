import Refine.MoulinUnaided.Proof.Program.Nodes
/-! # src/program/outside.rs: a node with a map that a design supplies -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
variable {R : Run} {p p' q : program.Program} {ws : program.Wires} {n m : ℕ} {A : ℕ → Val} {M M' : ℕ → ℕ → Fp}
  {nd : program.Node} {o : program.outside.Outside}

/-- A map has one matrix. -/
theorem Acts.unique {f} (a : Acts f n m M) (b : Acts f n m M') (hn : n ≤ Usize.max) {i j} (hi : i < m) (hj : j < n) :
    M i j = M' i j := by
  obtain ⟨x, ex⟩ : ∃ x : Slice U64, x.val = (List.range n).map fun t => if t = j then 1#u64 else 0#u64 :=
    ⟨(alloc.vec.Vec.from ((List.range n).map fun t => if t = j then 1#u64 else 0#u64) (by simpa using hn)).deref, by simp⟩
  have hx : Fps x.val n fun t => if t = j then 1 else 0 := ⟨by simp [ex], fun t ht => by
    rw [ex, getElem!_pos (List.map _ _) t (by simpa using ht), List.getElem_map, List.getElem_range]
    beta_reduce
    split
    · exact (ZMod.val_one _).symm
    · exact word_zero rfl⟩
  obtain ⟨r, e, h⟩ := spec_imp_exists (a.shares x _ hx)
  obtain ⟨r', e', h'⟩ := spec_imp_exists (b.shares x _ hx)
  obtain rfl : r = r' := by simpa [e] using e'
  have := (fp_word (h.2 i hi)).symm.trans (fp_word (h'.2 i hi))
  simpa [hj] using this

/-- The program q with one more supplied map, which serves its last node nd. -/
structure Served (p : program.Program) (nd : program.Node) (o : program.outside.Outside) (q p' : program.Program) : Prop where
  added : Added p nd false q
  same : p' = { q with shares := p'.shares, outside := p'.outside }
  outside : p'.outside.val = q.outside.val ++ [o]
  node : o.node.val = p.nodes.val.length
open Classical in
theorem Served.den (e : Served p nd o q p') (g : Formed R p) (ok : NodeOk p nd) (u : Valid p o.input) (w) : den R p' w =
    if p.wires.val ≤ w ∧ w < p.wires.val + nd.len.val then output R p (den R p) nd (w - p.wires.val) + ∑ j ∈ range o.input.len.val,
      matOf o.map o.input.len.val nd.len.val (w - p.wires.val) j • Prog.den R p (wireAt p o.input j) else Prog.den R p w := by
  have a := e.added
  have nodes : p'.nodes.val = p.nodes.val ++ [nd] := by rw [e.same]; exact a.nodes
  have lg : Longer p p' := by rw [e.same]; exact ⟨a.longer.terms, a.longer.inputs, a.longer.lists, a.longer.greatest, a.longer.stored, a.longer.count⟩
  have last : p'.nodes.val[o.node.val]! = nd := by rw [e.node, nodes, ← a.nodes]; exact a.new
  have split' (d n i) : supplied p' d n i = supplied p d n i + if nd = n then ∑ j ∈ range o.input.len.val,
      matOf o.map o.input.len.val n.len.val i j • d (wireAt p o.input j) else 0 := by
    unfold supplied
    rw [e.outside, a.outside, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, last]
    congr 1
    · refine congrArg _ (List.map_congr_left fun x hx => ?_)
      have k := g.outside x hx
      rw [prefix_get (nodes ▸ List.prefix_append _ _) k.node, sum_congr rfl fun j hj => by rw [lg.wireAt k.input (mem_range.1 hj)]]
    · rw [sum_congr rfl fun j hj => by rw [lg.wireAt u (mem_range.1 hj)]]
  have old (l : List program.Node) (hl : ∀ n ∈ l, n ∈ p.nodes.val) : after R p' l = after R p l := by
    unfold after
    generalize (cell : ℕ → Val) = d
    induction l generalizing d with
    | nil => rfl
    | cons n l ih =>
      rw [List.foldl_cons, List.foldl_cons, ← ih fun m hm => hl m (.tail _ hm)]
      congr 1; funext w; split
      · have mem := hl n (.head _)
        obtain ⟨k, hk, ek⟩ := List.getElem_of_mem mem
        have top := g.out_le hk
        rw [getElem!_pos p.nodes.val k hk, ek] at top
        rw [(lg.node (g.nodes n mem)).2 d _ (by omega), split', if_neg fun c => by have := a.out; rw [c] at this; omega, add_zero]
      · rfl
  have base := old p.nodes.val fun _ h => h
  rw [Prog.den, nodes]
  unfold after at base ⊢
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, base, a.out]
  split
  · rw [(lg.node ok).2 _ _ (by omega), split', if_pos rfl, g.supplied_new a.out (by omega), zero_add]; rfl
  · rfl

theorem served_quiet (a : Added p nd false q) (g : Good R p) (k : Quiet R p q (nd.len.val + 1)) (ok : NodeOk p nd)
    (bare : nd.kind = .Lanes ∧ nd.count.val = 0) {s v} (hv : v.val = q.outside.val ++ [o]) (node : o.node.val = p.nodes.val.length)
    (h : Has R p o.input n A) (act : Acts o.map n nd.len.val M) (room : Room p (nd.len.val + 2))
    (sh : p.holds_shares → Wrote q.shares.val s.val p.wires.val nd.len.val fun i => ∑ j ∈ range n, M i j * A j R.σ) :
    let p' := { q with shares := s, outside := v }
    Quiet R p p' (nd.len.val + 2) ∧ ∀ i < nd.len.val, den R p' (p.wires.val + i) = ∑ j ∈ range n, M i j • A j := by
  intro p'
  have e : Served p nd o q p' := ⟨a, rfl, hv, node⟩
  have f := k.good.toFormed
  have lq : Longer q p' := ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, le_rfl⟩
  have hw := a.waiting
  simp only [Bool.false_eq_true, if_false] at hw
  have sz : size p' = size q + 1 := by simp only [size, p', hv, List.length_append, List.length_singleton]; omega
  have old (w) (lt : w < p.wires.val) : den R p' w = den R p w := by rw [e.den g.toFormed ok h.valid, if_neg (by omega)]
  have new (i) (hi : i < nd.len.val) : den R p' (p.wires.val + i) = ∑ j ∈ range n, M i j • A j := by
    rw [e.den g.toFormed ok h.valid, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, output, bare.1]
    simp only [bare.2, range_zero, sum_empty, zero_add, h.len]
    refine sum_congr rfl fun j hj => ?_
    rw [h.den j (mem_range.1 hj), matOf, Acts.unique (Classical.epsilon_spec ⟨M, act⟩) act (h.len ▸ by scalar_tac) hi (mem_range.1 hj)]
  have last : q.nodes.val[o.node.val]! = nd := node ▸ a.new
  have fm : Formed R p' := ⟨⟨f.small.1, f.small.2.1, by have := k.size; unfold Room at room; omega⟩, f.outs, f.wires,
    fun n hn => (lq.node (R := R) (f.nodes n hn)).1, f.stored, f.values, fun ws h => ⟨lq.under (f.opening ws h).1 le_rfl, (f.opening ws h).2⟩,
    f.count, f.returned, f.waiting, f.floor, f.used, fun x hx => by
      rcases List.mem_append.1 (hv ▸ hx) with c | c
      · exact (f.outside x c).mono lq List.prefix_rfl fun _ h => .inl h
      · obtain rfl := List.mem_singleton.1 c
        refine ⟨by show _ < q.nodes.val.length; rw [a.nodes, node]; simp, last ▸ bare, ?_, ⟨M, last ▸ h.len ▸ act⟩, fun j hj => ?_⟩
        · show Under p' q.nodes.val[x.node.val]!.out.val x.input
          rw [last, a.out]; exact lq.under (a.longer.under h.valid le_rfl) le_rfl
        · have := (g.waiting.2 j (hw.1 ▸ hj)).1; omega⟩
  refine ⟨⟨⟨k.layout, k.holds, k.wires, old, k.rdy, k.lists, k.greatest, k.stored, k.count, k.values⟩, ⟨fm, ?_⟩, k.same, ?_,
    k.used, by have := k.size; omega⟩, new⟩
  · have was := k.good.shares
    unfold Shares at was ⊢
    dsimp only [p']
    split
    · rename_i hs
      rw [if_pos hs] at was
      obtain ⟨w1, w2, w3⟩ := sh (k.holds ▸ hs)
      refine ⟨w1.trans was.1, fun w lt => ?_⟩
      rcases Nat.lt_or_ge w p.wires.val with c | c
      · have := was.2 w lt
        rw [k.den w c, ← old w c, ← w2 w (by omega)] at this
        exact this
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le c
        have hi : i < nd.len.val := by have := a.wires; omega
        refine ⟨fun _ => (w3 i hi).congr ?_, fun no => absurd ((a.rdy g.toFormed _).2 ⟨g.rdy_above c, nofun⟩) no⟩
        rw [show den R _ _ = _ from new i hi, Finset.sum_apply]; rfl
    · rename_i hs; rwa [if_neg hs] at was
  · rw [List.append_nil]
    exact opens_eq g.toFormed ⟨a.longer.terms, a.longer.inputs, a.longer.lists, a.longer.greatest, a.longer.stored, a.longer.count⟩
      a.opening old

variable [X : Ext]
/-- The outputs are ready at once, since the inputs are. -/
theorem outside_spec {L : Type} (I : program.outside.Linear L) (map : alloc.sync.Arc L) (g : Good R p) (h : Has R p ws n A)
    (rdy : Rdys p ws) {len : Usize} (hl : len.val = m) (act : Acts ⟨I.apply map.val, I.transpose map.val⟩ n m M)
    (room : Room p (m + 2)) :
    program.outside.Program.outside I p ws len map ⦃ y => Quiet R p y.2 (m + 2) ∧
      Has R y.2 y.1 m (fun i => ∑ j ∈ range n, M i j • A j) ∧ Rdys y.2 y.1 ∧ y.1.listed.val = 0 ∧ y.1.step.val = 1 ⦄ := by
  subst hl
  have big : p.wires.val + p.nodes.val.length + p.inputs.val.length + p.outside.val.length + len.val + 2 < 2 ^ 31 := by
    unfold Room size at room; omega
  have ef : (UScalar.cast .U32 p.inputs.len).val = p.inputs.val.length := by rw [cast32 (by simp; omega)]; simp
  have ec : (UScalar.cast .U32 0#usize).val = 0 := cast32 (by simp)
  have el := cast32 (x := len) (by omega)
  have ok : NodeOk p (mkNode p len .Lanes p.inputs.len 0#usize) :=
    ⟨by simp only [mkNode, ef, ec]; omega, fun j hj => by simp only [mkNode, ec] at hj; omega⟩
  unfold program.outside.Program.outside program.outside.supplied.Supplied.new
  rw [bind_tc_ok]
  refine spec_bind (waits_spec g.toFormed h.valid) fun w hw => ?_
  simp only [massert, hw.2 rdy, Bool.false_eq_true, not_false_eq_true, if_true, bind_tc_ok]
  refine spec_bind (node_spec g ok (by unfold Room at room ⊢; omega) nofun fun _ => ⟨fun _ j hj => ?_, ?_⟩) ?_
  · simp only [mkNode, ec] at hj; omega
  · rintro _ ⟨j, hj, -⟩; simp only [mkNode, ec] at hj; omega
  rintro ⟨out, q⟩ ⟨k, has, ⟨r1, r2, r3, r4⟩, rd, a⟩
  dsimp only at k has r1 r2 r3 r4 rd a ⊢
  generalize hn : mkNode p len .Lanes p.inputs.len 0#usize = nd at ok has a
  have nl : nd.len.val = len.val := hn ▸ el
  refine spec_bind (Pₘ := fun y => y.2.1 = q.holds_shares ∧ y.2.2 = out ∧ (p.holds_shares →
    Wrote q.shares.val y.1.val p.wires.val len.val fun i => ∑ j ∈ range n, M i j * A j R.σ)) ?_ ?_
  · split
    · rename_i hs
      have was := k.good.shares
      rw [Shares, if_pos hs] at was
      have l1 := was.1; have eo := (castSize out.at).trans r3
      refine spec_bind (shares_of_spec k.good (h.mono k.toLater) (rdy.mono h.valid k.toLater)) fun x hx => ?_
      simp only [secret_deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, Std.lift, bind_tc_ok]
      refine spec_bind (act.shares _ _ (by simpa using hx)) fun y hy => ?_
      refine spec_bind (alloc.vec.Vec.index_mut_RangeFrom_spec q.shares ⟨_⟩ (by scalar_tac)) ?_
      rintro ⟨c, back⟩ ⟨-, c2, c3⟩
      refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ c _ (by
        have := hy.1; dsimp only at c2; simp only [Slice.length, alloc.vec.Vec.length, deref_val] at *; omega)) fun c' e => ?_
      subst e
      refine spec.ret ⟨hs.symm, rfl, fun _ => ?_⟩
      dsimp only at c3 ⊢
      rw [c3, eo]
      exact Wrote.setSlice (by omega) (by simpa using hy)
    · rename_i hs
      exact spec.ret ⟨by simpa using hs, rfl, fun c => absurd (k.holds ▸ c) hs⟩
  rintro ⟨s, b, out'⟩ ⟨rfl, rfl, sh⟩
  have ln : q.nodes.val.length = p.nodes.val.length + 1 := by rw [a.nodes]; simp
  refine spec_bind (Usize.sub_spec (by simp; omega)) fun i hi => ?_
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [a.outside]; scalar_tac)) fun v hv => spec.ret ?_
  obtain ⟨k1, k2⟩ := served_quiet (o := ⟨i, ws, ⟨I.apply map.val, I.transpose map.val⟩⟩) (s := s) a g (nl ▸ k) ok
    ⟨hn ▸ rfl, hn ▸ ec⟩ hv (by have := hi.1; simp at this; dsimp only; omega) h (nl ▸ act) (nl ▸ room) (nl ▸ sh)
  rw [nl] at k1 k2
  have at' (j) : wireAt q out' j = p.wires.val + j := by simp [wireAt, r1, r2, r3]
  exact ⟨k1, ⟨⟨has.valid.below, has.valid.run, has.valid.listed, has.valid.one⟩, has.len, fun j hj => (congrArg _ (at' j)).trans (k2 j hj)⟩,
    rd rfl, r1, r2⟩
end Refine.MoulinUnaided.Prog
