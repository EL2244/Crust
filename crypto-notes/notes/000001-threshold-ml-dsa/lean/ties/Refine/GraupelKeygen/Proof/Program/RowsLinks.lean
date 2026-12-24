import Refine.GraupelKeygen.Proof.Program.RowsTies
/-! # mac::link_keys on the two sets -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout
variable [graupel_keygen.Ext] {R : Prog.Run} {p : program.Program} {ls : List Line} {h c : ℕ} {S : mac.Placed}
namespace Rows
abbrev Triple := Array U32 3#usize
/-- The table names the places 1 to o - 1 of the long row, and no other place. -/
def Tab (t : List Triple) (o : ℕ) : Prop := t.length = 98304 ∧ ∀ v < 98304,
  if 0 < v ∧ v < o then t[v]!.val[0]!.val = 0 ∧ t[v]!.val[1]!.val = 0 ∧ t[v]!.val[2]!.val = v else t[v]!.val[0]!.val = U32.max
theorem enter_long (a : Sited S 1 256974 0) {j : Usize} (hj : j.val = 0) {t : Slice Triple} (ht : Tab t.val 1) :
    S.enter_later j t ⦃ y => Tab y.val 85658 ⦄ := by
  have rows := a.rows
  unfold mac.Placed.enter_later mac.Placed.enter_later_loop0
  refine index_loop _ (fun r (y : Slice Triple) => Tab y.val (if r = 0 then 1 else 85658)) _ _ _ _ (by simp) ht ?_ ?_
  · intro r it it' t1 hr e b
    have r0 : r.val = 0 := by omega
    rw [if_pos r0] at b
    simp only [mac.Placed.enter_later_loop0.body, e, bind_tc_ok]
    refine spec_bind (nats_index a.starts (by omega)) fun i hi => ?_
    rw [r0] at hi
    refine spec_bind (U32.add_spec (by scalar_tac)) fun i1 h1 => ?_
    refine spec_bind (Pl.add_is (n := 1) (by simp [r0]) (by omega)) fun i2 h2 => ?_
    refine spec_bind (nats_index a.starts (by omega)) fun i3 h3 => ?_
    have h1 : i1.val = 1 := by rw [h1, hi]; rfl
    have h3 : i3.val = 85658 := by rw [h3, h2]
    unfold mac.Placed.enter_later_loop0_loop0
    refine spec_bind (span_loop steps32 _ (fun o (y : Slice Triple) => Tab y.val o) (fun y => Tab y.val 85658) _ _ _ (h1 ▸ b) ?_ ?_)
      fun y hy => spec.ret ⟨y, rfl, by simpa using hy⟩
    · intro o jt jt' t2 lo hi' e' b2
      simp only [mac.Placed.enter_later_loop0_loop0.body, e', bind_tc_ok, Std.lift]
      refine spec_bind (nats_index a.places (by rw [castSize]; omega)) fun x hx => ?_
      have xv : (UScalar.cast .Usize x).val = o.val := by rw [castSize, hx, castSize]; simp
      refine spec_bind (slice_set _ (by rw [xv, b2.1]; omega) _) fun t3 h4 => spec.ret (.inl ⟨t3, rfl, ?_⟩)
      have c0 := cast32 (x := j) (by omega); have c1 := cast32 (x := r) (by omega)
      refine ⟨by rw [h4, List.length_set, b2.1], fun v hv => ?_⟩
      have old := b2.2 v hv
      rw [h4, xv, Pl.bang_set (by rw [b2.1]; omega)]
      by_cases q : v = o.val
      · rw [if_pos q, if_pos (by omega)]
        exact ⟨c0.trans hj, c1.trans r0, q.symm⟩
      · rw [if_neg q]
        by_cases z : 0 < v ∧ v < o.val
        · rw [if_pos z] at old; rwa [if_pos (by omega)]
        · rw [if_neg z] at old; rwa [if_neg (by omega)]
    · intro jt jt' t2 e' b2
      simp only [mac.Placed.enter_later_loop0_loop0.body, e', bind_tc_ok]
      exact spec.ret ⟨_, rfl, by rwa [h1, h3] at b2⟩
  · intro it it' t1 e b
    simp only [mac.Placed.enter_later_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, by simpa [rows] using b⟩
theorem enter_small (a : Sited S 16 3 85658) {j : Usize} {t : Slice Triple} : S.enter_later j t ⦃ y => y = t ⦄ := by
  have rows := a.rows
  unfold mac.Placed.enter_later mac.Placed.enter_later_loop0
  refine index_loop _ (fun _ (y : Slice Triple) => y = t) _ _ _ _ (by simp) rfl ?_ ?_
  · intro r it it' t1 hr e b
    simp only [mac.Placed.enter_later_loop0.body, e, bind_tc_ok]
    refine spec_bind (nats_index a.starts (by omega)) fun i hi => ?_
    have hi : i.val = r.val := by rw [hi]; show 3 / 3 * r.val = _; omega
    refine spec_bind (U32.add_spec (by show i.val + 1 ≤ _; rw [U32.max_eq]; omega)) fun i1 h1 => ?_
    refine spec_bind (Pl.add_is (n := r.val + 1) (by simp) (by omega)) fun i2 h2 => ?_
    refine spec_bind (nats_index a.starts (by omega)) fun i3 h3 => ?_
    have h1 : i1.val = r.val + 1 := by rw [h1, hi]; rfl
    have h3 : i3.val = r.val + 1 := by rw [h3, h2]; show 3 / 3 * (r.val + 1) = _; omega
    unfold mac.Placed.enter_later_loop0_loop0
    refine spec_bind (span_loop steps32 _ (fun _ (y : Slice Triple) => y = t) (fun y => y = t) _ _ _ b ?_ ?_)
      fun y hy => spec.ret ⟨y, rfl, hy⟩
    · intro o jt jt' t2 lo hi'; omega
    · intro jt jt' t2 e' b2
      simp only [mac.Placed.enter_later_loop0_loop0.body, e', bind_tc_ok]
      exact spec.ret ⟨_, rfl, b2⟩
  · intro it it' t1 e b
    simp only [mac.Placed.enter_later_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, b⟩
theorem cells (x : Triple) (j : Usize) (hj : j.val < 3) : x.index_usize j = ok x.val[j.val]! := by
  obtain ⟨y, e1, e2⟩ := spec_imp_exists (Array.index_usize_spec x j (by simpa using hj))
  rw [e1, e2, getElem!_pos x.val _ (by simpa using hj)]
theorem later_spec {t : alloc.vec.Vec Triple} (tab : Tab t.val 85658) :
    mac.link_keys_loop1 ⟨0#usize, t.len⟩ t (alloc.vec.Vec.new Usize) ⦃ l => nats l.val = (List.range 85657).map (· + 1) ⦄ := by
  have none : mac.NONE.val = U32.max := by unfold mac.NONE; simp [U32.rMax, U32.max_eq]
  have len := tab.1
  unfold mac.link_keys_loop1
  refine index_loop _ (fun v (l : alloc.vec.Vec Usize) => nats l.val = (List.range (min v 85658 - 1)).map (· + 1)) _ _ _ _ (by simp)
    rfl ?_ ?_
  · intro v it it' l hv e b
    have hv : v.val < t.val.length := by simpa using hv
    have short := Prog.nats_len b
    have cell := tab.2 v (by omega)
    simp only [mac.link_keys_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [Prog.vec_at t hv, bind_tc_ok, cells _ 0#usize (by decide), bind_tc_ok]
    by_cases z : 0 < v.val ∧ v.val < 85658
    · rw [if_pos z] at cell
      rw [if_pos (by
        simp only [bne_iff_ne, ne_eq]; intro q
        have := congrArg UScalar.val q
        rw [none, U32.max_eq] at this; have := cell.1; simp_all)]
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun l' hl => spec.ret ⟨_, rfl, ?_⟩
      rw [Nat.min_eq_left z.2.le] at b
      rw [Nat.min_eq_left z.2, show v.val + 1 - 1 = v.val - 1 + 1 from (Nat.sub_add_cancel z.1).symm]
      exact nats_snoc b hl (Nat.sub_add_cancel z.1).symm
    · rw [if_neg z] at cell
      rw [if_neg (by rw [show t.val[v.val]!.val[(0#usize).val]! = mac.NONE from UScalar.eq_of_val_eq (cell.trans none.symm)]; simp)]
      have q : min (v.val + 1) 85658 - 1 = min v.val 85658 - 1 := by rcases not_and_or.1 z with z | z <;> omega
      exact spec.ret ⟨_, rfl, q ▸ b⟩
  · intro it it' l e b
    simp only [mac.link_keys_loop1.body, e, bind_tc_ok]
    have q : min t.len.val 85658 - 1 = 85657 := by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, len]; omega
    exact spec.ret ⟨_, rfl, by rwa [q] at b⟩
variable {A B : mac.Placed} {t : alloc.vec.Vec Triple} {L : alloc.vec.Vec Usize} (tab : Tab t.val 85658)
  (hL : nats L.val = (List.range 85657).map (· + 1))
include tab hL
theorem keys_spec {ss : Slice mac.Placed} (e0 : ss.val = [A, B]) (a : Sited A 1 256974 0) {n : Usize} (hn : n.val = 256971) :
    mac.link_keys_loop2 ⟨0#usize, n⟩ ss t L (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) ⦃ z =>
      nats z.1.val = (List.range 256971).map (fun i => stack 0 (i % 3)) ∧
      nats z.2.val = (List.range 256971).map fun i => stack (i / 3 + 1) (i % 3) ⦄ := by
  have keys := keys_val; have len := tab.1
  have first {i : Usize} (hi : i.val = 0) : Slice.index_usize ss i = ok A := by
    rw [Prog.slice_at ss (by rw [e0, hi]; simp), e0, hi]; rfl
  unfold mac.link_keys_loop2
  refine index_loop _ (fun i (z : alloc.vec.Vec U32 × alloc.vec.Vec U32) =>
      nats z.1.val = (List.range i).map (fun i => stack 0 (i % 3)) ∧
      nats z.2.val = (List.range i).map fun i => stack (i / 3 + 1) (i % 3)) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨u0, u1⟩ hi e ⟨b0, b1⟩
    have l0 := Prog.nats_len b0; have l1 := Prog.nats_len b1
    dsimp only at l0 l1
    simp only [mac.link_keys_loop2.body, e, bind_tc_ok]
    refine spec_bind (Pl.div_is keys (by omega)) fun j hj => spec_bind (nats_index hL (by omega)) fun v hv => ?_
    refine spec_bind (Pl.rem_is keys (by omega)) fun l hl => ?_
    have cell := tab.2 v (by omega)
    rw [if_pos (by omega)] at cell
    simp only [Prog.vec_at t (i := v) (by omega), cells _ 0#usize (by decide), cells _ 1#usize (by decide), Std.lift, bind_tc_ok,
      first (i := 0#usize) rfl]
    rw [first (by rw [castSize]; exact cell.1), bind_tc_ok]
    have r0 : (UScalar.cast .Usize t.val[v.val]!.val[(1#usize).val]!).val = 0 := by rw [castSize]; exact cell.2.1
    refine spec_bind (key_spec fit_long a (by omega) (by omega)) fun x hx => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v0 e0 => ?_
    refine spec_bind (stack_key a.stacked (by omega) (by omega)) fun y hy => ?_
    have := stack_lt (v := v.val) (j := l.val) (by omega) (by omega)
    refine spec_bind (slot_spec (by omega)) fun y' hy' => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v1 e1 =>
      spec.ret ⟨(v0, v1), rfl, nats_snoc b0 e0 ?_, nats_snoc b1 e1 ?_⟩
    · rw [hx, r0, hl]
    · rw [hy', hy, hv, hj, hl]
  · rintro it it' ⟨u0, u1⟩ e b
    simp only [mac.link_keys_loop2.body, e, bind_tc_ok]
    rw [hn] at b
    exact spec.ret ⟨_, rfl, b⟩
theorem set_links_spec {ss : Slice mac.Placed} (e0 : ss.val = [A, B]) (a : Sited A 1 256974 0) {o : Usize} (ho : o.val + 256971 < 2 ^ 31) :
    mac.set_links ss t.deref L.deref o ⦃ z => ∃ A', z.val = [A', B] ∧ Sited A' 1 256974 0 ∧ A'.carried = A.carried ∧
      ∀ u, 0 < u → u < 85658 → A'.links.val[u]!.val = o.val + 3 * (u - 1) ⦄ := by
  have keys := keys_val; have len := tab.1; have count := Prog.nats_len hL
  unfold mac.set_links mac.set_links_loop
  refine index_loop _ (fun i (z : Slice mac.Placed) => ∃ A', z.val = [A', B] ∧ Sited A' 1 256974 0 ∧ A'.carried = A.carried ∧
      ∀ u, 0 < u → u < i + 1 → A'.links.val[u]!.val = o.val + 3 * (u - 1)) _ _ _ _ (by simp)
    ⟨A, e0, a, rfl, fun u h1 h2 => by simp at h2; omega⟩ ?_ ?_
  · rintro i it it' z hi e ⟨A', ez, b1, b2, b3⟩
    have hi : i.val < L.val.length := by simpa using hi
    have lv : L.val[i.val]!.val = i.val + 1 := nats_get hL (by omega)
    have cell := tab.2 L.val[i.val]!.val (by omega)
    rw [if_pos (by omega)] at cell
    simp only [mac.set_links_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    simp only [bind_tc_ok, Prog.slice_at L.deref (i := i) (by simpa using hi), deref_val,
      Prog.slice_at t.deref (i := L.val[i.val]!) (by rw [deref_val]; omega), cells _ 0#usize (by decide), cells _ 2#usize (by decide), Std.lift]
    have s0 : (UScalar.cast .Usize t.val[L.val[i.val]!.val]!.val[(0#usize).val]!).val = 0 := by rw [castSize]; exact cell.1
    have s2 : (UScalar.cast .Usize t.val[L.val[i.val]!.val]!.val[(2#usize).val]!).val = i.val + 1 := by
      rw [castSize]; exact cell.2.2.trans lv
    refine spec_bind (Slice.index_mut_usize_spec z _ (by rw [s0]; simp [ez])) ?_
    rintro ⟨x, back⟩ ⟨hx, hb⟩
    have hx : x = A' := by
      have lt : (UScalar.cast .Usize t.val[L.val[i.val]!.val]!.val[(0#usize).val]!).val < z.val.length := by rw [s0, ez]; simp
      rw [show x = _ from hx, ← getElem!_pos z.val _ lt, s0, ez]; rfl
    subst hx
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (Pl.mul_is (n := 3 * i.val) (by rw [keys]) (by omega)) fun i5 h5 => ?_
    refine spec_bind (Pl.add_is (n := o.val + 3 * i.val) (by rw [h5]) (by omega)) fun i6 h6 => ?_
    have lt : i.val + 1 < x.links.val.length := by rw [b1.links]; omega
    unfold mac.Placed.set_link
    simp only [bind_assoc]
    refine spec_bind (vec_cell _ (by rw [s2]; exact lt)) ?_
    rintro ⟨y, back'⟩ ⟨-, hb'⟩
    simp only [Std.uncurry_apply_pair, Std.lift, bind_tc_ok]
    dsimp only at hb hb'
    refine spec.ret ⟨_, rfl, { x with links := back' (UScalar.cast .U32 i6) }, ?_,
      ⟨b1.stacked, b1.rows, b1.masks, b1.starts, b1.places, by simp [hb', b1.links], b1.carried⟩, b2, fun u h1 h2 => ?_⟩
    · rw [hb, Slice.set_val_eq, s0, ez]; rfl
    · dsimp only
      rw [hb', s2, Pl.bang_set lt]
      split
      · rw [cast32 (by omega), h6]; omega
      · exact b3 u h1 (by omega)
  · intro it it' z e b
    simp only [mac.set_links_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, by simpa only [Slice.len_val, Slice.length, deref_val, count] using b⟩
end Rows
open Rows
theorem link_keys_spec (s : St R p ls h c) {ss : Slice mac.Placed} (a : SetsAre ss.val ls) (hp : ls ++ [.links] <+: order)
    (hc : c + 2 ^ 22 < 2 ^ 31) :
    mac.link_keys p ss ⦃ y => Go R p y.1 ls [.links] h c (2 ^ 22) ∧ SetsAre y.2.val (ls ++ [.links]) ⦄ := by
  obtain ⟨A, B, e0, hA, hB⟩ := a
  have keys := keys_val; have sv := Prog.slots_val
  have none : mac.NONE.val = U32.max := by unfold mac.NONE; simp [U32.rMax, U32.max_eq]
  have first : Slice.index_usize ss 0#usize = ok A := by rw [Prog.slice_at ss (by rw [e0]; simp), e0]; rfl
  unfold mac.link_keys mac.link_keys_loop0
  simp only [first, mac.Stacks.count, bind_tc_ok]
  have cnt : (alloc.vec.Vec.len A.stacks.first).val = 6 := by simpa using Prog.nats_len hA.stacked.first
  refine spec_bind (Pl.mul_is (n := 98304) (by rw [cnt, sv]) (by omega)) fun i1 h1 => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ i1 (by
    obtain ⟨y, e1, e2⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 (Array.repeat 3#usize mac.NONE) fun _ _ => rfl)
    exact e1.trans (e2 ▸ rfl))) fun t0 ⟨ht0, _⟩ => ?_
  refine spec_bind (index_loop _ (fun j (t : alloc.vec.Vec Triple) => Tab t.val (if j = 0 then 1 else 85658))
    (fun t : alloc.vec.Vec Triple => Tab t.val 85658) _ _ _ (by simp) ⟨by rw [← h1, ht0]; simp, fun v hv => ?_⟩ ?_ ?_) fun t tab => ?_
  · rw [if_neg (by simp; omega), ht0, getElem!_pos (List.replicate _ _) v (by simp; omega), List.getElem_replicate, ← none]; rfl
  · intro j it it' t hj e b
    have hj : j.val < ss.val.length := by simpa using hj
    simp only [mac.link_keys_loop0.body, e, bind_tc_ok, Prog.slice_at ss hj, Std.lift, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
    by_cases z : j.val = 0
    · rw [if_pos z] at b
      rw [show ss.val[j.val]! = A by rw [e0, z]; rfl]
      exact spec_bind (enter_long hA.toSited z b) fun t' b' => spec.ret ⟨_, rfl, by simpa using b'⟩
    · rw [if_neg z] at b
      rw [show ss.val[j.val]! = B by rw [e0, show j.val = 1 by rw [e0] at hj; simp at hj; omega]; rfl]
      exact spec_bind (enter_small hB.1) fun t' b' => spec.ret ⟨_, rfl, by
        have : Tab t'.val 85658 := by rw [b']; exact b
        simpa using this⟩
  · intro it it' t e b
    simp only [mac.link_keys_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, by simpa [e0] using b⟩
  refine spec_bind (later_spec tab) fun L hL => ?_
  refine spec_bind (Pl.mul_is (n := 256971) (by rw [keys]; simp [Prog.nats_len hL]) (by omega)) fun i5 h5 => ?_
  refine spec_bind (keys_spec tab hL e0 hA.toSited h5) ?_
  rintro ⟨u0, u1⟩ ⟨b0, b1⟩
  have low (v j) (hv : v < 98304) (hj : j < 6) : stack v j < Layout.one := by have := stack_lt hv hj; unfold Layout.one; omega
  have wire {q : program.Program} {d} (x : St R q ls h d) : Layout.one < q.wires.val :=
    x.one ▸ (x.good.toFormed.den_base (w := oneAt q) le_rfl).2.2
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (list_at s.good (n := 256971) (a := fun i => stack 0 (i % 3)) (by simpa using Prog.nats_len b0)
    (fun i hi => by simpa using nats_get b0 hi) (fun i _ => (low _ _ (by omega) (by omega)).trans (wire s)) (s.room (by omega))) ?_
  rintro ⟨w1, p1⟩ ⟨q1, n1⟩
  have g1 := s.quiet q1.quiet
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (list_at q1.good (n := 256971) (a := fun i => stack (i / 3 + 1) (i % 3)) (by simpa using Prog.nats_len b1)
    (fun i hi => by simpa using nats_get b1 hi) (fun i _ => (low _ _ (by omega) (by omega)).trans (wire g1.st0))
    (g1.st0.room (by omega))) ?_
  rintro ⟨w2, p2⟩ ⟨q2, n2⟩
  have g2 := first0 g1 (g1.st0.quiet q2.quiet)
  have m1 := g2.st0.base (n1.mono q2.later) fun i _ => (low _ _ (by omega) (by omega)).le
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (masked_line (l := .links) g2.st0 hp m1.1 m1.2 n2 (fun _ _ => rfl) (by show _ + (2 * 256971 + 4) < _; omega)) ?_
  rintro ⟨o, p3⟩ ⟨g3, e1, -⟩
  have small : Line.links.start + 256971 < 2 ^ 31 := line_small g3 hp
  dsimp only at e1
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (set_links_spec tab hL e0 hA.toSited (by omega)) fun z ⟨A', ez, c1, c2, c3⟩ => spec.ret
    ⟨(first0 g2 g3).weaken (by show _ + (2 * 256971 + 4) ≤ _; omega), A', B, ez, ⟨c1, fun k hk => ?_, fun _ => e1 ▸ c3⟩, hB⟩
  rw [c2, hA.tie k hk]
  rcases e : carrier k with _ | ⟨l, i⟩
  · rfl
  · obtain ⟨-, f, c, rfl, -⟩ := carrier_some e
    simp only [Option.elim, List.mem_append, List.mem_singleton, reduceCtorEq, or_false]
end Refine.GraupelKeygen.Program
