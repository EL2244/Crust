import Refine.GlazeLasting.Statement.Sponges
import Refine.GlazeJoined.Proof.Cap.Permute
/-! # The permutation on states side by side -/
noncomputable section
namespace Refine.GlazeLasting.Sponges
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Fips204 Fips204.Keccak Mldsa Mldsa.Round
open GlazeJoined.Tree (W get_W put_W five_get idx0 idx1 idx2 idx3 idx4 from_part d_part)

variable {L N : Usize}
/-- Word w of state l. -/
def V (a : Array (Array U64 L) N) (w l : ℕ) : Lane := W a.val[w]! l
theorem lane_at (a : Array (Array U64 L) 25#usize) (l w : ℕ) (h : w < 25) : lane (stateAt a l) w = V a w l := by simp [lane, stateAt, h, V, W]
theorem get_V {β : Type} (a : Array (Array U64 L) N) (w l : Usize) (hw : w.val < N.val) (hl : l.val < L.val) (k : U64 → Result β) (post : β → Prop)
    (hk : ∀ v : U64, v.bv = V a w.val l.val → k v ⦃ post ⦄) :
    (do let x ← Array.index_usize a w
        let y ← Array.index_usize x l
        k y) ⦃ post ⦄ := by
  step as ⟨x, hx⟩
  step with get_W x l hl as ⟨y, hy⟩
  exact hk _ (by rw [hy, V, hx, getElem!_pos _ _ (by simpa using hw)])
theorem V_set (a : Array (Array U64 L) N) (w l : Usize) (hw : w.val < N.val) (hl : l.val < L.val) (v : U64) (m j : ℕ) :
    V (a.set w (a.val[w.val]!.set l v)) m j = if m = w.val ∧ j = l.val then v.bv else V a m j := by
  unfold V
  rw [Array.set_val_eq]
  by_cases h : m = w.val
  · subst h
    rw [getElem!_pos (List.set _ _ _) _ (by simpa using hw), List.getElem_set_self, GlazeJoined.Tree.W_set _ _ _ hl]
    simp
  · rw [if_neg (by tauto)]; simp [List.getElem!_eq_getElem?_getD, Ne.symm h]
theorem mut_V (a : Array (Array U64 L) N) (w : Usize) (hw : w.val < N.val) :
    Array.index_mut_usize a w ⦃ x back => x = a.val[w.val]! ∧ ∀ y, back y = a.set w y ⦄ := by
  step as ⟨x, back, hx, hb⟩
  exact ⟨by rw [hx, getElem!_pos _ _ (by simpa using hw)], fun y => by rw [hb]⟩
/-- A write of one word. -/
theorem put_V {β : Type} (a : Array (Array U64 L) N) (w l : Usize) (hw : w.val < N.val) (hl : l.val < L.val) (v : U64)
    (k : (Array U64 L → Array (Array U64 L) N) → Array U64 L → Result β) (post : β → Prop)
    (hk : ∀ back y, (∀ m j, V (back y) m j = if m = w.val ∧ j = l.val then v.bv else V a m j) → k back y ⦃ post ⦄) :
    (do let (x, back) ← Array.index_mut_usize a w
        let y ← Array.update x l v
        k back y) ⦃ post ⦄ := by
  step with mut_V a w hw as ⟨x, back, hx, hb⟩
  step as ⟨y, hy⟩
  exact hk _ _ fun m j => by rw [hb, hy, hx, V_set a w l hw hl]
theorem turn_get (i : Usize) (h : i.val < 25) : Array.index_usize lanes.TURNS i ⦃ x => x.val = offset (i.val % 5) (i.val / 5) % 64 ⦄ := by
  rw [show lanes.TURNS = glaze_joined.tree.TURNS by unfold lanes.TURNS glaze_joined.tree.TURNS; rfl]
  exact GlazeJoined.Tree.turn_get i h
theorem constants_spec : lanes.CONSTANTS ⦃ r => ∀ i < 24, W r i = constant i ⦄ := by
  rw [show lanes.CONSTANTS = glaze_joined.tree.CONSTANTS by unfold lanes.CONSTANTS glaze_joined.tree.CONSTANTS; rfl]
  exact GlazeJoined.Tree.constants_spec

abbrev States (L : Usize) := Array (Array U64 L) 25#usize
theorem b_part {β : Type} (a : States L) (d : Std.Array U64 5#usize) (l f : Usize) (x y : ℕ) (hl : l.val < L.val) (hx : x < 5) (hy : y < 5)
    (hf : f.val = (x + 3 * y) % 5 + 5 * x) (hd : ∀ k < 5, W d k = dcol (stateAt a l.val) k) (k : U64 → Result β) (post : β → Prop)
    (hk : ∀ v : U64, v.bv = lane (pi (rho (theta (stateAt a l.val)))) (x + 5 * y) → k v ⦃ post ⦄) :
    (do let a1 ← Array.index_usize a f
        let i28 ← Array.index_usize a1 l
        let i30 ← f % 5#usize
        let i31 ← Array.index_usize d i30
        let i32 ← lift (i28 ^^^ i31)
        let i34 ← Array.index_usize lanes.TURNS f
        let i35 ← lift (core.num.U64.rotate_left i32 i34)
        k i35) ⦃ post ⦄ := by
  refine get_V a f l (by simp; omega) hl _ _ fun u hu => ?_
  step as ⟨m, hm⟩
  step with get_W d m (by simp; omega) as ⟨v, hv⟩
  step as ⟨z, _, hz⟩
  step with turn_get f (by omega) as ⟨t, ht⟩
  simp only [lift, bind_tc_ok]
  refine hk _ ?_
  replace hz : U64.bv z = U64.bv u ^^^ U64.bv v := hz
  show (U64.bv z).rotateLeft t.val = _
  rw [prt_at _ _ _ _ hx hy rfl, ht, rotateLeft_mod, hz, lane_at _ _ _ (by omega), ← hd _ (by omega), ← hf, hu, hv, hm,
    show f.val % 5 = (x + 3 * y) % 5 by omega, show f.val / 5 = x by omega]
theorem chi_part {β : Type} (B : State) (b0 b1 b2 b3 b4 bx : U64) (c l y : Usize) (next : States L) (hc : c.val < 5) (hy : y.val < 5)
    (hl : l.val < L.val) (hb : ∀ x < 5, ([b0, b1, b2, b3, b4][x]!).bv = lane B (x + 5 * y.val)) (hx : bx = [b0, b1, b2, b3, b4][c.val]!)
    (k : (Array U64 L → States L) → Array U64 L → Result β) (post : β → Prop)
    (hk : ∀ back z, (∀ m j, V (back z) m j = if m = c.val + 5 * y.val ∧ j = l.val then lane (chi B) (c.val + 5 * y.val) else V next m j) →
      k back z ⦃ post ⦄) :
    (do let i81 ← c + 1#usize
        let i82 ← i81 % 5#usize
        let i83 ← Array.index_usize (Array.make 5#usize [b0, b1, b2, b3, b4]) i82
        let i84 ← lift (~~~ i83)
        let i85 ← c + 2#usize
        let i86 ← i85 % 5#usize
        let i87 ← Array.index_usize (Array.make 5#usize [b0, b1, b2, b3, b4]) i86
        let i88 ← lift (i84 &&& i87)
        let i89 ← 5#usize * y
        let i90 ← c + i89
        let (a6, back) ← Array.index_mut_usize next i90
        let i93 ← lift (bx ^^^ i88)
        let a7 ← Array.update a6 l i93
        k back a7) ⦃ post ⦄ := by
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step with five_get b0 b1 b2 b3 b4 i2 ((c.val + 1) % 5) (by omega) (by omega) as ⟨u, hu⟩
  simp only [lift, bind_tc_ok]
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step with five_get b0 b1 b2 b3 b4 i6 ((c.val + 2) % 5) (by omega) (by omega) as ⟨v, hv⟩
  step as ⟨i9, h9⟩
  step as ⟨i10, h10⟩
  refine put_V next i10 l (by simp; omega) hl _ _ _ fun r z hr => hk r z fun m j => ?_
  rw [hr, show i10.val = c.val + 5 * y.val by omega, chi_at _ _ _ hc hy, ← hb _ hc, ← hb _ (by omega), ← hb _ (by omega), ← hx, ← hu, ← hv]
  rfl

set_option maxRecDepth 20000 in
theorem row_spec (a next : States L) (d : Std.Array U64 5#usize) (l y : Usize) (hl : l.val < L.val) (hy : y.val < 5)
    (hd : ∀ k < 5, W d k = dcol (stateAt a l.val) k) : lanes.row a d next l y ⦃ r => ∀ m j, V r m j =
      if j = l.val ∧ m / 5 = y.val then lane (chi (pi (rho (theta (stateAt a l.val))))) m else V next m j ⦄ := by
  unfold lanes.row
  refine from_part 0#usize y (by simp) hy _ _ fun f0 e0 => ?_
  refine from_part 1#usize y (by simp) hy _ _ fun f1 e1 => ?_
  refine from_part 2#usize y (by simp) hy _ _ fun f2 e2 => ?_
  refine from_part 3#usize y (by simp) hy _ _ fun f3 e3 => ?_
  refine from_part 4#usize y (by simp) hy _ _ fun f4 e4 => ?_
  simp only [idx0, idx1, idx2, idx3, idx4, bind_tc_ok]
  refine b_part a d l f0 0 y.val hl (by omega) hy e0 hd _ _ fun b0 h0 => ?_
  refine b_part a d l f1 1 y.val hl (by omega) hy e1 hd _ _ fun b1 h1 => ?_
  refine b_part a d l f2 2 y.val hl (by omega) hy e2 hd _ _ fun b2 h2 => ?_
  refine b_part a d l f3 3 y.val hl (by omega) hy e3 hd _ _ fun b3 h3 => ?_
  refine b_part a d l f4 4 y.val hl (by omega) hy e4 hd _ _ fun b4 h4 => ?_
  generalize pi (rho (theta (stateAt a l.val))) = B at *
  have hb : ∀ x < 5, ([b0, b1, b2, b3, b4][x]!).bv = lane B (x + 5 * y.val) := by
    intro x hx; interval_cases x <;> assumption
  refine chi_part B b0 b1 b2 b3 b4 b0 0#usize l y _ (by simp) hy hl hb rfl _ _ fun k0 n0 s0 => ?_
  refine chi_part B b0 b1 b2 b3 b4 b1 1#usize l y _ (by simp) hy hl hb rfl _ _ fun k1 n1 s1 => ?_
  refine chi_part B b0 b1 b2 b3 b4 b2 2#usize l y _ (by simp) hy hl hb rfl _ _ fun k2 n2 s2 => ?_
  refine chi_part B b0 b1 b2 b3 b4 b3 3#usize l y _ (by simp) hy hl hb rfl _ _ fun k3 n3 s3 => ?_
  refine chi_part B b0 b1 b2 b3 b4 b4 4#usize l y _ (by simp) hy hl hb rfl _ _ fun k4 n4 s4 => (spec_ok _).2 fun m j => ?_
  simp only [UScalar.ofNatCore_val_eq] at s0 s1 s2 s3 s4
  rw [s4, s3, s2, s1, s0]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem parity_part {β : Type} (a : States L) (c l : Usize) (hc : c.val < 5) (hl : l.val < L.val) (k : U64 → Result β) (post : β → Prop)
    (hk : ∀ v : U64, v.bv = parity (stateAt a l.val) c.val → k v ⦃ post ⦄) :
    (do let a1 ← Array.index_usize a c
        let i ← Array.index_usize a1 l
        let i1 ← c + 5#usize
        let a2 ← Array.index_usize a i1
        let i2 ← Array.index_usize a2 l
        let i3 ← lift (i ^^^ i2)
        let i4 ← c + 10#usize
        let a3 ← Array.index_usize a i4
        let i5 ← Array.index_usize a3 l
        let i6 ← lift (i3 ^^^ i5)
        let i7 ← c + 15#usize
        let a4 ← Array.index_usize a i7
        let i8 ← Array.index_usize a4 l
        let i9 ← lift (i6 ^^^ i8)
        let i10 ← c + 20#usize
        let a5 ← Array.index_usize a i10
        let i11 ← Array.index_usize a5 l
        let i12 ← lift (i9 ^^^ i11)
        k i12) ⦃ post ⦄ := by
  simp only [lift, bind_tc_ok]
  refine get_V a c l (by simp; omega) hl _ _ fun u0 e0 => ?_
  step as ⟨i1, h1⟩
  refine get_V a i1 l (by simp; omega) hl _ _ fun u1 e1 => ?_
  step as ⟨i2, h2⟩
  refine get_V a i2 l (by simp; omega) hl _ _ fun u2 e2 => ?_
  step as ⟨i3, h3⟩
  refine get_V a i3 l (by simp; omega) hl _ _ fun u3 e3 => ?_
  step as ⟨i4, h4⟩
  refine get_V a i4 l (by simp; omega) hl _ _ fun u4 e4 => hk _ ?_
  show u0.bv ^^^ u1.bv ^^^ u2.bv ^^^ u3.bv ^^^ u4.bv = _
  rw [parity_lt _ _ hc, lane_at _ _ _ (by omega), lane_at _ _ _ (by omega), lane_at _ _ _ (by omega), lane_at _ _ _ (by omega),
    lane_at _ _ _ (by omega), e0, e1, e2, e3, e4, h1, h2, h3, h4]

set_option maxRecDepth 20000 in
theorem round_spec (a next : States L) (c : U64) :
    lanes.round a next c ⦃ r => ∀ l < L.val, stateAt r l = Keccak.round (stateAt a l) c.bv ⦄ := by
  unfold lanes.round lanes.round_loop
  refine index_loop _ (fun k s => ∀ m < 25, ∀ j < k, V s m j = lane (Keccak.round (stateAt a j) c.bv) m) _ _ _ _ (by simp)
    (fun m _ j h => by simp at h) ?_ ?_
  · intro l it it' s hl e hs
    simp only [lanes.round_loop.body, e, bind_tc_ok]
    refine parity_part a 0#usize l (by simp) hl _ _ fun c0 e0 => ?_
    refine parity_part a 1#usize l (by simp) hl _ _ fun c1 e1 => ?_
    refine parity_part a 2#usize l (by simp) hl _ _ fun c2 e2 => ?_
    refine parity_part a 3#usize l (by simp) hl _ _ fun c3 e3 => ?_
    refine parity_part a 4#usize l (by simp) hl _ _ fun c4 e4 => ?_
    have hb : ∀ x < 5, ([c0, c1, c2, c3, c4][x]!).bv = parity (stateAt a l.val) x := by
      intro x hx; interval_cases x <;> assumption
    refine d_part _ c0 c1 c2 c3 c4 0#usize (by simp) hb _ _ fun d0 f0 => ?_
    refine d_part _ c0 c1 c2 c3 c4 1#usize (by simp) hb _ _ fun d1 f1 => ?_
    refine d_part _ c0 c1 c2 c3 c4 2#usize (by simp) hb _ _ fun d2 f2 => ?_
    refine d_part _ c0 c1 c2 c3 c4 3#usize (by simp) hb _ _ fun d3 f3 => ?_
    refine d_part _ c0 c1 c2 c3 c4 4#usize (by simp) hb _ _ fun d4 f4 => ?_
    have hd : ∀ k < 5, W (Array.make 5#usize [d0, d1, d2, d3, d4]) k = dcol (stateAt a l.val) k := by
      intro x hx; interval_cases x <;> assumption
    refine spec_bind (row_spec a s _ l 0#usize hl (by simp) hd) fun n0 s0 => ?_
    refine spec_bind (row_spec a n0 _ l 1#usize hl (by simp) hd) fun n1 s1 => ?_
    refine spec_bind (row_spec a n1 _ l 2#usize hl (by simp) hd) fun n2 s2 => ?_
    refine spec_bind (row_spec a n2 _ l 3#usize hl (by simp) hd) fun n3 s3 => ?_
    refine spec_bind (row_spec a n3 _ l 4#usize hl (by simp) hd) fun n4 s4 => ?_
    simp only [UScalar.ofNatCore_val_eq] at s0 s1 s2 s3 s4
    have key : Keccak.round (stateAt a l.val) c.bv = iota c.bv (chi (pi (rho (theta (stateAt a l.val))))) := rfl
    generalize chi (pi (rho (theta (stateAt a l.val)))) = Z at *
    have all : ∀ m < 25, ∀ j, V n4 m j = if j = l.val then lane Z m else V s m j := by
      intro m hm j
      rw [s4, s3, s2, s1, s0]
      split_ifs <;> first | rfl | omega
    refine get_V n4 0#usize l (by simp) hl _ _ fun u hu => ?_
    simp only [lift, bind_tc_ok]
    refine put_V n4 0#usize l (by simp) hl _ _ _ fun bk r hr => (spec_ok _).2 ⟨_, rfl, fun m hm j h => ?_⟩
    rw [hr, all m hm]
    by_cases h1 : j = l.val
    · rw [h1, if_pos rfl, key, iota]
      split_ifs with h2
      · show u.bv ^^^ c.bv = _
        rw [hu, all _ (by simp), if_pos rfl, h2.1]
        simp [lane]
      · have : 0 ≠ m := fun e => h2 ⟨e.symm, rfl⟩
        simp [lane, this]
    · rw [if_neg (by tauto), if_neg h1]; exact hs m hm j (by omega)
  · intro it it' s e hs
    simp only [lanes.round_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨s, rfl, fun l hl => Round.lane_ext fun w hw => ?_⟩
    rw [lane_at _ _ _ hw, hs _ hw _ hl]

/-- Rounds in pairs, from pair a to pair 12. -/
theorem pairs_loop (body : Span × lanes.Sponges L → Result (ControlFlow (Span × lanes.Sponges L) (lanes.Sponges L)))
    (hb : body = fun (i, s) => lanes.Sponges.next_loop.body i s) (a : Usize) (ha : a.val ≤ 12) (s : lanes.Sponges L) :
    loop body (⟨a, 12#usize⟩, s) ⦃ r => ∀ l < L.val, stateAt r.state l = rounds (2 * a.val) (24 - 2 * a.val) (stateAt s.state l) ⦄ := by
  subst hb
  refine span_loop stepsSize _ (fun k (q : lanes.Sponges L) => ∀ l < L.val, stateAt q.state l = rounds (2 * a.val) (2 * k - 2 * a.val) (stateAt s.state l))
    _ _ _ _ (fun _ _ => by rw [Nat.sub_self]; rfl) ?_ ?_
  · rintro i it it' q h0 hi e h
    simp only [lanes.Sponges.next_loop.body, e, bind_tc_ok]
    have hi' : i.val < 12 := by simpa using hi
    refine spec_bind constants_spec fun C hC => ?_
    step as ⟨i1, hi1⟩
    step with get_W C i1 (by simp; omega) as ⟨c, hc⟩
    refine spec_bind (round_spec q.state q.between c) fun e2 he2 => ?_
    refine spec_bind constants_spec fun C' hC' => ?_
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step with get_W C' i4 (by simp; omega) as ⟨c', hc'⟩
    refine spec_bind (round_spec e2 q.state c') fun a2 ha2 => ?_
    refine (spec_ok _).2 (.inl ⟨_, rfl, fun l hl => ?_⟩)
    rw [show 2 * (i.val + 1) - 2 * a.val = 2 * i.val - 2 * a.val + 1 + 1 by omega, rounds_succ, rounds_succ, ← h l hl, ha2 l hl, he2 l hl, hc, hc',
      hC _ (by omega), hC' _ (by omega), hi1, hi4, hi3, show 2 * a.val + (2 * i.val - 2 * a.val) = 2 * i.val by omega,
      show 2 * a.val + (2 * i.val - 2 * a.val + 1) = 2 * i.val + 1 by omega]
  · rintro it it' q e h
    simp only [lanes.Sponges.next_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [show max a.val (12#usize).val = 12 by simp; omega] at h
theorem next_run (s : lanes.Sponges L) : s.next ⦃ r => ∀ l < L.val, stateAt r.state l = keccakP 12 (stateAt s.state l) ⦄ :=
  spec_mono (pairs_loop _ rfl 6#usize (by simp) s) fun _ h l hl => (h l hl).trans (Fips204.Keccak.keccakP_form (n := 12) (by omega) _).symm
theorem whole_spec (s : lanes.Sponges L) : s.whole ⦃ r => ∀ l < L.val, stateAt r.state l = keccakP 24 (stateAt s.state l) ⦄ :=
  spec_mono (pairs_loop _ rfl 0#usize (by simp) s) fun _ h l hl => (h l hl).trans (Fips204.Keccak.keccakP_form le_rfl _).symm

end Refine.GlazeLasting.Sponges
