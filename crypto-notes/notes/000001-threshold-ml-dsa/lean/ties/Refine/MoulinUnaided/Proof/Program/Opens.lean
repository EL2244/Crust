import Refine.MoulinUnaided.Proof.Program.Start
import Refine.MoulinUnaided.Proof.Program.Weigh
/-! # src/program.rs: products under masks -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
variable [X : Ext] {R : Run} {p : program.Program} {ws u v r r' : program.Wires} {n : ℕ} {x : ℕ → Fp} {A B : ℕ → Val}
  {a b : ℕ → ℕ} {L : layout.Layout} {cts : ℕ} {pairs : List (ℕ × ℕ)} {shown : List ℕ}

/-! ## Products -/
/-- The product of the slots a i and b i lies at q i. -/
def Joined (cts : ℕ) (pairs : List (ℕ × ℕ)) (n : ℕ) (a b q : ℕ → ℕ) : Prop :=
  ∀ i < n, ∃ j, Joins pairs j (a i) (b i) ∧ q i = 16384 * (cts + j) + a i % 16384
variable {q : ℕ → ℕ}
theorem Joined.lt (hL : LayoutIs p.layout cts pairs shown) (hq : Joined cts pairs n a b q) (i) (hi : i < n) : q i < oneAt p := by
  obtain ⟨j, ⟨-, hj⟩, e⟩ := hq i hi
  have : j < pairs.length := hj.elim (fun h => (List.getElem?_eq_some_iff.1 h).1) fun h => (List.getElem?_eq_some_iff.1 h).1
  rw [oneAt, hL.cts_eq, show p.layout.pairs.val.length = pairs.length by rw [← hL.pairs_eq, List.length_map]]; omega
/-- Both factors of a product are slots of ciphertexts. -/
theorem Joined.base (hL : LayoutIs p.layout cts pairs shown) (hq : Joined cts pairs n a b q) (i) (hi : i < n) :
    a i ≤ oneAt p ∧ b i ≤ oneAt p := by
  obtain ⟨j, ⟨-, hj⟩, -⟩ := hq i hi
  rw [oneAt, hL.cts_eq]
  rcases hj with h | h <;> have := hL.inside _ (List.mem_of_getElem? h) <;> dsimp only at this <;> omega
theorem products_of_spec (g : Good R p) (hL : LayoutIs p.layout cts pairs shown) (hu : At p u n a) (hv : At p v n b)
    (hq : Joined cts pairs n a b q) (room : Room p (n + 1)) :
    p.products_of u v ⦃ y => Quiet R p y.2 (n + 1) ∧ At y.2 y.1 n q ∧ ∀ i < n, q i < oneAt p ⦄ := by
  have big := usize_big
  have sz : size p + (n + 1) < 2 ^ 31 := room
  have one := (g.den_base le_rfl).2.2; have := g.wires_lt
  unfold program.Program.products_of
  refine spec_bind (len_spec _) fun _ _ => ?_
  refine spec_bind (len_spec _) fun e he => ?_
  rw [hu.len] at he
  refine spec_bind (Pₘ := fun y => y.1 = p ∧ nats y.2.val = (List.range n).map q) ?_ ?_
  · unfold program.Program.products_of_loop
    refine index_loop _ (fun k (l : alloc.vec.Vec U32) => nats l.val = (List.range k).map q) _ _ _ _ (by simp)
      (by simp [nats, alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro i it it' l hi e hl
      have hi : i.val < n := by omega
      obtain ⟨j, hj, e1⟩ := hq i hi
      have := hq.lt hL i hi
      simp only [program.Program.products_of_loop.body, e, Std.lift, bind_tc_ok]
      refine spec_bind (at_spec g.toFormed hu.valid (hu.len ▸ hi)) fun w hw => ?_
      refine spec_bind (at_spec g.toFormed hv.valid (hv.len ▸ hi)) fun w1 hw1 => ?_
      have a1 := (castSize w).trans (hw.1.trans (hu.wire i hi))
      have a2 := (castSize w1).trans (hw1.1.trans (hv.wire i hi))
      refine spec_bind (product_spec hL (p := j) (by rwa [a1, a2])) fun c hc => ?_
      rw [a1, ← e1] at hc
      refine spec_bind (slot_spec (by omega)) fun w2 h2 => ?_
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [(nats_range hl).1]; omega)) fun l' hl' => spec.ret ⟨l', rfl, ?_⟩
      rw [hl', List.range_succ, List.map_append, ← hl, nats, nats, List.map_append]
      simp only [List.map_singleton, h2, hc]
    · intro it it' l e hl
      simp only [program.Program.products_of_loop.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, rfl, he ▸ hl⟩
  rintro ⟨_, z⟩ ⟨rfl, hz⟩
  obtain ⟨z1, z2⟩ := nats_range hz
  have dz : z.deref.val = z.val := by simp
  refine spec_mono (list_spec g (l := z.deref) (fun w hw => ?_) (by rw [dz, z1]; exact room)) ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (dz ▸ hw)
    rw [← getElem!_pos z.val i hi, z2 i (z1 ▸ hi)]; exact (hq.lt hL i (z1 ▸ hi)).trans one
  rintro ⟨y, p1⟩ ⟨s1, h1⟩
  rw [dz, z1] at s1 h1
  exact ⟨s1, h1.congr z2, hq.lt hL⟩
theorem oneAt_eq {p'} (e : Later R p p') : oneAt p' = oneAt p := by unfold oneAt; rw [e.layout]
/-- The values that an opening of n lanes puts at the count of p, step apart, lie below top. -/
theorem reach_of {o : program.Opened} {top k : ℕ} (small : top < 2 ^ 31) (hk : o.step.val ≤ k) (k2 : k ≤ 2)
    (h : o.first.val + k * n ≤ top + (k - 1)) (pos : 0 < k) (hf : o.first.val < 2 ^ 32) : Reach o top n := by
  refine ⟨hf, by omega, fun hn => ?_⟩
  have : o.step.val * (n - 1) ≤ k * (n - 1) := Nat.mul_le_mul_right _ hk
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.mul_succ] at h; simp only [Nat.add_sub_cancel] at this ⊢; omega
theorem Formed.count_lt (g : Formed R p) : p.count.val < 2 ^ 31 := by have := g.small.2.2; unfold size at this; omega
theorem square_call (g : Good R p) (hL : LayoutIs p.layout cts pairs shown) (h : Has R p v n A) (rdy : Rdys p v)
    (hm : Unused p r n a) (hq : Joined cts pairs n a a q) (room : Room p (4 * n + 9)) :
    p.square v r ⦃ y => Step R p y.2 (4 * n + 9) ((List.range n).map fun i => A i - cell (a i)) (upTo n a) ∧
      Has R y.2 y.1 n fun i => let d := R.vals (p.count.val + i)
        d ^ 2 • unit p + (2 * d) • cell (a i) + cell (q i) ⦄ := by
  have sz : size p + (4 * n + 9) < 2 ^ 31 := room
  unfold program.Program.square
  refine spec_bind (open_masked_spec g h rdy hm (by unfold Room; omega)) ?_
  rintro ⟨o, p1⟩ ⟨s1, o1, o2⟩
  have z1 := s1.size; dsimp only at s1 o1 o2 z1
  refine spec_bind (products_of_spec s1.good (s1.layout ▸ hL) (hm.wires.mono s1.toLater) (hm.wires.mono s1.toLater) hq
    (by unfold Room; omega)) ?_
  rintro ⟨rr, p2⟩ ⟨s2, h2, q2⟩
  have z2 := s2.size; dsimp only at s2 h2 z2
  have s := s1.trans s2
  have cnt : p2.count.val = p.count.val + n := by simpa using s.count_eq g
  have := s.good.count_lt
  have reach : Reach o p2.count.val n := reach_of (k := 1) (by omega) o2.le (by omega) (by rw [o1]; omega) (by omega) (by rw [o1]; omega)
  refine spec_bind (len_spec _) fun e he => ?_
  rw [h.len] at he
  refine spec_bind (ones_spec s.good.toFormed (by omega)) fun ones h1 => ?_
  refine spec_bind (factor_one R p2 p2.count.val n) fun f0 k0 => ?_
  refine spec_bind (fp_from_i64 _) fun two k2 => ?_
  refine spec_bind (factor_opened R p2 k2 reach) fun f1 k1 => ?_
  refine spec_bind (factor_both R p2 reach reach) fun f2 k2 => ?_
  simp only [Std.lift, bind_tc_ok]
  have b0 := (h2.base s.good.toFormed fun i hi => by rw [oneAt_eq s2.toLater]; exact (q2 i hi).le).1
  have b1 := ((hm.wires.mono s.toLater).base s.good.toFormed fun i hi => by rw [oneAt_eq s.toLater]; exact hm.base i hi).1
  refine spec_mono (lanes_spec s.good (n := n) (m := 3) (by simp) (by omega) (top := p2.count.val) le_rfl
    (F := fun j i => match j with
      | 0 => 1 | 1 => ((2#i64).val : Fp) * R.vals (o.first.val + o.step.val * i)
      | _ => R.vals (o.first.val + o.step.val * i) * R.vals (o.first.val + o.step.val * i))
    (Y := fun j i => match j with | 0 => cell (q i) | 1 => cell (a i) | _ => unit p2) (fun j hj => ?_) (by unfold Room; omega)) ?_
  · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    exacts [⟨b0, k0.1⟩, ⟨b1, k1⟩, ⟨he ▸ h1.1, k2⟩]
  rintro ⟨y, p3⟩ ⟨s3, h3, -⟩
  refine ⟨by simpa using (s.trans s3).weaken (c' := 4 * n + 9) (by omega) subset_rfl, h3.congr fun i _ => ?_⟩
  simp only [sum_range_succ, sum_range_zero, o1, o2, s.toLater.unit, show ((2#i64).val : Fp) = 2 from rfl, one_mul]
  module
theorem and_call (g : Good R p) (hL : LayoutIs p.layout cts pairs shown) (hu : Has R p u n A) (hv : Has R p v n B)
    (ru : Rdys p u) (rv : Rdys p v) (hm : Unused p r n a) (hq : Joined cts pairs n a a q) (room : Room p (6 * n + 16)) :
    p.and u v r ⦃ y => Step R p y.2 (6 * n + 16) ((List.range n).map fun i => A i + B i - cell (a i)) (upTo n a) ∧
      Has R y.2 y.1 n fun i => let d := R.vals (p.count.val + i)
        (2 : Fp)⁻¹ • (d ^ 2 • unit p + (2 * d) • cell (a i) + cell (q i) - A i - B i) ⦄ := by
  have sz : size p + (6 * n + 16) < 2 ^ 31 := room
  unfold program.Program.and
  refine spec_bind (combine_spec g hu hv fp_one fp_one (by unfold Room; omega)) ?_
  rintro ⟨t, p1⟩ ⟨s1, h1, r1⟩
  have z1 := s1.size; dsimp only at s1 h1 r1 z1
  refine spec_bind (square_call s1.good (s1.layout ▸ hL) h1 (r1 ru rv) (hm.mono s1 fun _ _ => id) hq (by unfold Room; omega)) ?_
  rintro ⟨sq, p2⟩ ⟨s2, h2⟩
  have z2 := s2.size; dsimp only at s2 h2 z2
  have s := s1.trans s2
  have c1 : p1.count.val = p.count.val := by simpa using s1.count_eq g
  refine spec_bind half_spec fun f e0 => ?_
  refine spec_bind (factor_number R p2 0 n e0) fun f0 k0 => ?_
  refine spec_bind half_spec fun f e1 => ?_
  refine spec_bind (fp_neg e1) fun f e1 => ?_
  refine spec_bind (factor_number R p2 0 n e1) fun f1 k1 => ?_
  refine spec_bind half_spec fun f e2 => ?_
  refine spec_bind (fp_neg e2) fun f e2 => ?_
  refine spec_bind (factor_number R p2 0 n e2) fun f2 k2 => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (lanes_spec s.good (n := n) (m := 3) (by simp) (by omega) (top := 0) (Nat.zero_le _)
    (F := fun j _ => match j with | 0 => 2⁻¹ | 1 => -2⁻¹ | _ => -2⁻¹)
    (Y := fun j i => match j with
      | 0 => R.vals (p1.count.val + i) ^ 2 • unit p1 + (2 * R.vals (p1.count.val + i)) • cell (a i) + cell (q i)
      | 1 => A i | _ => B i) (fun j hj => ?_) (by unfold Room; omega)) ?_
  · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    exacts [⟨h2, k0⟩, ⟨hu.mono s.toLater, k1⟩, ⟨hv.mono s.toLater, k2⟩]
  rintro ⟨y, p3⟩ ⟨s3, h3, -⟩
  refine ⟨by simpa using (s.trans s3).weaken (c' := 6 * n + 16) (by omega) subset_rfl, h3.congr fun i _ => ?_⟩
  simp only [sum_range_succ, sum_range_zero, c1, s1.toLater.unit]
  module
theorem times_sign_call (g : Good R p) (hL : LayoutIs p.layout cts pairs shown) (hu : At p u n b) {k : U32}
    (hk : Holds p k n x) (h : Has R p v n A) (rdy : Rdys p v) (hm : Unused p r n a) (hq : Joined cts pairs n b a q)
    (room : Room p (4 * n + 8)) :
    p.times_sign u k v r ⦃ y => Step R p y.2 (4 * n + 8) ((List.range n).map fun i => A i - cell (a i)) (upTo n a) ∧
      Has R y.2 y.1 n fun i => x i • (R.vals (p.count.val + i) • cell (b i) + cell (q i)) ⦄ := by
  have sz : size p + (4 * n + 8) < 2 ^ 31 := room
  unfold program.Program.times_sign
  refine spec_bind (open_masked_spec g h rdy hm (by unfold Room; omega)) ?_
  rintro ⟨o, p1⟩ ⟨s1, o1, o2⟩
  have z1 := s1.size; dsimp only at s1 o1 o2 z1
  refine spec_bind (products_of_spec s1.good (s1.layout ▸ hL) (hu.mono s1.toLater) (hm.wires.mono s1.toLater) hq
    (by unfold Room; omega)) ?_
  rintro ⟨rr, p2⟩ ⟨s2, h2, q2⟩
  have z2 := s2.size; dsimp only at s2 h2 z2
  have s := s1.trans s2
  have cnt : p2.count.val = p.count.val + n := by simpa using s.count_eq g
  have := s.good.count_lt
  have reach : Reach o p2.count.val n := reach_of (k := 1) (by omega) o2.le (by omega) (by rw [o1]; omega) (by omega) (by rw [o1]; omega)
  refine spec_bind (factor_opened_stored R reach (hk.mono s.toLater)) fun f0 k0 => ?_
  refine spec_bind (factor_stored R p2.count.val fp_one (hk.mono s.toLater)) fun f1 k1 => ?_
  simp only [Std.lift, bind_tc_ok]
  have b0 := ((hu.mono s.toLater).base s.good.toFormed fun i hi => by rw [oneAt_eq s.toLater]; exact (hq.base hL i hi).1).1
  have b1 := (h2.base s.good.toFormed fun i hi => by rw [oneAt_eq s2.toLater]; exact (q2 i hi).le).1
  refine spec_mono (lanes_spec s.good (n := n) (m := 2) (by simp) (by omega) (top := p2.count.val) le_rfl
    (F := fun j i => match j with | 0 => R.vals (o.first.val + o.step.val * i) * x i | _ => 1 * x i)
    (Y := fun j i => match j with | 0 => cell (b i) | _ => cell (q i)) (fun j hj => ?_) (by unfold Room; omega)) ?_
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    exacts [⟨b0, k0⟩, ⟨b1, k1⟩]
  rintro ⟨y, p3⟩ ⟨s3, h3, -⟩
  refine ⟨by simpa using (s.trans s3).weaken (c' := 4 * n + 8) (by omega) subset_rfl, h3.congr fun i _ => ?_⟩
  simp only [sum_range_succ, sum_range_zero, o1, o2, one_mul]
  module
theorem carried_product_call (g : Good R p) (hL : LayoutIs p.layout cts pairs shown) (hu : At p r n a) (hv : At p r' n b)
    (hq : Joined cts pairs n a b q) {o o' : program.Opened} {top : ℕ} (ht : top ≤ p.count.val) (ho : Reach o top n)
    (ho' : Reach o' top n) (room : Room p (2 * n + 6)) :
    p.carried_product r r' o o' ⦃ y => Quiet R p y.2 (2 * n + 6) ∧ (top ≤ p.values.val.length → Rdys y.2 y.1) ∧
      Has R y.2 y.1 n fun i => let d := R.vals (o.first.val + o.step.val * i); let e := R.vals (o'.first.val + o'.step.val * i)
        (d * e) • unit p + d • cell (b i) + e • cell (a i) + cell (q i) ⦄ := by
  have sz : size p + (2 * n + 6) < 2 ^ 31 := room
  unfold program.Program.carried_product
  refine spec_bind (products_of_spec g hL hu hv hq (by unfold Room; omega)) ?_
  rintro ⟨rr, p1⟩ ⟨s, h2, q2⟩
  have z1 := s.size; dsimp only at s h2 z1
  refine spec_bind (len_spec _) fun e he => ?_
  rw [hu.len] at he
  refine spec_bind (ones_spec s.good.toFormed (by omega)) fun ones h1 => ?_
  refine spec_bind (factor_both R p1 ho ho') fun f0 k0 => ?_
  refine spec_bind (factor_opened R p1 fp_one ho) fun f1 k1 => ?_
  refine spec_bind (factor_opened R p1 fp_one ho') fun f2 k2 => ?_
  refine spec_bind (factor_one R p1 top n) fun f3 k3 => ?_
  simp only [Std.lift, bind_tc_ok]
  have b1 := (hv.mono s.toLater).base s.good.toFormed fun i hi => by rw [oneAt_eq s.toLater]; exact (hq.base hL i hi).2
  have b2 := (hu.mono s.toLater).base s.good.toFormed fun i hi => by rw [oneAt_eq s.toLater]; exact (hq.base hL i hi).1
  have b3 := h2.base s.good.toFormed fun i hi => by rw [oneAt_eq s.toLater]; exact (q2 i hi).le
  refine spec_mono (lanes_spec s.good (n := n) (m := 4) (by simp) (by omega) (top := top) (ht.trans s.count)
    (F := fun j i => match j with
      | 0 => R.vals (o.first.val + o.step.val * i) * R.vals (o'.first.val + o'.step.val * i)
      | 1 => 1 * R.vals (o.first.val + o.step.val * i) | 2 => 1 * R.vals (o'.first.val + o'.step.val * i) | _ => 1)
    (Y := fun j i => match j with | 0 => unit p1 | 1 => cell (b i) | 2 => cell (a i) | _ => cell (q i))
    (fun j hj => ?_) (by unfold Room; omega)) ?_
  · obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    exacts [⟨he ▸ h1.1, k0⟩, ⟨b1.1, k1⟩, ⟨b2.1, k2⟩, ⟨b3.1, k3.1⟩]
  rintro ⟨y, p2⟩ ⟨s2, h3, -, -, r3⟩
  refine ⟨by simpa using (s.trans s2).weaken (c' := 2 * n + 6) (by omega) subset_rfl,
    fun t => r3 (s.same ▸ t) fun j hj => ?_, h3.congr fun i _ => ?_⟩
  · obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    exacts [h1.2, b1.2, b2.2, b3.2]
  simp only [sum_range_succ, sum_range_zero, s.toLater.unit]
  module
theorem product_call (g : Good R p) (hL : LayoutIs p.layout cts pairs shown) (hu : Has R p u n A) (hv : Has R p v n B)
    (ru : Rdys p u) (rv : Rdys p v) (hm : Unused p r n a) (hm' : Unused p r' n b) (apart : ∀ i < n, ∀ j < n, a i ≠ b j)
    (hq : Joined cts pairs n a b q) (room : Room p (8 * n + 14)) :
    p.product u v r r' ⦃ y => Step R p y.2 (8 * n + 14)
        ((List.range (n * 2)).map fun i => if i % 2 = 0 then A (i / 2) - cell (a (i / 2)) else B (i / 2) - cell (b (i / 2)))
        (upTo n a ∪ upTo n b) ∧
      Has R y.2 y.1 n fun i => let d := R.vals (p.count.val + 2 * i); let e := R.vals (p.count.val + 2 * i + 1)
        (d * e) • unit p + d • cell (b i) + e • cell (a i) + cell (q i) ⦄ := by
  have big := usize_big
  have sz : size p + (8 * n + 14) < 2 ^ 31 := room
  unfold program.Program.product
  refine spec_bind (less_masks_spec g hu hm (by unfold Room; omega)) ?_
  rintro ⟨dx, p1⟩ ⟨s1, h1, r1⟩
  have z1 := s1.size; dsimp only at s1 h1 r1 z1
  refine spec_bind (less_masks_spec s1.good (hv.mono s1.toLater)
    (hm'.mono s1 fun j hj ⟨i, hi, e⟩ => apart i hi j hj e) (by unfold Room; omega)) ?_
  rintro ⟨dy, p2⟩ ⟨s2, h2, r2⟩
  have z2 := s2.size; dsimp only at s2 h2 r2 z2
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (open_zipped_spec s2.good (m := 2) (n := n) (by simp) (by omega)
    (Y := fun j i => if j = 0 then A i - cell (a i) else B i - cell (b i)) (fun j hj => ?_) (by unfold Room; omega)) ?_
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    exacts [⟨h1.mono s2.toLater, (r1 ru).mono h1.valid s2.toLater⟩, ⟨h2, r2 (rv.mono hv.valid s1.toLater)⟩]
  rintro ⟨o, p3⟩ ⟨s3, o1, o2⟩
  have z3 := s3.size; dsimp only at s3 o1 o2 z3
  have s := (s1.trans s2).trans s3
  have c2 : p2.count.val = p.count.val := by simpa using (s1.trans s2).count_eq g
  have c3 : p3.count.val = p.count.val + n * 2 := by simpa using s.count_eq g
  have := s.good.count_lt
  have first : o.first.val = p.count.val := by rw [o1, c2]
  refine spec_bind (Usize.add_spec (by simp; omega)) fun f hf => ?_
  have hf : f.val = p.count.val + 1 := by simpa [first] using hf
  refine spec_mono (carried_product_call s.good (s.layout ▸ hL) (hm.wires.mono s.toLater) (hm'.wires.mono s.toLater) hq
    (top := p3.count.val) le_rfl (reach_of (k := 2) (by omega) o2.le le_rfl (by omega) (by omega) (by omega))
    (reach_of (o := ⟨f, 2#usize⟩) (k := 2) (by omega) le_rfl le_rfl (by dsimp only; omega) (by omega) (by dsimp only; omega))
    (by unfold Room; omega)) ?_
  rintro ⟨y, p4⟩ ⟨s4, -, h4⟩
  refine ⟨by simpa using (s.trans s4).weaken (c' := 8 * n + 14) (by omega) subset_rfl, h4.congr fun i _ => ?_⟩
  simp only [first, o2, hf, s.toLater.unit, show (2#usize).val = 2 from rfl, Nat.add_right_comm _ 1]
end Refine.MoulinUnaided.Prog
