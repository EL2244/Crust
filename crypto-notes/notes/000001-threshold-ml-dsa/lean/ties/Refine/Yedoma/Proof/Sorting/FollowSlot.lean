import Refine.Yedoma.Proof.Sorting.FollowWithin
import Refine.Yedoma.Proof.Sorting.Shapes
/-! # The code follows the steps inside a slot -/
namespace Refine.Yedoma.Proof.Sorting
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
variable {C σ W S : Type} {I : gates.Gates C W S} {G : Gates σ W S} {R : C → σ → Prop} {c : C} {s t : σ}

theorem shape_facts {kind} {sh : profile.Shape} (es : Shape.of sh = shape kind) : sh.places.val = (shape kind).places ∧
    sh.slots.val = (shape kind).slots ∧ (sh.caps.val[0]'(by simp)).val = (shape kind).caps[0]! ∧ (shape kind).blocks ≤ 192 ∧
    ((shape kind).caps[0]! = 7 ∨ (shape kind).caps[0]! = 8) ∧ 15 ≤ (shape kind).slots ∧ (shape kind).slots ≤ 26 := by
  refine ⟨by rw [← es]; rfl, by rw [← es]; rfl, by rw [← es]; simp [Shape.of, nats], ?_⟩
  cases kind <;> decide
theorem ranks_f (T : Tracks I G R) (h : R c s) {kind} {sh : profile.Shape} {count : Usize} {l : Slice (Member W)} {before : W} {ν : Member W}
    {n L b} (run : G.ranks (shape kind) n L before ν s = some (b, t)) (es : Shape.of sh = shape kind) (en : count.val = n) (e : l.val = L)
    (hn : n ≤ 64) (hl : 2 ≤ L.length) :
    sort.ranks I c sh count l before ν ⦃ a c' => a.1.val = b.1 ∧ a.2 = b.2 ∧ R c' t ∧ b.1.length = (shape kind).caps[0]! ⦄ := by
  subst en e
  have := big16
  have h8 : sort.BLOCK.val = 8 := by simp [sort.BLOCK]
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := shape_facts es
  obtain ⟨more, u1, r1, run⟩ := run_bind.1 run
  obtain ⟨left, u2, r2, run⟩ := run_bind.1 run
  obtain ⟨all, u3, r3, run⟩ := run_bind.1 run
  obtain ⟨zeros, u4, r4, run⟩ := run_bind.1 run
  obtain ⟨m, u5, r5, run⟩ := run_bind.1 run
  obtain ⟨ρ, u6, r6, run⟩ := run_bind.1 run
  cases run
  have hm : m.length = (shape kind).caps[0]! - 1 := by simpa using mapM_length r5
  unfold sort.ranks
  step as ⟨inner, hin⟩
  have hin : inner.val = (shape kind).blocks := by rw [hin, h8, p1]; rfl
  step as ⟨cap, hcap⟩
  have hcap : cap.val = (shape kind).caps[0]! := by rw [hcap, ← p3]
  have hc : 7 ≤ cap.val ∧ cap.val ≤ 8 := by omega
  have hs : 15 ≤ sh.slots.val ∧ sh.slots.val ≤ 26 := by omega
  step with more_f T h r1 (l := l) rfl (by omega) as ⟨v1, c1, g1, h1, l1⟩
  step with cast_f inner (by omega) as ⟨row, hrow⟩
  have : 1 ≤ v1.val.length := by rw [g1]; omega
  step as ⟨s1, f1, _⟩
  have : inner.val * count.val ≤ 192 * 64 := Nat.mul_le_mul (by omega) hn
  step as ⟨i, hi⟩
  step with join_f T h1 r2 (l := s1) (len := i) (by simp [f1, g1]) (by rw [hi, hin]) as ⟨v2, c2, g2, h2⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step with dot_f T h2 r3 (a := ⟨v2, 0#isize, row, 1#isize⟩) (b := ⟨before, 0#isize, row, 1#isize⟩) (z := ⟨count, i1, i2, inner⟩)
    (by simp [Side.of, g2, hrow, hin]) (by simp [Side.of, hrow, hin]) (by simp [Sizes.of, hin, hi1, hi2, hcap, p2]) as ⟨v3, c3, g3, h3⟩
  have : sh.slots.val * count.val ≤ 26 * 64 := Nat.mul_le_mul (by omega) hn
  step as ⟨i3, hi3⟩
  step with zeros_f T h3 r4 (n := i3) (by rw [hi3, p2]) as ⟨v4, c4, g4, h4⟩
  step as ⟨y, hy⟩
  subst g3 g4
  have loop' : sort.ranks_loop I sh ⟨1#usize, cap⟩ c4 count v3 v4 (alloc.slice.Slice.into_vec y) ⦃ c' x => x.val = .Zero :: m ∧ R c' u5 ⦄ := by
    unfold sort.ranks_loop
    refine from_map_follows _ _ (fun x y u => x.2.val = y ∧ R x.1 u) _ 1#usize cap _ [.Zero] r5 rfl (by rw [hcap])
      ⟨by simp [hy, alloc.slice.Slice.into_vec], h4⟩ ?_ ?_
    · rintro k it it' ⟨c1, o1⟩ y u z u' hk0 hk e hl ⟨rfl, h1⟩ r
      simp only [sort.ranks_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      dsimp only at h1 hl
      simp only [List.length_cons, List.length_nil] at hl
      obtain ⟨w, u'', r, e'⟩ := run_map.1 r
      cases e'
      step as ⟨a1, b1⟩
      step as ⟨a2, b2⟩
      have : a1.val * a2.val ≤ 8 * 26 := Nat.mul_le_mul (by omega) (by omega)
      step as ⟨a3, b3⟩
      have : a3.val * count.val ≤ 8 * 26 * 64 := Nat.mul_le_mul (by omega) hn
      step as ⟨a4, b4⟩
      have : k.val * count.val ≤ 8 * 64 := Nat.mul_le_mul (by omega) hn
      step as ⟨a5, b5⟩
      step as ⟨a6, b6⟩
      have : a6.val * count.val ≤ 26 * 64 := Nat.mul_le_mul (by omega) hn
      step as ⟨a7, b7⟩
      step as ⟨s1, f1⟩
      step with concat_f T h1 r (l := s1) (by simp [runs, f1, b1, b2, b3, b4, b5, b6, b7, p2]) as ⟨v1, c1, g1, h1⟩
      step as ⟨o, p⟩
      exact ⟨_, rfl, by rw [p, g1], h1⟩
    · rintro it it' ⟨c1, o1⟩ e h
      simp only [sort.ranks_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with loop' as ⟨c5, v5, g5, h5⟩
  step with fill_f T h5 r6 (l := v5) g5 (by rw [List.length_cons, hm]; omega) as ⟨v6, c6, g6, h6, l6⟩
  exact ⟨g6, h6, by rw [l6, List.length_cons, hm]; omega⟩
theorem rows_f (i : core.marker.Copy W) (flags : W) (payload : Slice W) (len : Usize) (hl : payload.val.length < 2 ^ 16) :
    sort.rows i flags payload len ⦃ r => r.val = (flags :: payload.val).map (·, 0#usize, len) ⦄ := by
  have := big16
  unfold sort.rows sort.rows_loop
  step as ⟨y, hy⟩
  refine index_loop _ (fun n x => x.val = (flags :: payload.val.take n).map (·, 0#usize, len)) _ 0#usize _ _ (by simp)
    (by simp [hy, alloc.slice.Slice.into_vec]) ?_ ?_
  · rintro j it it' out hj e ho
    have hj : j.val < payload.val.length := by simpa using hj
    have : out.val.length ≤ j.val + 1 := by rw [ho]; simp
    simp only [sort.rows_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, hx⟩
    step as ⟨o, p⟩
    exact ⟨_, rfl, by rw [p, ho, hx, List.take_succ_eq_append_getElem hj]; simp only [List.map_cons, List.map_append, List.map_nil, List.cons_append]⟩
  · rintro it it' out e ho
    simp only [sort.rows_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ho⟩
theorem gather_f (T : Tracks I G R) (h : R c s) {kind} {sh : profile.Shape} {count : Usize} {flags chosen : W} {payload : Slice W}
    {n L b} (run : G.gather (shape kind) n flags chosen L s = some (b, t)) (es : Shape.of sh = shape kind) (en : count.val = n)
    (e : payload.val = L) (hn : n ≤ 64) (hl : L.length < 2 ^ 16) :
    sort.gather I c sh count (flags, chosen) payload ⦃ a c' => a = b ∧ R c' t ⦄ := by
  subst en e
  have := big16
  have := lanes_le
  simp only [lanes] at this
  have h8 : sort.BLOCK.val = 8 := by simp [sort.BLOCK]
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := shape_facts es
  obtain ⟨all, u1, r1, run⟩ := run_bind.1 run
  unfold sort.gather
  simp only [uncurry_apply_pair]
  step as ⟨inner, hin⟩
  have hin : inner.val = (shape kind).blocks := by rw [hin, h8, p1]; rfl
  have : inner.val * count.val ≤ 192 * 64 := Nat.mul_le_mul (by omega) hn
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with rows_f _ flags payload i1 hl as ⟨v, hv⟩
  step with cast_f inner (by omega) as ⟨row, hrow⟩
  step with concat_f T h r1 (l := v.deref) (by simp [runs, hv, hi1, hi, hin, h8, Function.comp_def]) as ⟨v1, c1, g1, h1⟩
  have : v.val.length = payload.val.length + 1 := by simp [hv]
  step as ⟨i3, hi3⟩
  exact dot_f T h1 run (by simp [Side.of, g1, hrow, hin]) (by simp [Side.of, hrow, hin]) (by simp [Sizes.of, hin, hi3, h8, p2, this])
theorem members_f (i : core.marker.Copy W) (l : Slice W) : sort.members i l ⦃ r => r.val = l.val.map .Is ⦄ := by
  unfold sort.members sort.members_loop
  refine index_loop _ (fun n x => x.val = (l.val.take n).map .Is) _ 0#usize _ _ (by simp) rfl ?_ ?_
  · rintro j it it' out hj e ho
    have hj : j.val < l.val.length := by simpa using hj
    have : out.val.length ≤ j.val := by rw [ho]; simp
    simp only [sort.members_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, hx⟩
    step as ⟨o, p⟩
    exact ⟨_, rfl, by rw [p, ho, hx, List.take_succ_eq_append_getElem hj]; simp only [List.map_cons, List.map_append, List.map_nil]⟩
  · rintro it it' out e ho
    simp only [sort.members_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ho⟩
theorem tables_f (T : Tracks I G R) (h : R c s) (digits : Slice W) (live : W) (hl : digits.val.length = 11) :
    Follows (sort.tables I c digits live) (G.tables digits.val live s) (fun x y => x.1.val = y.1 ∧ x.2.val = y.2) R := by
  rintro b t run
  have := big16
  obtain ⟨n, u0, r0, run⟩ := run_bind.1 run
  obtain ⟨low, u1, r1, run⟩ := run_bind.1 run
  obtain ⟨high, u2, r2, run⟩ := run_bind.1 run
  obtain ⟨top, u3, r3, run⟩ := run_bind.1 run
  obtain ⟨odd, u4, r4, run⟩ := run_bind.1 run
  obtain ⟨even, u5, r5, run⟩ := run_bind.1 run
  obtain ⟨a, u6, r6, run⟩ := run_bind.1 run
  obtain ⟨a', u7, r7, run⟩ := run_bind.1 run
  obtain ⟨hs, u8, r8, run⟩ := run_bind.1 run
  obtain ⟨ls, u9, r9, run⟩ := run_bind.1 run
  cases run
  obtain ⟨k, q0, e0⟩ := Option.map_eq_some_iff.1 r0
  cases e0
  have l1 : low.length = 32 := by simpa [hl] using onehot_length _ le_rfl r1
  have l2 : high.length = 32 := by simpa [hl] using onehot_length _ le_rfl r2
  unfold sort.tables
  step with T.count c s live h _ q0 as ⟨n', en, _⟩
  step with members_f as ⟨d, hd⟩
  have ld : d.val.length = 11 := by simp [hd, hl]
  step as ⟨s1, f1, _⟩
  step with onehot_f T h r1 (l := s1) (by simp [f1, hd, List.slice]) (by simp [hl]) as ⟨v1, c1, g1, h1⟩
  step as ⟨s2, f2, _⟩
  step with onehot_f T h1 r2 (l := s2) (by simp [f2, hd, List.slice, List.take_drop]) (by simp [hl]) as ⟨v2, c2, g2, h2⟩
  step as ⟨x3, e3⟩
  step with mul_f T h2 r3 (x := .Is live) (y := x3) rfl (by rw [e3, ← hd]; simp_lists) as ⟨v3, c3, g3, h3⟩
  step as ⟨x4, e4⟩
  step with mul_f T h3 r4 (x := v3) (y := x4) g3 (by rw [e4, ← hd]; simp_lists) as ⟨v4, c4, g4, h4⟩
  step as ⟨s5, f5⟩
  step with xor_f T h4 r5 (l := s5) (by simp [f5, g3, g4]) (by simp) as ⟨v5, c5, g5, h5⟩
  subst g2
  step as ⟨x6, e6⟩
  step as ⟨s6, f6⟩
  step with xor_f T h5 r6 (l := s6) (by rw [f6, e6, g5]; simp_lists) (by simp) as ⟨v6, c6, g6, h6⟩
  step as ⟨x7, e7⟩
  step as ⟨s7, f7⟩
  step with xor_f T h6 r7 (l := s7) (by rw [f7, e7, g4]; simp_lists) (by simp) as ⟨v7, c7, g7, h7⟩
  step as ⟨_, back, _, hback⟩
  have m1 : (back v6).val = v2.val.set 0 a := by simp [hback, g6]
  have : 1 < (back v6).val.length := by simp [m1, l2]
  step as ⟨_, back', _, hback'⟩
  have m2 : (back' v7).val = a :: a' :: v2.val.drop 2 := by
    rw [hback', alloc.vec.Vec.set_val_eq, m1, g7]
    obtain ⟨p, q, r, e⟩ : ∃ p q r, v2.val = p :: q :: r := by
      match v2.val, l2 with
      | p :: q :: r, _ => exact ⟨p, q, r, rfl⟩
    simp [e]
  step as ⟨s8, f8⟩
  step with extend_f T (back' v7) s8 (by simp [m2, f8, l2]; omega) as ⟨v8, g8⟩
  step with wires_f T h7 r8 (l := v8.deref) (n := n') (by simp [g8, m2, f8, g4, g5]) en (by simp [l2]) as ⟨v9, c9, g9, h9, _⟩
  step with wires_f T h9 r9 (l := v1.deref) (n := n') (by simpa using g1) en (by simp [l1]) as ⟨v10, c10, g10, h10, _⟩
  exact ⟨g9, g10, h10⟩
end Refine.Yedoma.Proof.Sorting
