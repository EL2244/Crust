import Refine.Yedoma.Proof.Sorting.FollowLists
/-! # The code follows the steps on the flags of a block, the trim and the payload -/
namespace Refine.Yedoma.Proof.Sorting
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
variable {C σ W S : Type} {I : gates.Gates C W S} {G : Gates σ W S} {R : C → σ → Prop} {c : C} {s t : σ}

theorem group_f (T : Tracks I G R) (h : R c s) {f ρ first : Slice (Member W)} {low high : Member W} {E b b'}
    (run : G.group f.val ρ.val E low high s = some ((b, b'), t)) (e : first.val = E) (hf : f.val.length = 8) (hρ : 4 ≤ ρ.val.length)
    (hE : E.length < 2 ^ 16) :
    sort.group I c f ρ first (low, high) ⦃ a c' => a.1.val = b ∧ a.2.val = b' ∧ R c' t ∧ b.length = 4 ∧ b'.length = 3 ⦄ := by
  subst e
  have := big16
  unfold sort.group
  simp only [uncurry_apply_pair]
  step as ⟨y, hy⟩
  have loop' : sort.group_loop I ⟨1#usize, 4#usize⟩ c f ρ first low high (alloc.slice.Slice.into_vec y) (alloc.vec.Vec.new _)
      ⦃ x => x.2.1.val = b ∧ x.2.2.val = b' ∧ R x.1 t ∧ b.length = 4 ∧ b'.length = 3 ⦄ := by
    unfold sort.group_loop
    refine from_follows _ _ (fun k x y u => x.2.1.val = y.1 ∧ x.2.2.val = y.2 ∧ R x.1 u ∧ y.1.length = k ∧ y.2.length + 1 = k) _
      1#usize 4#usize _ run rfl rfl ⟨by simp [hy, alloc.slice.Slice.into_vec], rfl, h, rfl, rfl⟩ ?_ ?_
    · rintro k it it' ⟨c1, o1, o2⟩ ⟨y1, y2⟩ u z u' hk0 hk e ⟨rfl, rfl, h1, l1, l2⟩ r
      simp only [sort.group_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      dsimp only at h1 l1 l2 r
      obtain ⟨less, u1, r1, r⟩ := run_bind.1 r
      obtain ⟨gap, u2, r2, r⟩ := run_bind.1 r
      obtain ⟨rank, u3, r3, r⟩ := run_bind.1 r
      obtain ⟨g, u4, r4, r⟩ := run_bind.1 r
      cases r
      step as ⟨s0, f0, _⟩
      step with inner_f T h1 r1 (x := first) (y := s0) rfl f0 hE as ⟨v1, c1, g1, h1⟩
      step as ⟨x1, e1⟩
      step as ⟨s1, f1⟩
      step with xor_f T h1 r2 (l := s1) (by rw [f1, e1, g1]; simp_lists) (by simp) as ⟨v2, c2, g2, h2⟩
      step as ⟨s2, f2⟩
      step as ⟨x3, e3⟩
      step as ⟨s3, f3⟩
      step with place_f T h2 r3 (p := s2) (l := s3) (by simp [f2, g2]) (by rw [f3, e3]; simp_lists) (by simp) (by simp) as ⟨v3, c3, g3, h3⟩
      step as ⟨o1', p1⟩
      step as ⟨i, hi⟩
      step as ⟨x4, e4⟩
      step as ⟨j, hj⟩
      step as ⟨x5, e5⟩
      step as ⟨s4, f4⟩
      step as ⟨s5, f5⟩
      step with place_f T h3 r4 (p := s4) (l := s5) (by rw [f4, e4, e5, ← hj, ← show i.val = k.val - 1 from hi]; simp_lists)
        (by rw [f5]; exact empty_val) (by simp) (by simp) as ⟨v4, c4, g4, h4⟩
      step as ⟨o2', p2⟩
      exact ⟨_, rfl, by rw [p1, g3], by rw [p2, g4], h4, by simp [l1], by simp [l2]⟩
    · rintro it it' ⟨c1, o1, o2⟩ e ⟨h1, h2, h3, h4, h5⟩
      simp only [sort.group_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3, h4, by dsimp only at h5; omega⟩
  refine spec_bind loop' ?_
  rintro ⟨c1, o1, o2⟩ h
  exact (spec_ok _).2 h
theorem in_group_f (T : Tracks I G R) (h : R c s) {rank g : Slice (Member W)} {ν : Member W} {K E b}
    (run : G.inGroup K E ν s = some (b, t)) (ek : rank.val = K) (e : g.val = E) (hK : K.length < 2 ^ 16) (hE : E.length = 3) :
    sort.in_group I c rank g ν ⦃ a c' => a.val = b ∧ R c' t ∧ b.length = 4 ⦄ := by
  subst ek e
  have := big16
  obtain ⟨⟨e, now, last⟩, u, r1, run⟩ := run_bind.1 run
  obtain ⟨rest, u', r2, run⟩ := run_bind.1 run
  cases run
  unfold sort.in_group
  step as ⟨y, hy⟩
  have loop' : sort.in_group_loop I ⟨0#usize, 3#usize⟩ c rank g (alloc.slice.Slice.into_vec y) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
      ⦃ c' x => x.val = last ∧ R c' u ∧ last.length = 3 ⦄ := by
    unfold sort.in_group_loop
    refine range_follows _ _ (fun k x y u => x.2.1.val = y.1 ∧ x.2.2.1.val = y.2.1 ∧ x.2.2.2.val = y.2.2 ∧ R x.1 u ∧
      y.1.length = k + 1 ∧ y.2.2.length = k) _ 3#usize _ rfl r1 ⟨by simp [hy, alloc.slice.Slice.into_vec], rfl, rfl, h, rfl, rfl⟩ ?_ ?_
    · rintro k it it' ⟨c1, o1, o2, o3⟩ ⟨y1, y2, y3⟩ u z u' hk e ⟨rfl, rfl, rfl, h1, l1, l2⟩ r
      simp only [sort.in_group_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      dsimp only at h1 l1 l2 r
      have hk : k.val < 3 := hk
      obtain ⟨e', u1, r1, r⟩ := run_bind.1 r
      obtain ⟨counts, u2, r2, r⟩ := run_bind.1 r
      obtain ⟨now, u3, r3, r⟩ := run_bind.1 r
      obtain ⟨gap, u4, r4, r⟩ := run_bind.1 r
      obtain ⟨x, u5, r5, r⟩ := run_bind.1 r
      cases r
      step as ⟨x1, e1⟩
      step as ⟨s1, f1⟩
      step with both_f T h1 r1 (x := o1.deref) (y := s1) (by simp) (by rw [f1, e1]; simp_lists) (by omega) (by simp)
        as ⟨v1, c1, g1, h1, m1⟩
      simp only [List.length_cons, List.length_nil] at m1
      step with hot_f T h1 r2 (l := v1.deref) (by simpa using g1) (by omega) as ⟨v2, c2, g2, h2, m2⟩
      step with more_f T h2 r3 (l := v2.deref) (by simpa using g2) (by omega) as ⟨v3, c3, g3, h3, m3⟩
      step with gaps_f T h3 r4 (x := v3.deref) (y := o2.deref) (by simpa using g3) (by simp) as ⟨v4, c4, g4, h4, m4⟩
      step with inner_f T h4 r5 (x := rank) (y := v4.deref) rfl (by simpa using g4) hK as ⟨v5, c5, g5, h5⟩
      step as ⟨o, p⟩
      exact ⟨_, rfl, g1, g3, by rw [p, g5], h5, by omega, by simp [l2]⟩
    · rintro it it' ⟨c1, o1, o2, o3⟩ e ⟨_, _, h3, h4, _, h5⟩
      simp only [sort.in_group_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h3, h4, h5⟩
  step with loop' as ⟨c1, v, g1, h1, l1⟩
  subst g1
  step as ⟨x0, e0⟩
  step as ⟨x1, e1⟩
  step as ⟨x2, e2⟩
  step as ⟨s1, f1⟩
  have : s1.val = ν :: v.val := by
    obtain ⟨p, q, r, e⟩ := List.length_eq_three.1 l1
    rw [f1, e0, e1, e2]; simp [e]
  step with xor_f T h1 r2 (l := s1) this (by simp [l1]) as ⟨v2, c2, g2, h2⟩
  step as ⟨o, p⟩
  exact ⟨by rw [p, g2], h2, by simp [l1]⟩
theorem halves_f (T : Tracks I G R) (h : R c s) {last : Slice (Member W)} {high : Member W} {L b}
    (run : G.halves L high s = some (b, t)) (e : last.val = L) (hL : L.length = 4) :
    sort.halves I c last high ⦃ a c' => a.val = b ∧ R c' t ∧ b.length = 8 ⦄ := by
  subst e
  have := big16
  obtain ⟨m, u1, r1, run⟩ := run_bind.1 run
  obtain ⟨upper, u2, r2, run⟩ := run_bind.1 run
  obtain ⟨o, u3, r3, run⟩ := run_bind.1 run
  cases run
  have hm : m.length = 3 := by simpa using mapM_length r1
  unfold sort.halves
  step as ⟨y, hy⟩
  have loop' : sort.halves_loop I ⟨1#usize, 4#usize⟩ c last high (alloc.slice.Slice.into_vec y) ⦃ c' x => x.val = .Zero :: m ∧ R c' u1 ⦄ := by
    unfold sort.halves_loop
    refine from_map_follows _ _ (fun x y u => x.2.val = y ∧ R x.1 u) _ 1#usize 4#usize _ [.Zero] r1 rfl rfl
      ⟨by simp [hy, alloc.slice.Slice.into_vec], h⟩ ?_ ?_
    · rintro k it it' ⟨c1, o1⟩ y u z u' hk0 hk e hl ⟨rfl, h1⟩ r
      simp only [sort.halves_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      dsimp only at h1 hl
      simp only [List.length_cons, List.length_nil] at hl
      step as ⟨x1, e1⟩
      step with mul_f T h1 r (x := high) (y := x1) rfl (by rw [e1]; simp_lists) as ⟨v1, c1, g1, h1⟩
      step as ⟨o, p⟩
      exact ⟨_, rfl, by rw [p, g1], h1⟩
    · rintro it it' ⟨c1, o1⟩ e h
      simp only [sort.halves_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with loop' as ⟨c1, v1, g1, h1⟩
  step with fill_f T h1 r2 (l := v1) g1 (by simp [hm]) as ⟨v2, c2, g2, h2, l2⟩
  step with gaps_f T h2 r3 (x := last) (y := v2.deref) rfl (by simpa using g2) as ⟨v3, c3, g3, h3, l3⟩
  simp only [List.length_cons] at l2
  step with extend_f T v3 v2.deref (by simp [g2, g3]; omega) as ⟨v4, g4⟩
  exact ⟨by simp [g4, g3, g2], h3, by simp; omega⟩
theorem within_f (T : Tracks I G R) (h : R c s) {f ρ : Slice (Member W)} {ν : Member W} {F P b} (run : G.within F P ν s = some (b, t))
    (ef : f.val = F) (eρ : ρ.val = P) (hf : F.length = 8) (hρ : 4 ≤ P.length ∧ P.length < 2 ^ 16) :
    sort.within I c f ρ ν ⦃ a c' => a.val = b ∧ R c' t ∧ b.length = 8 ⦄ := by
  subst ef eρ
  obtain ⟨a, u1, r1, run⟩ := run_bind.1 run
  obtain ⟨a', u2, r2, run⟩ := run_bind.1 run
  obtain ⟨e, u3, r3, run⟩ := run_bind.1 run
  obtain ⟨first, u4, r4, run⟩ := run_bind.1 run
  obtain ⟨more, u5, r5, run⟩ := run_bind.1 run
  obtain ⟨low, u6, r6, run⟩ := run_bind.1 run
  obtain ⟨high, u7, r7, run⟩ := run_bind.1 run
  obtain ⟨⟨rank, g⟩, u8, r8, run⟩ := run_bind.1 run
  obtain ⟨rank', u9, r9, run⟩ := run_bind.1 run
  obtain ⟨last, u10, r10, r11⟩ := run_bind.1 run
  unfold sort.within
  step as ⟨x0, e0⟩
  step as ⟨s0, f0⟩
  step as ⟨x1, e1⟩
  step as ⟨s1, f1⟩
  step with both_f T h r1 (x := s0) (y := s1) (by rw [f0, e0]; simp_lists) (by rw [f1, e1]; simp_lists) (by simp) (by simp) as ⟨v1, c1, g1, h1, l1⟩
  step as ⟨x2, e2⟩
  step as ⟨s2, f2⟩
  step as ⟨x3, e3⟩
  step as ⟨s3, f3⟩
  step with both_f T h1 r2 (x := s2) (y := s3) (by rw [f2, e2]; simp_lists) (by rw [f3, e3]; simp_lists) (by simp) (by simp) as ⟨v2, c2, g2, h2, l2⟩
  simp only [List.length_cons, List.length_nil] at l1 l2
  step with both_f T h2 r3 (x := v1.deref) (y := v2.deref) (by simpa using g1) (by simpa using g2) (by omega) (by omega) as ⟨v3, c3, g3, h3, l3⟩
  step with hot_f T h3 r4 (l := v3.deref) (by simpa using g3) (by omega) as ⟨v4, c4, g4, h4, l4⟩
  step with more_f T h4 r5 (l := v4.deref) (by simpa using g4) (by omega) as ⟨v5, c5, g5, h5, l5⟩
  step with inner_f T h5 r6 (x := ρ) (y := v5.deref) rfl (by simpa using g5) hρ.2 as ⟨v6, c6, g6, h6⟩
  step as ⟨s7, f7⟩
  step with xor_f T h6 r7 (l := s7) (by simp [f7, g6]) (by simp) as ⟨v7, c7, g7, h7⟩
  subst g6 g7
  step with group_f T h7 r8 (first := v4.deref) (by simpa using g4) hf hρ.1 (by omega) as ⟨v8, w8, c8, g8, g8', h8, l8, l8'⟩
  step with fill_f T h8 r9 (l := v8) g8 (by omega) as ⟨v9, c9, g9, h9, l9⟩
  step with in_group_f T h9 r10 (rank := v9.deref) (g := w8.deref) (by simpa using g9) (by simpa using g8') (by omega) l8'
    as ⟨v10, c10, g10, h10, l10⟩
  exact halves_f T h10 r11 (by simpa using g10) l10
open Classical in
theorem kind_eq (a b : profile.Kind) : profile.Kind.Insts.CoreCmpPartialEqKind.eq a b = Result.ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [profile.Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, profile.Kind.read_discriminant]
theorem trim_f (T : Tracks I G R) (h : R c s) {kind} {l : Slice (Member W)} {ν ok : Member W} {L b} (run : G.trim kind L ν ok s = some (b, t))
    (e : l.val = L) (hl : 10 ≤ L.length) : sort.trim I c kind l ν ok ⦃ a c' => a = b ∧ R c' t ⦄ := by
  subst e
  have := big16
  obtain ⟨m, u1, r1, run⟩ := run_bind.1 run
  obtain ⟨zero, u2, r2, run⟩ := run_bind.1 run
  obtain ⟨pair, u3, r3, run⟩ := run_bind.1 run
  obtain ⟨under, u4, r4, run⟩ := run_bind.1 run
  obtain ⟨neither, u5, r5, run⟩ := run_bind.1 run
  obtain ⟨lowest, u6, r6, run⟩ := run_bind.1 run
  obtain ⟨cut, u7, r7, run⟩ := run_bind.1 run
  have hm : m.length = 7 := by simpa using mapM_length r1
  unfold sort.trim
  step as ⟨y, hy⟩
  have loop' : sort.trim_loop I ⟨2#usize, 9#usize⟩ c l (alloc.slice.Slice.into_vec y) ⦃ c' x => x.val = ok :: m ∧ R c' u1 ⦄ := by
    unfold sort.trim_loop
    refine from_map_follows _ _ (fun x y u => x.2.val = y ∧ R x.1 u) _ 2#usize 9#usize _ [ok] r1 rfl rfl
      ⟨by simp [hy, alloc.slice.Slice.into_vec], h⟩ ?_ ?_
    · rintro k it it' ⟨c1, o1⟩ y u z u' hk0 hk e hl ⟨rfl, h1⟩ r
      simp only [sort.trim_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      dsimp only at h1 hl
      simp only [List.length_cons, List.length_nil] at hl
      step as ⟨x1, e1⟩
      rw [show l.val[k.val]! = x1 by rw [e1]; simp_lists] at r
      step with no_f T h1 r as ⟨v1, c1, g1, h1⟩
      step as ⟨o, p⟩
      exact ⟨_, rfl, by rw [p, g1], h1⟩
    · rintro it it' ⟨c1, o1⟩ e h
      simp only [sort.trim_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with loop' as ⟨c1, v1, g1, h1⟩
  step with every_f T h1 r2 (l := v1.deref) (by simpa using g1) (by simp [hm]) as ⟨v2, c2, g2, h2⟩
  step as ⟨x0, e0⟩
  step as ⟨x1, e1⟩
  step with mul_f T h2 r3 (x := x0) (y := x1) (by rw [e0]; simp_lists) (by rw [e1]; simp_lists) as ⟨v3, c3, g3, h3⟩
  rw [← g3] at r4
  step with no_f T h3 r4 as ⟨v4, c4, g4, h4⟩
  step as ⟨x2, e2⟩
  step as ⟨x3, e3⟩
  step as ⟨s5, f5⟩
  step with xor_f T h4 r5 (l := s5) (by rw [f5, e2, e3, g3]; simp_lists) (by simp) as ⟨v5, c5, g5, h5⟩
  step as ⟨i, hi⟩
  have hi : i.val = l.val.length - 1 := by simpa using hi
  step as ⟨x4, e4⟩
  step with mul_f T h5 r6 (x := x4) (y := v4) (by rw [e4, ← hi]; simp_lists) g4 as ⟨v6, c6, g6, h6⟩
  step with mul_f T h6 r7 (x := v2) (y := v6) g2 g6 as ⟨v7, c7, g7, h7⟩
  have last : ∀ {c8 u8 lone}, R c8 u8 → (G.sum [ν, cut, lone] >>= fun x => pure (x, lone)) u8 = some (b, t) →
      (do let s2 ← lift (Array.to_slice (Array.make 3#usize [ν, v7, lone]))
          let (b6, c9) ← gates.xor I c8 s2
          Result.ok ((b6, lone), c9)) ⦃ a c' => a = b ∧ R c' t ⦄ := by
    intro c8 u8 lone h8 run
    obtain ⟨x, u9, r9, run⟩ := run_bind.1 run
    cases run
    step as ⟨s9, f9⟩
    step with xor_f T h8 r9 (l := s9) (by simp [f9, g7]) (by simp) as ⟨v9, c9, g9, h9⟩
    exact ⟨by rw [g9], h9⟩
  cases kind with
  | Low =>
    rw [if_pos rfl] at run
    obtain ⟨borrow, u8, r8, run⟩ := run_bind.1 run
    obtain ⟨lone, u9, r9, run⟩ := run_bind.1 run
    simp only [kind_eq, bind_tc_ok, decide_true, if_true]
    refine spec_bind (?_ : _ ⦃ (x : C × Member W) => x.2 = lone ∧ R x.1 u9 ⦄) ?_
    · step as ⟨x5, e5⟩
      step with mul_f T h7 r8 (x := x5) (y := v5) (by rw [e5]; simp_lists) g5 as ⟨v8, c8, g8, h8⟩
      step with mul_f T h8 r9 (x := v2) (y := v8) g2 g8 as ⟨v9, c9, g9, h9⟩
      exact ⟨g9, h9⟩
    · rintro ⟨c9, v9⟩ ⟨rfl, h9⟩
      exact last h9 run
  | Kept | Fresh =>
    rw [if_neg (by simp)] at run
    simp only [kind_eq, bind_tc_ok, reduceCtorEq, decide_false, Bool.false_eq_true, if_false, uncurry_apply_pair]
    exact last h7 run
theorem with_bit_f (i : core.marker.Copy W) (one : Slice (Member W)) (b : Usize) (hl : one.val.length = 8) (hb : b.val < 3) :
    sort.with_bit i one b ⦃ r => r.val = (List.range 8).map fun t => if t.testBit b.val then one.val[t]! else .Zero ⦄ := by
  have h8 : sort.BLOCK.val = 8 := by simp [sort.BLOCK]
  have := big16
  unfold sort.with_bit sort.with_bit_loop
  refine index_loop _ (fun n x => x.val = (List.range n).map fun t => if t.testBit b.val then one.val[t]! else .Zero) _ 0#usize _ _
    (by simp) rfl ?_ ?_
  · rintro j it it' out hj e ho
    have : out.val.length = j.val := by simp [ho]
    have : b.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
    simp only [sort.with_bit_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have hy : y.val = (j.val >>> b.val) % 2 := by rw [hy, UScalar.val_and, hx]; exact Nat.and_one_is_mod _
    have hb : j.val.testBit b.val = decide ((j.val >>> b.val) % 2 = 1) := by simp [Nat.testBit, Nat.one_and_eq_mod_two]
    refine spec_bind (?_ : _ ⦃ (a : Member W) => a = if j.val.testBit b.val then one.val[j.val]! else .Zero ⦄) ?_
    · split
      · next h1 =>
        have h1 : (j.val >>> b.val) % 2 = 1 := by rw [← hy, h1]; rfl
        step as ⟨z, hz⟩
        simp [hz, hb, h1, show j.val < one.val.length by omega]
      · next h1 =>
        have h1 : ¬ (j.val >>> b.val) % 2 = 1 := fun h => h1 (by scalar_tac)
        simp [hb, h1]
    · rintro a rfl
      step as ⟨o, p⟩
      exact ⟨_, rfl, by rw [p, ho, List.range_succ, List.map_append]; rfl⟩
  · rintro it it' out e ho
    simp only [sort.with_bit_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho, h8]⟩
theorem cast_f (x : Usize) (h : x.val < 2 ^ 24) : lift (UScalar.hcast .Isize x) ⦃ y => y.val = x.val ⦄ :=
  UScalar.hcast_inBounds_spec .Isize x (by scalar_tac)
theorem payloads_f (T : Tracks I G R) (h : R c s) {each size : Usize} {one : Slice (Member W)} {got : W} {n L k b}
    (run : G.payloads n L got k s = some (b, t)) (en : each.val = n) (e : one.val = L) (ek : size.val = k) :
    sort.pick I c each one got size ⦃ a c' => a.val = b ∧ R c' t ∧ b.length = k ⦄ := by
  subst en e ek
  have h8 : sort.BLOCK.val = 8 := by simp [sort.BLOCK]
  obtain ⟨w, u1, r1, run⟩ := run_bind.1 run
  obtain ⟨x, u2, r2, run⟩ := run_bind.1 run
  unfold sort.pick
  step with join_f T h r1 (l := one) (len := each) rfl rfl as ⟨v1, c1, g1, h1⟩
  step with cast_f sort.BLOCK (by omega) as ⟨i, hi⟩
  step with cast_f sort.BLOCK (by omega) as ⟨j, hj⟩
  step with dot_f T h1 r2 (a := ⟨v1, 0#isize, 0#isize, 1#isize⟩) (b := ⟨got, i, j, 1#isize⟩) (z := ⟨each, 1#usize, size, sort.BLOCK⟩)
    (by simp [Side.of, g1]) (by simp [Side.of, hi, hj, h8]) (by simp [Sizes.of, h8]) as ⟨v2, c2, g2, h2⟩
  subst g2
  exact cuts_f T h2 run rfl rfl
theorem marked_f (T : Tracks I G R) (h : R c s) {lone full : Member W} {zeros : W} {count each : Usize} {n m b}
    (run : G.marked lone full zeros n m s = some (b, t)) (en : count.val = n) (em : each.val = m) (hnm : n ≤ m) :
    sort.marked I c (lone, full) zeros count each ⦃ a c' => a = b ∧ R c' t ⦄ := by
  subst en em
  obtain ⟨w, u1, r1, run⟩ := run_bind.1 run
  obtain ⟨x, u2, r2, run⟩ := run_bind.1 run
  unfold sort.marked
  simp only [uncurry_apply_pair]
  step with wire_f T h r1 (a := full) (n := count) rfl rfl as ⟨v1, c1, g1, h1⟩
  step as ⟨i, hi⟩
  step as ⟨s2, f2⟩
  step with concat_f T h1 r2 (l := s2) (by simp [runs, f2, g1, hi]) as ⟨v2, c2, g2, h2⟩
  step as ⟨s3, f3⟩
  exact xor_f T h2 run (by simp [f3, g2]) (by simp)
end Refine.Yedoma.Proof.Sorting
