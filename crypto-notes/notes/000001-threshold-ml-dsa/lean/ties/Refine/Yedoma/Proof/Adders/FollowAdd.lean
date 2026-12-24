import Refine.Yedoma.Proof.Adders.Follow
/-! # The code of products of lists and of additions follows the steps -/
namespace Refine.Yedoma.Proof
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
variable {C σ W S : Type} {I : gates.Gates C W S} {G : Gates σ W S} {R : C → σ → Prop} (T : Tracks I G R) {c : C} {s t : σ}

omit T in
theorem readyOf_same {a : Member W} {k} (run : G.readyOf a s = some (k, t)) : t = s := by
  cases a with
  | Is w => simp only [Gates.readyOf, Option.map_eq_some_iff] at run; obtain ⟨_, _, e⟩ := run; cases e; rfl
  | Zero => cases run; rfl
  | One => cases run; rfl
include T
theorem ready_follows (h : R c s) (a : Member W) {k} (run : G.readyOf a s = some (k, t)) : gates.ready I c a ⦃ r => r.val = k ⦄ := by
  unfold gates.ready
  cases a with
  | Is w =>
    simp only [Gates.readyOf, Option.map_eq_some_iff] at run
    obtain ⟨_, e, e'⟩ := run
    cases e'
    exact T.ready c s w h _ e
  | Zero => cases run; simp
  | One => cases run; simp

/-- first changes no state, and takes one member out. -/
theorem first_follows (h : R c s) (v : alloc.vec.Vec (Member W)) {x a y} (hv : v.val = x) (run : G.first x s = some ((a, y), t)) :
    gates.first I c v ⦃ a' v' => a' = a ∧ v'.val = y ∧ t = s ∧ y.length + 1 = x.length ⦄ := by
  subst hv
  obtain ⟨k, u, e, run⟩ := run_bind.1 run
  obtain ⟨b, u', e', run⟩ := run_bind.1 run
  obtain ⟨hk, e'⟩ := run_entry.1 e'
  cases e'
  cases run
  have loop : gates.first_loop I ⟨1#usize, v.len⟩ c v 0#usize ⦃ r => r.val = k ∧ t = s ⦄ := by
    unfold gates.first_loop
    refine span_follows _ _ (fun j x y u => x.val = y ∧ y < j ∧ u = s) _ _ _ _ (by simp) (by simp) e ⟨by simp, by simp, rfl⟩ ?_ ?_
    · rintro i it it' x y u z u' - hi nx ⟨rfl, hx, rfl⟩ run
      obtain ⟨r1, u1, e1, run⟩ := run_bind.1 run
      cases readyOf_same e1
      obtain ⟨r2, u2, e2, run⟩ := run_bind.1 run
      cases readyOf_same e2
      cases run
      simp only [gates.first_loop.body, nx, bind_tc_ok]
      step as ⟨b, hb⟩
      step with ready_follows T h b (by rw [hb]; simpa [hi] using e1) as ⟨i1, h1⟩
      step as ⟨b', hb'⟩
      step with ready_follows T h b' (by rw [hb']; simpa [show x.val < v.val.length by omega] using e2) as ⟨i2, h2⟩
      by_cases q : r1 < r2
      · rw [if_pos (by scalar_tac)]
        exact spec_of_eq rfl ⟨_, rfl, by simp [q], by simp [q]⟩
      · rw [if_neg (by scalar_tac)]
        exact spec_of_eq rfl ⟨_, rfl, by simp [q], by simp [q]; omega⟩
    · rintro it it' x e ⟨h1, -, h2⟩
      simp only [gates.first_loop.body, e, bind_tc_ok]
      exact spec_of_eq rfl ⟨_, rfl, h1, h2⟩
  unfold gates.first
  step with loop as ⟨j, hj, ht⟩
  subst hj
  refine spec_mono (remove_spec _ v j hk) ?_
  rintro ⟨a', v'⟩ ⟨h1, h2⟩
  exact ⟨h1, h2, ht, by rw [List.length_eraseIdx_of_lt hk]; omega⟩

theorem every_follows (h : R c s) (l : Slice (Member W)) {x a} (hl : l.val = x) (run : G.every x s = some (a, t)) :
    gates.every I c l ⦃ a' c' => a' = a ∧ R c' t ⦄ := by
  subst hl
  obtain ⟨left, u, e, run⟩ := run_bind.1 run
  cases run
  generalize hf : (fun (l : List (Member W)) (_ : ℕ) => (_ : Does σ (List (Member W)))) = f at e
  unfold gates.every
  step with to_vec_member T as ⟨v, hv⟩
  have loop : gates.every_loop I c v ⦃ c' v' => v'.val = left ∧ R c' t ⦄ := by
    unfold gates.every_loop
    refine loop.spec_decr_nat (fun x => x.2.val.length) (fun x => ∃ (m : List ℕ) (u : σ), m.length = x.2.val.length - 1 ∧ R x.1 u ∧
      m.foldlM f x.2.val u = some (left, t)) _ _ _ ?_ ⟨List.range (l.val.length - 1), s, by simp [hv], h, by rw [hv]; exact e⟩
    rintro ⟨c, v⟩ ⟨m, u, hm, h, run⟩
    dsimp only at hm h run
    unfold gates.every_loop.body
    dsimp only
    split
    · next q =>
      have q : 1 < v.val.length := by scalar_tac
      obtain ⟨i, m, rfl⟩ : ∃ i m', m = i :: m' := by cases m with | nil => simp at hm; omega | cons i m => exact ⟨_, _, rfl⟩
      obtain ⟨y, u', e, more⟩ := run_foldlM_cons.1 run
      rw [← hf] at e
      obtain ⟨⟨a, y1⟩, u1, e1, e⟩ := run_bind.1 e
      obtain ⟨⟨b, y2⟩, u2, e2, e⟩ := run_bind.1 e
      obtain ⟨p, u3, e3, e⟩ := run_bind.1 e
      cases e
      step with first_follows T h v rfl e1 as ⟨a', v1, ha, h1, hu, l1⟩
      subst ha hu
      step with first_follows T h v1 h1 e2 as ⟨b', v2, hb, h2, hu, l2⟩
      subst hb hu
      step with mul_follows T h a' b' e3 as ⟨p', c', hp, h'⟩
      have := v.property
      step as ⟨v3, h3⟩
      have l3 : v3.val.length = y2.length + 1 := by simp [h3, h2]
      refine ⟨⟨m, _, by simp at hm; omega, h', ?_⟩, by omega⟩
      rw [h3, h2, hp]; exact more
    · next q =>
      have q : ¬ 1 < v.val.length := by scalar_tac
      obtain rfl : m = [] := List.length_eq_zero_iff.1 (by omega)
      cases run
      exact spec_of_eq rfl ⟨rfl, h⟩
  step with loop as ⟨c', v', h1, h'⟩
  step as ⟨b, hb⟩
  cases left with
  | nil => simp [hb, h1, h']
  | cons a rest =>
    rw [if_neg (by simp [hb, h1])]
    step as ⟨b1, hb1⟩
    exact ⟨by simp [hb1, h1], h'⟩

theorem equal_follows (h : R c s) (l : Slice (Member W)) {x a} (hl : l.val = x) (run : G.equal x s = some (a, t)) :
    gates.equal I c l ⦃ a' c' => a' = a ∧ R c' t ⦄ := by
  subst hl
  obtain ⟨same, u, e, run⟩ := run_bind.1 run
  rw [mapM_as_fold] at e
  have loop : gates.equal_loop I ⟨1#usize, l.len⟩ c l (alloc.vec.Vec.new _) ⦃ c' v => v.val = same ∧ R c' u ⦄ := by
    unfold gates.equal_loop
    refine list_follows _ _ _ (fun k x y u => x.2.val = y ∧ y.length + 1 = k ∧ R x.1 u) _ _ _ _ (by simp) e ⟨rfl, rfl, h⟩ ?_ ?_
    · rintro i it it' ⟨c, v⟩ y u z u' h1 hi e ⟨rfl, hy, h⟩ hk run
      have hi : i.val < l.val.length := by simpa using hi
      have h1 : 1 ≤ i.val := h1
      dsimp only at hy h
      obtain ⟨b, u2, e2, run⟩ := run_map.1 run
      cases run
      simp only [gates.equal_loop.body, e, bind_tc_ok]
      step as ⟨j, hj⟩
      step as ⟨b0, hb0⟩
      step as ⟨b1, hb1⟩
      step as ⟨m, hm⟩
      step with xor_follows T h m (x := [b0, b1, .One]) (by simp [hm]) (by
        simpa [hb0, hb1, hj, show i.val - 1 + 1 = i.val by omega] using e2) as ⟨b2, c', hb2, h'⟩
      have := l.property
      step as ⟨v', hv'⟩
      exact ⟨_, rfl, by rw [hv', hb2], by simp [hy], h'⟩
    · rintro it it' ⟨c, v⟩ e ⟨h1, -, h2⟩
      simp only [gates.equal_loop.body, e, bind_tc_ok]
      exact spec_of_eq rfl ⟨_, rfl, h1, h2⟩
  unfold gates.equal
  step with loop as ⟨c', v, hv, h'⟩
  exact every_follows T h' v.deref ((deref_val _).trans hv) run

theorem next_follows (h : R c s) (v : alloc.vec.Vec (Member W)) (k : Member W) {x a y} (hv : v.val = x)
    (run : G.next x k s = some ((a, y), t)) :
    gates.next I c v k ⦃ a' v' => a' = a ∧ v'.val = y ∧ t = s ∧ y.length = x.length - 1 ⦄ := by
  unfold gates.next
  step as ⟨b, hb⟩
  unfold Gates.next at run
  by_cases q : x = []
  · rw [if_pos q] at run
    cases run
    simp [hb, hv, q]
  · rw [if_neg q] at run
    rw [if_neg (by simp [hb, hv, q])]
    refine spec_mono (first_follows T h v hv run) ?_
    rintro ⟨a', v'⟩ ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by omega⟩

theorem joined_follows (h : R c s) (v : alloc.vec.Vec (Member W)) (n : Usize) (hn : n.val < 2 ^ 23) {y}
    (run : G.joinedColumn v.val n.val s = some (y, t)) : gates.joined I c v n ⦃ r c' => r.1 = y.1 ∧ r.2.val = y.2 ∧ R c' t ⦄ := by
  obtain ⟨⟨here, sum, pairs⟩, u, e, run⟩ := run_bind.1 run
  obtain ⟨carry, u', e', run⟩ := run_bind.1 run
  cases run
  have loop : gates.joined_loop I ⟨0#usize, n⟩ c v .Zero (alloc.vec.Vec.new _)
      ⦃ c' r p => R c' u ∧ r = sum ∧ p.val = pairs ∧ pairs.length = n.val ⦄ := by
    unfold gates.joined_loop
    refine range_follows _ _ (fun k x y u => R x.1 u ∧ x.2.1.val = y.1 ∧ x.2.2.1 = y.2.1 ∧ x.2.2.2.val = y.2.2 ∧ y.2.2.length = k) _ _ _
      rfl e ⟨h, rfl, rfl, rfl, rfl⟩ ?_ ?_
    · rintro i it it' ⟨c, v, r, p⟩ ⟨y1, y2, y3⟩ u z u' hi e ⟨h, h1, h2, h3, h4⟩ run
      dsimp only at h h1 h2 h3 h4
      subst h1 h2 h3
      obtain ⟨⟨a, rest⟩, u1, e1, run⟩ := run_bind.1 run
      obtain ⟨b, u2, e2, run⟩ := run_bind.1 run
      cases run
      simp only [gates.joined_loop.body, e, bind_tc_ok]
      step with next_follows T h v _ rfl e1 as ⟨a', v', ha, hv, hu, _⟩
      subst ha hu
      have := big
      step as ⟨p', hp⟩
      step as ⟨m, hm⟩
      step with xor_follows T h m (by simp [hm]) e2 as ⟨b', c', hb, h'⟩
      exact ⟨_, rfl, h', hv, hb, hp, by simp [h4]⟩
    · rintro it it' ⟨c, v, r, p⟩ e ⟨h0, -, h2, h3, h4⟩
      simp only [gates.joined_loop.body, e, bind_tc_ok]
      exact spec_of_eq rfl ⟨_, rfl, h0, h2, h3, h4⟩
  unfold gates.joined
  step with loop as ⟨c', r, p, h', hr, hp, hl⟩
  step as ⟨m, hm⟩
  step with place_follows T h' p.deref m ((deref_val _).trans hp) (by simp [hm]; rfl) (by omega) (by simp) e' as ⟨k, c'', hk, h''⟩
  step as ⟨y, hy⟩
  exact ⟨hr, by simp [alloc.slice.Slice.into_vec, hy, hk], h''⟩

/-- One adder, as adders takes it. -/
def adder (G : Gates σ W S) (here : List (Member W)) (one : Bool) : Does σ (List (Member W) × Bool × Member W) := do
  let (x, here) ← G.first here
  let (y, here) ← G.first here
  let (z, rest) ← G.next here (constant one)
  let left ← G.sum [x, z]
  let right ← G.sum [y, z]
  let carry ← G.place [(left, right)] [z]
  pure (rest ++ [← G.sum [left, y]], one && here ≠ [], carry)
omit T in
theorem adders_step (k : ℕ) (a b : Member W) (l up : List (Member W)) (one : Bool) : G.adders (k + 1) (a :: b :: l) one up =
    adder G (a :: b :: l) one >>= fun y => G.adders k y.1 y.2.1 (up ++ [y.2.2]) := by
  rw [Gates.adders] <;> simp [adder]

theorem adder_follows (h : R c s) (v up : alloc.vec.Vec (Member W)) (one : Bool) (hup : up.val.length < Usize.max) {y}
    (run : adder G v.val one s = some (y, t)) : gates.adder I c v up one
      ⦃ o c' v' up' => o = y.2.1 ∧ R c' t ∧ v'.val = y.1 ∧ up'.val = up.val ++ [y.2.2] ∧ y.1.length < v.val.length ⦄ := by
  obtain ⟨⟨a, l1⟩, u1, e1, run⟩ := run_bind.1 run
  obtain ⟨⟨b, l2⟩, u2, e2, run⟩ := run_bind.1 run
  obtain ⟨⟨z, l3⟩, u3, e3, run⟩ := run_bind.1 run
  obtain ⟨left, u4, e4, run⟩ := run_bind.1 run
  obtain ⟨right, u5, e5, run⟩ := run_bind.1 run
  obtain ⟨carry, u6, e6, run⟩ := run_bind.1 run
  obtain ⟨d, u7, e7, run⟩ := run_bind.1 run
  cases run
  unfold gates.adder
  step with first_follows T h v rfl e1 as ⟨a', v1, ha, h1, hu, n1⟩
  subst ha hu
  step with first_follows T h v1 h1 e2 as ⟨b', v2, hb, h2, hu, n2⟩
  subst hb hu
  have := v.property
  cases one <;> simp only [Bool.false_eq_true, if_false, if_true, bind_tc_ok, bind_assoc]
  all_goals
    try step with alloc.vec.Vec.is_empty_spec as ⟨q, hq⟩
    simp only [constant, Bool.false_eq_true, if_false, if_true] at e3
    simp only [gates.constant, Bool.false_eq_true, if_false, if_true, bind_tc_ok]
    step with next_follows T h v2 _ h2 e3 as ⟨z', v3, hz, h3, hu, n3⟩
    subst hz hu
    step as ⟨m1, hm1⟩
    step with xor_follows T h m1 (by simp [hm1]) e4 as ⟨left', c1, hl, r1⟩
    subst hl
    step as ⟨m2, hm2⟩
    step with xor_follows T r1 m2 (by simp [hm2]) e5 as ⟨right', c2, hr, r2⟩
    subst hr
    step as ⟨m3, hm3⟩
    step as ⟨m4, hm4⟩
    step with place_follows T r2 m3 m4 (by simp [hm3]) (by simp [hm4]) (by simp) (by simp) e6 as ⟨carry', c3, hc, r3⟩
    step as ⟨up', hup'⟩
    step as ⟨m5, hm5⟩
    step with xor_follows T r3 m5 (by simp [hm5]) e7 as ⟨d', c4, hd, r4⟩
    have : v3.val.length < Usize.max := by rw [h3]; omega
    step as ⟨v4, h4⟩
    refine ⟨by simp [*], r4, by rw [h4, h3, hd], by rw [hup', hc], by simp; omega⟩

theorem adders_follows (h : R c s) (v : alloc.vec.Vec (Member W)) (one : Bool) (hv : v.val.length < 2 ^ 23) {y}
    (run : G.adders v.val.length v.val one [] s = some (y, t)) :
    gates.adders I c v one ⦃ r c' => r.1 = y.1 ∧ r.2.val = y.2 ∧ R c' t ∧ y.2.length ≤ v.val.length ⦄ := by
  have := big
  have loop : gates.adders_loop I c v one (alloc.vec.Vec.new _) ⦃ c' here o up => ∃ k u, R c' u ∧ here.val.length ≤ 1 ∧
      here.val.length + up.val.length ≤ v.val.length ∧ G.adders k here.val o up.val u = some (y, t) ⦄ := by
    unfold gates.adders_loop
    refine loop.spec_decr_nat (fun x => x.2.1.val.length) (fun x => ∃ k u, R x.1 u ∧
      x.2.1.val.length + x.2.2.2.val.length ≤ v.val.length ∧ G.adders k x.2.1.val x.2.2.1 x.2.2.2.val u = some (y, t)) _ _ _ ?_
      ⟨_, s, h, by simp, run⟩
    rintro ⟨c, here, o, up⟩ ⟨k, u, h, hl, more⟩
    dsimp only at h hl more
    unfold gates.adders_loop.body
    dsimp only
    split
    · next q =>
      have q : 1 < here.val.length := by scalar_tac
      obtain ⟨a, b, l, e⟩ : ∃ a b l, here.val = a :: b :: l := by
        rcases hh : here.val with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [hh] at q ⊢
      cases k with
      | zero => rw [e] at more; exact nomatch (show (none : Option _) = some _ from more)
      | succ k =>
        rw [e, adders_step, ← e] at more
        obtain ⟨z, u', e', more⟩ := run_bind.1 more
        step with adder_follows T h here up o (by omega) e' as ⟨o', c', here', up', h1, h2, h3, h4, h5⟩
        refine ⟨⟨k, u', h2, by simp [h3, h4]; omega, ?_⟩, by rw [h3]; exact h5⟩
        rw [h1, h3, h4]; exact more
    · next q => exact spec_of_eq rfl ⟨k, u, h, by scalar_tac, hl, more⟩
  unfold gates.adders
  step with loop as ⟨c', here, o, up, k, u, h', h1, hl, more⟩
  step as ⟨b, hb⟩
  rcases hh : here.val with _ | ⟨a, _ | ⟨a', l⟩⟩
  · rw [hh, Gates.adders] at more
    cases more
    cases o <;> simp [hb, hh, constant, gates.constant, h'] <;> omega
  · rw [hh, Gates.adders] at more
    rw [if_neg (by simp [hb, hh])]
    rw [hh] at hl
    simp only [List.length_singleton] at hl
    cases o
    · cases more
      simp only [Bool.false_eq_true, if_false]
      step as ⟨b1, hb1⟩
      exact ⟨by simp [hb1, hh], h', by omega⟩
    · obtain ⟨z, u', e', more⟩ := run_bind.1 more
      cases more
      simp only [if_true]
      step as ⟨b1, hb1⟩
      step as ⟨up', hup⟩
      step as ⟨b2, hb2⟩
      step with no_follows T h' b2 (by simpa [hb2, hh] using e') as ⟨b3, c'', hb3, h''⟩
      exact ⟨hb3, by simp [hup, hb1, hh], h'', by simp; omega⟩
  · simp [hh] at h1

end Refine.Yedoma.Proof
