import Refine.Yedoma.Proof.Adders.FollowAdd
/-! # The code of one-hot tables follows the steps -/
namespace Refine.Yedoma.Proof
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
variable {C σ W S : Type} {I : gates.Gates C W S} {G : Gates σ W S} {R : C → σ → Prop} (T : Tracks I G R) {c : C} {s t : σ}

/-- The entries with the low part a. -/
def crossing (G : Gates σ W S) (low high : List (Member W)) (root : Member W) (out : List (Member W)) (a : ℕ) : Does σ (List (Member W)) := do
  let (out, column) ← (List.range' 1 (high.length - 1)).foldlM (init := (out, [← G.mul root low[a]!])) fun (out, column) b => do
    let x ← G.mul low[a]! high[b]!
    pure (out.set (b * low.length + a) x, column ++ [x])
  pure (out.set a (← G.sum column))
omit T in
theorem cell {a b m n : ℕ} (ha : a < m) (hb : b < n) : b * m + a < m * n := by nlinarith
include T

theorem crossed_follows (h : R c s) (out : Slice (Member W)) (a : Usize) (x : gates.Halves W) (ha : a.val < x.low.val.length)
    (h0 : 0 < x.high.val.length) (hh : x.high.val.length < 2 ^ 23) (ho : out.val.length = x.low.val.length * x.high.val.length) {y}
    (run : crossing G x.low.val x.high.val x.root out.val a.val s = some (y, t)) :
    gates.crossed I c out a x ⦃ c' o => R c' t ∧ o.val = y ∧ y.length = out.val.length ⦄ := by
  have := big
  have := out.property
  obtain ⟨p, u, e, run⟩ := run_bind.1 run
  obtain ⟨⟨o, col⟩, u', e', run⟩ := run_bind.1 run
  obtain ⟨z, u'', e'', run⟩ := run_bind.1 run
  cases run
  unfold gates.crossed
  step as ⟨l, hl⟩
  have hl : l = x.low.val[a.val]! := by simp [hl, ha]
  subst hl
  step with mul_follows T h _ _ e as ⟨b, c1, hb, h1⟩
  subst hb
  step as ⟨m, hm⟩
  have loop : gates.crossed_loop I ⟨1#usize, x.high.len⟩ c1 out a x.high x.low.val[a.val]! x.low.len (alloc.slice.Slice.into_vec m)
      ⦃ c' o' col' => R c' u' ∧ o'.val = o ∧ col'.val = col ∧ o.length = out.val.length ⦄ := by
    unfold gates.crossed_loop
    refine span_follows _ _ (fun j x y u => R x.1 u ∧ x.2.1.val = y.1 ∧ x.2.2.val = y.2 ∧ y.1.length = out.val.length ∧ y.2.length = j)
      _ _ _ _ (by simp) (by simp) e' ⟨h1, rfl, by simp [alloc.slice.Slice.into_vec, hm], rfl, rfl⟩ ?_ ?_
    · rintro i it it' ⟨c, o, col⟩ ⟨y1, y2⟩ u z u' - hi nx ⟨h, h1, h2, h3, h4⟩ more
      dsimp only at h h1 h2 h3 h4
      subst h1 h2
      obtain ⟨d, u2, e2, more⟩ := run_bind.1 more
      cases more
      have := cell ha hi
      simp only [gates.crossed_loop.body, nx, bind_tc_ok]
      step as ⟨b1, hb1⟩
      step with mul_follows T h x.low.val[a.val]! b1 (x := d) (t := u') (by rw [hb1]; simpa [hi] using e2) as ⟨d', c', hd, h'⟩
      step as ⟨i0, hi0⟩
      step as ⟨i1, hi1⟩
      step as ⟨o', ho'⟩
      step as ⟨col', hc⟩
      exact ⟨_, rfl, h', by simp [ho', hi1, hi0, hd], by rw [hc, hd], by simp [h3], by simp [h4]⟩
    · rintro it it' ⟨c, o, col⟩ nx ⟨h0, h1, h2, h3, -⟩
      simp only [gates.crossed_loop.body, nx, bind_tc_ok]
      exact spec_of_eq rfl ⟨_, rfl, h0, h1, h2, h3⟩
  step with loop as ⟨c2, o', col', h2, ho', hc, hlen⟩
  step with xor_follows T h2 col'.deref ((deref_val _).trans hc) e'' as ⟨z', c3, hz, h3⟩
  have := cell ha h0
  step as ⟨o2, ho2⟩
  exact ⟨h3, by simp [ho2, ho', hz], by simp [hlen]⟩

theorem cross_follows (h : R c s) (x : gates.Halves W) (l0 : 0 < x.low.val.length) (h0 : 0 < x.high.val.length)
    (hh : x.low.val.length * x.high.val.length < 2 ^ 23) {y} (run : G.cross x.low.val x.high.val x.root s = some (y, t)) :
    gates.cross I c x ⦃ o c' => o.val = y ∧ R c' t ∧ y.length = x.low.val.length * x.high.val.length ⦄ := by
  have := big
  have hh' : x.high.val.length < 2 ^ 23 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ l0) hh
  obtain ⟨o, u, e, run⟩ := run_bind.1 run
  unfold gates.cross
  step as ⟨n, hn⟩
  step with alloc.vec.from_elem_spec _ _ n (clone_member T.copy _) as ⟨v, hv, _⟩
  have loop0 : gates.cross_loop0 I ⟨1#usize, x.low.len⟩ c x.low x.high x.root v
      ⦃ c' o' => R c' u ∧ o'.val = o ∧ o.length = x.low.val.length * x.high.val.length ⦄ := by
    unfold gates.cross_loop0
    refine span_follows _ (crossing G x.low.val x.high.val x.root)
      (fun j x' y u => R x'.1 u ∧ x'.2.val = y ∧ y.length = x.low.val.length * x.high.val.length)
      _ _ _ _ (by simp) (by simp) e ⟨h, by simp [hv, hn], by simp⟩ ?_ ?_
    · rintro i it it' ⟨c, o⟩ y u z u' - hi nx ⟨h, h1, h2⟩ more
      dsimp only at h h1
      subst h1
      simp only [gates.cross_loop0.body, nx, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
      step with crossed_follows T h o.slice i ⟨x.low, x.high, x.root⟩ hi h0 hh' h2 more as ⟨c', o', h', ho, hl⟩
      exact ⟨_, rfl, h', ho, hl.trans h2⟩
    · rintro it it' ⟨c, o⟩ nx h
      simp only [gates.cross_loop0.body, nx, bind_tc_ok]
      exact spec_of_eq rfl ⟨_, rfl, h⟩
  step with loop0 as ⟨c1, o', h1, ho, hl⟩
  unfold gates.cross_loop1
  refine range_follows _ _ (fun j x' y u => R x'.1 u ∧ x'.2.val = y ∧ y.length = x.low.val.length * x.high.val.length)
    _ _ _ (by simp) run ⟨h1, ho, hl⟩ ?_ ?_
  · rintro i it it' ⟨c, o⟩ y u z u' hi nx ⟨h, h1, h2⟩ more
    dsimp only at h h1
    subst h1
    obtain ⟨d, u2, e2, more⟩ := run_bind.1 more
    cases more
    have c0 := cell l0 hi
    have c1 : (i.val + 1) * x.low.val.length ≤ x.low.val.length * x.high.val.length := by nlinarith
    have c2 : (i.val + 1) * x.low.val.length = i.val * x.low.val.length + x.low.val.length := by ring
    simp only [gates.cross_loop1.body, nx, bind_tc_ok]
    step as ⟨b1, hb1⟩
    step as ⟨i0, hi0⟩
    step as ⟨_, back, _, hback⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    subst hback
    step as ⟨m, hm, _⟩
    step with xor_follows T h m (by
      rw [hm]; simp [List.slice, hi0, hi1, hi3, hi2, hb1, hi, c2]) e2 as ⟨d', c', hd, h'⟩
    step as ⟨i4, hi4⟩
    step as ⟨_, back', _, hback'⟩
    exact ⟨_, rfl, h', by simp [hback', hi4, hi0, hd], by simp [h2]⟩
  · rintro it it' ⟨c, o⟩ nx ⟨h0, h1, h2⟩
    simp only [gates.cross_loop1.body, nx, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, h1, h0, h2⟩

theorem onehot_follows (h : R c s) (l : Slice (Member W)) (root : Member W) (hl : l.val.length ≤ 16) {x y} (ex : l.val = x)
    (run : G.onehot x root s = some (y, t)) : gates.onehot I c l root ⦃ o c' => o.val = y ∧ R c' t ∧ y.length = 2 ^ x.length ⦄ := by
  subst ex
  induction hn : l.val.length using Nat.strong_induction_on generalizing l c s t root y with | _ n ih =>
  unfold gates.onehot
  step as ⟨b, hb⟩
  rcases hx : l.val with _ | ⟨a, _ | ⟨a', rest⟩⟩
  · rw [hx, Gates.onehot] at run
    cases run
    rw [if_pos (by simp [hb, hx])]
    step as ⟨m, hm⟩
    exact ⟨by simp [alloc.slice.Slice.into_vec, hm], h, by simp [← hn, hx]⟩
  · rw [hx, Gates.onehot] at run
    obtain ⟨p, u, e, run⟩ := run_bind.1 run
    obtain ⟨q, u', e', run⟩ := run_bind.1 run
    cases run
    rw [if_neg (by simp [hb, hx])]
    rw [if_pos (by simp [UScalar.eq_equiv, hx])]
    step as ⟨b1, hb1⟩
    step with mul_follows T h root b1 (by simpa [hb1, hx] using e) as ⟨p', c1, hp, h1⟩
    step as ⟨m, hm⟩
    step with xor_follows T h1 m (by simp [hm, hp]) e' as ⟨q', c2, hq, h2⟩
    step as ⟨m', hm'⟩
    exact ⟨by simp [alloc.slice.Slice.into_vec, hm', hp, hq], h2, by simp [← hn, hx]⟩
  · rw [hx, Gates.onehot, ← hx] at run
    obtain ⟨low, u, e, run⟩ := run_bind.1 run
    obtain ⟨high, u', e', run⟩ := run_bind.1 run
    have len : l.val.length = rest.length + 2 := by simp [hx]
    rw [if_neg (by simp [hb, hx])]
    rw [if_neg (by simp [hx])]
    step as ⟨half, hh⟩
    have hh : half.val = (rest.length + 2) / 2 := by simp [hh, len]
    step as ⟨m, hm, _⟩
    have hm : m.val = l.val.take ((rest.length + 2) / 2) := by simp [hm, hh, List.slice]
    have lm : m.val.length = (rest.length + 2) / 2 := by rw [hm, List.length_take]; omega
    step with ih _ (by omega) h m .One (by omega) (by rw [hm]; exact e) rfl as ⟨lo, c1, hlo, h1, llo⟩
    step as ⟨m', hm', _⟩
    have hm' : m'.val = l.val.drop ((rest.length + 2) / 2) := by simp [hm', hh]
    have lm' : m'.val.length = rest.length + 2 - (rest.length + 2) / 2 := by rw [hm', List.length_drop]; omega
    step with ih _ (by omega) h1 m' root (by omega) (by rw [hm']; exact e') rfl as ⟨hi, c2, hhi, h2, lhi⟩
    have prod : lo.val.length * hi.val.length = 2 ^ n := by
      rw [hlo, hhi, llo, lhi, ← pow_add, lm, lm', ← hn, len]; congr 1; omega
    refine spec_mono (cross_follows T h2 ⟨lo, hi, root⟩ (by simp [hlo, llo]) (by simp [hhi, lhi]) ?_ (by rw [hlo, hhi]; exact run)) ?_
    · rw [prod]; exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (hn ▸ hl)) (by decide)
    · rintro ⟨o, c'⟩ ⟨h1, h2, h3⟩
      exact ⟨h1, h2, h3.trans prod⟩

end Refine.Yedoma.Proof
