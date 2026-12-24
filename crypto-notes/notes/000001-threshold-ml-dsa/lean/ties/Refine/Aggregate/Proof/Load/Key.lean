import Refine.Aggregate.Proof.Load.Lib
import Rust.AggregateVerify.Funs.SystemsKey
open aggregate_verify.systems

namespace Refine.Aggregate.Load.Key
open Aeneas Aeneas.Std Result Aeneas.Std.WP aggregate_verify Refine.Aggregate.Load

theorem read_kinds_spec (w : Slice U64) (nk : U64) (h1 : nk.val = 1) (hw : 7 ≤ w.val.length) :
    key.read_kinds w nk ⦃ r => OkThen r fun x => x.2.val = 8 + w.val[7]!.val ∧ x.2.val ≤ w.val.length ∧
      ∃ a, x.1.val = [(a, x.2)] ∧ a.val = 8 ⦄ := by
  unfold key.read_kinds key.read_kinds_loop
  step*
  refine exit_loop64 _ 1 (fun i (s : Usize × alloc.vec.Vec (Usize × Usize)) =>
    if i = 0 then s.1.val = 7 ∧ s.2.val = [] else
    s.1.val = 8 + w.val[7]!.val ∧ s.1.val ≤ w.val.length ∧ ∃ a, s.2.val = [(a, s.1)] ∧ a.val = 8) _ _ _ h1 (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro i it it' ⟨a, ks⟩ hi e hI
    have : i.val = 0 := by omega
    simp only [this, if_true] at hI
    obtain ⟨h7, hk⟩ := hI
    simp only [key.read_kinds_loop.body, e, bind_tc_ok]
    have := w.property
    split
    · exact spec_ok _ |>.2 (.inr ⟨_, rfl, by simp⟩)
    step as ⟨x, hx⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    split
    · exact spec_ok _ |>.2 (.inr ⟨_, rfl, by simp⟩)
    have b5 : i5.val = i4.val := by rw [h5, cast64]
    step as ⟨i6, h6⟩
    step as ⟨y, hy⟩
    step as ⟨i8, h8⟩
    have b8 : i8.val = x.val := by rw [h8, hy, ← hx, castUsize _ (by scalar_tac)]
    step as ⟨en, he⟩
    step as ⟨i9, h9⟩
    step as ⟨k1, hk1⟩
    have bx : w.val[7]! = x := by rw [hx, getElem!_pos _ _ (by scalar_tac)]; simp [h7]
    refine .inl ⟨_, rfl, ?_⟩
    rw [if_neg (by omega), bx]
    exact ⟨by scalar_tac, by scalar_tac, i9, by simp [hk1, hk], by scalar_tac⟩
  · rintro it ⟨a, ks⟩ e hI
    simp only [key.read_kinds_loop.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, by simpa using hI⟩

theorem read_codes_spec (w : Slice U64) (a : Usize) (lty : U64) (ha : a.val ≤ w.val.length)
    (hl : lty.val ≤ 16) :
    key.read_codes w a lty ⦃ r => OkThen r fun x =>
      x.1.val.length = 2 ^ lty.val ∧ ∃ c ∈ x.1.val.head?, c.1 = w.val[a.val]! ⦄ := by
  unfold key.read_codes key.read_codes_loop
  have p16 : 2 ^ lty.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) hl
  have p0 : 0 < 2 ^ lty.val := Nat.two_pow_pos _
  have := small_bits (k := lty.val) (by omega)
  step as ⟨c, hc⟩
  step as ⟨n, hn⟩
  have bn : n.val = 2 ^ lty.val := by rw [hn, Nat.shiftLeft_eq]; exact (Nat.mod_eq_of_lt (by scalar_tac)).trans (by simp)
  refine exit_loop64 _ (2 ^ lty.val) (fun i (s : Usize × alloc.vec.Vec (U64 × Array U64 8#usize)) =>
      s.1.val ≤ w.val.length ∧ s.2.val.length = i ∧
      if i = 0 then s.1 = a else ∃ c ∈ s.2.val.head?, c.1 = w.val[a.val]!) _ _ _ bn (by simp)
    (by simp [alloc.vec.Vec.with_capacity, ha]) ?_ ?_
  · rintro j it it' ⟨b, cs⟩ hi e ⟨h1, h2, h4⟩
    dsimp only at h1 h2 h4
    simp only [key.read_codes_loop.body, e, bind_tc_ok]
    clear hc hn bn e this
    have := w.property
    step as ⟨i1, g1⟩
    split
    · exact spec_ok _ |>.2 (.inr ⟨_, rfl, by simp⟩)
    step as ⟨i2, g2⟩
    step as ⟨c, gc, gl⟩
    have l9 : 9 ≤ c.length := by scalar_tac
    step as ⟨x0, gx⟩
    step as ⟨x1, _⟩
    step as ⟨x2, _⟩
    step as ⟨x3, _⟩
    step as ⟨x4, _⟩
    step as ⟨x5, _⟩
    step as ⟨x6, _⟩
    step as ⟨x7, _⟩
    step as ⟨x8, _⟩
    step as ⟨cs1, gcs⟩
    step as ⟨a1, ga⟩
    refine .inl ⟨_, rfl, by scalar_tac, by simp [gcs, h2], ?_⟩
    rw [if_neg (by omega), gcs]
    split at h4
    · have : cs.val = [] := List.eq_nil_of_length_eq_zero (by omega)
      refine ⟨_, by rw [this]; rfl, ?_⟩
      rw [gx, ← h4, getElem!_pos _ _ (by scalar_tac)]
      simp [gc, List.slice]
    · obtain ⟨z, hz, hz'⟩ := h4
      exact ⟨z, by cases hh : cs.val <;> simp_all, hz'⟩
  · rintro it ⟨b, cs⟩ e ⟨h1, h2, h4⟩
    simp only [key.read_codes_loop.body, e, bind_tc_ok]
    refine spec_ok _ |>.2 ⟨_, rfl, ?_⟩
    rw [if_neg (by omega)] at h4
    exact (okThen_ok _ _).2 ⟨h2, h4⟩

structure PrefixIs (p : table.terms.Prefix (Usize × Usize)) (w : List U64) : Prop where
  mu : p.mu_max = w[3]!
  m : p.m_max = w[4]!
  lty : p.lty = w[5]!
  kinds : ∃ a e, p.kinds.val = [(a, e)] ∧ a.val = 8 ∧ e.val = 8 + w[7]!.val ∧ e.val ≤ w.length
  count : p.codes.val.length ≤ 2 ^ 16
  code : ∃ c ∈ p.codes.val.head?, c.1 = w[8 + w[7]!.val]!

theorem place_prefix_spec (w : Slice U64) (label : U64) (h1 : w.val[6]!.val = 1) :
    key.place_prefix w label ⦃ r => OkThen r fun p => PrefixIs p w.val ⦄ := by
  unfold key.place_prefix
  dsimp only
  split
  · simp
  have hw : 7 ≤ w.val.length := by scalar_tac
  step as ⟨a0, _⟩
  split
  · simp
  step as ⟨a1, _⟩
  step as ⟨a2, _⟩
  step as ⟨a3, h3⟩
  step as ⟨a4, h4⟩
  step as ⟨a5, h5⟩
  step as ⟨a6, h6⟩
  split
  · simp
  split
  · simp
  have b6 : a6.val = 1 := by rw [h6, ← h1, getElem!_pos _ _ (by omega)]
  step with read_kinds_spec as ⟨r, hr⟩
  rcases r with ⟨ks, en⟩ | e
  swap
  · simp
  obtain ⟨k1, k2, a, k3, k4⟩ := (okThen_ok _ _).1 hr
  simp only [branch_ok, bind_tc_ok]
  step with read_codes_spec as ⟨r, hr⟩
  rcases r with ⟨cs, en2⟩ | e
  swap
  · simp
  obtain ⟨c1, c2⟩ := (okThen_ok _ _).1 hr
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
  split
  · simp
  refine spec_ok _ |>.2 ((okThen_ok _ _).2 ⟨?_, ?_, ?_, ⟨a, en, k3, k4, k1, k2⟩, ?_, ?_⟩)
  · rw [getElem!_pos _ _ (by omega)]; exact h3
  · rw [getElem!_pos _ _ (by omega)]; exact h4
  · rw [getElem!_pos _ _ (by omega)]; exact h5
  · exact c1.trans_le (Nat.pow_le_pow_right (by omega) (by scalar_tac))
  · rw [← k1]; exact c2

theorem kind_words_spec (w : Slice U64) (places : Slice (Usize × Usize)) (a en : Usize) (hp : places.val = [(a, en)])
    (h1 : a.val ≤ en.val) (h2 : en.val ≤ w.val.length) :
    key.kind_words w places ⦃ r => ∃ v, r.val = [v] ∧ v.val = w.val.slice a.val en.val ⦄ := by
  unfold key.kind_words key.kind_words_loop
  refine Table.range_loop _ 1 (fun i (s : alloc.vec.Vec (alloc.vec.Vec U64)) =>
    if i = 0 then s.val = [] else ∃ v, s.val = [v] ∧ v.val = w.val.slice a.val en.val) _ _ _ (by simp [hp]) (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' s hi e hI
    have z : i.val = 0 := by omega
    rw [if_pos z] at hI
    simp only [key.kind_words_loop.body, e, bind_tc_ok]
    have : places.length = 1 := by simp [hp]
    obtain ⟨⟨x, y⟩, ex, hx⟩ := spec_imp_exists (Slice.index_usize_spec places i (by omega))
    simp only [ex, bind_tc_ok, uncurry_apply_pair]
    obtain ⟨rfl, rfl⟩ : x = a ∧ y = en := by simpa [hp, z] using hx
    step as ⟨c, gc, _⟩
    step as ⟨v, gv⟩
    step as ⟨s1, gs⟩
    refine ⟨_, rfl, ?_⟩
    rw [if_neg (by omega)]
    exact ⟨v, by simp [gs, hI], by rw [← gc, gv]; rfl⟩
  · intro it s e hI
    simp only [key.kind_words_loop.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, by simpa using hI⟩

end Refine.Aggregate.Load.Key
