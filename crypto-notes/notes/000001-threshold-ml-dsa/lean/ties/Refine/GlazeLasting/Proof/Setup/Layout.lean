import Refine.GlazeLasting.Statement.SetupDesk
import Refine.GlazeLasting.Proof.Use.Arith
import Refine.MoulinUnaided.Proof.Program.Stacks
/-! # The layout of a set-up on the engine -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Classical
open MoulinUnaided.Prog MoulinUnaided.Prog.Pl
open moulin_mpc (mac.Stacks mac.KEYS)
variable {s : setup.shape.Shape} {a : Ask}

/-- One stack with one mask a place. -/
def Single (S : mac.Stacks) : Prop := S.first.val = [0#usize] ∧ S.masks.val = [1#usize]
theorem single_new {m : Slice Usize} (hm : m.val = [1#usize]) : mac.Stacks.new m ⦃ Single ⦄ := by
  have := usize_big; have kv : mac.KEYS.val = 3 := (by simp [mac.KEYS])
  unfold mac.Stacks.new moulin_mpc.mac.Stacks.new_loop
  refine spec_bind (range_loop _ 1 (fun i (x : alloc.vec.Vec Usize × Usize) => x.1.val = List.replicate i 0#usize ∧ (i = 0 → x.2 = 0#usize))
    (fun f => f.val = [0#usize]) _ _ (by simp [hm]) (by simp) ⟨rfl, fun _ => rfl⟩ ?_ ?_) fun f hf => ?_
  · rintro i it it' ⟨f, b⟩ hi e ⟨h1, h2⟩
    have i0 : i.val = 0 := by omega
    obtain rfl : b = 0#usize := h2 i0
    rw [i0] at h1
    dsimp only at h1
    simp only [moulin_mpc.mac.Stacks.new_loop.body, e, bind_tc_ok]
    have l1 : f.val.length = 0 := by simp [h1]
    have l2 : m.val.length = 1 := by simp [hm]
    step as ⟨f', hf'⟩
    step as ⟨w, hw⟩
    have : w.val = 1 := by simp [hw, hm, i0]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by simp [hf', h1, i0], by omega⟩
  · rintro it ⟨f, b⟩ e ⟨h1, -⟩
    simp only [moulin_mpc.mac.Stacks.new_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
  · refine spec_bind (alloc.slice.Slice.to_vec_spec core.clone.CloneUsize m fun _ _ => rfl) fun v hv => (spec_ok _).2 ⟨hf, ?_⟩
    rw [hv] at hm; exact hm
theorem single_pairs {S : mac.Stacks} (h : Single S) : S.pairs ⦃ p => twos p.val = [(0, 3), (1, 3), (2, 3)] ⦄ := by
  have := usize_big; have kv : mac.KEYS.val = 3 := (by simp [mac.KEYS]); obtain ⟨h1, h2⟩ := h
  unfold mac.Stacks.pairs mac.Stacks.count moulin_mpc.mac.Stacks.pairs_loop0
  simp only [bind_tc_ok]
  refine range_loop _ 1 (fun i (p : alloc.vec.Vec _) => twos p.val = if i = 0 then [] else [(0, 3), (1, 3), (2, 3)]) _ _ _ (by simp [h1]) (by simp) rfl ?_ ?_
  · rintro i it it' p hi e hp
    have i0 : i.val = 0 := by omega
    rw [if_pos i0] at hp
    simp only [moulin_mpc.mac.Stacks.pairs_loop0.body, e, bind_tc_ok]
    have l1 : S.first.val.length = 1 := by simp [h1]
    have l2 : S.masks.val.length = 1 := by simp [h2]
    step as ⟨w, hw⟩
    have : w.val = 1 := by simp [hw, h2, i0]
    have m : w.val * mac.KEYS.val = 3 := by rw [this, kv]
    step as ⟨n, hn⟩
    unfold moulin_mpc.mac.Stacks.pairs_loop0_loop0
    refine spec_bind (range_loop _ 3 (fun g (q : alloc.vec.Vec _) => twos q.val = (List.range g).map (·, 3)) (fun q => twos q.val = [(0, 3), (1, 3), (2, 3)])
      _ _ (by simp; omega) (by simp) hp ?_ ?_) fun q hq => (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by omega)]; exact hq⟩
    · rintro g it it' q hg e hq
      have len : q.val.length = g.val := by simpa [twos] using congrArg List.length hq
      simp only [moulin_mpc.mac.Stacks.pairs_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨x, hx⟩
      have x0 : x.val = 0 := by simp [hx, h1, i0]
      step as ⟨y, hy⟩
      rw [kv] at hy
      step as ⟨u, hu⟩
      step as ⟨x', hx'⟩
      have x1 : x'.val = 0 := by simp [hx', h1, i0]
      step as ⟨y', hy'⟩
      step as ⟨d, hd⟩
      rw [kv] at hd
      step as ⟨v, hv⟩
      step as ⟨q', hq'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hq', twos_push _ (a := u) (b := v) rfl, hq, List.range_succ, List.map_append, show u.val = g.val by omega, show v.val = 3 by omega]; rfl
    · rintro it q e hq
      simp only [moulin_mpc.mac.Stacks.pairs_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hq⟩
  · rintro it p e hp
    simp only [moulin_mpc.mac.Stacks.pairs_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hp⟩

theorem groups_le (h : a.Fits) : a.N * (a.N - 1) ≤ 32 * 31 ∧ a.groups ≤ 2 := by
  have : a.N * (a.N - 1) ≤ 32 * 31 := Nat.mul_le_mul h.2.2.2 (by have := h.2.2.2; omega)
  exact ⟨this, by unfold Ask.groups; omega⟩
theorem pairs_length (a : Ask) : a.pairs.length = 13 + 20 * a.groups := by simp [Ask.pairs]; omega
theorem pairs_fine (h : a.groups ≤ 2) : a.pairs.Nodup ∧ (∀ x ∈ a.pairs, x.1 ≤ x.2 ∧ x.2 < a.ciphertexts) ∧ a.pairs[3]? = some (4, 4) := by
  unfold Ask.pairs Ask.ciphertexts
  generalize a.groups = g at *
  interval_cases g <;> decide
@[step] theorem triangle_spec (hs : ShapeIs s a) : s.triangle ⦃ r => r.val = 135168 ⦄ := by unfold setup.shape.Shape.triangle; rw [hs.1]; step*
theorem squared_val : setup.shape.SQUARED.val = 4 := by simp [setup.shape.SQUARED]
@[step] theorem first_group_spec (hs : ShapeIs s a) : s.first_group ⦃ r => r.val = 14 ⦄ := by
  have sv := Pl.slots_val; have := squared_val; have := usize_big
  unfold setup.shape.Shape.first_group
  rw [hs.1]
  step as ⟨k, hk⟩
  step as ⟨i, hi⟩
  step with triangle_spec hs as ⟨t, ht⟩
  step as ⟨u, hu⟩
  step as ⟨c, hc⟩
  rw [sv, hu, hi, hk, ht] at hc
  step as ⟨r, hr⟩
  omega

/-- The layout is that of the text. -/
theorem layout_spec [Ext] (hs : ShapeIs s a) : s.layout ⦃ L => LayoutIs L a.ciphertexts a.pairs a.shown ∧ L.tosses.val = 3 ∧ L.attempts.val = 8 ⦄ := by
  have sv := Pl.slots_val; have qv := squared_val; have := usize_big; obtain ⟨g1, g2⟩ := groups_le hs.2.2.2; have n4 := hs.2.2.2.2.2.1; have hn := hs.2.2.1
  unfold setup.shape.Shape.layout
  step with first_group_spec hs as ⟨first, hf⟩
  simp only [lift, bind_tc_ok]
  step with single_new (m := Array.to_slice (Array.make 1#usize [1#usize])) rfl as ⟨S, hS⟩
  step with single_pairs hS as ⟨p1, h1⟩
  step as ⟨i, hi⟩
  have m1 : s.parties.val * i.val = a.N * (a.N - 1) := by rw [hi, hn]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have per : setup.shape.PER_PAIR ⦃ r => r.val = 54 ⦄ := by
    have : params.BASE.val = 216 := by simp [params.BASE]
    unfold setup.shape.PER_PAIR; step*
  step with per as ⟨i3, hi3⟩
  have m2 : i2.val * i3.val = a.N * (a.N - 1) / 2 * 54 := by rw [hi2, hi1, m1, hi3]
  step as ⟨i4, hi4⟩
  step as ⟨g, hg⟩
  replace hg : g.val = a.groups := by rw [hg, sv, hi4, m2]; rfl
  unfold setup.shape.Shape.layout_loop0
  refine spec_bind (range_loop _ 14 (fun c (p : alloc.vec.Vec _) => 4 ≤ c ∧ twos p.val = [(0, 3), (1, 3), (2, 3)] ++ (List.range' 4 (c - 4)).map fun c => (c, c))
    (fun p => twos p.val = [(0, 3), (1, 3), (2, 3)] ++ (List.range' 4 10).map fun c => (c, c)) _ _ hf (by simp [qv]) ⟨by simp [qv], by simp [qv, h1]⟩ ?_ ?_) fun p2 h2 => ?_
  · rintro c it it' p hc e ⟨lo, hp⟩
    have len : p.val.length = 3 + (c.val - 4) := by have := congrArg List.length hp; simp [twos] at this; omega
    simp only [setup.shape.Shape.layout_loop0.body, e, bind_tc_ok]
    step as ⟨p', hp'⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [hp', twos_push _ (a := c) (b := c) rfl, hp, show c.val + 1 - 4 = c.val - 4 + 1 by omega, List.range'_concat, List.map_append, List.append_assoc,
      show 4 + 1 * (c.val - 4) = c.val by omega]; rfl
  · rintro it p e ⟨_, hp⟩
    simp only [setup.shape.Shape.layout_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hp⟩
  step as ⟨i5, hi5⟩
  unfold setup.shape.Shape.layout_loop1
  refine spec_bind (range_loop _ (20 * a.groups) (fun c (p : alloc.vec.Vec _) => twos p.val = twos p2.val ++
    (List.range c).map fun x => (14 + 9 * (x / 20) + x % 20 / 5, 14 + 9 * (x / 20) + 4 + x % 5)) (fun p => twos p.val = a.pairs) _ _ (by rw [← hg]; exact hi5) (by simp)
    (by simp) ?_ ?_) fun p3 h3 => ?_
  · rintro x it it' p hx e hp
    have len : p.val.length = 13 + x.val := by have := congrArg List.length hp; rw [h2] at this; simp [twos] at this; omega
    have wv : setup.shape.WIDE.val = 5 := by simp [setup.shape.WIDE]
    simp only [setup.shape.Shape.layout_loop1.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨j1, hj1⟩
    step as ⟨t, ht⟩
    step as ⟨j2, hj2⟩
    step as ⟨j3, hj3⟩
    rw [wv] at hj3
    step as ⟨j4, hj4⟩
    step as ⟨j5, hj5⟩
    step as ⟨j6, hj6⟩
    rw [wv] at hj6
    step as ⟨j7, hj7⟩
    step as ⟨p', hp'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hp', twos_push _ (a := j4) (b := j7) rfl, hp, List.range_succ, List.map_append, List.append_assoc,
      show j4.val = 14 + 9 * (x.val / 20) + x.val % 20 / 5 by omega, show j7.val = 14 + 9 * (x.val / 20) + 4 + x.val % 5 by omega]; rfl
  · rintro it p e hp
    simp only [setup.shape.Shape.layout_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hp, h2]; rfl⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  rw [hs.1]
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  step with triangle_spec hs as ⟨t, ht⟩
  step as ⟨u, hu⟩
  obtain ⟨f1, f2, f3⟩ := pairs_fine g2
  have pl : placesOf a.ciphertexts (Array.to_slice (Array.make 1#usize [(3#usize, ({ start := 0#usize, «end» := i9 } : core.ops.range.Range Usize))])).val = a.shown := by
    simp [placesOf, Ask.shown, show i9.val = 16384 by omega]
  refine spec_mono (layout_new (cts := a.ciphertexts) (pairs := a.pairs) (by unfold Ask.ciphertexts; omega)
    (by rw [pairs_length]; unfold Ask.ciphertexts; omega) (by rw [deref_val]; exact h3) f1 f2 ?_ (by rw [pl]; exact List.pairwise_lt_range' ..)) fun L ⟨l1, l2, l3⟩ =>
      ⟨pl ▸ l1, by rw [l2]; rfl, by rw [l3]; omega⟩
  intro x hx
  obtain rfl : x = (3#usize, ⟨0#usize, i9⟩) := by simpa using hx
  exact ⟨⟨4, f3⟩, by simp; omega, by simp; omega⟩
end Refine.GlazeLasting.Setup
