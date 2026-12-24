import Refine.GlazeJoined.Proof.Relation.Columns
/-! # The laws on the norm, the shell, the radius, the cut and the score -/
noncomputable section
namespace Refine.GlazeJoined.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open ControlFlow Glaze.Argument

/-- The pairs of a block differ, and the weights of products stand where the code looks for them. -/
structure Spots (L : Layout) : Prop where
  (nodup : L.pairs.Nodup) (count : 17 * L.pairs.length = 833 - 17 * (L.bits / 17 - 32)) (bits : L.bits = 603 ∨ L.bits = 615)
  (self : ∀ k < 136, spot L.pairs k = (k, k)) (far : ∀ k < 136, spot L.pairs (136 + k) = (k, 136 + k))
  (mid : ∀ k < 257, spot L.pairs (272 + k) = (272 + k, 272 + k))
  (last : ∀ i < 215, spot L.pairs (L.bits + i - (L.bits / 17 - 32) * 17) = (L.bits + i, L.bits + i))
theorem spots {L : Layout} (h : L = narrow ∨ L = wide) : Spots L := by
  rcases h with rfl | rfl <;> constructor <;> decide +kernel
/-- The sum x holds the law g of a block. -/
abbrev Holding (L : Layout) (x : argument.Sum) (g : Law) : Prop := Parts x.lin.val x.quad.val x.target 49 L.pairs g
def backAt (i δ : ℕ) : F := ((i + 32 - δ) % 32 : ℕ)
/-- The numbers of a statement that is well formed. -/
theorem formed_numbers {s : relation.Statement} (hf : (input s).Formed) :
    (0 < s.numbers.n1.val ∧ s.numbers.n1.val < 2 ^ 32 ∧ 0 < s.numbers.slack.val ∧ s.numbers.slack.val < 2 ^ 32) ∧
    s.shifts.val[0]!.val < 32 ∧ s.shifts.val[1]!.val < 32 ∧ |s.numbers.m0.val| < 2 ^ 32 ∧ |s.numbers.m1.val| < 2 ^ 32 ∧
    (0 < s.numbers.b.val ∧ s.numbers.b.val ≤ 45200) ∧ |s.numbers.constant.val| < 2 ^ 40 ∧ s.rotation.val.length = 257 * 257 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, -⟩ := hf
  simp only [input, numbersOf, ints_length] at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  refine ⟨by omega, f2, f3, ?_, ?_, ⟨f8, f9⟩, f10, f1⟩ <;> rw [abs_lt] <;> omega
theorem table_at (a : Std.Array U32 63#usize) (i : Usize) (h : i.val < 63) : Array.index_usize a i ⦃ r => r.val = (nats a.val)[i.val]! ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, nats, getElem!_pos (List.map _ _) _ (by simpa using h), List.getElem_map]

variable {L : Layout} (sp : Spots L) (s : relation.Statement) (hf : (input s).Formed) (g : Slice Fp) {n : ℕ} {γ : ℕ → F} (hg : Has g.val n γ)
  (out : argument.Sum) {G : Law} (ho : Holding L out G) (on : Slice Fp) {B : ℕ → F} (hb : Has on.val 215 B)
include sp hf hg ho hb
theorem sum_shell_spec (hn : 7 ≤ n) : let δ := (input s).shifts
    relation.sum_shell s g out on ⦃ o b => Holding L o (G + ∑ i ∈ range 257, γ 0 • times (272 + i) (272 + i) - (γ 0 * 4101 ^ 2 + γ 1) • const 1 +
      (γ 2 + γ 3 * backAt 31 δ.1) • entry 270 + (-γ 3) • entry 271 + (-γ 4) • times 134 270 + (γ 5 - γ 6) • entry 133) ∧
    Has b.val 215 (B + spreadOn 0 17 (2 ^ 17 - 1) (γ 0) + ∑ i ∈ range 63, (γ 1 + (if i < 31 then γ 3 * backAt i δ.1 else γ 4 * backAt (i - 31) δ.2 - γ 2) +
      (γ 6 * (high[i]! : ℕ) - γ 5 * (low[i]! : ℕ))) • Pi.single (17 + i) 1 + spreadOn 80 13 (2 ^ 13 - 1) (-γ 5) + spreadOn 93 13 (2 ^ 13 - 1) (-γ 6)) ⦄ := by
  intro δ
  unfold relation.sum_shell relation.sum_shell_loop0 relation.sum_shell_loop1
  obtain ⟨nn, s0, s1, -⟩ := formed_numbers hf
  obtain ⟨-, -, -, pr, ps, pp, -, -, -, pt, pf, pa, -, -, d, -, -, -, sh, -⟩ := places_val
  have cnt := sp.count; have bt := sp.bits
  have get (k : Usize) (hk : k.val < 7) := slice_get g k hg (by omega)
  have e0 : s.shifts.val[0]! = s.shifts.val[0]'(by simp) := getElem!_pos s.shifts.val _ _
  have e1 : s.shifts.val[1]! = s.shifts.val[1]'(by simp) := getElem!_pos s.shifts.val _ _
  refine spec_bind (law_loop (Holding L) id _ G (fun i => γ 0 • times (272 + i) (272 + i)) _ out ho ?_ ?_) ?_
  · intro i it it' w g' hi e q
    simp only [relation.sum_shell_loop0.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    step with quad_at sp.nodup w.quad p q.quad (by omega) (272 + i.val, 272 + i.val) (by rw [hp, pa]; exact sp.mid _ (by omega)) as ⟨x, back, cx, put⟩
    step with get 0#usize (by decide) as ⟨f, c, v⟩
    step as ⟨y, cy, vy⟩
    exact ⟨_, rfl, q.on_quad (put y _ cy (by rw [vy, v] <;> rfl))⟩
  · intro it it' w e
    simp [relation.sum_shell_loop0.body, e]
  rintro o' ⟨o, eo, q⟩
  obtain rfl : o = o' := eo.symm
  rw [d] at q
  step with get 0#usize (by decide) as ⟨f, c, v⟩
  step with add_range_spec on B hb s.numbers nn 0#usize (by decide) f c as ⟨b1, h1⟩
  step with get 0#usize (by decide) as ⟨f1, c1, v1⟩
  have nv : relation.NORM.val = 4101 := by simp [relation.NORM]
  step as ⟨i, hi⟩
  step with Glaze.from_i64_spec i (by rw [hi, nv]; norm_num) as ⟨f2, c2, v2⟩
  step as ⟨f3, c3, v3⟩
  step with get 1#usize (by decide) as ⟨f4, c4, v4⟩
  step as ⟨f5, c5, v5⟩
  step with Glaze.add_assign_spec o.target f5 q.canon c5 as ⟨f6, c6, v6⟩
  have q := q.on_target (a := γ 0 * 4101 ^ 2 + γ 1) c6 (by rw [v6, v5, v3, v1, v2, v4, hi, nv]; norm_num)
  step with group_spec relation.SHELL (by omega) as ⟨k, hk⟩
  have hk : k.val = 63 := by rw [hk, sh] <;> rfl
  refine spec_bind (bump_loop (fun v : Slice Fp => v.val) _ 215 _ (fun i => γ 1 + (if i < 31 then γ 3 * backAt i δ.1 else γ 4 * backAt (i - 31) δ.2 - γ 2) +
      (γ 6 * (high[i]! : ℕ) - γ 5 * (low[i]! : ℕ))) (17 + ·) k b1 h1 ?_ ?_) fun b2 h2 => ?_
  · intro i it it' w g' hi e hw
    simp only [relation.sum_shell_loop1.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun x => Canon x ∧ fp x = if i.val < 31 then γ 3 * backAt i δ.1 else γ 4 * backAt (i - 31) δ.2 - γ 2) ?_ fun x ⟨cx, vx⟩ => ?_
    · split <;> rename_i lt
      · have lt : i.val < 31 := lt
        step with get 3#usize (by decide) as ⟨f, c, v⟩
        step as ⟨u, hu⟩
        step with back_spec i (by omega) u (by rw [hu, ← e0]; exact s0) as ⟨f1, c1, v1⟩
        step as ⟨r, cr, vr⟩
        exact ⟨cr, by rw [if_pos lt, vr, v, v1, hu, ← e0] <;> rfl⟩
      · have lt : ¬ i.val < 31 := lt
        step with get 4#usize (by decide) as ⟨f, c, v⟩
        step as ⟨j, hj⟩
        step as ⟨u, hu⟩
        step with back_spec j (by omega) u (by rw [hu, ← e1]; exact s1) as ⟨f1, c1, v1⟩
        step as ⟨f2, c2, v2⟩
        step with get 2#usize (by decide) as ⟨f3, c3, v3⟩
        step as ⟨r, cr, vr⟩
        exact ⟨cr, by rw [if_neg lt, vr, v2, v, v1, v3, hu, ← e1, hj] <;> rfl⟩
    step with get 6#usize (by decide) as ⟨f, c, v⟩
    step with table_at glaze.tables.HIGH i (by omega) as ⟨u, hu⟩
    step as ⟨u', hu'⟩
    step as ⟨f1, c1, v1⟩
    step as ⟨f2, c2, v2⟩
    step with get 5#usize (by decide) as ⟨f3, c3, v3⟩
    step with table_at glaze.tables.LOW i (by omega) as ⟨t, ht⟩
    step as ⟨t', ht'⟩
    step as ⟨f4, c4, v4⟩
    step as ⟨f5, c5, v5⟩
    step as ⟨f6, c6, v6⟩
    step with first_bit_spec' relation.SHELL (by omega) as ⟨a, ha⟩
    have ha : a.val = 17 := by rw [ha, sh] <;> rfl
    step as ⟨p, hp⟩
    step with slice_at w p hw (by omega) as ⟨y, back, o⟩
    have := o.canon
    step with get 1#usize (by decide) as ⟨f7, c7, v7⟩
    step as ⟨f8, c8, v8⟩
    step as ⟨f9, c9, v9⟩
    step as ⟨f10, c10, v10⟩
    have a1 : u'.val = high[i.val]! := by rw [hu', high, ← hu]; simp
    have a2 : t'.val = low[i.val]! := by rw [ht', low, ← ht]; simp
    exact ⟨_, rfl, by rw [← ha, ← hp]; exact o.bump f10 _ c10 (by rw [v10, v9, v8, v7, vx, v6, v2, v5, v, v1, v3, v4, a1, a2] <;> rfl)⟩
  · intro it it' w e
    simp [relation.sum_shell_loop1.body, e]
  rw [hk] at h2
  step with vec_at o.lin relation.at.TOP q.lin (by omega) as ⟨f7, back, o1⟩
  have := o1.canon
  step with get 2#usize (by decide) as ⟨f8, c8, v8⟩
  step with get 3#usize (by decide) as ⟨f9, c9, v9⟩
  step as ⟨u, hu⟩
  step with back_spec 31#usize (by decide) u (by rw [hu, ← e0]; exact s0) as ⟨f10, c10, v10⟩
  step as ⟨f11, c11, v11⟩
  step as ⟨f12, c12, v12⟩
  step as ⟨f13, c13, v13⟩
  have q := q.on_lin (pt ▸ o1.bump f13 (γ 2 + γ 3 * backAt 31 δ.1) c13 (by rw [v13, v12, v11, v8, v9, v10, hu, ← e0] <;> rfl))
  step with vec_at _ relation.at.FIRST q.lin (by omega) as ⟨f14, back1, o2⟩
  have := o2.canon
  step with get 3#usize (by decide) as ⟨f15, c15, v15⟩
  step as ⟨f16, c16, v16⟩
  have q := q.on_lin (pf ▸ o2.bump f16 (-γ 3) c16 (by rw [v16, v15, sub_eq_add_neg] <;> rfl))
  unfold relation.product
  step as ⟨p, hp⟩
  step with quad_at sp.nodup o.quad p q.quad (by omega) (134, 270) (by rw [hp, pp, ps]; exact sp.far _ (by omega)) as ⟨f17, back2, c17, put⟩
  step with get 4#usize (by decide) as ⟨f18, c18, v18⟩
  step as ⟨f19, c19, v19⟩
  have q := q.on_quad (put f19 (-γ 4) c19 (by rw [v19, v18, sub_eq_add_neg] <;> rfl))
  step with vec_at _ relation.at.RADIUS q.lin (by omega) as ⟨f20, back3, o3⟩
  have := o3.canon
  step with get 5#usize (by decide) as ⟨f21, c21, v21⟩
  step with get 6#usize (by decide) as ⟨f22, c22, v22⟩
  step as ⟨f23, c23, v23⟩
  step as ⟨f24, c24, v24⟩
  have q := q.on_lin (pr ▸ o3.bump f24 (γ 5 - γ 6) c24 (by rw [v24, v23, v21, v22] <;> rfl))
  step with get 5#usize (by decide) as ⟨f25, c25, v25⟩
  step as ⟨f26, c26, v26⟩
  step with add_range_spec b2 _ h2 s.numbers nn 2#usize (by decide) f26 c26 as ⟨b3, h3⟩
  step with get 6#usize (by decide) as ⟨f27, c27, v27⟩
  step as ⟨f28, c28, v28⟩
  step with add_range_spec b3 _ h3 s.numbers nn 3#usize (by decide) f28 c28 as ⟨b4, h4⟩
  rw [v28, v27, v26, v25, v] at h4
  exact ⟨q, h4⟩

set_option maxHeartbeats 600000 in
theorem sum_score_spec (hn : 3 ≤ n) (hc : Canon s.score) : let x := input s
    relation.sum_score s g out on ⦃ o b => Holding L o (G + ∑ j ∈ range 128, γ 0 • times j (136 + j) + γ 0 • times 132 268 +
      (γ 1 - γ 0 * 2 ^ 20) • entry 269 - (-(γ 0 * 2 ^ 19 + γ 1 * x.row.N1)) • const 1 + (-γ 2) • entry (264 + x.attempt % 4) +
      (γ 2 * x.row.m0) • times 133 269 + (γ 2 * x.row.m1) • times 133 133 - (γ 2 * (x.row.C - x.row.slack - x.score)) • const 1) ∧
    Has b.val 215 (B + spreadOn 162 20 (2 ^ 20 - 1) (-γ 0) + spreadOn 140 22 (2 * x.row.N1).toNat (-γ 1) + spreadOn 182 33 (2 * x.row.slack).toNat (-γ 2)) ⦄ := by
  intro x
  unfold relation.sum_score relation.sum_score_loop
  obtain ⟨nn, -, -, m0, m1, -, cc, -⟩ := formed_numbers hf
  obtain ⟨pk, -, pd, pr, -, pp, pe, -, pn, -⟩ := places_val
  have cnt := sp.count; have bt := sp.bits
  have get (k : Usize) (hk : k.val < 3) := slice_get g k hg (by omega)
  have cb : relation.CUT_BITS.val = 20 := by simp [relation.CUT_BITS]
  refine spec_bind (law_loop (Holding L) id _ G (fun j => γ 0 • times j (136 + j)) _ out ho ?_ ?_) ?_
  · intro i it it' w g' hi e q
    have hi : i.val < 128 := hi
    simp only [relation.sum_score_loop.body, e, bind_tc_ok, relation.product]
    step as ⟨p0, hp0⟩
    step as ⟨p, hp⟩
    step with quad_at sp.nodup w.quad p q.quad (by omega) (i.val, 136 + i.val) (by rw [hp, hp0, pp, pk, Nat.zero_add]; exact sp.far _ (by omega)) as ⟨x, back, cx, put⟩
    step with get 0#usize (by decide) as ⟨f, c, v⟩
    step as ⟨y, cy, vy⟩
    exact ⟨_, rfl, q.on_quad (put y _ cy (by rw [vy, v] <;> rfl))⟩
  · intro it it' w e
    simp [relation.sum_score_loop.body, e]
  rintro o' ⟨o, eo, q⟩
  obtain rfl : o = o' := eo.symm
  rw [show (128#usize).val = 128 from rfl] at q
  unfold relation.product
  step as ⟨p, hp⟩
  step with quad_at sp.nodup o.quad p q.quad (by omega) (132, 268) (by rw [hp, pp, pd]; exact sp.far _ (by omega)) as ⟨f, back, c, put⟩
  step with get 0#usize (by decide) as ⟨f1, c1, v1⟩
  step as ⟨f2, c2, v2⟩
  have q := q.on_quad (put f2 (γ 0) c2 (by rw [v2, v1] <;> rfl))
  step with vec_at o.lin relation.at.N1 q.lin (by omega) as ⟨f3, back1, o1⟩
  have := o1.canon
  step with get 1#usize (by decide) as ⟨f4, c4, v4⟩
  step with get 0#usize (by decide) as ⟨f5, c5, v5⟩
  step as ⟨i1, hi1⟩
  step as ⟨f6, c6, v6⟩
  have v6 : fp f6 = 2 ^ 20 := by rw [v6, hi1, cb]; simp [U64.size, U64.numBits]
  step as ⟨f7, c7, v7⟩
  step as ⟨f8, c8, v8⟩
  step as ⟨f9, c9, v9⟩
  have q := q.on_lin (pn ▸ o1.bump f9 (γ 1 - γ 0 * 2 ^ 20) c9 (by rw [v9, v8, v7, v4, v5, v6] <;> rfl))
  step with get 0#usize (by decide) as ⟨f10, c10, v10⟩
  step as ⟨f11, c11, v11⟩
  step with add_range_spec on B hb s.numbers nn 7#usize (by decide) f11 c11 as ⟨b1, h1⟩
  step with get 1#usize (by decide) as ⟨f12, c12, v12⟩
  step as ⟨f13, c13, v13⟩
  step with add_range_spec b1 _ h1 s.numbers nn 6#usize (by decide) f13 c13 as ⟨b2, h2⟩
  step with get 0#usize (by decide) as ⟨f14, c14, v14⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨f15, c15, v15⟩
  have v15 : fp f15 = 2 ^ 19 := by rw [v15, hi3, hi2, cb]; simp [U64.size, U64.numBits]
  step as ⟨f16, c16, v16⟩
  step with get 1#usize (by decide) as ⟨f17, c17, v17⟩
  step with Glaze.from_i64_spec s.numbers.n1 (by rw [abs_lt]; omega) as ⟨f18, c18, v18⟩
  step as ⟨f19, c19, v19⟩
  step as ⟨f20, c20, v20⟩
  step with Glaze.sub_assign_spec o.target f20 q.canon c20 as ⟨f21, c21, v21⟩
  have q := q.on_target (a := -(γ 0 * 2 ^ 19 + γ 1 * x.row.N1)) c21 (by rw [v21, v20, v19, v16, v14, v15, v17, v18, sub_eq_add_neg] <;> rfl)
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  have a4 : i5.val = x.attempt % 4 := by
    have : i4.val < 4 := by rw [hi4]; exact Nat.mod_lt _ (by decide)
    rw [hi5, UScalar.cast_val_eq, Nat.mod_eq_of_lt (lt_of_lt_of_le this (by
      show 4 ≤ 2 ^ System.Platform.numBits; rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num)), hi4] <;> rfl
  have := Nat.mod_lt x.attempt (show 0 < 4 by decide)
  step as ⟨i6, hi6⟩
  step with vec_at _ i6 q.lin (by omega) as ⟨f22, back2, o2⟩
  have := o2.canon
  step with get 2#usize (by decide) as ⟨f23, c23, v23⟩
  step as ⟨f24, c24, v24⟩
  have q := q.on_lin (p := 264 + x.attempt % 4) (by rw [← a4, ← pe, ← hi6]; exact o2.bump f24 (-γ 2) c24 (by rw [v24, v23, sub_eq_add_neg] <;> rfl))
  step as ⟨i7, hi7⟩
  step with quad_at sp.nodup _ i7 q.quad (by omega) (133, 269) (by rw [hi7, pp, pr]; exact sp.far _ (by omega)) as ⟨f25, back3, c25, put3⟩
  step with get 2#usize (by decide) as ⟨f26, c26, v26⟩
  step with Glaze.from_i64_spec s.numbers.m0 (by omega) as ⟨f27, c27, v27⟩
  step as ⟨f28, c28, v28⟩
  step as ⟨f29, c29, v29⟩
  have q := q.on_quad (put3 f29 (γ 2 * x.row.m0) c29 (by rw [v29, v28, v26, v27] <;> rfl))
  step with quad_at sp.nodup _ relation.at.RADIUS q.quad (by omega) (133, 133) (by rw [pr]; exact sp.self _ (by omega)) as ⟨f30, back4, c30, put4⟩
  step with get 2#usize (by decide) as ⟨f31, c31, v31⟩
  step with Glaze.from_i64_spec s.numbers.m1 (by omega) as ⟨f32, c32, v32⟩
  step as ⟨f33, c33, v33⟩
  step as ⟨f34, c34, v34⟩
  have q := q.on_quad (put4 f34 (γ 2 * x.row.m1) c34 (by rw [v34, v33, v31, v32] <;> rfl))
  step with get 2#usize (by decide) as ⟨f35, c35, v35⟩
  step as ⟨f36, c36, v36⟩
  step with add_range_spec b2 _ h2 s.numbers nn 8#usize (by decide) f36 c36 as ⟨b3, h3⟩
  step with get 2#usize (by decide) as ⟨f37, c37, v37⟩
  rw [abs_lt] at cc
  step as ⟨i8, hi8⟩
  step with Glaze.from_i64_spec i8 (by rw [abs_lt]; omega) as ⟨f38, c38, v38⟩
  step as ⟨f39, c39, v39⟩
  step as ⟨f40, c40, v40⟩
  step as ⟨f41, c41, v41⟩
  have q := q.on_target (a := γ 2 * (x.row.C - x.row.slack - x.score)) c41 (by rw [v41, v40, v39, v38, v37, hi8, Int.cast_sub] <;> rfl)
  rw [v36, v35, v13, v12, v11, v10] at h3
  exact ⟨q, h3⟩

end Refine.GlazeJoined.Rel
