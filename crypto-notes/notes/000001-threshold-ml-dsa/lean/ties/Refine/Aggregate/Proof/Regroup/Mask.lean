import Refine.Aggregate.Proof.Load.Keys
import Refine.Aggregate.Proof.Regroup.Math
import Rust.AggregateVerify.Funs.TableOwn
open aggregate_verify.table.regroup
namespace Refine.Aggregate.Load.Lanes
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow aggregate_verify Finset

attribute [-step] Array.index_usize_spec Slice.index_usize_spec alloc.vec.Vec.index_usize_spec
attribute [local step] word_spec slice_spec vec_spec
attribute [local irreducible] mSum rSum cw runW

@[step] theorem holds_spec (m : Std.Array U64 4#usize) (y : Usize) (h : y.val < 256) :
    holds m y ⦃ r => r = bitW (g m) y.val ⦄ := by
  unfold holds
  step*
  have : i4.val = (g m (y.val / 64) >>> (y.val % 64)) &&& 1 := by
    rw [i4_post, UScalar.val_and, i3_post, i1_post, i_post, i2_post]; rfl
  rw [bitW, Nat.testBit, Nat.and_comm, ← this, Bool.eq_iff_iff]
  have h2 : i4.val < 2 := by rw [this, Nat.and_one_is_mod]; omega
  simp only [decide_eq_true_eq, bne_iff_ne]
  constructor
  · rintro rfl; simp
  · intro h3; scalar_tac

@[step] theorem flip_spec (m : Std.Array U64 4#usize) (y : Usize) (h : y.val < 256) :
    table.regroup.flip m y ⦃ r => ∀ j < 4, g r j = if j = y.val / 64 then g m j ^^^ 2 ^ (y.val % 64) else g m j ⦄ := by
  unfold table.regroup.flip
  step*
  rename_i j
  have h1 : i1.val = 2 ^ (y.val % 64) := by
    rw [i1_post, i_post, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
    simpa [U64.size, U64.numBits] using Nat.pow_lt_pow_right (a := 2) (by omega) (Nat.mod_lt y.val (by omega : 64 > 0))
  have h4 : i4.val = g m (y.val / 64) ^^^ 2 ^ (y.val % 64) := by
    rw [i4_post, UScalar.val_xor, h1, i3_post, i2_post]
  subst r_post
  split_ifs with hj
  · subst hj; rw [← h4, ← i2_post]; simp only [g, Array.set_val_eq]
    rw [List.set_getElem!_eq _ _ _ _ ⟨by simp; omega, rfl⟩]
  · simp only [g, Array.set_val_eq]; rw [List.set_getElem!_ne]; omega

@[step] theorem plus_spec (a b : Std.Array U64 4#usize) :
    plus a b ⦃ r => ∀ j < 4, g r j = g a j ^^^ g b j ⦄ := by
  unfold plus
  step*
  intro j hj
  interval_cases j <;> simp [g_make, *]

@[step] theorem within_spec (a b : Std.Array U64 4#usize) : within a b ⦃ _ => True ⦄ := by
  unfold within
  step*

@[step] theorem keyed_spec (p : Std.Array U64 4#usize) (r c : U64) :
    keyed p r c ⦃ k => (∀ j < 4, g k j = g p j) ∧ g k 4 = r.val ∧ g k 5 = c.val ⦄ := by
  unfold keyed
  step*
  refine ⟨fun j hj => ?_, by simp [g_make], by simp [g_make]⟩
  interval_cases j <;> simp [g_make, *]

@[step] theorem line_spec (n f s : Usize) (h : f.val + s.val * (n.val - 1) < 256) :
    line n f s ⦃ m => ∀ N φ, N * N ≤ 256 → mSum N (g m) φ =
      ∑ i ∈ range n.val, if f.val + s.val * i < N * N then φ (f.val + s.val * i) else 0 ⦄ := by
  unfold line line_loop
  refine range_loop _ (fun i m => ∀ N φ, N * N ≤ 256 → mSum N (g m) φ =
      ∑ i ∈ range i, if f.val + s.val * i < N * N then φ (f.val + s.val * i) else 0) _ _ _ _ ?_ ?_ ?_
  · intro N φ hN
    rw [mSum_zero hN g_zero]; simp
  · intro it it' m i e _ hi hI
    have : s.val * i.val ≤ s.val * (n.val - 1) := Nat.mul_le_mul_left _ (by omega)
    simp only [line_loop.body, e, bind_tc_ok]
    step*
    refine ⟨rfl, fun N φ hN => ?_⟩
    rw [mSum_flip hN m1_post, hI N φ hN, sum_range_succ, i2_post, i1_post]
  · intro it m e hI
    simp only [line_loop.body, e, bind_tc_ok]
    simpa using hI

def Diag (n : ℕ) (d : Std.Array U64 4#usize) : Prop := ∀ φ, mSum n (g d) φ = ∑ i ∈ range n, φ ((n + 1) * i)

@[step] theorem shapes_spec (n : Usize) (h0 : 0 < n.val) (h : n.val ≤ 16) :
    shapes n ⦃ v => 0 < v.val.length ∧ v.val.length ≤ 33 ∧ Diag n.val v.val[0]! ⦄ := by
  unfold shapes shapes_loop
  have hn : (n.val + 1) * (n.val - 1) < 256 := by interval_cases n.val <;> omega
  have hnn : n.val * n.val ≤ 256 := Nat.mul_le_mul h h
  have hm : n.val * (n.val - 1) ≤ 16 * 15 := Nat.mul_le_mul h (by omega)
  step*
  refine range_loop _ (fun i v => v.val.length = 1 + 2 * i ∧ v.val[0]! = a) _ _ _ _ ?_ ?_ ?_
  · simp [out_post]
  · intro it it' v j e _ hj hI
    have : n.val * j.val ≤ 16 * 15 := Nat.mul_le_mul h (by omega)
    simp only [shapes_loop.body, e, bind_tc_ok]
    step*
    refine ⟨rfl, by simp [*]; omega, ?_⟩
    rw [out2_post, out1_post, ← hI.2, List.append_assoc, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]
  · intro it v e hI
    simp only [shapes_loop.body, e, bind_tc_ok]
    refine done_spec ⟨by omega, by simp at hI; omega, fun φ => ?_⟩
    rw [hI.2, a_post _ _ hnn, i_post]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [if_pos (by simp; nlinarith)]; simp

theorem cancel (s m p : V) : s + p + (m + p) = s + m := by rw [add_assoc, add_left_comm p, twice, add_zero]

noncomputable def sSum (n : ℕ) (f : ℕ → ℕ → ℕ → V) (l : List (Std.Array U64 6#usize)) : V :=
  (l.map fun k => mSum n (g k) (f (g k 4) (g k 5))).sum
attribute [local irreducible] sSum

abbrev K4 := Std.Array U64 4#usize
abbrev K6 := Std.Array U64 6#usize

@[step] theorem parts_spec (m : Std.Array U64 4#usize) (n : Usize) (sh : Slice (Std.Array U64 4#usize)) (r c : U64)
    (out : alloc.vec.Vec (Std.Array U64 6#usize)) (hn : n.val ≤ 16) (hs : sh.val.length ≤ 33)
    (hl : out.val.length + 289 ≤ Usize.max) (hr : r.val < 2 ^ 32) (hc : c.val < 2 ^ 32) (ho : Small 4 out.val) :
    parts m n sh r c out ⦃ o => o.val.length ≤ out.val.length + 289 ∧ Small 4 o.val ∧
      ∀ f, sSum n.val f o.val = sSum n.val f out.val + mSum n.val (g m) (f r.val c.val) ⦄ := by
  have hnn : n.val * n.val ≤ 256 := Nat.mul_le_mul hn hn
  have push : ∀ (o : List K6) (k : K6) (p : K4), Small 4 o →
      (∀ j < 4, g k j = g p j) → g k 4 = r.val → g k 5 = c.val → Small 4 (o ++ [k]) ∧
      ∀ f, sSum n.val f (o ++ [k]) = sSum n.val f o + mSum n.val (g p) (f r.val c.val) := by
    intro o k p h1 h2 h3 h4
    refine ⟨h1.push (h3 ▸ hr) (h4 ▸ hc), fun f => ?_⟩
    simp [sSum, h3, h4, mSum_congr hnn h2]
  have first : parts_loop0 ⟨0#usize, sh.len⟩ m sh r c out ⦃ m1 o => o.val.length ≤ out.val.length + 33 ∧
      Small 4 o.val ∧ ∀ f, sSum n.val f o.val + mSum n.val (g m1) (f r.val c.val) =
        sSum n.val f out.val + mSum n.val (g m) (f r.val c.val) ⦄ := by
    unfold parts_loop0
    refine range_loop _ (fun i x => x.2.val.length ≤ out.val.length + i ∧ Small 4 x.2.val ∧
      ∀ f, sSum n.val f x.2.val + mSum n.val (g x.1) (f r.val c.val) =
        sSum n.val f out.val + mSum n.val (g m) (f r.val c.val)) _ _ _ _ ⟨by simp, ho, fun _ => rfl⟩ ?_ ?_
    · rintro it it' ⟨m', o⟩ i e _ hi ⟨h1, h2, h3⟩
      simp only [parts_loop0.body, e, bind_tc_ok]
      dsimp only at h1 h2 h3
      step*
      · obtain ⟨p1, p2⟩ := push o.val a3 a2 h2 a3_post a3_post1 a3_post2
        refine ⟨rfl, by simp [*]; omega, out1_post ▸ p1, fun f => ?_⟩
        dsimp only
        obtain rfl : a2 = a1 := a2_post.trans a1_post.symm
        rw [out1_post, p2, mSum_xor hnn m1_post, ← h3]
        exact cancel _ _ _
      · exact ⟨rfl, by dsimp only; omega, h2, h3⟩
    · rintro it ⟨m', o⟩ e ⟨h1, h2, h3⟩
      simp only [parts_loop0.body, e, bind_tc_ok]
      exact done_spec ⟨by simp at h1; omega, h2, h3⟩
  unfold parts
  step with first as ⟨m1, o1, q1, q2, q3⟩
  step as ⟨nn, hq⟩
  unfold parts_loop1
  refine range_loop _ (fun i o => o.val.length ≤ o1.val.length + i ∧ Small 4 o.val ∧ ∀ f, sSum n.val f o.val =
    sSum n.val f o1.val + ∑ y ∈ range i, if bitW (g m1) y then f r.val c.val y else 0) _ _ _ _ ⟨by simp, q2, by simp⟩ ?_ ?_
  · rintro it it' o y e _ hi ⟨h1, h2, h3⟩
    simp only [parts_loop1.body, e, bind_tc_ok]
    step*
    · obtain ⟨p1, p2⟩ := push o.val a1 a h2 a1_post a1_post1 a1_post2
      refine ⟨rfl, by simp [*]; omega, out1_post ▸ p1, fun f => ?_⟩
      rw [out1_post, p2, h3, sum_range_succ, a_post _ _ hnn, ← b_post, add_assoc, if_pos ‹b = true›]
      simp [show y.val < n.val * n.val by omega]
    · refine ⟨rfl, by dsimp only; omega, h2, fun f => ?_⟩
      rw [h3, sum_range_succ, ← b_post, if_neg ‹¬ b = true›, add_zero]
  · rintro it o e ⟨h1, h2, h3⟩
    simp only [parts_loop1.body, e, bind_tc_ok]
    refine done_spec ⟨by simp at h1; omega, h2, fun f => ?_⟩
    rw [h3, ← q3]; simp [mSum, hq]

@[step] theorem mask_spec (cells : Slice (Std.Array U64 3#usize)) (lo b : Usize) (d : Std.Array U64 4#usize) (n : ℕ)
    (hn : n * n ≤ 256) (hd : Diag n d) (hab : lo.val ≤ b.val) (hb : b.val ≤ cells.val.length) :
    mask cells lo b d ⦃ m => ∀ φ, mSum n (g m) φ = ∑ i ∈ Ico lo.val b.val, cw n φ (g cells.val[i]! 2) ⦄ := by
  unfold mask mask_loop
  refine range_loop _ (fun i m => ∀ φ, mSum n (g m) φ = ∑ i ∈ Ico lo.val i, cw n φ (g cells.val[i]! 2)) _ _ _ _ ?_ ?_ ?_
  · intro φ; rw [mSum_zero hn g_zero]; simp
  · intro it it' m i e h0 hi hI
    simp only [mask_loop.body, e, bind_tc_ok, BLOCK]
    step*
    · refine ⟨rfl, fun φ => ?_⟩
      rw [mSum_xor hn m1_post, hI, sum_Ico_succ_top h0, hd, ← a_post, ← i1_post, cw, if_pos (by scalar_tac)]
    · rw [i3_post, cast_usize] <;> (subst a_post a1_post; scalar_tac)
    · have h2 : i3.val = i1.val := by rw [i3_post, cast_usize] <;> (subst a_post a1_post; scalar_tac)
      refine ⟨rfl, fun φ => ?_⟩
      rw [mSum_flip hn m1_post, hI, sum_Ico_succ_top h0, ← a_post, ← i1_post, cw, h2,
        if_neg (show ¬ 256 ≤ i1.val by scalar_tac)]
  · intro it m e hI
    simp only [mask_loop.body, e, bind_tc_ok]
    simpa [hab] using hI

end Refine.Aggregate.Load.Lanes
