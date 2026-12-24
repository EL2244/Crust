import Refine.GlazeLevers.Proof.Matrix.Factor
import Refine.GlazeLasting.Proof.Matrix.Bounds
/-! # K2 and its bound -/
noncomputable section
namespace Refine.GlazeLevers.Matrix
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze_lasting_levers Classical Finset
open GlazeLasting GlazeLasting.Matrix
open Glaze.Rotation (bmod_small shl128)
theorem size_spec (x : I128) (h : |x.val| < 2 ^ 100) : core.num.I128.abs x ⦃ r => r.val = |x.val| ⦄ := by
  unfold core.num.I128.abs
  rw [abs_lt] at h
  split
  · next c => step as ⟨y, hy⟩; rw [hy, abs_of_neg c]
  · next c => rw [spec_ok, abs_of_nonneg (not_lt.1 c)]
theorem dominant_spec (a l : Slice I128) (m : Usize) (hm : m.val ≤ 99) {A L} (ha : Sq m.val a.val A) (hl : Sq m.val l.val L) (uA : Under m.val (2 ^ 80) A)
    (uL : Under m.val (2 ^ 40) L) :
    matrix.dominant a l m ⦃ b => b = true ↔ Dominant m.val A L ⦄ := by
  set R : Square := fun i j => A i j - ∑ k ∈ range m.val, L i k * L j k with hR
  have bR i (hi : i < m.val) j (hj : j < m.val) : |R i j| ≤ 2 ^ 87 := by
    have := abs_le.1 (uA i hi j hj); have := abs_le.1 (sum_prod_le hm uL hi hj le_rfl); simp only [hR]; rw [abs_le]; omega
  unfold matrix.dominant matrix.dominant_loop0
  refine spec_mono (all_loop _ (fun i => ∑ j ∈ (range m.val).erase i, |R i j| ≤ R i i) _ _ _ (by simp) ?_ ?_) fun b h => by simpa [Dominant] using h
  · intro i it it' x _ hi e
    simp only [matrix.dominant_loop0.body, e, bind_tc_ok]
    have room : matrix.dominant_loop0_loop0 ⟨0#usize, m⟩ a l m i 0#i128 ⦃ r => r.val = ∑ j ∈ range m.val, if i.val = j then R i.val j else -|R i.val j| ⦄ := by
      unfold matrix.dominant_loop0_loop0
      refine index_loop _ (fun k (s : I128) => s.val = ∑ j ∈ range k, if i.val = j then R i.val j else -|R i.val j|) _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro j it it' s hj e hs
        simp only [matrix.dominant_loop0_loop0.body, e, bind_tc_ok]
        refine at_spec a m hm ha i j hi hj _ _ fun z hz => ?_
        step with product_spec l m hm hl uL i j m hi hj le_rfl as ⟨p, hp⟩
        have b := bR _ hi _ hj
        have b' := abs_le.1 b
        simp only [hR, ← hp, ← hz] at b'
        step as ⟨r, hr⟩
        have er : r.val = R i.val j.val := by simp only [hR, hr, hz, hp]
        have one : (if i = j then ok r else do let i5 ← core.num.I128.abs r; -. i5 : Result I128) ⦃ t => t.val = if i.val = j.val then R i.val j.val else -|R i.val j.val| ⦄ := by
          split
          · next c => rw [spec_ok, if_pos (by rw [c]), er]
          · next c =>
            step with size_spec r (by rw [er]; omega) as ⟨t, ht⟩
            rw [er] at ht
            have := abs_nonneg (R i.val j.val)
            step as ⟨u, hu⟩
            rw [if_neg fun h => c (UScalar.eq_of_val_eq h), hu, ht]
        step with one as ⟨t, ht⟩
        have u := abs_le.1 (sum_le (f := fun j => if i.val = j then R i.val j else -|R i.val j|) (b := 2 ^ 87) (n := j.val + 1) fun k hk => by
          have := bR _ hi k (by omega); split <;> simpa using this)
        rw [sum_range_succ, ← hs, ← ht] at u
        step as ⟨o, ho⟩
        exact ⟨_, rfl, by rw [sum_range_succ, ho, hs, ht]⟩
      · intro it it' s e h
        simp only [matrix.dominant_loop0_loop0.body, e, bind_tc_ok, spec_ok]
        exact ⟨_, rfl, by simpa using h⟩
    step with room as ⟨r, hr⟩
    refine ⟨_, rfl, ?_⟩
    rw [← add_sum_erase _ _ (mem_range.2 hi), if_pos rfl, sum_congr rfl (g := fun j => -|R i.val j|) fun j m => if_neg (ne_of_mem_erase m).symm, sum_neg_distrib] at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, IScalar.le_equiv, hr]
    exact and_congr_right fun _ => by simp [hR]
  · intro it it' x e
    simp [matrix.dominant_loop0.body, e]

theorem short_spec [Ext] {m c n G} (h : Is m c n G) : m.short ⦃ b => b = true ↔ Short (sizes c) G ⦄ := by
  unfold Short
  set k := sizes c
  have := usize_big
  obtain ⟨-, top, f28, cap, -⟩ := sizes_le c
  have er : m.rows.val = k.rows := h.size.2.1
  have eg : G.length = k.rows := h.rows.1
  rw [← er] at eg ⊢
  have hm : m.rows.val ≤ 99 := er ▸ top
  have sq : m.rows.val * m.rows.val ≤ 99 * 99 := Nat.mul_le_mul hm hm
  have fc : (k.f : ℤ) * k.cap ≤ 28 * 65536 := by exact_mod_cast Nat.mul_le_mul f28 cap
  have fc0 : 0 ≤ (k.f : ℤ) * k.cap := by positivity
  have sym i j (hi : i < m.rows.val) (hj : j < m.rows.val) : scaled k G i j = scaled k G j i := by
    have len (x : ℕ) (hx : x < m.rows.val) : G[x]!.length = n := by
      rw [getElem!_pos G _ (eg ▸ hx)]; exact (h.rows.2 _ (List.getElem_mem _)).1
    simp only [scaled, Matrix.inner, len i hi, len j hj, eq_comm (a := i)]
    rw [sum_congr rfl fun _ _ => mul_comm _ _]
  unfold matrix.Matrix.short matrix.Matrix.short_loop0
  rw [h.size.1]
  step with constants_spec c as ⟨z, z1, z2, z3⟩
  have zs : (UScalar.hcast .I128 z.slots).val = k.cap := by
    rw [UScalar.hcast_val_eq, z3]; exact bmod_small (k := 127) (by rw [abs_of_nonneg (by positivity)]; omega)
  simp only [lift, bind_tc_ok]
  have zp : z.gram.val * (UScalar.hcast .I128 z.slots).val = k.f * k.cap := by rw [z2, zs]
  step as ⟨p1, e1⟩
  step as ⟨p2, e2⟩
  step as ⟨bound, eb⟩
  have eb : bound.val = 2 ^ 14 * k.f * k.cap := by rw [eb, e2, e1, zp, mul_assoc (2 ^ 14 : ℤ)]; simp; ring
  have bb : 0 ≤ bound.val ∧ bound.val ≤ 2 ^ 14 * (28 * 65536) := by rw [eb, mul_assoc]; omega
  step as ⟨w0, hc⟩
  step as ⟨a, ha⟩
  rw [← h.size.1]
  refine spec_bind (index_loop _ (fun i (a : alloc.vec.Vec I128) => a.val.length = m.rows.val * m.rows.val ∧
      ∀ x < m.rows.val, ∀ y < m.rows.val, x < i → y < i → a.val[m.rows.val * x + y]!.val = scaled k G x y ∧ |scaled k G x y| ≤ 2 ^ 80)
    (fun a => Sq m.rows.val a.val (scaled k G) ∧ Under m.rows.val (2 ^ 80) (scaled k G)) _ _ _ (by simp) ⟨by rw [ha, List.length_replicate, hc], by simp⟩ ?_ ?_) ?_
  · intro i it it' a hi e ⟨la, I⟩
    simp only [matrix.Matrix.short_loop0.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩
    unfold matrix.Matrix.short_loop0_loop0
    refine spec_bind (index_loop _ (fun j (a : alloc.vec.Vec I128) => a.val.length = m.rows.val * m.rows.val ∧ ∀ x < m.rows.val, ∀ y < m.rows.val,
        x < i.val ∧ y < i.val ∨ x = i.val ∧ y < j ∨ y = i.val ∧ x < j → a.val[m.rows.val * x + y]!.val = scaled k G x y ∧ |scaled k G x y| ≤ 2 ^ 80)
      (fun a => a.val.length = m.rows.val * m.rows.val ∧ ∀ x < m.rows.val, ∀ y < m.rows.val, x < i.val + 1 → y < i.val + 1 →
        a.val[m.rows.val * x + y]!.val = scaled k G x y ∧ |scaled k G x y| ≤ 2 ^ 80)
      _ _ _ (by simp) ⟨la, fun x hx y hy c => I x hx y hy (by simp at c; omega) (by simp at c; omega)⟩ ?_ ?_) fun a ha => (spec_ok _).2 ⟨_, rfl, ha⟩
    · intro j it it' a hj e ⟨la, I⟩
      simp only [matrix.Matrix.short_loop0_loop0.body, e, bind_tc_ok]
      have first : (if i = j then ok bound else ok 0#i128 : Result I128) ⦃ t => t.val = if i.val = j.val then bound.val else 0 ⦄ := by
        split
        · next c => rw [if_pos (by rw [c]), spec_ok]
        · next c => rw [if_neg fun h => c (UScalar.eq_of_val_eq h), spec_ok]; rfl
      have jm : j.val < m.rows.val := by omega
      step with first as ⟨t, ht⟩
      step with row_spec h i (eg ▸ hi) as ⟨s, hs⟩
      step with row_spec h j (eg ▸ jm) as ⟨s', hs'⟩
      step with inner_spec hs hs' as ⟨p, hp⟩
      have b := abs_le.1 (inner_le hs hs')
      have t' : 0 ≤ t.val ∧ t.val ≤ 2 ^ 14 * (28 * 65536) := by rw [ht]; split <;> omega
      step as ⟨q, hq⟩
      step as ⟨d, hd⟩
      have sc : matrix.SCALE.val = 40 := by simp [matrix.SCALE]
      step as ⟨w, hw⟩
      have ew : w.val = scaled k G i.val j.val := by
        rw [hw, sc, shl128 (by rw [abs_lt]; omega), scaled, hd, hq, ht, hp, eb, mul_comm]
      have bw : |scaled k G i.val j.val| ≤ 2 ^ 80 := by rw [scaled, ← eb, ← ht, ← hp, abs_le]; omega
      have := place_lt hi jm; have := place_lt jm hi
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      step as ⟨_, back, _, hb⟩
      step as ⟨u', hu'⟩
      step as ⟨v', hv'⟩
      subst hb
      step as ⟨_, back', _, hb'⟩
      subst hb'
      refine ⟨_, rfl, by simpa using la, fun x hx y hy c => ?_⟩
      have := place_lt hx hy
      simp only [alloc.vec.Vec.set_val_eq, hv, hv', hu, hu']
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_set, List.getElem_set]
      split_ifs with c1 c2
      · obtain ⟨rfl, rfl⟩ := place_inj hi hy c1
        rw [sym _ _ hx hy]; exact ⟨ew, bw⟩
      · obtain ⟨rfl, rfl⟩ := place_inj jm hy c2
        exact ⟨ew, bw⟩
      · have n1 : ¬ (x = j.val ∧ y = i.val) := fun ⟨p, q⟩ => c1 (by rw [p, q])
        have n2 : ¬ (x = i.val ∧ y = j.val) := fun ⟨p, q⟩ => c2 (by rw [p, q])
        have := I x hx y hy (by omega); rwa [getElem!_pos _ _ (by omega)] at this
    · intro it it' a e ⟨la, I⟩
      simp only [matrix.Matrix.short_loop0_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, la, fun x hx y hy c c' => I x hx y hy (by omega)⟩
  · intro it it' a e ⟨la, I⟩
    simp only [matrix.Matrix.short_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, ⟨la, fun x hx y hy => (I x hx y hy hx hy).1⟩, fun x hx y hy => (I x hx y hy hx hy).2⟩
  · intro a ⟨s, u⟩
    refine spec_bind (factor_spec a.deref m.rows hm (A := scaled k G) (by simpa using s) u) fun o ho => ?_
    cases hf : (List.range m.rows.val).foldlM (column m.rows.val (scaled k G)) 0 <;> simp only [hf] at ho
    · subst ho; simp
    · obtain ⟨l, rfl, sl, ul⟩ := ho
      exact spec_mono (dominant_spec a.deref l.deref m.rows hm (by simpa using s) (by simpa using sl) u ul) fun b hb => by simpa using hb
theorem bounds : Bounds := by
  rintro k G n L len dom x
  have inn (i : ℕ) (hi : i < k.rows) (j : ℕ) : (Matrix.inner G[i]! G[j]! : ℝ) = ∑ c ∈ range n, (((G[i]!)[c]! : ℤ) : ℝ) * (((G[j]!)[c]! : ℤ) : ℝ) := by
    rw [Matrix.inner, len i hi]; push_cast; rfl
  have key := dominant_nonneg (n := k.rows) (fun i j => (scaled k G i j : ℝ) - ∑ e ∈ range k.rows, (L i e : ℝ) * L j e) (fun i hi j hj => by
    simp only [scaled, Int.cast_mul, Int.cast_sub, inn i hi, inn j hj, eq_comm (a := i)]
    rw [sum_congr rfl fun _ _ => mul_comm _ _, sum_congr rfl (f := fun e => (L i e : ℝ) * L j e) fun _ _ => mul_comm _ _]) (fun i hi => by exact_mod_cast dom i hi) x
  simp only [sub_mul, sum_sub_distrib] at key
  rw [square_sum k.rows k.rows fun i e => (L i e : ℝ)] at key
  have pos : 0 ≤ ∑ e ∈ range k.rows, (∑ i ∈ range k.rows, (L i e : ℝ) * x i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have whole : ∑ i ∈ range k.rows, ∑ j ∈ range k.rows, (scaled k G i j : ℝ) * x i * x j =
      2 ^ 40 * (2 ^ 14 * k.f * k.cap * ∑ r ∈ range k.rows, x r ^ 2 - 20 * ∑ c ∈ range n, (∑ r ∈ range k.rows, (((G[r]!)[c]! : ℤ) : ℝ) * x r) ^ 2) := by
    rw [← square_sum k.rows n fun i c => (((G[i]!)[c]! : ℤ) : ℝ)]
    simp only [mul_sub, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [show (2 : ℝ) ^ 40 * (2 ^ 14 * k.f * k.cap * x i ^ 2) = ∑ j ∈ range k.rows, if i = j then 2 ^ 40 * (2 ^ 14 * k.f * k.cap * x i ^ 2) else 0 by rw [sum_ite_eq, if_pos hi], ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [scaled, Int.cast_mul, Int.cast_sub, inn i (mem_range.1 hi)]
    split
    · next c => subst c; push_cast; ring
    · push_cast; ring
  rw [whole] at key
  nlinarith
end Refine.GlazeLevers.Matrix
