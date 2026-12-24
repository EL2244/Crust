import Refine.Pingo.Proof.Store.Sums
/-! # The share and the rest from the sums -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read Took AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Coin (Row)
open Finset
namespace Sto
variable {d : params.Derived} {ρ : Row} {g : ramp.Ramp} (h : OnRow d ρ) (hg : ramp.Ramp.new d.row = ok (some g))
abbrev Both := zeroize.Zeroizing (alloc.vec.Vec Row64 × alloc.vec.Vec Row64)
/-- The count of classes. -/
def classes (ρ : Row) : ℕ := min (Ramp.holders ρ) ρ.active
/-- o holds the residues f and f'. -/
def Pairs (o : Both) (f f' : ℕ → ℕ → Z64) : Prop := o.val.1.val.length = 11 ∧ o.val.2.val.length = 11 ∧
  ∀ j < 11, ∀ i < 256, z (cell o.val.1.val j i) = f j i ∧ z (cell o.val.2.val j i) = f' j i
theorem Pairs.congr {o f f' e e'} (h : Pairs o f f') (c : ∀ j < 11, ∀ i < 256, f j i = e j i ∧ f' j i = e' j i) : Pairs o e e' :=
  ⟨h.1, h.2.1, fun j hj i hi => ⟨(h.2.2 j hj i hi).1.trans (c j hj i hi).1, (h.2.2 j hj i hi).2.trans (c j hj i hi).2⟩⟩
theorem betas : ∀ ρ ∈ Coin.rows.take 10, ∀ a < 4, (rampOf ρ).beta.getD a 0 < 2 ^ 20 := by decide +kernel
theorem beta_spec (g : ramp.Ramp) : core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨7#usize⟩ g.numbers.to_slice ⦃ b =>
    b.val.length = 4 ∧ ∀ a < 4, b.val[a]! = g.numbers.val[7 + a]! ⦄ := by
  step as ⟨b, e, l⟩
  exact ⟨by simp [e], fun a ha => by rw [e]; simp⟩

include h hg
theorem width_spec : ramp.Ramp.width g ⦃ w => w.val = classes ρ * 2816 ⦄ := by
  have := Rp.sizes_of ρ h.2
  unfold ramp.Ramp.width
  step with g_spec h hg as ⟨x, ex⟩
  step as ⟨y, ey⟩
  have : y.val = classes ρ := by rw [ey, core.cmp.impls.OrdUsize.min_val, ex, (numbers h hg).active, classes]
  have : classes ρ ≤ 9 := by unfold classes; omega
  simp only [size_eq, bind_tc_ok]
  step*
theorem weight_spec (k : Usize) (h1 : 0 < k.val) (h2 : k.val ≤ Ramp.holders ρ) : ramp.Ramp.weight g k ⦃ w => w.val = (rampOf ρ).weight ρ k.val ⦄ := by
  have sz := Rp.sizes_of ρ h.2
  have nm := numbers h hg
  unfold ramp.Ramp.weight ramp.Ramp.weight_loop
  step with g_spec h hg as ⟨x, ex⟩
  step with aget g.numbers 2#usize (by decide) as ⟨y, ey⟩
  have vs : (UScalar.cast .Usize y).val = (rampOf ρ).s := by
    have : y.val = (rampOf ρ).s := ey ▸ nm.s
    rw [cast_small y (by omega) (.inl rfl), this]
  simp only [lift, bind_tc_ok]
  step with beta_spec g as ⟨b, lb, hb⟩
  generalize UScalar.cast .Usize y = s at vs
  refine index_loop _ (fun n (o : I64) => o.val = ∑ a ∈ range n, (rampOf ρ).beta.getD a 0 * (k.val - 1).choose a * (Ramp.holders ρ - k.val).choose ((rampOf ρ).s - 1 - a) ∧
    o.val ≤ n * 2 ^ 36) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro a it it' o ha e ⟨h3, h4⟩
    simp only [ramp.Ramp.weight_loop.body, e, bind_tc_ok, lift, uncurry_apply_pair]
    have o0 : 0 ≤ o.val := by rw [h3]; positivity
    split
    · step as ⟨x0, e0, _⟩
      step as ⟨x1, e1, _⟩
      step as ⟨x2, e2, _⟩
      split
      · step as ⟨x3, e3, _⟩
        step with choose_spec x3 a (by scalar_tac) (by omega) as ⟨x4, e4⟩
        step as ⟨x5, e5, _⟩
        step as ⟨x6, e6, _⟩
        step as ⟨x7, e7, _⟩
        step with choose_spec x5 x7 (by scalar_tac) (by omega) as ⟨x8, e8⟩
        have b4 : x4.val ≤ 2 ^ 8 := e4 ▸ (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        have b8 : x8.val ≤ 2 ^ 8 := e8 ▸ (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        have : x4.val * x8.val ≤ 2 ^ 8 * 2 ^ 8 := Nat.mul_le_mul b4 b8
        step as ⟨c, ec⟩
        step with sget b a (by omega) as ⟨x9, e9⟩
        have v9 : x9.val = (rampOf ρ).beta.getD a.val 0 := by rw [e9, hb _ (by omega), nm.beta _ (by omega)]
        have := betas ρ h.2 a.val (by omega)
        have vc : (UScalar.cast .U64 c).val = c.val := by scalar_tac
        have : x9.val * c.val ≤ 2 ^ 20 * 2 ^ 16 := Nat.mul_le_mul (by omega) (by omega)
        step as ⟨x11, e11⟩
        · rw [vc]; scalar_tac
        rw [vc] at e11
        have v12 : (UScalar.hcast .I64 x11).val = x11.val := by
          rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
        have : a.val < 4 := by omega
        step as ⟨o', eo⟩
        refine ⟨_, rfl, ?_, by push_cast; omega⟩
        rw [eo, v12, sum_range_succ, h3, e11, ec, e4, e8, v9, e3, e5, e7, e6, ex, vs]; push_cast; ring
      · refine (spec_ok _).2 ⟨_, rfl, ?_, by push_cast; omega⟩
        rw [sum_range_succ, h3, Nat.choose_eq_zero_of_lt (k := _ - 1 - a.val) (by scalar_tac)]; simp
    · refine (spec_ok _).2 ⟨_, rfl, ?_, by push_cast; omega⟩
      rw [sum_range_succ, h3, Nat.choose_eq_zero_of_lt (k := a.val) (by scalar_tac)]; simp
  · rintro it it' o e ⟨h3, -⟩
    simp only [ramp.Ramp.weight_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h3, vs, Ramp.weight]⟩

omit h hg in
theorem class_loop (s : Slice I64) (k : Usize) (hk : 0 < k.val) (hk' : k.val ≤ 9) (ls : k.val * 2816 ≤ s.val.length) (p w : I64) (o f f') (ho : Pairs o f f') :
    ramp.Ramp.finish_loop0_loop0 ⟨0#usize, 2816#usize⟩ s o k p w ⦃ r => Pairs r (fun j i => f j i + z p * z s.val[(k.val - 1) * 2816 + (256 * j + i)]!)
      fun j i => f' j i + z w * z s.val[(k.val - 1) * 2816 + (256 * j + i)]! ⦄ := by
  unfold ramp.Ramp.finish_loop0_loop0
  refine index_loop _ (fun n (r : Both) => Pairs r (fun j i => f j i + if 256 * j + i < n then z p * z s.val[(k.val - 1) * 2816 + (256 * j + i)]! else 0)
    fun j i => f' j i + if 256 * j + i < n then z w * z s.val[(k.val - 1) * 2816 + (256 * j + i)]! else 0) _ _ _ _ (by simp) (ho.congr (by simp)) ?_ ?_
  · rintro c it it' ⟨u, v⟩ hc e ⟨h1, h2, h3⟩
    have hc' : c.val < 2816 := hc
    dsimp only at h1 h2 h3
    simp only [ramp.Ramp.finish_loop0_loop0.body, e, bind_tc_ok, lift, size_eq, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨x0, e0, _⟩
    step as ⟨x2, e2⟩
    step as ⟨x3, e3⟩
    step with sget s x3 (by rw [e3, e2, e0, Nat.sub_mul]; omega) as ⟨x, ex⟩
    step as ⟨j, ej⟩
    step with uget u j (by omega) as ⟨a, ea⟩
    step as ⟨i, ei⟩
    step with aget a i (by simp; omega) as ⟨y, ey⟩
    step as ⟨j1, ej1⟩
    step with umut u j1 (by omega) as ⟨a1, back, ea1, eb⟩
    step as ⟨i1, ei1⟩
    step as ⟨a2, ea2⟩
    step as ⟨j2, ej2⟩
    step with uget v j2 (by omega) as ⟨a3, ea3⟩
    step as ⟨i2, ei2⟩
    step with aget a3 i2 (by simp; omega) as ⟨y', ey'⟩
    step as ⟨j3, ej3⟩
    step with umut v j3 (by omega) as ⟨a4, back', ea4, eb'⟩
    step as ⟨i3, ei3⟩
    step as ⟨a5, ea5⟩
    refine ⟨_, rfl, by simpa [eb] using h1, by simpa [eb'] using h2, fun l hl t ht => ?_⟩
    dsimp only
    rw [eb, eb', ea2, ea5, ea1, ea4, cell_set _ _ _ (by omega) (by omega), cell_set _ _ _ (by omega) (by omega)]
    by_cases q : 256 * l + t = c.val
    · have := h3 l hl t ht
      rw [if_neg (by omega), if_neg (by omega), add_zero, add_zero] at this
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), z_add, z_add, z_mul, z_mul, ← this.1, ← this.2, ey, ey', ea, ea3, ex, e3, e2, e0, q,
        show j.val = l by omega, show i.val = t by omega, show j2.val = l by omega, show i2.val = t by omega]
      exact ⟨rfl, rfl⟩
    · rw [if_neg (show ¬ (l = j1.val ∧ t = i1.val) by omega), if_neg (show ¬ (l = j3.val ∧ t = i3.val) by omega)]
      simpa only [show 256 * l + t < c.val + 1 ↔ 256 * l + t < c.val by omega] using h3 l hl t ht
  · intro it it' r e h
    simp only [ramp.Ramp.finish_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.congr fun j hj i hi => by simp [show 256 * j + i < 2816 by omega]⟩

omit h hg in
theorem noise_loop (N : alloc.vec.Vec (U64 × alloc.vec.Vec Row32)) (u : Usize) (hu : u.val < N.val.length) (ln : (N.val[u.val]!).2.val.length = 11) (w : I64) (o f f')
    (ho : Pairs o f f') : ramp.Ramp.finish_loop1_loop0 ⟨0#usize, 11#usize⟩ N o u w ⦃ r =>
      Pairs r f fun j i => f' j i + z w * ((cell (N.val[u.val]!).2.val j i).val : ℤ) ⦄ := by
  unfold ramp.Ramp.finish_loop1_loop0
  refine index_loop _ (fun n (r : Both) => Pairs r f fun j i => f' j i + if j < n then z w * ((cell (N.val[u.val]!).2.val j i).val : ℤ) else 0) _ _ _ _ (by simp) (ho.congr (by simp)) ?_ ?_
  · intro j it it' r hj e hr
    have hj' : j.val < 11 := hj
    simp only [ramp.Ramp.finish_loop1_loop0.body, e, bind_tc_ok]
    unfold ramp.Ramp.finish_loop1_loop0_loop0
    refine spec_bind (index_loop _ (fun n (r : Both) => Pairs r f fun l i => f' l i + if l < j.val ∨ l = j.val ∧ i < n then z w * ((cell (N.val[u.val]!).2.val l i).val : ℤ) else 0)
      (fun r => Pairs r f fun l i => f' l i + if l < j.val + 1 then z w * ((cell (N.val[u.val]!).2.val l i).val : ℤ) else 0) _ _ _ (by simp) (hr.congr (by simp)) ?_ ?_)
      fun r h => (spec_ok _).2 ⟨_, rfl, h⟩
    · rintro i it it' ⟨a, v⟩ hi e ⟨h1, h2, h3⟩
      have hi' : i.val < 256 := hi
      dsimp only at h1 h2 h3
      simp only [ramp.Ramp.finish_loop1_loop0_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair,
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
      step with uget v j (by omega) as ⟨b, eb⟩
      step with aget b i hi as ⟨y, ey⟩
      refine spec_bind (uget N u hu) ?_
      rintro ⟨G, n⟩ en
      rw [← en] at ln h3 ⊢
      simp only [uncurry_apply_pair]
      step with uget n j (by dsimp only at ln; omega) as ⟨c, ec⟩
      step with aget c i hi as ⟨x, ex⟩
      step with umut v j (by omega) as ⟨a2, back, ea2, eb2⟩
      step as ⟨a3, ea3⟩
      refine ⟨_, rfl, h1, by simpa [eb2] using h2, fun l hl t ht => ⟨(h3 l hl t ht).1, ?_⟩⟩
      dsimp only
      rw [eb2, ea3, ea2, cell_set _ _ _ (by omega) hi']
      split
      · next q =>
        obtain ⟨rfl, rfl⟩ := q
        have := (h3 _ hl _ ht).2
        rw [if_neg (by omega), add_zero] at this
        rw [if_pos (by omega), z_add, z_mul, z_cast, ← this, ey, eb, ex, ec]; rfl
      · rw [(h3 l hl t ht).2]; congr 1; split_ifs <;> first | rfl | omega
    · intro it it' r e h
      simp only [ramp.Ramp.finish_loop1_loop0_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, h.congr fun l hl t ht => ⟨rfl, ?_⟩⟩
      congr 1; have : t < (256#usize).val := ht
      split_ifs <;> first | rfl | omega
  · intro it it' r e h
    simp only [ramp.Ramp.finish_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.congr fun j hj i hi => by simp [hj]⟩

omit h hg in
theorem round_loop (L : I64) (o : Both) (S A : ℕ → ℕ → ℤ) (ho : Pairs o (fun j i => S j i) fun j i => A j i)
    (hb : ∀ j < 11, ∀ i < 256, |S j i| < 2 ^ 62 ∧ |L.val * A j i + 2 ^ 19| < 2 ^ 63) : ramp.Ramp.finish_loop2 ⟨0#usize, 11#usize⟩ L o ⦃ r =>
      Pairs r (fun j i => S j i) fun j i => (S j i - (L.val * A j i + 2 ^ 19) / 2 ^ 20 : ℤ) ⦄ := by
  unfold ramp.Ramp.finish_loop2
  refine index_loop _ (fun n (r : Both) => Pairs r (fun j i => S j i) fun j i => if j < n then ((S j i - (L.val * A j i + 2 ^ 19) / 2 ^ 20 : ℤ) : Z64) else A j i)
    _ _ _ _ (by simp) (ho.congr (by simp)) ?_ ?_
  · intro j it it' r hj e hr
    have hj' : j.val < 11 := hj
    simp only [ramp.Ramp.finish_loop2.body, e, bind_tc_ok]
    unfold ramp.Ramp.finish_loop2_loop0
    refine spec_bind (index_loop _ (fun n (r : Both) => Pairs r (fun j i => S j i) fun l i => if l < j.val ∨ l = j.val ∧ i < n then
      ((S l i - (L.val * A l i + 2 ^ 19) / 2 ^ 20 : ℤ) : Z64) else A l i)
      (fun r => Pairs r (fun j i => S j i) fun l i => if l < j.val + 1 then ((S l i - (L.val * A l i + 2 ^ 19) / 2 ^ 20 : ℤ) : Z64) else A l i) _ _ _ (by simp) (hr.congr (by simp)) ?_ ?_)
      fun r h => (spec_ok _).2 ⟨_, rfl, h⟩
    · rintro i it it' ⟨a, v⟩ hi e ⟨h1, h2, h3⟩
      have hi' : i.val < 256 := hi
      dsimp only at h1 h2 h3
      simp only [ramp.Ramp.finish_loop2_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair,
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index, ramp.WEIGHT]
      step with uget v j (by omega) as ⟨b, eb⟩
      step with aget b i hi as ⟨y, ey⟩
      step as ⟨x4, e4, _⟩
      step as ⟨x5, e5, _⟩
      have v5 : x5.val = 2 ^ 19 := by rw [e5, e4, I64.size, I64.numBits]; decide
      step as ⟨kn, ek, _⟩
      step with uget a j (by omega) as ⟨c, ec⟩
      step with aget c i hi as ⟨x, ex⟩
      step with umut v j (by omega) as ⟨a2, back, ea2, eb2⟩
      step as ⟨a3, ea3⟩
      refine ⟨_, rfl, h1, by simpa [eb2] using h2, fun l hl t ht => ⟨(h3 l hl t ht).1, ?_⟩⟩
      dsimp only
      rw [eb2, ea3, ea2, cell_set _ _ _ (by omega) hi']
      split
      · next q =>
        obtain ⟨rfl, rfl⟩ := q
        obtain ⟨t1, t2⟩ := h3 _ hl _ ht
        rw [if_neg (by omega)] at t2
        unfold cell at t1 t2
        have := z_val (a := core.num.I64.wrapping_add (core.num.I64.wrapping_mul L y) x5) (y := L.val * A j.val i.val + 2 ^ 19)
          (by rw [z_add, z_mul, ey, eb, t2, z, z, v5]; push_cast; rfl) (hb _ hl _ ht).2
        rw [if_pos (by omega), z_sub, ex, ec, t1, z, ek, this, Int.shiftRight_eq_div_pow]; push_cast; rfl
      · rw [(h3 l hl t ht).2]; split_ifs <;> first | rfl | omega
    · intro it it' r e h
      simp only [ramp.Ramp.finish_loop2_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, h.congr fun l hl t ht => ⟨rfl, ?_⟩⟩
      have : t < (256#usize).val := ht
      split_ifs <;> first | rfl | omega
  · intro it it' r e h
    simp only [ramp.Ramp.finish_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.congr fun j hj i hi => by simp [hj]⟩

theorem finish_spec (party : Usize) (hp : party.val < 64) (act : U64) (s : Slice I64) (ls : s.val.length = classes ρ * 2816) (N : alloc.vec.Vec (U64 × alloc.vec.Vec Row32))
    (hN : ∀ y ∈ N.val, y.2.val.length = 11 ∧ y.1.val.testBit party.val ∧ 0 < pop (y.1.val &&& act.val) ∧ pop (y.1.val &&& act.val) ≤ 4) (S A : ℕ → ℕ → ℤ)
    (hS : ∀ j < 11, ∀ i < 256, (S j i : Z64) = ∑ c ∈ range (classes ρ), ((Ramp.scale ρ / (c + 1) : ℕ) : Z64) * z s.val[c * 2816 + (256 * j + i)]!)
    (hA : ∀ j < 11, ∀ i < 256, (A j i : Z64) = ∑ c ∈ range (classes ρ), ((rampOf ρ).weight ρ (c + 1) : Z64) * z s.val[c * 2816 + (256 * j + i)]! +
      (N.val.map fun y => ((rampOf ρ).beta.getD (pop (y.1.val &&& act.val) - 1) 0 : Z64) * ((cell y.2.val j i).val : ℤ)).sum)
    (hb : ∀ j < 11, ∀ i < 256, |S j i| < 2 ^ 62 ∧ |Ramp.scale ρ * A j i + 2 ^ 19| < 2 ^ 63) : ramp.Ramp.finish g party act s N ⦃ r =>
      Pairs r (fun j i => S j i) fun j i => (S j i - (Ramp.scale ρ * A j i + 2 ^ 19) / 2 ^ 20 : ℤ) ⦄ := by
  have sz := Rp.sizes_of ρ h.2
  have nm := numbers h hg
  unfold ramp.Ramp.finish
  step with g_spec h hg as ⟨x, ex⟩
  step with beta_spec g as ⟨b, lb, eb⟩
  simp only [Dr.L_eq, Dr.K_eq, Dr.eleven, bind_tc_ok, zeroize.Zeroizing.new]
  step with grid_spec (inst := core.clone.CloneI64) (fun _ => rfl) 0#i64 11#usize as ⟨u, lu, hu⟩
  step with grid_spec (inst := core.clone.CloneI64) (fun _ => rfl) 0#i64 11#usize as ⟨v, lv, hv⟩
  step as ⟨y, ey⟩
  have vy : y.val = classes ρ := by rw [ey, core.cmp.impls.OrdUsize.min_val, ex, nm.active, classes]
  have c9 : 0 < classes ρ ∧ classes ρ ≤ 9 ∧ classes ρ ≤ Ramp.holders ρ := by unfold classes; omega
  step as ⟨y1, ey1⟩
  let P (n : ℕ) (j i : ℕ) : Z64 := ∑ c ∈ range n, ((Ramp.scale ρ / (c + 1) : ℕ) : Z64) * z s.val[c * 2816 + (256 * j + i)]!
  let Q (n : ℕ) (j i : ℕ) : Z64 := ∑ c ∈ range n, ((rampOf ρ).weight ρ (c + 1) : Z64) * z s.val[c * 2816 + (256 * j + i)]!
  have one : ramp.Ramp.finish_loop0 ⟨1#usize, y1⟩ g.n g.active g.numbers g.lcm g.piece g.noise s ⟨(u, v)⟩ ⦃ r => Pairs r (P (classes ρ)) (Q (classes ρ)) ⦄ := by
    unfold ramp.Ramp.finish_loop0
    refine index_loop _ (fun n (r : Both) => 0 < n ∧ Pairs r (P (n - 1)) (Q (n - 1))) _ _ _ _ (by simp; omega)
      ⟨by simp, lu, lv, fun j hj i hi => by simp [hu j hj i hi, hv j hj i hi, P, Q, z]⟩ ?_ ?_
    · rintro k it it' r hk e ⟨h0, hr⟩
      simp only [ramp.Ramp.finish_loop0.body, e, bind_tc_ok, lift, size_eq]
      have vk : (UScalar.hcast .I64 k).val = k.val := by
        rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
      have := nm.lcm
      step as ⟨p, ep⟩
      step with weight_spec h hg k h0 (by omega) as ⟨w, ew⟩
      step with class_loop s k h0 (by omega) (by rw [ls]; exact Nat.mul_le_mul_right _ (by omega)) p w r _ _ hr as ⟨r', hr'⟩
      refine ⟨_, rfl, by omega, hr'.congr fun j _ i _ => ?_⟩
      obtain ⟨c, hc⟩ : ∃ c, k.val = c + 1 := ⟨k.val - 1, by omega⟩
      rw [vk, this, Int.tdiv_eq_ediv_of_nonneg (by omega)] at ep
      simp only [P, Q, hc, Nat.add_sub_cancel, sum_range_succ, z, ep, ew]
      exact ⟨by rw [← Int.natCast_div, Int.cast_natCast], by rw [Int.cast_natCast]⟩
    · rintro it it' r e ⟨-, hr⟩
      simp only [ramp.Ramp.finish_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [ey1, vy, Nat.add_sub_cancel] at hr⟩
  step with one as ⟨o1, h1⟩
  let R (y : U64 × alloc.vec.Vec Row32) (j i : ℕ) : Z64 := ((rampOf ρ).beta.getD (pop (y.1.val &&& act.val) - 1) 0 : Z64) * ((cell y.2.val j i).val : ℤ)
  have two : ramp.Ramp.finish_loop1 ⟨0#usize, N.len⟩ party act N b o1 ⦃ r => Pairs r (P (classes ρ)) fun j i => Q (classes ρ) j i + (N.val.map (R · j i)).sum ⦄ := by
    unfold ramp.Ramp.finish_loop1
    refine index_loop _ (fun n (r : Both) => Pairs r (P (classes ρ)) fun j i => Q (classes ρ) j i + ((N.val.take n).map (R · j i)).sum) _ _ _ _ (by simp)
      (h1.congr fun _ _ _ _ => ⟨rfl, (add_zero _).symm⟩) ?_ ?_
    · intro m it it' r hm e hr
      have hm' : m.val < N.val.length := hm
      obtain ⟨n1, n2, n3, n4⟩ := hN _ (List.getElem_mem hm')
      simp only [ramp.Ramp.finish_loop1.body, e, bind_tc_ok, lift, alloc.vec.Vec.index_slice_index, Dr.L_eq, Dr.K_eq, Dr.eleven, uncurry_apply_pair]
      have gm : alloc.vec.Vec.index_usize N m = ok N.val[m.val] := by
        obtain ⟨y, e, hy⟩ := spec_imp_exists (uget N m hm'); rw [e, hy, getElem!_pos]
      generalize hy : N.val[m.val] = y at n1 n2 n3 n4 gm
      obtain ⟨G, n⟩ := y
      simp only [gm, bind_tc_ok, uncurry_apply_pair]
      step with bit_spec G party hp as ⟨t, et⟩
      rw [if_pos (et.2 n2)]
      step with count_spec (G &&& act) as ⟨p, ep⟩
      rw [UScalar.val_and] at ep
      dsimp only at n3 n4
      have vp : (UScalar.cast .Usize p).val = p.val := by scalar_tac
      step as ⟨c, ec, _⟩
      step with sget b c (by omega) as ⟨w, ew⟩
      have vw : w.val = (rampOf ρ).beta.getD (pop (G.val &&& act.val) - 1) 0 := by rw [ew, eb _ (by omega), nm.beta _ (by omega), ec, vp, ep]
      have := betas ρ h.2 (pop (G.val &&& act.val) - 1) (by omega)
      have vw' : (UScalar.hcast .I64 w).val = w.val := by
        rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
      step with noise_loop N m hm' (by rw [getElem!_pos N.val m.val hm', hy]; exact n1) _ r _ _ hr as ⟨r', hr'⟩
      refine ⟨_, rfl, hr'.congr fun j _ i _ => ⟨rfl, ?_⟩⟩
      rw [List.take_add_one, List.getElem?_eq_getElem hm', getElem!_pos N.val m.val hm', hy, List.map_append, List.sum_append, z, vw', vw, add_assoc]
      simp only [R, Q, Option.toList_some, List.map_singleton, List.sum_singleton, Int.cast_natCast]
    · intro it it' r e hr
      simp only [ramp.Ramp.finish_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hr⟩
  step with two as ⟨o2, h2⟩
  rw [← nm.lcm] at hb ⊢
  exact round_loop g.lcm o2 S A (h2.congr fun j hj i hi => ⟨(hS j hj i hi).symm, (hA j hj i hi).symm⟩) hb

end Sto

end Refine.Pingo
