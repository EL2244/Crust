import Refine.Aggregate.Proof.Layers.Arr
import Refine.Aggregate.Proof.Layers.MathShift
import Rust.AggregateVerify.Funs.OuterLincheck
open aggregate_verify.outer.keccak_layers aggregate_verify.outer.lincheck

namespace Refine.Aggregate.Layers
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Refine.Aggregate.Math.Layers Aggregate.Iop Aggregate.Iop.Keccak
variable {F E : Type} [Field E] {I : aggregate_verify.subfield.Fe F} {φ : F → E}

@[step] theorem eq_bits_spec (h : FeOk I φ) (r : Slice F) (x : Usize) (hr : r.length ≤ 32) :
    eq_bits I r x ⦃ z => φ z = eqv r.length (tab φ r.val) x.val ⦄ := by
  unfold eq_bits eq_bits_loop
  step as ⟨e0, he0⟩
  apply range_loop _ _ (fun k e => φ e = eqBits (tab φ r.val) x.val k)
  · intro it it' e he hn
    simp only [eq_bits_loop.body, hn, bind_tc_ok]
    simpa [eqBits_eq] using he
  · intro k it it' e hk he hn
    simp only [eq_bits_loop.body, hn, bind_tc_ok]
    have hk' : k.val < r.length := by simpa using hk
    have hb : k.val < System.Platform.numBits := lt_numBits (by omega)
    step as ⟨i, hi, _⟩
    step as ⟨i1, hi1, _⟩
    have hbit := bit_usize hi hi1
    split
    · rename_i c
      step with slice_get φ as ⟨t, ht⟩
      step as ⟨e1, he1⟩
      simp [eqBits, hbit.1 c, he1, he, ht]
    · rename_i c
      step with slice_get φ as ⟨t, ht⟩
      step as ⟨o, ho⟩
      step as ⟨u, hu⟩
      step as ⟨e1, he1⟩
      simp [eqBits, mt hbit.2 c, he1, he, ht, hu, ho]
  · simp
  · simpa [eqBits]

theorem eq_inner_spec (h : FeOk I φ) {N : Usize} (t : Array F N) (k n : Usize) (rk : F) (hk : k.val < 6)
    (hn : n.val = 2 ^ k.val) (hN : 2 * 2 ^ k.val ≤ N.val) :
    eq_array_loop0_loop0 I ⟨0#usize, n⟩ t k rk ⦃ u =>
      tab φ u.val = eqInner k.val (φ rk) (tab φ t.val) (2 ^ k.val) ⦄ := by
  unfold eq_array_loop0_loop0
  apply range_loop _ _ (fun m (u : Array F N) => tab φ u.val = eqInner k.val (φ rk) (tab φ t.val) m)
  · intro it it' u hu hx
    simp only [eq_array_loop0_loop0.body, hx, bind_tc_ok]
    simpa [hn] using hu
  · intro x it it' u hx hu hnext
    simp only [eq_array_loop0_loop0.body, hnext, bind_tc_ok]
    have hN' : N.val ≤ Usize.max := by scalar_tac
    step with arr_get φ as ⟨t1, h1⟩
    step as ⟨t2, h2⟩
    step with one_shl as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with arr_set φ as ⟨t3, h3⟩
    step with arr_get φ as ⟨t4, h4⟩
    step with one_shl as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step with arr_get φ as ⟨t5, h5⟩
    step as ⟨t6, h6⟩
    step with arr_set φ as ⟨a, ha⟩
    simp [eqInner, eqInnerStep, ha, h6, h5, h4, h3, h2, h1, hi3, hi2, hi1, hi, hu]
  · simp
  · simp [eqInner]

@[step] theorem eq_array_spec (h : FeOk I φ) (N : Usize) (r : Slice F) (hr : r.length ≤ 6) (hN : N.val = 2 ^ r.length) :
    eq_array N I r ⦃ t => ∀ x < N.val, tab φ t.val x = eqv r.length (tab φ r.val) x ⦄ := by
  unfold eq_array eq_array_loop0
  have hpos : 0 < N.val := hN ▸ Nat.two_pow_pos _
  step as ⟨z, hz⟩
  step as ⟨o, ho⟩
  step with arr_set φ as ⟨a, ha⟩
  apply range_loop _ _ (fun k (u : Array F N) => tab φ u.val = eqOuter (tab φ r.val) k)
  · intro it it' u hu hx
    simp only [eq_array_loop0.body, hx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun x hx => ?_⟩
    rw [hu, eqOuter_apply, if_pos (by simpa [hN] using hx)]
    simp
  · intro k it it' u hk hu hnext
    simp only [eq_array_loop0.body, hnext, bind_tc_ok]
    have hk' : k.val < r.length := by simpa using hk
    have hp : 2 * 2 ^ k.val ≤ N.val := by
      rw [hN, ← Nat.pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hk'
    step with slice_get φ as ⟨rk, h1⟩
    step with one_shl as ⟨i, hi⟩
    step with eq_inner_spec h as ⟨t1, h2⟩
    simp [eqOuter, h2, h1, hu]
  · simp
  · rw [ha, tab_repeat_zero φ _ _ hz, ho]
    funext x
    by_cases c : x = 0 <;> simp [eqOuter, eqStart, c]

@[step] theorem e_table_spec (h : FeOk I φ) (ry : Slice F) (hr : ry.length = 3) :
    e_table I ry ⦃ t => ∀ y < 8, tab φ t.val y = eqv 3 (tab φ ry.val) y ⦄ := by
  unfold e_table
  have := eq_array_spec h 8#usize ry (by omega) (by rw [hr]; rfl)
  simpa [hr] using this

@[step] theorem lam_table_spec (h : FeOk I φ) (rz : Array F 6#usize) :
    lam_table I rz ⦃ t => ∀ z < 64, tab φ t.val z = eqv 6 (tab φ rz.val) z ⦄ := by
  unfold lam_table
  have := eq_array_spec h 64#usize rz.to_slice (by simp) (by simp)
  simpa [lift] using this

@[step] theorem lam_dot_spec (h : FeOk I φ) (lam : Array F 64#usize) (w : U64) :
    lam_dot I lam w ⦃ s => φ s = ∑ z : Fin 64, tab φ lam.val z * bitOf w.val z ⦄ := by
  unfold lam_dot lam_dot_loop
  step as ⟨z0, hz0⟩
  apply range_loop _ _ (fun k s => φ s = lamDot (tab φ lam.val) w.val k)
  · intro it it' s hs hn
    simp only [lam_dot_loop.body, hn, bind_tc_ok]
    simpa [← lamDot_64] using hs
  · intro z it it' s hz hs hn
    simp only [lam_dot_loop.body, hn, bind_tc_ok]
    have hz' : z.val < 64 := by simpa using hz
    step as ⟨i, hi, _⟩
    step as ⟨i1, hi1, _⟩
    have hbit := bit_u64 hi hi1
    split
    · rename_i c
      step with arr_get φ as ⟨t, ht⟩
      step as ⟨s1, hs1⟩
      simp [lamDot, hbit.1 c, hs1, hs, ht]
    · rename_i c
      simp [lamDot, mt hbit.2 c, hs]
  · simp
  · simpa [lamDot]

theorem below_spec (h : FeOk I φ) (n : Usize) (w : Slice (Array F 2#usize)) (hw : w.length < 32) :
    aggregate_verify.outer.keccak_layers.below I n w ⦃ s => φ s = Math.Layers.below (fac φ 0 w.val) (fac φ 1 w.val) w.length n.val ⦄ := by
  have hloop : ∀ p0 a0 : F, φ p0 = 0 → φ a0 = 1 → below_loop I ⟨0#usize, w.len⟩ n w p0 a0 ⦃ p a =>
      (φ p, φ a) = belowLoop (fac φ 0 w.val) (fac φ 1 w.val) n.val w.length ⦄ := by
    intro p0 a0 hp0 ha0
    unfold below_loop
    apply range_loop _ _ (fun k (s : F × F) => (φ s.1, φ s.2) = belowLoop (fac φ 0 w.val) (fac φ 1 w.val) n.val k)
    · rintro it it' ⟨p, a⟩ hs hn
      simp only [below_loop.body, hn, bind_tc_ok]
      simpa using hs
    · rintro k it it' ⟨p, a⟩ hk hs hn
      simp only [below_loop.body, hn, bind_tc_ok]
      have hk' : k.val < w.length := by simpa using hk
      have hb : k.val < System.Platform.numBits := lt_numBits (by omega)
      have e1 : φ p = (belowLoop (fac φ 0 w.val) (fac φ 1 w.val) n.val k.val).1 := congrArg Prod.fst hs
      have e2 : φ a = (belowLoop (fac φ 0 w.val) (fac φ 1 w.val) n.val k.val).2 := congrArg Prod.snd hs
      step with slice_get (fun a : Array F 2#usize => tab φ a.val 0) as ⟨x, hx⟩
      step with arr_get φ as ⟨zero, hzero⟩
      step with slice_get (fun a : Array F 2#usize => tab φ a.val 1) as ⟨y, hy⟩
      step with arr_get φ as ⟨one, hone⟩
      have f0 : φ zero = fac φ 0 w.val k.val := hzero.trans hx
      have f1 : φ one = fac φ 1 w.val k.val := hone.trans hy
      step as ⟨i, hi, _⟩
      step as ⟨i1, hi1, _⟩
      have hbit := bit_usize hi hi1
      split
      · rename_i c
        step as ⟨t, ht⟩
        step as ⟨t1, ht1⟩
        step as ⟨p1, hp1⟩
        step as ⟨u, hu⟩
        step as ⟨a1, ha1⟩
        simp [belowLoop, hbit.1 c, hp1, ha1, hu, ht, ht1, f0, f1, e1, e2]
      · rename_i c
        step as ⟨p1, hp1⟩
        step as ⟨u, hu⟩
        step as ⟨a1, ha1⟩
        simp [belowLoop, mt hbit.2 c, hp1, ha1, hu, f0, f1, e1, e2]
    · simp
    · simp [belowLoop, hp0, ha0]
  unfold aggregate_verify.outer.keccak_layers.below
  step as ⟨p0, hp0⟩
  step as ⟨a0, ha0⟩
  step with hloop as ⟨p, a, hpa⟩
  have hb : w.len.val < System.Platform.numBits := lt_numBits (by simpa using hw)
  step as ⟨i2, hi2, _⟩
  have e1 := congrArg Prod.fst hpa
  have e2 := congrArg Prod.snd hpa
  have hl : w.len.val = w.length := by simp
  split
  · rename_i c
    have : n.val >>> w.length = 0 := by rw [← hl, ← hi2, c]; rfl
    simpa [Math.Layers.below, this] using e1
  · rename_i c
    have : n.val >>> w.length ≠ 0 := by rw [← hl, ← hi2]; exact fun e => c (UScalar.eq_of_val_eq e)
    simpa [Math.Layers.below, this] using e2

@[step] theorem bank_sum_spec [CharP E 2] (h : FeOk I φ) (banks : core.ops.range.Range Usize)
    (w : Slice (Array F 2#usize)) (hw : w.length < 32) (hb : banks.end.val ≤ 2 ^ w.length) :
    bank_sum I banks w ⦃ s =>
      φ s = ∑ b ∈ Ico banks.start.val banks.end.val, prodW (fac φ 0 w.val) (fac φ 1 w.val) w.length b ⦄ := by
  rw [← bankSum_eq _ _ hb]
  unfold bank_sum bankSum
  split
  · rename_i c
    rw [if_pos (by scalar_tac)]
    exact h.zero
  · rename_i c
    rw [if_neg (by scalar_tac)]
    step with below_spec h as ⟨a, ha⟩
    step with below_spec h as ⟨b, hb⟩
    step as ⟨s, hs⟩
    rw [hs, ha, hb]

@[step] theorem eq_factors_spec (h : FeOk I φ) (r : Slice F) :
    eq_factors I r ⦃ w => w.length = r.length ∧
      ∀ i < r.length, fac φ 0 w.val i = 1 + tab φ r.val i ∧ fac φ 1 w.val i = tab φ r.val i ⦄ := by
  unfold eq_factors eq_factors_loop
  apply range_loop _ _ (fun k (w : alloc.vec.Vec (Array F 2#usize)) => w.length = k ∧
    ∀ i < k, fac φ 0 w.val i = 1 + tab φ r.val i ∧ fac φ 1 w.val i = tab φ r.val i)
  · intro it it' w hw hn
    simp only [eq_factors_loop.body, hn, bind_tc_ok]
    simpa using hw
  · rintro k it it' w hk ⟨hl, hw⟩ hn
    simp only [eq_factors_loop.body, hn, bind_tc_ok]
    have hk' : k.val < r.length := by simpa using hk
    step with slice_get φ as ⟨t, ht⟩
    step as ⟨o, ho⟩
    step as ⟨u, hu⟩
    step with slice_get φ as ⟨t3, ht3⟩
    step as ⟨w1, hw1⟩
    refine Or.inl ⟨_, rfl, by simp [hw1, ← hl], fun i hi => ?_⟩
    have hl' : w.val.length = k.val := hl
    simp only [fac, hw1, tab_concat, hl'] at hw ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
    · simpa [Function.update_of_ne c.ne] using hw i c
    · simp [tab, Aggregate.Reader.pt, Array.make, hu, ho, ht, ht3]
  · simp
  · simp [alloc.vec.Vec.with_capacity]

theorem shift_run_spec (h : FeOk I φ) (next p : Array F 64#usize) (c : Array F 3#usize) (s lo hi : Usize)
    (hs : s.val ≤ 64) (h1 : lo.val ≤ hi.val) (h2 : hi.val ≤ 64) :
    shift_run I next p c s ⟨lo, hi⟩ ⦃ u => tab φ u.val = shiftRun (tab φ c.val 0) (tab φ c.val 1)
      (tab φ c.val 2) s.val (tab φ p.val) (tab φ next.val) lo.val (hi.val - lo.val) ⦄ := by
  unfold shift_run shift_run_loop
  apply range_loop _ _ (fun m (u : Array F 64#usize) => lo.val ≤ m ∧ tab φ u.val = shiftRun (tab φ c.val 0)
    (tab φ c.val 1) (tab φ c.val 2) s.val (tab φ p.val) (tab φ next.val) lo.val (m - lo.val))
  · intro it it' u hu hx
    simp only [shift_run_loop.body, hx, bind_tc_ok]
    simpa using hu.2
  · rintro d it it' u hd ⟨hlo, hu⟩ hnext
    simp only [shift_run_loop.body, hnext, bind_tc_ok]
    step with arr_mut φ as ⟨t, b0, ht, hb0⟩
    step with arr_get φ as ⟨t1, h1⟩
    step with arr_get φ as ⟨t2, h2⟩
    step as ⟨t3, h3⟩
    step as ⟨t4, h4⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with arr_mut φ as ⟨t5, b1, h5, hb1⟩
    step with arr_get φ as ⟨t6, h6⟩
    step with arr_get φ as ⟨t7, h7⟩
    step as ⟨t8, h8⟩
    step as ⟨t9, h9⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3, _⟩
    step as ⟨i4, hi4⟩
    step with arr_mut φ as ⟨t10, b2, h10, hb2⟩
    step with arr_get φ as ⟨t11, h11⟩
    step with arr_get φ as ⟨t12, h12⟩
    step as ⟨t13, h13⟩
    step as ⟨t14, h14⟩
    refine Or.inl ⟨_, rfl, by omega, ?_⟩
    rw [show d.val + 1 - lo.val = d.val - lo.val + 1 by omega, shiftRun, show lo.val + (d.val - lo.val) = d.val by omega,
      ← hu]
    simp only [shiftWrite, addAt, hb2, h14, h13, h12, h11, h10, hb1, h9, h8, h7, h6, h5, hb0, h4, h3, h2, h1, ht,
      hi4, hi3, hi2, hi1, hi]
  · exact h1
  · simp [shiftRun]

@[step] theorem shift_table_spec (h : FeOk I φ) (rz : Array F 6#usize) (rz2 : Slice F) (hr : 6 ≤ rz2.length) :
    shift_table I rz rz2 ⦃ p => ∀ d < 64, tab φ p.val d = shiftLoop (tab φ rz.val) (tab φ rz2.val) 6 d ⦄ := by
  unfold shift_table shift_table_loop
  step as ⟨z, hz⟩
  step as ⟨o, ho⟩
  step with arr_set φ as ⟨a, ha⟩
  apply range_loop _ _ (fun k (u : Array F 64#usize) => tab φ u.val = shiftLoop (tab φ rz.val) (tab φ rz2.val) k)
  · intro it it' u hu hx
    simp only [shift_table_loop.body, hx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun d _ => ?_⟩
    rw [hu]
    rfl
  · intro k it it' u hk hu hnext
    simp only [shift_table_loop.body, hnext, bind_tc_ok]
    have hk' : k.val < 6 := by simpa using hk
    have hp : 2 ^ k.val ≤ 32 := Nat.pow_le_pow_right (by norm_num) (show k.val ≤ 5 by omega)
    have hq : 0 < 2 ^ k.val := Nat.two_pow_pos _
    step with arr_get φ as ⟨x, hx⟩
    step with slice_get φ as ⟨y, hy⟩
    step as ⟨o1, ho1⟩
    step as ⟨t1, h1⟩
    step as ⟨c0, hc0⟩
    step as ⟨o2, ho2⟩
    step as ⟨t3, h3⟩
    step as ⟨cp, hcp⟩
    step as ⟨o3, ho3⟩
    step as ⟨t5, h5⟩
    step as ⟨cm, hcm⟩
    step with one_shl as ⟨s, hs⟩
    step as ⟨z1, hz1⟩
    step as ⟨i, hi, _⟩
    step with shift_run_spec h as ⟨n1, hn1⟩
    step with shift_run_spec h as ⟨n2, hn2⟩
    refine Or.inl ⟨_, rfl, ?_⟩
    have e0 : tab φ [c0, cp, cm] 0 = φ c0 := rfl
    have e1 : tab φ [c0, cp, cm] 1 = φ cp := rfl
    have e2 : tab φ [c0, cp, cm] 2 = φ cm := rfl
    have e3 : 64 - (65 - 2 ^ k.val) = 2 ^ k.val - 1 := by omega
    rw [hn2, hn1, tab_repeat_zero φ _ _ hz1, shiftLoop, shiftStep, ← hu]
    simp [Array.make, e0, e1, e2, e3, hc0, hcp, hcm, h1, h3, h5, ho1, ho2, ho3, hx, hy, hi, hs]
    rfl
  · simp
  · rw [ha, tab_repeat_zero φ _ _ hz, ho]
    funext x
    by_cases c : x = 0 <;> simp [shiftLoop, eqStart, c]

theorem corr_copy_spec (φ : F → E) (t : Slice F) (u : Array F 64#usize) (ht : 64 ≤ t.length) :
    corr_loop0 ⟨0#usize, 64#usize⟩ t u ⦃ v => ∀ e < 64, tab φ v.val e = tab φ t.val e ⦄ := by
  unfold corr_loop0
  apply range_loop _ _ (fun k (v : Array F 64#usize) => ∀ e < k, tab φ v.val e = tab φ t.val e)
  · intro it it' v hv hx
    simp only [corr_loop0.body, hx, bind_tc_ok]
    simpa using hv
  · intro k it it' v hk hv hnext
    simp only [corr_loop0.body, hnext, bind_tc_ok]
    have hk' : k.val < 64 := by simpa using hk
    step with slice_get φ as ⟨x, hx⟩
    step with arr_set φ as ⟨a, ha⟩
    exact Or.inl ⟨_, rfl, fill_step ha hv hx⟩
  · simp
  · simp

theorem corr_step_spec (h : FeOk I φ) (rz : Array F 6#usize) (u next : Array F 64#usize) (k s : Usize)
    (hk : k.val < 6) (hs : s.val ≤ 64) :
    corr_loop1_loop0 I ⟨0#usize, 64#usize⟩ rz u k s next ⦃ v =>
      ∀ e < 64, tab φ v.val e = corrStep (tab φ rz.val k.val) s.val (tab φ u.val) e ⦄ := by
  unfold corr_loop1_loop0
  apply range_loop _ _ (fun n (v : Array F 64#usize) =>
    ∀ e < n, tab φ v.val e = corrStep (tab φ rz.val k.val) s.val (tab φ u.val) e)
  · intro it it' v hv hx
    simp only [corr_loop1_loop0.body, hx, bind_tc_ok]
    simpa using hv
  · intro e it it' v he hv hnext
    simp only [corr_loop1_loop0.body, hnext, bind_tc_ok]
    have he' : e.val < 64 := by simpa using he
    step with arr_get φ as ⟨t, h0⟩
    step with arr_get φ as ⟨t1, h1⟩
    step with arr_get φ as ⟨t2, h2⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with arr_get φ as ⟨t3, h3⟩
    step as ⟨t4, h4⟩
    step as ⟨t5, h5⟩
    step as ⟨t6, h6⟩
    step with arr_set φ as ⟨a, ha⟩
    refine Or.inl ⟨_, rfl, fill_step ha hv ?_⟩
    simp [corrStep, h6, h5, h4, h3, h2, h1, h0, hi1, hi]
  · simp
  · simp

theorem corr_steps_spec (h : FeOk I φ) (rz : Array F 6#usize) (u : Array F 64#usize) (t : ℕ → E)
    (hu : ∀ e < 64, tab φ u.val e = t e) :
    corr_loop1 I ⟨0#usize, 6#usize⟩ rz u ⦃ v => ∀ e < 64, tab φ v.val e = corrLoop (tab φ rz.val) t 6 e ⦄ := by
  unfold corr_loop1
  apply range_loop _ _ (fun k (v : Array F 64#usize) => ∀ e < 64, tab φ v.val e = corrLoop (tab φ rz.val) t k e)
  · intro it it' v hv hx
    simp only [corr_loop1.body, hx, bind_tc_ok]
    simpa using hv
  · intro k it it' v hk hv hnext
    simp only [corr_loop1.body, hnext, bind_tc_ok]
    have hk' : k.val < 6 := by simpa using hk
    have hp : 2 ^ k.val ≤ 32 := Nat.pow_le_pow_right (by norm_num) (show k.val ≤ 5 by omega)
    step with one_shl as ⟨s, hs⟩
    step as ⟨z, hz⟩
    step with corr_step_spec h as ⟨n, hn⟩
    refine Or.inl ⟨_, rfl, fun e he => ?_⟩
    rw [hn e he, corrLoop, corrStep, corrStep, hv e he, hv _ (Nat.mod_lt _ (by norm_num)), hs]
  · simp
  · simpa [corrLoop] using hu

@[step] theorem corr_spec (h : FeOk I φ) (rz : Array F 6#usize) (t : Slice F) (ht : 64 ≤ t.length) :
    aggregate_verify.outer.lincheck.corr I rz t ⦃ p => ∀ d < 64, tab φ p.val d = Math.Layers.corr (tab φ rz.val) (tab φ t.val) d ⦄ := by
  unfold aggregate_verify.outer.lincheck.corr
  step as ⟨z, hz⟩
  step with corr_copy_spec φ as ⟨u1, h1⟩
  step with corr_steps_spec h rz u1 _ h1 as ⟨u2, h2⟩
  step as ⟨z2, hz2⟩
  unfold corr_loop2
  apply range_loop _ _ (fun k (v : Array F 64#usize) => ∀ d < k, tab φ v.val d = Math.Layers.corr (tab φ rz.val) (tab φ t.val) d)
  · intro it it' v hv hx
    simp only [corr_loop2.body, hx, bind_tc_ok]
    simpa using hv
  · intro d it it' v hd hv hnext
    simp only [corr_loop2.body, hnext, bind_tc_ok]
    have hd' : d.val < 64 := by simpa using hd
    step as ⟨i, hi, _⟩
    step as ⟨i1, hi1⟩
    step with arr_get φ as ⟨x, hx⟩
    step with arr_set φ as ⟨a, ha⟩
    refine Or.inl ⟨_, rfl, fill_step ha hv ?_⟩
    rw [hx, hi1, hi, Math.Layers.corr]
    exact h2 _ (Nat.mod_lt _ (by norm_num))
  · simp
  · simp

end Refine.Aggregate.Layers
