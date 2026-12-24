import Refine.Pingo.Proof.Shape.Load
import Refine.Pingo.Proof.Shape.Roots
/-! # The key check -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open _root_.Pingo _root_.Pingo.Squares
open _root_.Pingo.Relation (spin adjoint)
open Finset Sq Dr Wd
set_option linter.unusedSimpArgs false
namespace Sh

theorem imul (x y : I128) (h : |x.val * y.val| < 2 ^ 127) : (x * y : Result I128) ⦃ z => z.val = x.val * y.val ⦄ := by
  rw [abs_lt] at h
  exact I128.mul_spec (by generalize x.val * y.val = p at *; scalar_tac) (by generalize x.val * y.val = p at *; scalar_tac)
theorem umul (x y : U128) (h : x.val * y.val < 2 ^ 128) : (x * y : Result U128) ⦃ z => z.val = x.val * y.val ⦄ :=
  U128.mul_spec (by generalize x.val * y.val = p at *; scalar_tac)
variable {d : params.Derived} {r : Coin.Row} (h : OnRow d r)
include h
theorem variances_spec : shape.variances d.row ⦃ v => (v.val[0]!).val = variance r false ∧ (v.val[1]!).val = variance r true ⦄ := by
  have t : ∀ r ∈ Coin.rows.take 10, 0 < r.active ∧ r.active < 18 ∧ r.dev1 < 2 ^ 20 ∧ r.dev2 < 2 ^ 20 := by decide +kernel
  obtain ⟨t2, t3, t4, t5⟩ := t r h.2
  have m0 := variance_mem h false
  have m1 := variance_mem h true
  have d1 := h.1.dev1; have d2 := h.1.dev2
  unfold shape.variances
  simp only [Std.lift, bind_tc_ok]
  have a : (UScalar.hcast .I64 d.row.active).val = r.active := by
    rw [s64, h.1.active]; exact bmod_of (k := 63) rfl (by omega) (by omega)
  have p1 : 0 ≤ d.row.dev1.val * d.row.dev1.val ∧ d.row.dev1.val * d.row.dev1.val < 2 ^ 40 := by rw [d1]; constructor <;> nlinarith
  have p2 : 0 ≤ d.row.dev2.val * d.row.dev2.val ∧ d.row.dev2.val * d.row.dev2.val < 2 ^ 40 := by rw [d2]; constructor <;> nlinarith
  have c : shape.CELL.val = 5592406 := by simp [shape.CELL]
  step as ⟨i, e⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  have v1 : i1.val = variance r false := by
    rw [e1, e, a, d1, Int.tdiv_eq_ediv_of_nonneg (by positivity)]; simp [variance, sq]
  have v3 : i3.val = variance r true + 5592406 := by
    rw [e3, e2, a, d2, Int.tdiv_eq_ediv_of_nonneg (by positivity)]; simp [variance, sq]
  step as ⟨i4, e4⟩
  simp [v1, e4, v3, c]

theorem cover_spec : shape.cover d.row ⦃ c => c.val = coverOf r ⦄ := by
  obtain ⟨-, -, c0, c1, c2, c3⟩ := cover_rows r h.2
  have m0 := variance_mem h false
  have m1 := variance_mem h true
  unfold shape.cover
  step with variances_spec h as ⟨v, v0, v1⟩
  simp only [Std.lift, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have h1 : i1.val = 44783648 := by rw [h1, hi]; rfl
  have h2 : i2.val = 1440000 := by rw [h2]; rfl
  step as ⟨a, ha⟩
  step with get_spec v 0#usize (by simp) as ⟨b, hb⟩
  have va : (IScalar.cast .I128 a).val = 1440000 := by rw [Dr.up128, ha, ← h2]; rfl
  have vb : (IScalar.cast .I128 b).val = variance r false := by rw [Dr.up128, hb]; exact v0
  step with imul (IScalar.cast .I128 a) (IScalar.cast .I128 b) (by rw [va, vb, abs_lt]; constructor <;> omega) as ⟨p, hp⟩
  step as ⟨a', ha'⟩
  step with get_spec v 1#usize (by simp) as ⟨b', hb'⟩
  have va' : (IScalar.cast .I128 a').val = 44783648 := by rw [Dr.up128, ha', ← h1]; rfl
  have vb' : (IScalar.cast .I128 b').val = variance r true := by rw [Dr.up128, hb']; exact v1
  step with imul (IScalar.cast .I128 a') (IScalar.cast .I128 b') (by rw [va', vb', abs_lt]; constructor <;> omega) as ⟨p', hp'⟩
  rw [va, vb] at hp; rw [va', vb'] at hp'
  have e : decide (p ≥ p') = partOf r := by rw [partOf, ← hp, ← hp']; rfl
  rw [e]
  step with one_shl 117#i32 117 rfl (by omega) as ⟨s, hs⟩
  step with one_shl 117#i32 117 rfl (by omega) as ⟨s', hs'⟩
  have ln : params.LN2_WIDE.val = 58966440806378323534486035691038621100 := by simp [params.LN2_WIDE]
  step with Glaze.mul_shift_spec params.LN2_WIDE params.LN2_WIDE 126#u32 (by simp) (by simp) (by rw [ln]; decide +kernel) as ⟨l, hl⟩
  rw [ln] at hl
  step with Glaze.mul_div_spec s s' l (by rw [hl]; decide +kernel) (by rw [hs, hs', hl]; decide +kernel) as ⟨q, hq⟩
  have vq : q.val = square := by rw [hq, hs, hs', hl]; rfl
  have at1 : Array.index_usize v (core.convert.num.FromUsizeBool.from (partOf r)) ⦃ x => x.val = variance r (partOf r) ⦄ := by
    cases partOf r
    exacts [spec_mono (get_spec v 0#usize (by simp)) fun _ e => e ▸ v0, spec_mono (get_spec v 1#usize (by simp)) fun _ e => e ▸ v1]
  have at2 : Array.index_usize (Array.make 2#usize [i1, i2]) (core.convert.num.FromUsizeBool.from (partOf r)) ⦃ x => x.val = floorOf (partOf r) ⦄ := by
    cases partOf r
    exacts [spec_mono (get_spec _ 0#usize (by simp)) fun _ e => e ▸ h1, spec_mono (get_spec _ 1#usize (by simp)) fun _ e => e ▸ h2]
  step with at1 as ⟨x, hx⟩
  step with at1 as ⟨y, hy⟩
  step with at2 as ⟨z, hz⟩
  have b1 := variance_mem h (partOf r)
  have b2 : 0 ≤ floorOf (partOf r) := by unfold floorOf; split_ifs <;> omega
  step as ⟨u, hu⟩
  step with Glaze.mul_div_spec q (IScalar.cast .I128 x) (IScalar.cast .I128 u) (by rw [Dr.up128]; omega)
    (by rw [Dr.up128, Dr.up128, vq, hx, hu, hy, hz]; exact c3.trans (by norm_num)) as ⟨w, hw⟩
  rw [Dr.up128, Dr.up128, vq, hx, hu, hy, hz] at hw
  step as ⟨k, hk⟩
  have vk : k.val + 1 = coverOf r := by rw [hk, Int.shiftRight_eq_div_pow, hw]; rfl
  step as ⟨o, ho⟩
  omega

variable {x : Fin 11 → Fin 256 → ℤ} (hx : Ranged r x)
include hx
theorem energy_le (p : Bool) (t : Fin 256) : 8 * |energy x p t| ≤ scaleOf r ^ 2 * variance r p := by
  obtain ⟨D0, -, v0, v1, -⟩ := row_facts r h.2
  have a (j) := spin_le (hx j) (adjoint_le (hx j)) t
  have s := sq_nonneg (scaleOf r)
  have b : |energy x p t| ≤ (if p then 1572864 else 20971520) * scaleOf r ^ 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => a j).trans_eq ?_)
    cases p <;> simp only [sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero] <;> simp <;> ring
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true] at b <;> nlinarith
theorem load_le (t : Fin 128) : |load r x (scaleOf r) t| ≤ 2 ^ 118 := by
  have D0 := (row_facts r h.2).1
  have a (p : Bool) : |2 ^ 120 * energy x p (t.castLE (by omega)) / (scaleOf r ^ 2 * variance r p)| ≤ 2 ^ 117 :=
    div_le (mul_pos (by positivity) (by linarith [(variance_mem h p).1])) (by
      rw [abs_mul, abs_of_pos (by positivity)]; linarith [energy_le h hx p (t.castLE (by omega))])
  rw [load, Fintype.sum_bool]
  exact (abs_add_le _ _).trans ((add_le_add (a true) (a false)).trans (by norm_num))
theorem gAt_le (k : Fin 128) : |gAt r x (scaleOf r) k| ≤ 257 * 2 ^ 118 := div_le (by norm_num) (atRoots_le (load_le h hx) k).2

theorem after_spec {first second : Half} (D : I64) (hD : D.val = scaleOf r) (h1 : Has first fun t : Fin 128 => energy x false (t.castLE (by omega)))
    (h2 : Has second fun t : Fin 128 => energy x true (t.castLE (by omega))) : shape.after_squares d first second D ⦃ y =>
      let κ := shaped r x (scaleOf r)
      if ∃ t, 2 ^ 18 < |κ t| then y = .Err .Range else if Spread r κ then ∃ g k, y = .Ok (g, k) ∧ Has g.val (gAt r x (scaleOf r)) ∧ Has k.val κ
      else y = .Err .Pad ⦄ := by
  obtain ⟨D0, D1, -⟩ := row_facts r h.2
  have gam : shape.gamma d first second D ⦃ g => Has g.val (gAt r x (scaleOf r)) ⦄ := by
    have vD : ((IScalar.hcast .U128 D).val : ℤ) = scaleOf r := by rw [h128, hD]; omega
    have dd : scaleOf r * scaleOf r ≤ 2580480 * 2580480 := by nlinarith
    have by' (p : Bool) (u : I64) (hu : u.val = variance r p) (i : U128) (hi : i.val = (IScalar.hcast .U128 D).val * (IScalar.hcast .U128 D).val) :
        (i * IScalar.hcast .U128 u : Result U128) ⦃ b => (b.val : ℤ) = scaleOf r ^ 2 * variance r p ∧ 0 < b.val ∧ b.val < 2 ^ 100 ⦄ := by
      have m := variance_mem h p
      have vu : ((IScalar.hcast .U128 u).val : ℤ) = variance r p := by rw [h128, hu]; omega
      have vi : (i.val : ℤ) = scaleOf r * scaleOf r := by rw [hi]; push_cast; rw [vD]
      have e : ((i.val * (IScalar.hcast .U128 u).val : ℕ) : ℤ) = scaleOf r ^ 2 * variance r p := by push_cast; rw [vi, vu]; ring
      have b0 : 0 < scaleOf r ^ 2 * variance r p := mul_pos (by positivity) (by omega)
      have b1 : scaleOf r ^ 2 * variance r p < 2 ^ 100 := by nlinarith
      refine spec_mono (umul i (IScalar.hcast .U128 u) (by rw [← e] at b1; exact_mod_cast b1.trans (show (2 : ℤ) ^ 100 < 2 ^ 128 by norm_num))) fun b hb => ?_
      rw [← hb] at e; omega
    have sq : (IScalar.hcast .U128 D * IScalar.hcast .U128 D : Result U128) ⦃ i => i.val = (IScalar.hcast .U128 D).val * (IScalar.hcast .U128 D).val ⦄ :=
      umul _ _ (by zify; rw [vD]; exact dd.trans_lt (by norm_num))
    unfold shape.gamma
    step with variances_spec h as ⟨v, v0, v1⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, bind_tc_ok, Std.lift]
    step with sq as ⟨i, hi⟩
    step with get_spec v 0#usize (by simp) as ⟨u, hu⟩
    step with by' false u (hu ▸ v0) i hi as ⟨b, e, b0, b1⟩
    step with add_load_spec (out := Array.repeat 128#usize 0#i128) (o := 0) h1 (fun k => by rw [rep_get _ _ k.2]; rfl) b b0 b1 (fun t => e ▸ energy_le h hx false _) (by simp) as ⟨o, ho⟩
    step with sq as ⟨i', hi'⟩
    step with get_spec v 1#usize (by simp) as ⟨u', hu'⟩
    step with by' true u' (hu' ▸ v1) i' hi' as ⟨b', e', b0', b1'⟩
    step with add_load_spec h2 ho b' b0' b1' (fun t => e' ▸ energy_le h hx true _) (fun t => by
      rw [Pi.zero_apply, zero_add]
      exact div_le (by omega) (by rw [abs_mul, abs_of_pos (by positivity), e]; linarith [energy_le h hx false (t.castLE (by omega))])) as ⟨o', ho'⟩
    have ho' : Has o' (load r x (scaleOf r)) := fun t => by
      rw [ho' t]; simp only [load, Fintype.sum_bool, e, e', Pi.zero_apply, zero_add]; exact add_comm _ _
    exact roots_spec ho' (load_le h hx) le_rfl 120#u32 (by simp) (by simp) fun k => (gAt_le h hx k).trans_lt (by norm_num)
  obtain ⟨-, -, c0, c1, -⟩ := cover_rows r h.2
  have eg (k) : goal r x (scaleOf r) k = max (isqrt (max (gAt r x (scaleOf r) k + 512) 0 * coverOf r / 2 ^ 56) + 1) 25380159564675 := by
    rw [goal, cover_eq h.2, least_eq]; rfl
  have bs (k) : 0 ≤ max (gAt r x (scaleOf r) k + 512) 0 * coverOf r / 2 ^ 56 ∧ max (gAt r x (scaleOf r) k + 512) 0 * coverOf r / 2 ^ 56 ≤ 2 ^ 117 := by
    have := abs_le.1 (gAt_le h hx k)
    exact ⟨Int.ediv_nonneg (mul_nonneg (le_max_right _ _) c0) (by norm_num), Int.ediv_le_of_le_mul (by norm_num)
      ((mul_le_mul (show max (gAt r x (scaleOf r) k + 512) 0 ≤ 2 ^ 127 by omega) c1 c0 (by norm_num)).trans (by norm_num))⟩
  have br (k) : 0 ≤ isqrt (max (gAt r x (scaleOf r) k + 512) 0 * coverOf r / 2 ^ 56) ∧
      isqrt (max (gAt r x (scaleOf r) k + 512) 0 * coverOf r / 2 ^ 56) ≤ 2 ^ 59 := by
    obtain ⟨a, b⟩ := bs k
    generalize max (gAt r x (scaleOf r) k + 512) 0 * coverOf r / 2 ^ 56 = y at *
    have : Nat.sqrt y.toNat < 2 ^ 59 := Nat.sqrt_lt'.2 (by omega)
    rw [isqrt, Int.sqrt]; omega
  have bg (k) : |goal r x (scaleOf r) k| ≤ 2 ^ 60 := by have := br k; rw [eg, abs_le]; constructor <;> omega
  unfold shape.after_squares
  step with gam as ⟨g, hg⟩
  step with cover_spec h as ⟨c, hc⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, bind_tc_ok, kappa_val]
  have s : shape.after_squares_loop ⟨0#usize, 128#usize⟩ g c ⟨Array.repeat 128#usize 0#i128⟩ ⦃ z => Has z.val (goal r x (scaleOf r)) ⦄ := by
    unfold shape.after_squares_loop
    refine index_loop _ (fun n (z : Zero' Half) => ∀ k : Fin 128, k.val < n → (z.val.val[k.val]!).val = goal r x (scaleOf r) k) _ _ _ _ (by simp)
      (fun _ c => absurd c (Nat.not_lt_zero _)) ?_ ?_
    · rintro k it it' ⟨z⟩ hk e q
      have hk : k.val < 128 := by simpa using hk
      simp only [shape.after_squares_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new]
      step with get_spec g.val k (by simpa using hk) as ⟨u, hu⟩
      have vu : u.val = gAt r x (scaleOf r) ⟨_, hk⟩ := by rw [hu]; exact hg ⟨_, hk⟩
      have b0 := abs_le.1 (vu ▸ gAt_le h hx ⟨_, hk⟩)
      have b1 := bs ⟨_, hk⟩; have b2 := br ⟨_, hk⟩; have e' := eg ⟨_, hk⟩
      rw [← vu, ← hc] at b1 b2 e'
      step as ⟨i, hi⟩
      step with larger_spec i 0#i128 (by rw [abs_lt]; simp; constructor <;> omega) as ⟨m, hm⟩
      step as ⟨w, hw⟩
      have vw : wv w = max (u.val + 512) 0 * c.val := by rw [hw, hm, hi]
      step with down_spec w 56#u32 (by simp) (by simp) (by rw [vw]; exact abs_lt.2 ⟨lt_of_lt_of_le (by norm_num) b1.1, b1.2.trans_lt (by norm_num)⟩) as ⟨s, hs⟩
      have vs : s.val = max (u.val + 512) 0 * c.val / 2 ^ 56 := by rw [hs, vw]
      rw [← vs] at b1 b2 e'
      step as ⟨w1, h1⟩
      step with Dr.root_spec w1 (by rw [h1]; exact b1.1) (by rw [h1]; exact b1.2.trans_lt (by norm_num)) as ⟨y, hy⟩
      rw [h1] at hy; rw [← hy] at b2 e'
      step as ⟨y1, hy1⟩
      have l : shape.LEAST.val = 25380159564675 := by simp [shape.LEAST]
      step with larger_spec y1 shape.LEAST (by rw [abs_lt]; constructor <;> omega) as ⟨o, ho⟩
      step with upd_spec z k o (by simpa using hk) as ⟨z', hz⟩
      refine ⟨_, rfl, fun j hj => ?_⟩
      rw [hz, set_get _ _ _ _ (by simpa using hk)]
      split_ifs with c
      · obtain rfl : j = ⟨k.val, hk⟩ := Fin.ext c
        rw [ho, e', hy1, l]
      · exact q j (by omega)
    · intro it it' z e q
      simp only [shape.after_squares_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, fun k => q k (by simp)⟩
  step with s as ⟨z, hz⟩
  step as ⟨w, hw⟩
  step with up_spec w 158#u32 (by simp) (by rw [hw]; simp) as ⟨w1, h1⟩
  have h1 : wv w1 = 2 ^ 158 := by rw [h1, hw]; simp
  have bd (t) : |draft r x (scaleOf r) t| ≤ 2 ^ 29 := div_le (by norm_num) (by
    have := abs_le.1 (fromRoots_le bg t); rw [abs_le]; constructor <;> linarith [this.1, this.2])
  step with back_spec hz bg (by norm_num) w1 (by rw [h1]; norm_num) 159#u32 (by simp) (by simp)
    (fun t => by rw [h1]; exact (bd t).trans_lt (by norm_num)) as ⟨k, hk⟩
  rw [h1] at hk
  step with raise_spec hz (k := draft r x (scaleOf r)) hk bg bd as ⟨k1, hk1, bk⟩
  step with tested_spec h (κ := shaped r x (scaleOf r)) hk1 bk as ⟨y, hy⟩
  rw [hy]
  split_ifs <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, spec_ok]
  exacts [rfl, ⟨_, _, rfl, hg, hk1⟩, rfl]

set_option maxRecDepth 8000 in
omit hx in
theorem design_spec (rest : Slice Ints) (hl : rest.length = 11) (hr : ∀ j : Fin 11, IntsAre (rest.val[j.val]!).val (x j)) (D : I64)
    (hD : D.val = scaleOf r) : shape.design d rest D ⦃ y => let κ := shaped r x (scaleOf r)
      if ¬ Ranged r x ∨ ∃ t, 2 ^ 18 < |κ t| then y = .Err .Range else if Spread r κ then
        ∃ g k, y = .Ok (g, k) ∧ Has g.val (gAt r x (scaleOf r)) ∧ Has k.val κ else y = .Err .Pad ⦄ := by
  obtain ⟨D0, D1, -⟩ := row_facts r h.2
  have L : params.L = ok 5#usize := L_eq
  have K : params.K = ok 6#usize := K_eq
  have part (j : Usize) : (core.convert.num.FromUsizeBool.from (decide (j ≥ 5#usize))).val = (decide (5 ≤ j.val)).toNat := by
    rw [show decide (j ≥ 5#usize) = decide (5 ≤ j.val) from rfl]; cases decide (5 ≤ j.val) <;> rfl
  have row (j : Usize) (hj : j.val < 11) : Slice.index_usize rest j ⦃ a => Has a (x ⟨j.val, hj⟩) ⦄ := by
    step as ⟨a, ha⟩
    rw [ha, ← getElem!_pos rest.val _ (by scalar_tac)]; exact has_of (hr ⟨_, hj⟩)
  let Out (j : Fin 11) (t : Fin 256) : Prop := (if j.val < 5 then 128 else 32) * scaleOf r < |x j t|
  have s0 : shape.design_loop0 ⟨0#usize, 11#usize⟩ rest D 0#i64 ⦃ o => (o.val < 0 ↔ ¬ Ranged r x) ⦄ := by
    unfold shape.design_loop0
    refine index_loop _ (fun n (o : I64) => o.val < 0 ↔ ∃ j t, j.val < n ∧ Out j t) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro j it it' o hj e q
      have hj : j.val < 11 := by simpa using hj
      simp only [shape.design_loop0.body, e, bind_tc_ok]
      have m : shape.range j D ⦃ m => m.val = (if j.val < 5 then 128 else 32) * scaleOf r ⦄ := by
        unfold shape.range
        simp only [L, bind_tc_ok, Std.lift]
        step with get_spec shape.RANGE _ (by rw [part]; cases decide (5 ≤ j.val) <;> simp) as ⟨u, hu⟩
        have vu : u.val = if j.val < 5 then 128 else 32 := by
          rw [hu, part]; by_cases c : j.val < 5 <;> simp [c, shape.RANGE, not_le.2, not_lt.1]
        step with I64.mul_spec (x := u) (y := D) (by rw [vu, hD]; split_ifs <;> scalar_tac) (by rw [vu, hD]; split_ifs <;> scalar_tac) as ⟨w, hw⟩
        rw [hw, vu, hD]
      step with m as ⟨m, hm⟩
      have bm : 0 ≤ m.val ∧ m.val ≤ 2 ^ 30 := by rw [hm]; split_ifs <;> omega
      have s : shape.design_loop0_loop0 ⟨0#usize, 256#usize⟩ rest o j m ⦃ o' => (o'.val < 0 ↔ o.val < 0 ∨ ∃ t, Out ⟨_, hj⟩ t) ⦄ := by
        unfold shape.design_loop0_loop0
        refine index_loop _ (fun n (o' : I64) => o'.val < 0 ↔ o.val < 0 ∨ ∃ t : Fin 256, t.val < n ∧ Out ⟨_, hj⟩ t) _ _ _ _ (by simp) (by simp) ?_ ?_
        · intro i it it' o' hi e q
          have hi : i.val < 256 := by simpa using hi
          simp only [shape.design_loop0_loop0.body, e, bind_tc_ok, Std.lift]
          step with row j hj as ⟨a, ha⟩
          step with get_spec a i (by simpa using hi) as ⟨u, hu⟩
          step with row j hj as ⟨a', ha'⟩
          step with get_spec a' i (by simpa using hi) as ⟨u', hu'⟩
          have vu : u.val = x ⟨_, hj⟩ ⟨_, hi⟩ := by rw [hu]; exact ha ⟨_, hi⟩
          have vu' : u'.val = u.val := by rw [hu', vu]; exact ha' ⟨_, hi⟩
          have := in64 u
          have out : (core.num.I64.wrapping_sub m u).val < 0 ∨ (core.num.I64.wrapping_add m u').val < 0 ↔ Out ⟨_, hj⟩ ⟨_, hi⟩ := by
            simp only [Out]
            rw [← hm, ← vu, core.num.I64.wrapping_sub_val_eq, core.num.I64.wrapping_add_val_eq, vu', lt_abs, Int.bmod_def, Int.bmod_def]
            split_ifs <;> omega
          refine ⟨_, rfl, ?_⟩
          rw [or_neg, or_neg, out, q, or_assoc]
          refine or_congr_right ⟨?_, fun ⟨t, c, b⟩ => ?_⟩
          · rintro (⟨t, c, b⟩ | c)
            exacts [⟨t, by omega, b⟩, ⟨_, by simp, c⟩]
          · by_cases c' : t.val = i.val
            · obtain rfl : t = ⟨_, hi⟩ := Fin.ext c'
              exact .inr b
            · exact .inl ⟨t, by omega, b⟩
        · intro it it' o' e q
          simp only [shape.design_loop0_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, q.trans (or_congr_right ⟨fun ⟨t, _, b⟩ => ⟨t, b⟩, fun ⟨t, b⟩ => ⟨t, by simp, b⟩⟩)⟩
      step with s as ⟨o', ho⟩
      refine ⟨_, rfl, ?_⟩
      rw [ho, q]
      refine ⟨?_, fun ⟨k, t, c, b⟩ => ?_⟩
      · rintro (⟨k, t, c, b⟩ | ⟨t, b⟩)
        exacts [⟨k, t, by omega, b⟩, ⟨_, t, by simp, b⟩]
      · by_cases c' : k.val = j.val
        · obtain rfl : k = ⟨_, hj⟩ := Fin.ext c'
          exact .inr ⟨t, b⟩
        · exact .inl ⟨k, t, by omega, b⟩
    · intro it it' o e q
      simp only [shape.design_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, q.trans ?_⟩
      simp only [Ranged, Out, not_forall, not_le]
      exact ⟨fun ⟨j, t, _, b⟩ => ⟨j, t, b⟩, fun ⟨j, t, b⟩ => ⟨j, t, by simp, b⟩⟩
  unfold shape.design
  simp only [L, K, bind_tc_ok]
  step as ⟨n, hn⟩
  obtain rfl : n = 11#usize := UScalar.eq_of_val_eq hn
  step with s0 as ⟨o, ho⟩
  rw [show pingo.core.hint.black_box o = ok o from rfl]
  simp only [ct.open, bind_tc_ok, decide_eq_true_eq]
  by_cases hx : Ranged r x
  swap
  · rw [if_pos (show o < 0#i64 from ho.2 hx), spec_ok, if_pos (.inl hx)]
  rw [if_neg (show ¬ o < 0#i64 from fun c => ho.1 c hx)]
  have bx (j t) : |x j t| ≤ 330301440 := (hx j t).trans (by split_ifs <;> omega)
  let E (n : ℕ) (p : Bool) (t : Fin 128) : ℤ := ∑ j with j.val < n ∧ decide (5 ≤ j.val) = p, spin (x j) (adjoint (x j)) (t.castLE (by omega))
  have bE (n p t) : |E n p t| ≤ 2 ^ 100 := (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => spin_le (bx j) (adjoint_le (bx j)) _).trans
    ((nsmul_le_nsmul_left (by norm_num) (card_le_univ _)).trans (by simp)))
  have s1 (z) : shape.design_loop1 ⟨0#usize, 11#usize⟩ rest ⟨Array.repeat 2#usize (Array.repeat 128#usize 0#i128)⟩ z ⦃ s =>
      ∀ p : Bool, Has (s.val.val[p.toNat]!) (E 11 p) ⦄ := by
    unfold shape.design_loop1
    refine index_loop _ (fun n (s : Zero' (Std.Array Half 2#usize) × Zero' Poly) => ∀ p : Bool, Has (s.1.val.val[p.toNat]!) (E n p)) _ _ _ _ (by simp)
      (fun p t => by rw [rep_get _ _ (by cases p <;> simp), rep_get _ _ t.2]; simp [E]) ?_ ?_
    · rintro j it it' ⟨⟨s⟩, z⟩ hj e q
      have hj : j.val < 11 := by simpa using hj
      simp only [shape.design_loop1.body, e, bind_tc_ok, L, Std.lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new]
      have cut : shape.design_loop1_loop0 ⟨0#usize, 256#usize⟩ rest z j ⦃ y => Has y.val (x ⟨_, hj⟩) ⦄ := by
        unfold shape.design_loop1_loop0
        refine index_loop _ (fun n (y : Zero' Poly) => ∀ t : Fin 256, t.val < n → (y.val.val[t.val]!).val = x ⟨_, hj⟩ t) _ _ _ _ (by simp)
          (fun _ c => absurd c (Nat.not_lt_zero _)) ?_ ?_
        · rintro i it it' ⟨y⟩ hi e q
          have hi : i.val < 256 := by simpa using hi
          simp only [shape.design_loop1_loop0.body, e, bind_tc_ok, Std.lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new]
          step with row j hj as ⟨a, ha⟩
          step with get_spec a i (by simpa using hi) as ⟨u, hu⟩
          step with upd_spec y i (IScalar.cast .I32 u) (by simpa using hi) as ⟨y', hy⟩
          refine ⟨_, rfl, fun t ht => ?_⟩
          rw [hy, set_get _ _ _ _ (by simpa using hi)]
          split_ifs with c
          · obtain rfl : t = ⟨_, hi⟩ := Fin.ext c
            have vu : u.val = x ⟨_, hj⟩ ⟨_, hi⟩ := by rw [hu]; exact ha ⟨_, hi⟩
            rw [IScalar.cast_val_eq, vu]; exact Glaze.Rotation.bmod_small (k := 31) ((bx _ _).trans_lt (by norm_num))
          · exact q t (by omega)
        · intro it it' y e q
          simp only [shape.design_loop1_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, fun t => q t (by simp)⟩
      step with cut as ⟨y, hy⟩
      have pj := part j
      generalize core.convert.num.FromUsizeBool.from (decide (j ≥ 5#usize)) = i at *
      have li : i.val < 2 := by rw [pj]; cases decide (5 ≤ j.val) <;> simp
      step as ⟨a, back, ha, hb⟩
      rw [← getElem!_pos s.val _ (by scalar_tac), pj] at ha
      step with add_square_spec hy (bx _) (ha ▸ q _) (bE _ _) as ⟨a', ha'⟩
      refine ⟨_, rfl, fun p t => ?_⟩
      have split : E (j.val + 1) p t = E j.val p t + if decide (5 ≤ j.val) = p then spin (x ⟨_, hj⟩) (adjoint (x ⟨_, hj⟩)) (t.castLE (by omega)) else 0 := by
        simp only [E, sum_filter]
        rw [← sum_ite_eq_of_mem' univ (⟨_, hj⟩ : Fin 11) (fun k => if decide (5 ≤ k.val) = p then spin (x k) (adjoint (x k)) (t.castLE (by omega)) else 0)
          (mem_univ _), ← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        by_cases c : k = ⟨_, hj⟩
        · subst c; simp
        · have : k.val ≠ j.val := fun e => c (Fin.ext e)
          rw [if_neg c, add_zero]; exact if_congr (and_congr_left' (by omega)) rfl rfl
      dsimp only
      rw [hb, set_get _ _ _ _ (by simpa using li), split, pj]
      by_cases c : decide (5 ≤ j.val) = p
      · rw [if_pos c, if_pos (by rw [c]), ← c]; exact ha' t
      · rw [if_neg c, if_neg (fun e => c (by revert e; cases p <;> cases decide (5 ≤ j.val) <;> simp)), add_zero]; exact q p t
    · rintro it it' ⟨s, z⟩ e q
      simp only [shape.design_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, q⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, bind_tc_ok]
  step as ⟨n, hn⟩
  obtain rfl : n = 11#usize := UScalar.eq_of_val_eq hn
  step with s1 _ as ⟨s, hs⟩
  have en (p : Bool) : E 11 p = fun t : Fin 128 => energy x p (t.castLE (by omega)) := funext fun t => by simp [E, energy]
  step with get_spec s.val 0#usize (by simp) as ⟨a, ha⟩
  step with get_spec s.val 1#usize (by simp) as ⟨b, hb⟩
  refine spec_mono (after_spec h hx D hD (by rw [ha, ← en]; exact hs false) (by rw [hb, ← en]; exact hs true)) fun y hy => ?_
  dsimp only at hy ⊢
  by_cases c : ∃ t, 2 ^ 18 < |shaped r x (scaleOf r) t|
  · rw [if_pos c] at hy; rw [if_pos (.inr c)]; exact hy
  · rw [if_neg c] at hy; rw [if_neg (not_or.2 ⟨not_not.2 hx, c⟩)]; exact hy
end Sh

end Refine.Pingo
