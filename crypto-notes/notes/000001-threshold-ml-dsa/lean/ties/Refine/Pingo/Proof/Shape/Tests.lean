import Refine.Pingo.Proof.Shape.Sums
import Refine.Pingo.Proof.Shape.Consts
/-! # The raise and the tests on kappa -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open _root_.Pingo _root_.Pingo.Squares
open _root_.Pingo.Relation (spin adjoint)
open Finset Sq Dr Wd
set_option linter.unusedSimpArgs false
namespace Sh

theorem cast64 (x : I128) (h : |x.val| < 2 ^ 63) : (IScalar.cast .I64 x).val = x.val := by
  rw [IScalar.cast_val_eq]; exact Glaze.Rotation.bmod_small (k := 63) h
theorem flag {x : I128} {i : U64} (hi : i.val = if x.val < 0 then 2 ^ 64 - 1 else 0) : (i != 0#u64) = true ↔ x.val < 0 := by
  simp only [bne_iff_ne, ne_eq]
  refine ⟨fun h => by_contra fun c => h (UScalar.eq_of_val_eq (by rw [hi, if_neg c]; rfl)), fun c h => ?_⟩
  rw [h, if_pos c] at hi; simp at hi
theorem one_shl (k : I32) (n : ℕ) (hk : k.val = n) (hn : n < 127) : (1#i128 <<< k : Result I128) ⦃ r => r.val = 2 ^ n ⦄ := by
  step as ⟨r, e⟩
  rw [e, show k.val.toNat = n by simp [hk]]; exact shl128 n hn

theorem raise_spec {goal kappa : Half} {g k : Fin 128 → ℤ} (hg : Has goal g) (hk : Has kappa k) (bg : ∀ t, |g t| ≤ 2 ^ 60) (bk : ∀ t, |k t| ≤ 2 ^ 29) :
    shape.raise goal kappa ⦃ r => let f := fun t => k t + if t = 0 then
      (univ.sup' univ_nonempty (fun j => g j - atRoots k j / 2 ^ 88) + 2 ^ 32) / 2 ^ 32 else 0
      Has r f ∧ ∀ t, |f t| ≤ 2 ^ 42 ⦄ := by
  have bv (j) : |atRoots k j / 2 ^ 88| ≤ 2 ^ 70 := div_le (by norm_num) ((atRoots_le bk j).2.trans (by norm_num))
  have bd (j) : |g j - atRoots k j / 2 ^ 88| ≤ 2 ^ 71 := by
    have := abs_le.1 (bv j); have := abs_le.1 (bg j); rw [abs_le]; constructor <;> omega
  unfold shape.raise
  step with roots_spec hk bk (by norm_num) 88#u32 (by simp) (by simp) (fun j => (bv j).trans_lt (by norm_num)) as ⟨v, hv⟩
  have hv : Has v.val fun j => atRoots k j / 2 ^ 88 := hv
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, bind_tc_ok, kappa_val]
  step with get_spec goal 0#usize (by simp) as ⟨a, ha⟩
  step with get_spec v.val 0#usize (by simp) as ⟨b, hb⟩
  have va : a.val = g 0 := by rw [ha]; exact hg 0
  have vb : b.val = atRoots k 0 / 2 ^ 88 := by rw [hb]; exact hv 0
  have := abs_le.1 (bd 0)
  step as ⟨l, hl⟩
  have s : shape.raise_loop ⟨1#usize, 128#usize⟩ goal v l ⦃ x => x.val = univ.sup' univ_nonempty fun j => g j - atRoots k j / 2 ^ 88 ⦄ := by
    unfold shape.raise_loop
    refine index_loop _ (fun n (x : I128) => (∀ j : Fin 128, j.val < n → g j - atRoots k j / 2 ^ 88 ≤ x.val) ∧ ∃ j, x.val = g j - atRoots k j / 2 ^ 88)
      _ _ _ _ (by simp) ⟨fun j c => ?_, 0, by omega⟩ ?_ ?_
    · obtain rfl : j = 0 := Fin.ext (by simpa using c)
      omega
    · rintro i it it' x hi e ⟨q, j0, q0⟩
      have hi : i.val < 128 := by simpa using hi
      simp only [shape.raise_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new]
      step with get_spec goal i (by simpa using hi) as ⟨a, ha⟩
      step with get_spec v.val i (by simpa using hi) as ⟨b, hb⟩
      have va : a.val = g ⟨_, hi⟩ := by rw [ha]; exact hg ⟨_, hi⟩
      have vb : b.val = atRoots k ⟨_, hi⟩ / 2 ^ 88 := by rw [hb]; exact hv ⟨_, hi⟩
      have := abs_le.1 (bd ⟨_, hi⟩); have := abs_le.1 (bd j0)
      step as ⟨d, hd⟩
      step with larger_spec x d (by rw [abs_lt]; constructor <;> omega) as ⟨y, hy⟩
      refine ⟨_, rfl, fun j c => ?_, ?_⟩
      · by_cases c' : j.val = i.val
        · obtain rfl : j = ⟨_, hi⟩ := Fin.ext c'
          omega
        · have := q j (by omega); omega
      · rcases le_total x.val d.val with c | c
        exacts [⟨⟨_, hi⟩, by omega⟩, ⟨j0, by omega⟩]
    · rintro it it' x e ⟨q, j, q0⟩
      simp only [shape.raise_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, le_antisymm (q0 ▸ le_sup' (fun j => g j - atRoots k j / 2 ^ 88) (mem_univ j)) (sup'_le _ _ fun j _ => q j (by simp))⟩
  step with s as ⟨m, hm⟩
  obtain ⟨j, -, hj⟩ := exists_mem_eq_sup' univ_nonempty fun j => g j - atRoots k j / 2 ^ 88
  have := abs_le.1 (bd j)
  rw [← hm] at hj ⊢
  step with one_shl 32#i32 32 rfl (by omega) as ⟨p, hp⟩
  step as ⟨u, hu⟩
  step as ⟨w, hw⟩
  have hw : w.val = (m.val + 2 ^ 32) / 2 ^ 32 := by rw [hw, Int.shiftRight_eq_div_pow, hu, hp]; rfl
  step with get_spec kappa 0#usize (by simp) as ⟨c, hc⟩
  have vc : c.val = k 0 := by rw [hc]; exact hk 0
  have := abs_le.1 (bk 0)
  step as ⟨y, hy⟩
  refine spec_mono (upd_spec kappa 0#usize y (by simp)) fun r e => ⟨fun t => ?_, fun t => ?_⟩
  · rw [e, set_get _ _ _ _ (by simp)]
    by_cases c : t = 0
    · subst c; simp only [if_true, Fin.val_zero, show (0#usize).val = 0 from rfl]; rw [hy, vc, hw]
    · beta_reduce; rw [if_neg c, add_zero, ← hk t]; congr 1; exact if_neg fun e => c (Fin.ext e)
  · have := abs_le.1 (bk t)
    rw [abs_le]; split_ifs <;> constructor <;> omega

theorem tested_spec {d r} (h : OnRow d r) {kappa : Half} {κ : Fin 128 → ℤ} (hk : Has kappa κ) (bk : ∀ t, |κ t| ≤ 2 ^ 42) :
    shape.tested d kappa ⦃ y => y = if ∃ t, 2 ^ 18 < |κ t| then .Err .Range else if Spread r κ then .Ok () else .Err .Pad ⦄ := by
  have most : shape.MOST ⦃ x => x.val = 2 ^ 18 ⦄ := by
    unfold shape.MOST; exact one_shl 18#i32 18 rfl (by omega)
  have s0 : shape.tested_loop0 ⟨0#usize, 128#usize⟩ kappa 0#i128 ⦃ x => (x.val < 0 ↔ ∃ t, 2 ^ 18 < |κ t|) ⦄ := by
    unfold shape.tested_loop0
    refine index_loop _ (fun n (x : I128) => x.val < 0 ↔ ∃ t : Fin 128, t.val < n ∧ 2 ^ 18 < |κ t|) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' x hi e q
      have hi : i.val < 128 := by simpa using hi
      simp only [shape.tested_loop0.body, e, bind_tc_ok, Std.lift]
      have := abs_le.1 (bk ⟨_, hi⟩)
      step with get_spec kappa i (by simpa using hi) as ⟨a, ha⟩
      have va : a.val = κ ⟨_, hi⟩ := by rw [ha]; exact hk ⟨_, hi⟩
      step with most as ⟨m, hm⟩
      step as ⟨u, hu⟩
      step with get_spec kappa i (by simpa using hi) as ⟨a', ha'⟩
      rw [← ha] at ha'; subst ha'
      step with most as ⟨m', hm'⟩
      step as ⟨w, hw⟩
      refine ⟨_, rfl, ?_⟩
      rw [or_neg, or_neg, q]
      refine ⟨?_, fun ⟨t, c, b⟩ => ?_⟩
      · rintro (⟨t, c, b⟩ | c)
        exacts [⟨t, by omega, b⟩, ⟨⟨_, hi⟩, by simp, lt_abs.2 (by omega)⟩]
      · by_cases c' : t.val = i.val
        · obtain rfl : t = ⟨_, hi⟩ := Fin.ext c'
          rw [lt_abs] at b; omega
        · exact .inl ⟨t, by omega, b⟩
    · intro it it' x e q
      simp only [shape.tested_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, q.trans ⟨fun ⟨t, _, b⟩ => ⟨t, b⟩, fun ⟨t, b⟩ => ⟨t, by simp, b⟩⟩⟩
  unfold shape.tested
  rw [kappa_val]
  step with s0 as ⟨o, ho⟩
  step with negative_spec o as ⟨b, hb⟩
  have hb := flag hb
  simp only [ct.open, bind_tc_ok]
  by_cases c2 : ∃ t, 2 ^ 18 < |κ t|
  · rw [if_pos (hb.2 (ho.2 c2)), if_pos c2]; simp
  · rw [if_neg fun c => c2 (ho.1 (hb.1 c)), if_neg c2]
    have small (t) : |κ t| ≤ 2 ^ 18 := not_lt.1 fun c => c2 ⟨t, c⟩
    have s1 : shape.tested_loop1 ⟨0#usize, 128#usize⟩ kappa ⟨Array.repeat 256#usize 0#i64⟩ ⦃ z => IntsAre z.val.val (Relation.whole κ) ⦄ := by
      unfold shape.tested_loop1
      refine index_loop _ (fun n (z : Zero' Ints) => ∀ m : Fin 256, (z.val.val[m.val]!).val = if m.val < n ∨ 256 - n < m.val then Relation.whole κ m else 0)
        _ _ _ _ (by simp) (fun m => by rw [rep_get _ _ (by simp), if_neg (by simp)]; rfl) ?_ ?_
      · rintro t it it' ⟨z⟩ ht e q
        have ht : t.val < 128 := by simpa using ht
        simp only [shape.tested_loop1.body, e, bind_tc_ok, Std.lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new]
        have := abs_le.1 (small ⟨_, ht⟩)
        step with get_spec kappa t (by simpa using ht) as ⟨u, hu⟩
        have vu : u.val = κ ⟨_, ht⟩ := by rw [hu]; exact hk ⟨_, ht⟩
        step with upd_spec z t (IScalar.cast .I64 u) (by simp; omega) as ⟨z1, h1⟩
        have a : (if t = 0#usize then (do let i ← Array.index_usize kappa 0#usize; ok (IScalar.cast .I64 i)) else
            (do let i ← Array.index_usize kappa t; let j ← -. i; ok (IScalar.cast .I64 j))) ⦃ x => x.val = if t.val = 0 then u.val else -u.val ⦄ := by
          split_ifs with c c' c'
          · subst c
            step with get_spec kappa 0#usize (by simp) as ⟨x, hx⟩
            rw [show x = u from hx.trans hu.symm]; exact cast64 _ (by rw [abs_lt]; constructor <;> omega)
          · exact absurd (congrArg (·.val) c) c'
          · exact absurd (UScalar.eq_of_val_eq c') c
          · step with get_spec kappa t (by simpa using ht) as ⟨x, hx⟩
            rw [← hu] at hx; subst hx
            step as ⟨y, hy⟩
            rw [cast64 _ (by rw [abs_lt]; constructor <;> omega), hy]
        step with a as ⟨y, hy⟩
        step as ⟨i, hi⟩
        step as ⟨j, hj⟩
        step with upd_spec z1 j y (by simp; omega) as ⟨z2, h2⟩
        refine ⟨_, rfl, fun m => ?_⟩
        have := m.2
        dsimp only at q ⊢
        rw [h2, set_get _ _ _ _ (by simp; omega), h1, set_get _ _ _ _ (by simp; omega)]
        split_ifs with c1 c2 c3 c4 c5
        · rw [hy, vu, Relation.whole]
          split_ifs with a1 a2 a2 a3 a3 <;> first | omega | (congr 1; exact Fin.ext (by simp; omega)) | (congr 2; exact Fin.ext (by simp; omega))
        · omega
        · rw [cast64 _ (by rw [abs_lt]; constructor <;> omega), vu, Relation.whole, dif_pos (by omega)]; congr 1; exact Fin.ext c3.symm
        · omega
        · rw [q, if_pos (by omega)]
        · rw [q, if_neg (by omega)]
      · intro it it' z e q
        simp only [shape.tested_loop1.body, e, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, ints_of (by simp) fun m => ?_⟩
        rw [q]; split_ifs with c
        · rfl
        · simp at c; rw [Relation.whole, dif_neg (by omega), dif_neg (by omega)]
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, bind_tc_ok, Std.lift]
    step with s1 as ⟨f, hf⟩
    set S := spin (Relation.whole κ) (Relation.whole κ) with eS
    have bS (k) : |S k| ≤ 2 ^ 44 := (spin_le (whole_le small) (whole_le small) k).trans (by norm_num)
    step with add_small_spec f.val f.val (Array.repeat 256#usize 0#i64) _ _ 0 hf hf (ints_of (Array.repeat 256#usize 0#i64).property fun k => by rw [rep_get _ _ k.2]; rfl)
      (fun i => (whole_le small i).trans_lt (by norm_num)) (fun i => (whole_le small i).trans (by norm_num))
      (fun k => by rw [Pi.zero_apply, zero_add]; exact (bS k).trans_lt (by norm_num)) as ⟨q, hq⟩
    have hq (i) (hi : i < 256) : (q.val[i]!).val = atN S i := by rw [ints_at hq i hi]; exact zero_add _
    have s2 : shape.tested_loop2 ⟨1#usize, 256#usize⟩ ⟨q⟩ 0#i128 ⦃ x => x.val = ∑ t, S t ^ 2 - S 0 ^ 2 ∧ 0 ≤ x.val ∧ x.val ≤ 2 ^ 96 ⦄ := by
      unfold shape.tested_loop2
      refine index_loop _ (fun n (x : I128) => x.val = ∑ t ∈ range n, atN S t ^ 2 - S 0 ^ 2 ∧ 0 ≤ x.val ∧ x.val ≤ n * 2 ^ 88) _ _ _ _ (by simp)
        ⟨by simp [atN], by simp, by simp⟩ ?_ ?_
      · rintro i it it' x hi e ⟨q1, q2, q3⟩
        have hi : i.val < 256 := by simpa using hi
        simp only [shape.tested_loop2.body, e, bind_tc_ok, Std.lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new]
        step with get_spec q i (by simpa using hi) as ⟨u, hu⟩
        step with get_spec q i (by simpa using hi) as ⟨u', hu'⟩
        rw [← hu] at hu'; subst hu'
        have vu : (IScalar.cast .I128 u').val = atN S i.val := by rw [Dr.up128, hu, hq _ hi]
        have p : 0 ≤ atN S i.val * atN S i.val ∧ atN S i.val * atN S i.val ≤ 2 ^ 88 := ⟨mul_self_nonneg _, by
          rw [← abs_mul_abs_self]; exact (mul_le_mul (bS _) (bS _) (abs_nonneg _) (by norm_num)).trans (by norm_num)⟩
        generalize IScalar.cast .I128 u' = y at *
        step with I128.mul_spec (x := y) (y := y) (by rw [vu]; scalar_tac) (by rw [vu]; scalar_tac) as ⟨m, hm⟩
        rw [vu] at hm
        step as ⟨z, hz⟩
        exact ⟨_, rfl, by rw [sum_range_succ, hz, hm, q1]; ring, by omega, by push_cast; omega⟩
      · rintro it it' x e ⟨q1, q2, q3⟩
        simp only [shape.tested_loop2.body, e, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, q1.trans (congrArg (· - _) ?_), q2, by simpa using q3⟩
        exact (Fin.sum_univ_eq_sum_range (fun i => atN S i ^ 2) 256).symm.trans (sum_congr rfl fun i _ => by rw [at_fin _ _ i.2])
    step with s2 as ⟨sp, e1, e2, e3⟩
    have bt := (row_facts r h.2).2.2.2.2.2.2.1
    have vb : (IScalar.cast .I128 d.b).val = r.Bt := by rw [Dr.up128, h.1.Bt]
    have pb : 0 ≤ (r.Bt : ℤ) * r.Bt ∧ (r.Bt : ℤ) * r.Bt ≤ 2 ^ 38 := ⟨by positivity, by nlinarith⟩
    generalize IScalar.cast .I128 d.b = B at *
    step with I128.mul_spec (x := B) (y := B) (by rw [vb]; scalar_tac) (by rw [vb]; scalar_tac) as ⟨bb, hbb⟩
    rw [vb] at hbb
    step with get_spec q 0#usize (by simp) as ⟨u, hu⟩
    have vu : (IScalar.cast .I128 u).val = S 0 := by rw [Dr.up128, hu]; exact hq 0 (by omega)
    have := abs_le.1 (bS 0)
    generalize IScalar.cast .I128 u = y at *
    step as ⟨m, hm⟩
    step as ⟨room, hr⟩
    step as ⟨k, hk'⟩
    have vr : room.val = r.Bt ^ 2 - 49 * S 0 := by rw [hr, hm, hbb, vu]; ring
    have r1 : 0 ≤ room.val * room.val ∧ room.val * room.val ≤ 2 ^ 102 := ⟨mul_self_nonneg _, by
      have : |room.val| ≤ 2 ^ 51 := by rw [abs_le]; constructor <;> omega
      rw [← abs_mul_abs_self]; exact (mul_le_mul this this (abs_nonneg _) (by norm_num)).trans (by norm_num)⟩
    have mul (x y : I128) (h : |x.val * y.val| < 2 ^ 127) : (core.num.I128.wrapping_mul x y).val = x.val * y.val := by
      rw [core.num.I128.wrapping_mul_val_eq]; exact Glaze.Rotation.bmod_small (k := 127) h
    have l1 := mul room room (by rw [abs_lt]; constructor <;> omega)
    have l2 := mul (core.num.I128.wrapping_mul room room) 10000#i128 (by rw [l1, abs_lt]; simp; constructor <;> omega)
    have l3 := mul sp k (by rw [hk', abs_lt]; simp; constructor <;> omega)
    rw [l1] at l2; rw [hk'] at l3
    simp only [IScalar.ofInt_val_eq] at l2
    have l4 : (core.num.I128.wrapping_sub (core.num.I128.wrapping_mul (core.num.I128.wrapping_mul room room) 10000#i128)
        (core.num.I128.wrapping_mul sp k)).val = room.val * room.val * 10000 - sp.val * 20034576 := by
      rw [core.num.I128.wrapping_sub_val_eq, l2, l3]
      exact Glaze.Rotation.bmod_small (k := 127) (by rw [abs_lt]; constructor <;> omega)
    step with negative_spec as ⟨b', hb'⟩
    have hb' := flag hb'
    rw [or_neg, l4] at hb'
    have sp' : Spread r κ ↔ ¬ (b' != 0#u64) = true := by
      rw [hb', Spread, ← e1, ← eS, ← vr]
      constructor
      · rintro ⟨a, b⟩ (c | c) <;> nlinarith
      · intro c; push Not at c; exact ⟨c.1, by nlinarith [c.2]⟩
    split_ifs with c4 c3 c3
    exacts [absurd c4 (sp'.1 c3), by simp, by simp, absurd (sp'.2 c4) c3]
end Sh

end Refine.Pingo
