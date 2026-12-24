import Refine.GlazeJoined.Proof.Prove.Coin
import Refine.Glaze.Proof.Normal
/-! # The mask, the response and the verdict of a trial -/
noncomputable section
namespace Refine.GlazeJoined.Prover
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight rounded roundedUp)
open Glaze.Argument (After Fps used eval)
open glaze_proof.field (Fp)
attribute [local irreducible] Glaze.Runs
open Rust.Scalar

attribute [local irreducible] rounded power Mldsa.read
theorem sq_le (x : List ℤ) (B : ℤ) (h : ∀ v ∈ x, |v| ≤ B) : 0 ≤ Glaze.sq x ∧ Glaze.sq x ≤ x.length * B ^ 2 := by
  induction x with
  | nil => simp [Glaze.sq]
  | cons a x ih =>
    have := ih fun v m => h v (List.mem_cons_of_mem _ m)
    have ha := sq_le_sq' (abs_le.1 (h a List.mem_cons_self)).1 (abs_le.1 (h a List.mem_cons_self)).2
    simp only [Glaze.sq, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    push_cast; constructor <;> nlinarith [sq_nonneg a]
theorem test_facts {l L} (h : LayoutIs l L) : L.rows ≤ 82 ∧ 0 ≤ L.bound ∧ L.bound < 2 ^ 53 ∧ 0 ≤ L.logM ∧ L.logM < 2 ^ 102 ∧ L.bits + 215 ≤ 833 ∧
    L.block.rows = 49 ∧ L.key.rows = 76 ∧ L.bits = 533 + L.rows := by
  rcases h.known with rfl | rfl <;> simp [narrow, wide, Layout.bits]

theorem exponent_spec {l L} (h : LayoutIs l L) (g : I64) : short.exponent l.test g ⦃ r =>
    r.val = max (rounded (g.val * 2 ^ 14 * 16605880064005514135954460904090) 64 + L.logM - 16) 0 ⦄ := by
  obtain ⟨-, -, -, -, p, m⟩ := h.test
  have t := test_facts h
  have x := exponent_val
  unfold short.exponent
  simp only [lift, bind_tc_ok]
  step as ⟨i, ei⟩
  have g2 := bnd64 g
  have vi : i.val = g.val * 2 ^ 14 := by rw [ei, cast128, shl128 _ _ (by rw [abs_lt]; omega)]
  have b := abs_le.1 (rounded_abs (x := i.val * l.test.per_square.val) (B := 2 ^ 120) (s := 64) (by omega) (by rw [vi, p, abs_le]; omega))
  step with Glaze.mul_shift_spec i l.test.per_square 64#u32 (by decide) (by decide)
    (show |rounded (i.val * l.test.per_square.val) 64| < _ by rw [abs_lt]; omega) as ⟨e, ee⟩
  replace ee : e.val = rounded (i.val * l.test.per_square.val) 64 := ee
  step as ⟨j, ej⟩
  step as ⟨k, ek⟩
  have vk : k.val = 16 := by rw [ek, ej, x, shl128 _ _ (by simp)]; simp
  step as ⟨n, en⟩
  refine spec_mono (larger_spec _ _) fun r er => ?_
  rw [er, add128 _ _ (by rw [abs_lt]; omega), ee, en, vi, p, m, vk, add_sub_assoc]; rfl

theorem keep_spec {l L} (h : LayoutIs l L) {f i} (d) (g : Gives d f i) (y z : Slice I64) (hy : y.length ≤ 82 ∧ ∀ v ∈ ints y.val, |v| ≤ 2 ^ 27)
    (hz : z.length ≤ 82 ∧ ∀ v ∈ ints z.val, |v| ≤ 2 ^ 28) :
    short.keep l.test d y z ⦃ b d' => (b = true ↔ Keeps L (ints y.val) (ints z.val) f i) ∧ Gives d' f (i + 32) ⦄ := by
  obtain ⟨-, sg, bd, -⟩ := h.test
  have t := test_facts h
  have sy := sq_le _ _ hy.2; have sz := sq_le _ _ hz.2
  have ny : ((ints y.val).length : ℤ) ≤ 82 := by simpa using hy.1
  have nz : ((ints z.val).length : ℤ) ≤ 82 := by simpa using hz.1
  replace sy : 0 ≤ Glaze.sq (ints y.val) ∧ Glaze.sq (ints y.val) ≤ 82 * 2 ^ 54 := ⟨sy.1, by nlinarith⟩
  replace sz : 0 ≤ Glaze.sq (ints z.val) ∧ Glaze.sq (ints z.val) ≤ 82 * 2 ^ 56 := ⟨sz.1, by nlinarith⟩
  unfold short.keep
  simp only [lift, bind_tc_ok]
  step with squares_spec z (by omega) as ⟨n, en⟩
  have s0 := sub64 l.test.bound n (by rw [abs_lt]; omega)
  generalize core.num.I64.wrapping_sub l.test.bound n = o at s0
  have σ : l.test.sigma.val = 7873920 := sg
  have loop : short.keep_loop ⟨0#usize, z.len⟩ l.test.sigma z o ⦃ r => r.val < 0 ↔ o.val < 0 ∨ ∃ x ∈ ints z.val, 4 * sigma < |x| ⦄ := by
    unfold short.keep_loop
    refine index_loop _ (fun k r => r.val < 0 ↔ o.val < 0 ∨ ∃ x ∈ (ints z.val).take k, 4 * sigma < |x|) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro j it it' r hj e a
      have hj : j.val < z.val.length := by simpa using hj
      simp only [short.keep_loop.body, e, bind_tc_ok, lift]
      step as ⟨u, eu⟩
      step as ⟨x, ex⟩
      step as ⟨u', eu'⟩
      step as ⟨x', ex'⟩
      have bx := abs_le.1 (hz.2 x.val (by rw [ex]; exact List.mem_map_of_mem (List.getElem_mem hj)))
      refine ⟨_, rfl, ?_⟩
      rw [or_neg, or_neg, a, sub64 _ _ (by rw [abs_lt]; omega), add64 _ _ (by rw [abs_lt, ex', ← ex]; omega), List.take_add_one,
        List.getElem?_eq_getElem (by simpa using hj), ex', ← ex]
      simp only [ints, List.getElem_map, ← ex, Option.toList_some, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left,
        or_assoc, sigma, lt_abs]
      refine or_congr_right (or_congr_right ?_)
      omega
    · intro it it' r e a
      simp only [short.keep_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [List.take_of_length_le (by simp)] at a
  step with loop as ⟨o1, e1⟩
  step with squares_spec y (by omega) as ⟨m, em⟩
  have s1 := sub64 n m (by rw [abs_lt]; omega)
  step with exponent_spec h (core.num.I64.wrapping_sub n m) as ⟨e, ee⟩
  step with coin_spec d g e (by rw [ee]; exact le_max_right _ _) as ⟨k, d1, k1, g1, k2⟩
  step as ⟨s, es⟩
  have vs : s.val = if o1.val < 0 then -1 else 0 := by rw [es, shr_sign _ rfl]
  have vn := not_sign vs
  have mk := (mask_of_sign vn .U64).and_right k
  simp only [core.hint.black_box, ct.open, bind_tc_ok]
  refine (spec_ok _).2 ⟨?_, g1⟩
  have v : (k &&& IScalar.hcast .U64 (~~~s) &&& 1#u64 = 1#u64) ↔ k.val = 1 ∧ ¬ o1.val < 0 := by
    rw [UScalar.eq_equiv, and_low (k := 1) rfl, mk]
    by_cases c : o1.val < 0 <;> simp only [c, if_true, if_false, not_true, not_false_iff, and_true, and_false, iff_false]
    · decide
    · show k.val % 2 ^ 1 = 1 ↔ _; omega
  rw [decide_eq_true_iff, v, k2, e1, s0, ee, s1, en, em, bd, Keeps]
  simp only [and_assoc, not_or, not_exists, not_and, not_lt, sub_nonneg]

theorem ints_get {ty} (l : List (IScalar ty)) (i : ℕ) (h : i < l.length) : (ints l)[i]! = l[i].val := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp [ints]
theorem mem_ints {ty} (l : List (IScalar ty)) (i : ℕ) (h : i < l.length) : l[i].val ∈ ints l := List.mem_map_of_mem (List.getElem_mem h)
theorem sq_sum (x : List ℤ) : Glaze.sq x = ∑ t ∈ range x.length, x[t]! ^ 2 := by
  induction x using List.reverseRecOn with
  | nil => simp [Glaze.sq]
  | append_singleton x a ih =>
    simp only [Glaze.sq, List.map_append, List.sum_append, List.length_append, List.length_singleton, sum_range_succ] at ih ⊢
    rw [ih]; congr 1
    · exact sum_congr rfl fun t ht => by rw [getElem!_pos x t (mem_range.1 ht), getElem!_pos _ t (by simp; have := mem_range.1 ht; omega),
        List.getElem_append_left]
    · simp
theorem entry_le {x : List ℤ} {B : ℤ} (hB : 0 ≤ B) (h : Glaze.sq x ≤ B ^ 2) (t : ℕ) : |x[t]!| ≤ B := by
  by_cases c : t < x.length
  · rw [sq_sum] at h
    exact abs_le_of_sq_le_sq' ((single_le_sum (fun i _ => sq_nonneg x[i]!) (mem_range.2 c)).trans h) hB |> abs_le.2
  · rw [getElem!_neg x t c]; simpa using hB
theorem dim_val : short.DIM.val = 257 := by simp [short.DIM]
theorem respond_spec (g : Slice I16) (a : Std.Array I32 257#usize) (y z : Slice I64) (hl : z.length ≤ 82 ∧ y.length = z.length ∧ g.length = z.length * 257)
    (hg : ∀ v ∈ ints g.val, |v| ≤ 190) (ha : Glaze.sq (ints a.val) ≤ 4101 ^ 2) (hy : ∀ v ∈ ints y.val, |v| ≤ 2 ^ 27) :
    short.respond g a y z ⦃ r => ints r.val = (List.range z.length).map (fun j => (ints y.val)[j]! + ∑ t ∈ range 257, (ints g.val)[257 * j + t]! * (ints a.val)[t]!) ∧
      ∀ v ∈ ints r.val, |v| ≤ 2 ^ 28 ⦄ := by
  have D := dim_val
  have la : (ints a.val).length = 257 := by simp
  have big := usize_big
  have G (n : ℕ) : |(ints g.val)[n]!| ≤ 190 := by
    by_cases c : n < g.val.length
    · rw [ints_get _ _ c]; exact hg _ (mem_ints _ _ c)
    · rw [getElem!_neg _ n (by simpa using c)]; simp
  have A := entry_le (by norm_num) ha
  have one (j t : ℕ) : |(ints g.val)[257 * j + t]! * (ints a.val)[t]!| ≤ 190 * 4101 := by
    rw [abs_mul]; exact mul_le_mul (G _) (A _) (abs_nonneg _) (by norm_num)
  have row (j : Usize) (hj : j.val < z.length) : short.respond_loop0_loop0 ⟨0#usize, short.DIM⟩ g a j 0#i32 ⦃ v =>
      v.val = ∑ t ∈ range 257, (ints g.val)[257 * j.val + t]! * (ints a.val)[t]! ⦄ := by
    unfold short.respond_loop0_loop0
    refine index_loop _ (fun k v => v.val = ∑ t ∈ range k, (ints g.val)[257 * j.val + t]! * (ints a.val)[t]! ∧ |v.val| ≤ (k : ℤ) * (190 * 4101)) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · rintro i it it' v hi e ⟨h1, h2⟩
      simp only [short.respond_loop0_loop0.body, e, bind_tc_ok, lift]
      step as ⟨p, ep⟩
      rw [D] at ep
      step as ⟨q, eq⟩
      have hq : q.val < g.val.length := by have := hl.2.2; simp only [Slice.length] at this hj; nlinarith
      step as ⟨u, eu⟩
      step as ⟨w, ew⟩
      have o := one j.val i.val
      rw [show 257 * j.val + i.val = q.val by omega, ints_get _ _ hq, ints_get _ _ (by simp; omega), ← eu, ← ew] at o
      have m := mul32 (IScalar.cast .I32 u) w (by rw [cast32]; omega)
      rw [cast32] at m
      have o' := abs_le.1 o; have h2' := abs_le.1 h2
      have s := add32 v (core.num.I32.wrapping_mul (IScalar.cast .I32 u) w) (by rw [m, abs_lt]; omega)
      refine ⟨_, rfl, ?_, by rw [s, m, abs_le]; omega⟩
      rw [s, m, sum_range_succ, h1, show 257 * j.val + i.val = q.val by omega, ints_get _ _ hq, ints_get _ _ (by simp; omega), ← eu, ← ew]
    · rintro it it' v e h
      simp only [short.respond_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [D] at h; exact h.1⟩
  have small (j : ℕ) : |∑ t ∈ range 257, (ints g.val)[257 * j + t]! * (ints a.val)[t]!| ≤ 2 ^ 24 := by
    have c := sum_mul_sq_le_sq_mul_sq (range 257) (fun t => (ints g.val)[257 * j + t]!) fun t => (ints a.val)[t]!
    have s1 : ∑ t ∈ range 257, (ints g.val)[257 * j + t]! ^ 2 ≤ 257 * 190 ^ 2 :=
      (sum_le_card_nsmul _ _ _ fun t _ => sq_le_sq' (abs_le.1 (G _)).1 (abs_le.1 (G _)).2).trans (by simp)
    rw [sq_sum, la] at ha
    refine abs_le.2 (abs_le_of_sq_le_sq' (c.trans ((mul_le_mul s1 ha (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)).trans (by norm_num))) (by norm_num))
  unfold short.respond short.respond_loop0
  refine index_loop _ (fun k r => r.length = z.length ∧ ∀ j < k, (ints r.val)[j]! = (ints y.val)[j]! +
    ∑ t ∈ range 257, (ints g.val)[257 * j + t]! * (ints a.val)[t]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' r hj e ⟨h1, h2⟩
    have hj : j.val < z.length := by simpa using hj
    simp only [short.respond_loop0.body, e, bind_tc_ok, lift]
    step with row j hj as ⟨v, ev⟩
    have hy' : j.val < y.val.length := by have := hl.2.1; simp only [Slice.length] at this hj; omega
    step as ⟨u, eu⟩
    have bu := abs_le.1 (hy _ (eu ▸ mem_ints _ _ hy'))
    have sv := abs_le.1 (ev ▸ small j.val)
    step as ⟨r', er⟩
    refine ⟨_, rfl, by rw [er]; simpa using h1, fun n hn => ?_⟩
    have hr : j.val < r.val.length := by simp only [Slice.length] at h1 hj; omega
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with c | rfl
    · rw [← h2 n c, er]; simp [ints, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show j.val ≠ n by omega)]
    · rw [er, ints_get _ _ (by simpa using hr), ints_get _ _ hy', ← eu, ← ev, ← cast64 v, ← add64 _ _ (by rw [cast64, abs_lt]; omega)]
      simp
  · rintro it it' r e ⟨h1, h2⟩
    simp only [short.respond_loop0.body, e, bind_tc_ok]
    have eq : ints r.val = (List.range z.length).map (fun j => (ints y.val)[j]! + ∑ t ∈ range 257, (ints g.val)[257 * j + t]! * (ints a.val)[t]!) :=
      List.ext_getElem (by simpa using h1) fun n a b => by
        rw [← getElem!_pos _ n a, h2 n (by simpa using b)]; simp
    refine (spec_ok _).2 ⟨_, rfl, eq, fun v hv => ?_⟩
    rw [eq] at hv
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hv
    have hn : n < y.val.length := by have := hl.2.1; simp only [Slice.length, List.mem_range] at this hn; omega
    have := abs_le.1 (hy _ (mem_ints _ _ hn)); have := abs_le.1 (small n)
    rw [ints_get _ _ hn, abs_le]; omega

def root0 : ℕ := Nat.sqrt ((sigma ^ 2 - 256).toNat * 2 ^ 192)
theorem root0_le : root0 ≤ 7873920 * 2 ^ 96 := by rw [root0, ← Nat.lt_succ_iff, Nat.sqrt_lt']; simp [sigma]
theorem maskEntry_eq (f : Flow) (i : ℕ) : maskEntry f i =
    Glaze.Normal.standard f i >>= fun p => Glaze.Normal.round (rounded (root0 * p.1) 112) f p.2 := rfl
theorem root0_eq (x : ℕ) (h : x = (sigma ^ 2 - 256).toNat * 2 ^ 64) : Nat.sqrt (x * 2 ^ 128 + 0) = root0 := by
  rw [h, root0, add_zero, mul_assoc, ← pow_add]
attribute [local irreducible] root0 Glaze.Normal.round Glaze.Normal.standard maskEntry
theorem maskEntry_le {f i p} (h : maskEntry f i = some p) : |p.1| ≤ 2 ^ 27 := by
  rw [maskEntry_eq] at h
  obtain ⟨⟨x, j⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 h
  have b := abs_le.1 (Glaze.standard_lt e1).1
  have r := abs_le.1 (Glaze.round_le e2).1
  have q := root0_le
  generalize root0 = s at q r
  have c := abs_le.1 (rounded_abs (x := s * x) (B := 7873920 * 15 * 2 ^ 64) (s := 112) (by omega) (by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul (show (s : ℤ) ≤ 7873920 * 2 ^ 96 by omega) (abs_le.2 b) (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  generalize rounded _ _ = u at c r
  rw [roundedUp] at r
  rw [abs_le]; omega
theorem mask_runs {l L} (h : LayoutIs l L) {f i} (d) (g : Gives d f i) (r) (hr : Glaze.Normal.IsRounder r) (y : Slice I64) :
    Runs (short.mask l.test d r y) (Glaze.Argument.many y.length (maskEntry f) i) fun x p => ints x.2.val = p.1 ∧ Gives x.1 f p.2 := by
  have σ : l.test.sigma.val = 7873920 := h.test.2.1
  unfold short.mask
  simp only [lift, bind_tc_ok]
  refine Runs.step ?_
  step as ⟨a, ea⟩
  refine Runs.step ?_
  step as ⟨b, eb⟩
  refine Runs.step ?_
  step as ⟨c, ec⟩
  have vb : (IScalar.hcast .U128 b).val = (sigma ^ 2 - 256).toNat := by
    rw [IScalar.hcast_val_eq, eb, ea, σ]; simp [sigma]
  have vc : c.val = (sigma ^ 2 - 256).toNat * 2 ^ 64 := by rw [ec, vb]; simp [sigma, U128.size, U128.numBits, Nat.shiftLeft_eq]
  refine Runs.step ?_
  step as ⟨s, es⟩
  have vs : s.val = root0 := es.trans (root0_eq _ vc)
  have q : s.val ≤ 7873920 * 2 ^ 96 := vs ▸ root0_le
  clear es vc ec vb
  have vr : (UScalar.hcast .I128 s).val = s.val := by rw [Glaze.Fx.hcastI, Glaze.Fx.bmod128 (by rw [abs_lt]; omega)]
  generalize UScalar.hcast .I128 s = root at vr
  unfold short.mask_loop
  refine Runs.draws_loop _ (maskEntry f) (fun xs j (s : glaze.draw.Draw × Slice I64) => s.2.length = y.length ∧ (ints s.2.val).take xs.length = xs ∧ Gives s.1 f j)
    _ y.len _ i ⟨rfl, rfl, g⟩ ?_ ?_
  · rintro k it it' ⟨d, z⟩ xs j hk e hx ⟨h1, h2, h3⟩
    simp only [short.mask_loop.body, e, bind_tc_ok]
    rw [maskEntry_eq]
    refine Runs.bind ((Glaze.standard_runs d h3).also fun y e => (Glaze.standard_lt e).1) ?_
    rintro ⟨x, d1⟩ ⟨X, j1⟩ - ⟨⟨e1, g1⟩, bx⟩
    dsimp only at e1 g1 bx ⊢
    have n1 : glaze.normal.NORMAL_FRAC.val = 80 := by simp [glaze.normal.NORMAL_FRAC]
    have n2 : glaze.fixed.FRAC.val = 64 := by simp [glaze.fixed.FRAC]
    refine Runs.step ?_
    step as ⟨u, eu⟩
    refine Runs.step ?_
    step as ⟨w, ew⟩
    have vw : w.val = 112 := by omega
    have c := abs_le.1 (rounded_abs (x := root.val * x.val) (B := 7873920 * 15 * 2 ^ 64) (s := 112) (by omega) (by
      rw [abs_mul, vr, abs_of_nonneg (by positivity), e1]
      exact (mul_le_mul (show (s.val : ℤ) ≤ 7873920 * 2 ^ 96 by omega) bx (abs_nonneg _) (by norm_num)).trans (by norm_num)))
    refine Runs.step ?_
    step with Glaze.mul_shift_spec root x w (by omega) (by omega) (by rw [vw, abs_lt]; omega) as ⟨m, em⟩
    rw [vw] at em
    have run := Glaze.round_runs r d1 m hr (by rw [abs_lt]; omega) g1
    rw [em, vr, vs, e1] at run
    rw [← Option.map_id' (x := Glaze.Normal.round _ f j1)]
    refine Runs.map run ?_
    rintro ⟨v, d2⟩ p - ⟨e2, g2⟩
    have hz : k.val < z.val.length := by simp only [Slice.length, Slice.len_val] at h1 hk; omega
    step as ⟨z', ez⟩
    refine ⟨_, rfl, by rw [ez]; simpa using h1, ?_, g2⟩
    rw [ez, List.length_append, List.length_singleton, List.take_add_one, hx, ← h2, hx, ← e2]
    simp [ints, List.take_set_of_le, List.map_set, hz]
  · rintro it it' ⟨d, z⟩ xs j e hx ⟨h1, h2, h3⟩
    simp only [short.mask_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, h3⟩
    rw [← h2, List.take_of_length_le (by simp only [Slice.length, Slice.len_val] at h1 hx; simp; omega)]

end Refine.GlazeJoined.Prover
