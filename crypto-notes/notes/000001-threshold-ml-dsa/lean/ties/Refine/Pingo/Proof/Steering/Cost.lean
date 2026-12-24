import Refine.Pingo.Proof.Steering.Admit
import Rust.Std.SpecBits
/-! # The cost of a choice -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow
open Common (Bytes Dig Fq)
open Refine.Mldsa (Gives read)
open _root_.JointTest (Rules Chal Fit polyMul conjugate)
namespace Ch

open Finset
theorem gamma_eq : steer.GAMMA2 = ok 261888#i64 := by
  have : steer.GAMMA2 ⦃ r => r.val = 261888 ⦄ := by
    unfold steer.GAMMA2 steer.Q
    simp only [lift, bind_tc_ok]
    have : (UScalar.hcast .I64 (UScalar.cast .U64 mldsa.ring.Q)).val = 8380417 := by simp [mldsa.ring.Q, UScalar.hcast_val_eq, UScalar.cast_val_eq]
    step as ⟨a, ha⟩; step as ⟨b, hb⟩
    rw [hb, ha, this]; rfl
  obtain ⟨r, e, h⟩ := spec_imp_exists this
  rw [e, show r = 261888#i64 by scalar_tac]
theorem gamma32 : (IScalar.cast .I32 261888#i64).val = 261888 := cast_small _ _ (by simp)
/-- The cost of one value, for the reach r. -/
def costOf (r v : ℤ) : ℤ := if 0 ≤ 261888 - |v| then max (r - |(261888 - |v|)|) 0 ^ 2 else 2 * r ^ 2 - max (r - |(261888 - |v|)|) 0 ^ 2
theorem costOf_range {r : ℤ} (h0 : 0 ≤ r) (h : r ≤ 120000) (v : ℤ) : 0 ≤ costOf r v ∧ costOf r v ≤ 2 ^ 35 := by
  have a := abs_nonneg (261888 - |v|)
  have b : 0 ≤ max (r - |(261888 - |v|)|) 0 ∧ max (r - |(261888 - |v|)|) 0 ≤ r := ⟨le_max_right .., max_le (by omega) h0⟩
  unfold costOf; split_ifs <;> constructor <;> nlinarith
theorem wabs_spec (x : I32) (h : -2 ^ 31 < x.val) : core.num.I32.wrapping_abs x ⦃ r => r.val = |x.val| ⦄ := by
  refine (spec_ok _).2 ?_
  show x.bv.abs.toInt = |x.bv.toInt|
  have : x.bv ≠ BitVec.intMin 32 := fun e => by have : x.val = (BitVec.intMin 32).toInt := congrArg BitVec.toInt e; rw [BitVec.toInt_intMin] at this; simp at this; omega
  rw [BitVec.toInt_abs_eq_natAbs_of_ne_intMin this, Int.natCast_natAbs]
theorem small32 {x : ℤ} (h : |x| < 2 ^ 31) : x.bmod (2 ^ 32) = x := by rw [abs_lt] at h; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem small64 {x : ℤ} (h : |x| < 2 ^ 63) : x.bmod (2 ^ 64) = x := by rw [abs_lt] at h; exact Int.bmod_eq_of_le (by omega) (by omega)
def near' (r v : ℤ) : ℤ := max (r - |(261888 - |v|)|) 0
def signed (r v : ℤ) : ℤ := if 0 ≤ 261888 - |v| then near' r v ^ 2 else -near' r v ^ 2
def past (v : ℤ) : ℤ := if 0 ≤ 261888 - |v| then 0 else 1
theorem costOf_eq (r v : ℤ) : costOf r v = signed r v + 2 * past v * r * r := by unfold costOf signed past near'; split_ifs <;> ring
theorem near_range {r : ℤ} (h0 : 0 ≤ r) (v : ℤ) : 0 ≤ near' r v ∧ near' r v ≤ r :=
  ⟨le_max_right .., max_le (by have := abs_nonneg (261888 - |v|); omega) h0⟩
theorem signed_le {r : ℤ} (h0 : 0 ≤ r) (h : r ≤ 120000) (v : ℤ) : |signed r v| ≤ 2 ^ 34 := by
  obtain ⟨a, b⟩ := near_range h0 v
  rw [abs_le]; unfold signed; split_ifs <;> constructor <;> nlinarith

theorem max32 (x y : I32) : core.cmp.Ord.max.trait_default core.cmp.OrdI32 x y ⦃ r => r.val = max x.val y.val ⦄ := by
  step as ⟨r, e⟩
  rw [e, core.cmp.impls.OrdI32.max]
  split <;> scalar_tac
theorem score_part (T : steer.Table) (h0 : 0 ≤ T.reach.val) (hr : T.reach.val ≤ 120000) (x : Std.Array I32 64#usize) (f : ℕ → ℤ)
    (hx : ∀ i < 64, (x.val[i]!).val = f i ∧ |f i| < 2 ^ 30) (s o : I64) (hs : |s.val| ≤ 2 ^ 43) (ho : |o.val| ≤ 2 ^ 9) :
    steer.Table.hints_loop0_loop1 ⟨0#usize, 64#usize⟩ T s o x ⦃ T' s' o' => T' = T ∧
      s'.val = s.val + ∑ i ∈ range 64, signed T.reach.val (f i) ∧ o'.val = o.val + ∑ i ∈ range 64, past (f i) ⦄ := by
  unfold steer.Table.hints_loop0_loop1
  refine index_loop _ (fun k (y : I64 × I64) => y.1.val = s.val + ∑ i ∈ range k, signed T.reach.val (f i) ∧ y.2.val = o.val + ∑ i ∈ range k, past (f i) ∧
    |y.1.val| ≤ 2 ^ 43 + k * 2 ^ 34 ∧ |y.2.val| ≤ 2 ^ 9 + k) _ _ _ _ (by simp) ⟨by simp, by simp, by simpa using hs, by simpa using ho⟩ ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨h1, h2, h3, h4⟩
    have hi : i.val < 64 := hi
    dsimp only at h1 h2 h3 h4
    simp only [steer.Table.hints_loop0_loop1.body, e, bind_tc_ok, lift, gamma_eq]
    step with Mldsa.read_spec x i hi as ⟨v, hv⟩
    obtain ⟨ev, bv⟩ := hx i.val hi
    rw [← hv] at ev
    have bv' := abs_lt.1 bv
    have p0 := abs_nonneg (f i.val)
    step with wabs_spec v (by omega) as ⟨w, hw⟩
    rw [ev] at hw
    generalize hg : core.num.I32.wrapping_sub (IScalar.cast .I32 261888#i64) w = g
    have vg : g.val = 261888 - |f i.val| := by
      rw [← hg, core.num.I32.wrapping_sub_val_eq, gamma32, hw]; exact small32 (by rw [abs_lt]; omega)
    step with wabs_spec g (by omega) as ⟨u, hu⟩
    have bu : 0 ≤ u.val ∧ u.val < 2 ^ 30 + 2 ^ 18 := by rw [hu, vg]; exact ⟨abs_nonneg _, by rw [abs_lt]; omega⟩
    generalize hd : core.num.I32.wrapping_sub T.reach u = d
    have vd : d.val = T.reach.val - |(261888 - |f i.val|)| := by
      rw [← hd, core.num.I32.wrapping_sub_val_eq, ← vg, ← hu]; exact small32 (by rw [abs_lt]; omega)
    step with max32 d 0#i32 as ⟨y, hy⟩
    replace hy : y.val = near' T.reach.val (f i.val) := by rw [hy, vd]; rfl
    step as ⟨p, hp⟩
    have vp : p.val = if g.val < 0 then -1 else 0 := by rw [hp]; exact Scalar.shr_sign g rfl
    obtain ⟨n0, n1⟩ := near_range h0 (f i.val)
    have vx := Scalar.sign_xor vp y
    have c1 : (IScalar.cast .I64 y).val = y.val := cast_small _ _ (by simp; omega)
    have v9 : (core.num.I32.wrapping_sub (y ^^^ p) p).val = if g.val < 0 then -y.val else y.val := by
      rw [core.num.I32.wrapping_sub_val_eq, vx, vp]
      split_ifs
      · rw [show -y.val - 1 - -1 = -y.val by ring]; exact small32 (by rw [abs_lt]; omega)
      · rw [sub_zero]; exact small32 (by rw [abs_lt]; omega)
    have c2 : (IScalar.cast .I64 (core.num.I32.wrapping_sub (y ^^^ p) p)).val = if g.val < 0 then -y.val else y.val := by
      rw [cast_small _ _ (by rw [v9]; simp; split_ifs <;> omega), v9]
    have c3 : (IScalar.cast .I64 p).val = -past (f i.val) := by
      rw [cast_small _ _ (by rw [vp]; simp; split_ifs <;> omega), vp, past, vg]; split_ifs <;> omega
    have sl := signed_le h0 hr (f i.val)
    have m : (core.num.I64.wrapping_mul (IScalar.cast .I64 y) (IScalar.cast .I64 (core.num.I32.wrapping_sub (y ^^^ p) p))).val =
        signed T.reach.val (f i.val) := by
      have : y.val * (if g.val < 0 then -y.val else y.val) = signed T.reach.val (f i.val) := by
        rw [signed, hy, vg]; split_ifs <;> first | omega | ring
      rw [core.num.I64.wrapping_mul_val_eq, c1, c2, this]; exact small64 (by omega)
    have pl : |past (f i.val)| ≤ 1 := by unfold past; split_ifs <;> simp
    have ik : (i.val : ℤ) < 64 := by exact_mod_cast hi
    have a1 := abs_add_le a.val (signed T.reach.val (f i.val))
    have a2 := abs_add_le b.val (past (f i.val))
    have r1 : (core.num.I64.wrapping_add a (core.num.I64.wrapping_mul (IScalar.cast .I64 y) (IScalar.cast .I64 (core.num.I32.wrapping_sub (y ^^^ p) p)))).val =
        a.val + signed T.reach.val (f i.val) := by rw [core.num.I64.wrapping_add_val_eq, m]; exact small64 (by omega)
    have r2 : (core.num.I64.wrapping_sub b (IScalar.cast .I64 p)).val = b.val + past (f i.val) := by
      rw [core.num.I64.wrapping_sub_val_eq, c3, sub_neg_eq_add]; exact small64 (by omega)
    refine ⟨(_, _), rfl, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · rw [r1, sum_range_succ, h1, add_assoc]
    · rw [r2, sum_range_succ, h2, add_assoc]
    · rw [r1]; push_cast; omega
    · rw [r2]; push_cast; omega
  · rintro it it' ⟨a, b⟩ e ⟨h1, h2, -⟩
    simp only [steer.Table.hints_loop0_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, h1, h2⟩

theorem sum_le (l : List ℕ) (f : ℕ → ℤ) {B : ℤ} (h : ∀ p, |f p| ≤ B) : |(l.map f).sum| ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, List.length_cons]; have := abs_add_le (f a) (l.map f).sum; have := h a; push_cast; nlinarith

theorem add_rows (T : steer.Table) (a : ℕ → ℤ) (k : Usize) (hk : k.val < T.low.length) (ha : ∀ j, |a j| ≤ 2 ^ 12)
    (hT : ∀ n < 768, ((T.low.val[k.val]!).val[n]!).val = ext a n) (p : Slice Usize) (L : List ℕ) (hp : nats p.val = L) (hl : L.length ≤ 256)
    (hL : ∀ q ∈ L, q ≤ 512) (part : Usize) (h4 : part.val < 4) (x : Std.Array I32 64#usize) (f : ℕ → ℤ) (hx : ∀ i < 64, (x.val[i]!).val = f i ∧ |f i| ≤ 2 ^ 21) :
    steer.Table.hints_loop0_loop0 ⟨0#usize, p.len⟩ T k p part x ⦃ T' y => T' = T ∧
      ∀ i < 64, (y.val[i]!).val = f i + (L.map fun q => ext a (q + (64 * part.val + i))).sum ⦄ := by
  have big := usize_big
  have pl : p.val.length = L.length := by rw [← hp, nats, List.length_map]
  unfold steer.Table.hints_loop0_loop0
  refine index_loop _ (fun n (y : Std.Array I32 64#usize) => ∀ i < 64,
    (y.val[i]!).val = f i + ((L.take n).map fun q => ext a (q + (64 * part.val + i))).sum) _ _ _ _ (by simp) (fun i hi => by rw [(hx i hi).1]; simp) ?_ ?_
  · intro j it it' u hj e hu
    have hj : j.val < p.val.length := by simpa using hj
    have hj' : j.val < L.length := pl ▸ hj
    simp only [steer.Table.hints_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨r0, hr0⟩
    step as ⟨q, hq⟩
    have eq : q.val = L[j.val] := by rw [hq]; simp only [← hp, nats, List.getElem_map]
    have rq := hL _ (List.getElem_mem hj')
    step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨q', hq'⟩
    obtain rfl : q' = q := hq'.trans hq.symm
    step as ⟨i4, e4⟩; step as ⟨i5, e5⟩; step as ⟨i6, e6⟩
    step as ⟨row, hrow, hlen⟩
    have r0' : r0 = T.low.val[k.val]! := by rw [hr0, getElem!_pos]
    have inner : steer.Table.hints_loop0_loop0_loop0 ⟨0#usize, 64#usize⟩ u row ⦃ v => (∀ i, 0 ≤ i → i < 64 →
        (v.val[i]!).val = (u.val[i]!).val + ext a (q'.val + (64 * part.val + i))) ∧ ∀ i, i < 0 ∨ 64 ≤ i → v.val[i]! = u.val[i]! ⦄ := by
      unfold steer.Table.hints_loop0_loop0_loop0
      refine fill_loop _ (fun i (y : I32) => y.val = (u.val[i]!).val + ext a (q'.val + (64 * part.val + i))) _ _ _ (by simp) (by simp) ?_ ?_
      · intro i it it' x' _ hi e _ hx'
        have hi : i.val < 64 := hi
        simp only [steer.Table.hints_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
        step with Mldsa.read_spec x' i hi as ⟨y, hy⟩
        have il : i.val < row.val.length := by have : row.val.length = i6.val - i2.val := hlen; omega
        step as ⟨z, hz⟩
        step as ⟨w, hw⟩
        refine ⟨_, ?_, by rw [hw]⟩
        have vz : z.val = ext a (q'.val + (64 * part.val + i.val)) := by
          rw [hz, row_get hrow _ _ (by simp; omega), r0', hT _ (by omega)]; congr 1; omega
        rw [core.num.I32.wrapping_add_val_eq, hy, hx' _ (.inr le_rfl), vz]
        refine small32 ?_
        have b1 := sum_le (L.take j.val) (fun q => ext a (q + (64 * part.val + i.val))) fun _ => ext_small ha _
        have b2 := ext_small ha (q'.val + (64 * part.val + i.val))
        have b3 := (hx _ hi).2
        have : ((L.take j.val).length : ℤ) ≤ 256 := by have := List.length_take_le' j.val L; omega
        rw [hu _ hi]; rw [abs_le] at b1 b2 b3; rw [abs_lt]; omega
      · intro it it' x e; simp [steer.Table.hints_loop0_loop0_loop0.body, e]
    step with inner as ⟨v, hv, _⟩
    refine ⟨_, rfl, fun i hi => ?_⟩
    rw [hv i (Nat.zero_le _) hi, hu i hi, List.take_succ_eq_append_getElem hj', List.map_append, List.sum_append, eq]; simp [add_assoc]
  · intro it it' u e hu
    simp only [steer.Table.hints_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, rfl, fun i hi => ?_⟩
    rw [hu i hi, List.take_of_length_le (by simp [pl])]

theorem hints_spec (T : steer.Table) (h0 : 0 ≤ T.reach.val) (hr : T.reach.val ≤ 120000) (a : ℕ → ℤ) (k : Usize) (hk : k.val < T.low.length)
    (ha : ∀ j, |a j| ≤ 2 ^ 12) (hT : ∀ n < 768, ((T.low.val[k.val]!).val[n]!).val = ext a n) (p : Slice Usize) (L : List ℕ) (hp : nats p.val = L)
    (hl : L.length ≤ 256) (hL : ∀ q ∈ L, q ≤ 512) (low : Std.Array I32 256#usize) (m : ℕ → ℤ) (hm : ∀ i < 256, (low.val[i]!).val = m i ∧ |m i| ≤ 2 ^ 21) :
    steer.Table.hints T k p low ⦃ r => r.val = ∑ i ∈ range 256, costOf T.reach.val (m i + (L.map fun q => ext a (q + i)).sum) ⦄ := by
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℤ, v = fun i => m i + (L.map fun q => ext a (q + i)).sum := ⟨_, rfl⟩
  have sb (n : ℕ) : |∑ i ∈ range n, signed T.reach.val (v i)| ≤ n * 2 ^ 34 := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ fun i _ => signed_le h0 hr (v i)).trans (by simp))
  have pb (n : ℕ) : 0 ≤ ∑ i ∈ range n, past (v i) ∧ ∑ i ∈ range n, past (v i) ≤ n :=
    ⟨sum_nonneg fun i _ => by unfold past; split_ifs <;> simp,
      (sum_le_card_nsmul _ _ 1 fun i _ => by unfold past; split_ifs <;> simp).trans (by simp)⟩
  have main : steer.Table.hints_loop0 ⟨0#usize, 4#usize⟩ T k p low 0#i64 0#i64 ⦃ T' s o => T' = T ∧
      s.val = ∑ i ∈ range 256, signed T.reach.val (v i) ∧ o.val = ∑ i ∈ range 256, past (v i) ⦄ := by
    unfold steer.Table.hints_loop0
    refine index_loop _ (fun n (y : steer.Table × I64 × I64) => y.1 = T ∧ y.2.1.val = ∑ i ∈ range (64 * n), signed T.reach.val (v i) ∧
      y.2.2.val = ∑ i ∈ range (64 * n), past (v i)) _ _ _ _ (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
    · rintro j it it' ⟨T', s, o⟩ hj e ⟨rfl, h1, h2⟩
      have hj : j.val < 4 := hj
      dsimp only at h1 h2
      simp only [steer.Table.hints_loop0.body, e, bind_tc_ok, lift, Array.to_slice_mut, uncurry_apply_pair]
      step as ⟨i, e0⟩; step as ⟨i1, e1⟩; step as ⟨i2, e2⟩
      step as ⟨s1, hs1, l1⟩
      have l1' : s1.val.length = 64 := by have : s1.val.length = i2.val - i.val := l1; omega
      step with core.slice.Slice.copy_from_slice.step_spec _ (Std.Array.repeat 64#usize 0#i32).to_slice s1 (by simp [l1']) as ⟨s2, hs2⟩
      have xv (t : ℕ) (ht : t < 64) : (((Std.Array.repeat 64#usize 0#i32).from_slice s2).val[t]!).val = m (64 * j.val + t) := by
        rw [Array.from_slice_val _ _ (by rw [hs2]; exact l1'), hs2, getElem!_pos _ _ (by omega), row_get hs1 _ _ (by simp; omega), e0]
        exact (hm _ (by omega)).1
      step with add_rows T' a k hk ha hT p L hp hl hL j hj _ (fun t => m (64 * j.val + t)) (fun t ht => ⟨xv t ht, (hm _ (by omega)).2⟩) as ⟨T1, x2, g1, g2⟩
      subst g1
      have jj : (j.val : ℤ) < 4 := by exact_mod_cast hj
      step with score_part T1 h0 hr x2 (fun t => v (64 * j.val + t)) (fun t ht => ⟨by rw [g2 t ht, hv], by
          have b1 := sum_le L (fun q => ext a (q + (64 * j.val + t))) fun _ => ext_small ha _
          have b2 := (hm (64 * j.val + t) (by omega)).2
          have : (L.length : ℤ) ≤ 256 := by omega
          rw [hv]; dsimp only; rw [abs_le] at b1 b2; rw [abs_lt]; omega⟩) s o
        (by have := sb (64 * j.val); rw [h1]; push_cast at this; omega)
        (by have := pb (64 * j.val); rw [h2, abs_le]; push_cast at this; omega) as ⟨T2, s', o', f1, f2, f3⟩
      exact ⟨(_, _, _), rfl, f1, by rw [Nat.mul_succ, sum_range_add, ← h1, f2], by rw [Nat.mul_succ, sum_range_add, ← h2, f3]⟩
    · rintro it it' ⟨T', s, o⟩ e h
      simp only [steer.Table.hints_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, h⟩
  unfold steer.Table.hints
  step with main as ⟨T', s, o, g1, g2, g3⟩
  subst g1
  simp only [lift, bind_tc_ok]
  have c : (IScalar.cast .I64 T'.reach).val = T'.reach.val := cast_small _ _ (by simp; omega)
  obtain ⟨p0, p1⟩ := pb 256
  have b := abs_le.1 (sb 256)
  rw [← g3] at p0 p1; rw [← g2] at b
  push_cast at p1 b
  step as ⟨i, e0⟩
  have q1 : 0 ≤ i.val * T'.reach.val ∧ i.val * T'.reach.val ≤ 512 * 120000 := by constructor <;> nlinarith
  step as ⟨i2, e2⟩
  rw [c] at e2
  have q2 : 0 ≤ i2.val * T'.reach.val ∧ i2.val * T'.reach.val ≤ 512 * 120000 * 120000 := by constructor <;> nlinarith
  step as ⟨i4, e4⟩
  rw [c] at e4
  step as ⟨r, er⟩
  rw [er, e4, e2, e0, g2, g3, sum_congr rfl fun i _ => costOf_eq _ _, sum_add_distrib, hv, mul_sum, sum_mul, sum_mul]

end Ch

end Refine.Pingo
