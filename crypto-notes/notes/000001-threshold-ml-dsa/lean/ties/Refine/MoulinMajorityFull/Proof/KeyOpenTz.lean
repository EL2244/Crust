import Refine.MoulinMajorityFull.Proof.KeyOpenTzMath
import Refine.MoulinMajorityFull.Proof.KeyRunBase
open Common Moulin MoulinMajority
open moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Moulin.Proof

theorem sumRow_zRow (A : Mat) (g : ℕ → Fp) (j : Fin 6) (f : ℕ → Fp) (x : ℕ)
    (hf : 256 * j.val ≤ x ∧ x < 256 * j.val + 256 → f x = 0) :
    sumRow A f g j 5 x = if 256 * j.val ≤ x ∧ x < 256 * j.val + 256 then zRow A g x else f x := by
  unfold sumRow
  split_ifs with r
  · rw [hf r, zero_add, zRow]
    have d1 : x / 256 = j.val := by omega
    have d2 : x % 256 = x - 256 * j.val := by omega
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [d1, d2]
    have hc' : c < 5 := Finset.mem_range.1 hc
    simp only [slotN, dif_pos hc', dif_pos (show j.val < 6 ∧ c < 5 from ⟨j.isLt, hc'⟩)]
  · rfl

@[step] theorem terms_spec : key.TERMS ⦃ r => r.val = 5 ⦄ := by
  unfold key.TERMS
  step with Fips.len_l_spec as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have : ¬ (PART_1 < i1) := by
    have : i1.val = 5 := by rw [hi1, hi]
    simp only [PART_1]; scalar_tac
  simp only [this, if_false]
  step with Fips.len_l_spec as ⟨i2, hi2⟩
  step as ⟨r, hr⟩
  rw [hr, hi2]

theorem tz_rows_spec {m : fips.Matrix} {rho : Fin 32 → Fin 256} {A : Mat} (h : MatrixIs m rho A)
    (s1 tz : alloc.vec.Vec field.Fp) (n : Usize) (hn : n.val = 6) {g : ℕ → Fp} (ht : Fps tz.val 1536 fun _ => 0)
    (hs : Fps s1.val 1280 g) :
    key.tz_points_loop0 ⟨0#usize, n⟩ m s1 tz ⦃ r => Fps r.val 1536 (zRow A g) ⦄ := by
  unfold key.tz_points_loop0
  refine Turns.span_loop _ (fun k (s : alloc.vec.Vec field.Fp) => Fps s.val 1536 fun x =>
    if x < 256 * k then zRow A g x else 0) _ _ _ _ (by simp) (ht.congr fun x _ => by simp) ?_ ?_
  · intro j it it' s hj e' hs'
    have hj' : j.val < 6 := by rw [← hn]; exact hj
    unfold key.tz_points_loop0.body
    simp only [e', bind_tc_ok]
    step with terms_spec as ⟨t, ht5⟩
    step with acc_row_spec h s1 s j t ⟨j.val, hj'⟩ rfl ht5 hs' hs as ⟨r, hr⟩
    refine ⟨r, rfl, hr.congr fun x hx => ?_⟩
    rw [sumRow_zRow A g ⟨j.val, hj'⟩ _ x (fun r => by simp only at r; show (if x < 256 * j.val then zRow A g x else 0) = 0; rw [if_neg (by omega)])]
    simp only
    split_ifs <;> first | rfl | omega
  · intro it it' s e' hs'
    unfold key.tz_points_loop0.body
    simp only [e', bind_tc_ok]
    refine (spec_ok _).2 ⟨s, rfl, hs'.congr fun x hx => ?_⟩
    rw [hn] at *
    rw [if_pos (by omega)]

theorem tz_last_spec (tz : alloc.vec.Vec field.Fp) (s2 qm : Slice field.Fp) (q : field.Fp) (count : Usize)
    {f a b : ℕ → Fp} {qv : Fp} (hn : count.val = 1536) (ht : Fps tz.val 1536 f) (ha : Fps s2.val 1536 a)
    (hb : Fps qm.val 1536 b) (hq : Fp1 q qv) :
    key.tz_points_loop1 ⟨0#usize, count⟩ tz s2 qm q ⦃ r => Fps r.val 1536 fun x => if x < 1536 then f x + a x + qv * b x else f x ⦄ := by
  unfold key.tz_points_loop1
  refine Turns.span_loop _ (fun k (s : alloc.vec.Vec field.Fp) => Fps s.val 1536 fun x =>
    if x < k then f x + a x + qv * b x else f x) _ _ _ _ (by simp) (ht.congr fun x _ => by simp) ?_ ?_
  · intro i it it' s hi e' hs'
    have hi' : i.val < 1536 := by rw [← hn]; exact hi
    unfold key.tz_points_loop1.body
    simp only [e', bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨x, hx⟩
    have fx : Fp1 x (f i.val) := by
      have := hs'.get (i := i.val) (by rw [hs'.1]; exact hi')
      rw [← hx] at this; simpa using this
    step as ⟨y, hy⟩
    have fy : Fp1 y (a i.val) := by rw [hy]; exact ha.get (by rw [ha.1]; exact hi')
    step with Circ.add_spec x y _ _ fx fy as ⟨u, hu⟩
    step as ⟨z, hz⟩
    have fz : Fp1 z (b i.val) := by rw [hz]; exact hb.get (by rw [hb.1]; exact hi')
    step with Circ.mul_spec q z _ _ hq fz as ⟨p, hp⟩
    step with Circ.add_spec u p _ _ hu hp as ⟨w, hw⟩
    step as ⟨o, back, ho, hback⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, show (s.set i w).val = s.val.set i.val w by simp]
    refine (hs'.set i.val hw).congr fun x hx => ?_
    by_cases xe : x = i.val
    · subst xe; simp
    · rw [if_neg xe]
      by_cases r1 : x < i.val
      · rw [if_pos r1, if_pos (by omega)]
      · rw [if_neg r1, if_neg (by omega)]
  · intro it it' s e' h
    unfold key.tz_points_loop1.body
    simp only [e', bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, by rwa [hn] at h⟩

theorem fps_drop_take (l : List U64) (a n : ℕ) (h : a + n ≤ l.length) (hg : ∀ x ∈ l, FpOk x) :
    Fps ((l.drop a).take n) n fun k => valAt fpOf l (a + k) := by
  refine ⟨by simp; omega, fun k hk => ?_⟩
  have hk' : a + k < l.length := by omega
  show Fp1 _ (valAt fpOf l (a + k))
  rw [getElem!_pos _ k (by simp; omega), List.getElem_take, List.getElem_drop, valAt_getElem _ _ hk']
  exact ⟨hg _ (List.getElem_mem _), rfl⟩

theorem key_s_spec : key.S ⦃ r => r.val = 2816 ⦄ := by
  unfold key.S
  step with Fips.len_l_spec as ⟨a, ha⟩
  step with Fips.len_k_spec as ⟨b, hb⟩
  step as ⟨r, hr⟩
  rw [hr, ha, hb]

@[step] theorem tz_points_spec {m : fips.Matrix} {rho : Fin 32 → Fin 256} {A : Mat} (h : MatrixIs m rho A)
    (tied : Slice field.Fp) (hl : tied.val.length = 4352) (hg : ∀ a ∈ tied.val, FpOk a) (o : OutputShares)
    (ho1 : ∀ k < 2816, (o .key k).1 = valAt fpOf tied.val k) (ho2 : ∀ c < 1536, (o .quotient c).1 = valAt fpOf tied.val (2816 + c)) :
    key.tz_points m tied ⦃ r => Fps r.val 1536 fun c => (publicVectorShares A o c).1 ⦄ := by
  unfold key.tz_points
  step with Fips.len_l_spec as ⟨i, hi⟩
  simp only [secret.Secret.new, bind_tc_ok]
  step with Fips.len_l_spec as ⟨i1, hi1⟩
  step as ⟨sl, hsl⟩
  have hsl' : sl.val = tied.val.take 1280 := by rw [hsl, hi1, List.slice, Nat.sub_zero, List.drop_zero]
  step with keySecret_extend_spec field.Fp.Insts.ZeroizeDefaultIsZeroes (fun x => fpLaws.clone x)
    (alloc.vec.Vec.with_capacity U64 i) sl (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, hsl'])
    as ⟨s11, hs11⟩
  simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  have f1 : Fps s11.slice.val 1280 fun k => valAt fpOf tied.val (0 + k) := by
    have e : s11.slice.val = (tied.val.drop 0).take 1280 := by
      show s11.val = _; rw [hs11, hsl']; simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
    rw [e]; exact fps_drop_take _ 0 1280 (by omega) hg
  step with Circ.forward_each_spec _ 1280 _ f1 as ⟨s3, hs3⟩
  step with Fips.len_k_spec as ⟨i2, hi2⟩
  step as ⟨v2, hv2⟩
  · exact fpLaws.clone _
  have z2 : Fps v2.val 1536 fun _ => 0 := by
    have hz : ∀ x ∈ v2.val, x = field.Fp.ZERO := fun x hx => List.eq_of_mem_replicate (hv2 ▸ hx)
    have hlen : v2.val.length = 1536 := by rw [hv2, List.length_replicate, hi2]
    refine ⟨hlen, fun k hk => ?_⟩
    rw [getElem!_pos _ k (by rw [hlen]; exact hk), hz _ (List.getElem_mem _)]
    exact Circ.zero_fp
  step with Fips.len_k_spec as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step with tz_rows_spec h { slice := s3 } v2 i4 (by rw [hi4, hi3]) z2 hs3 as ⟨tz1, htz1⟩
  step with Circ.inverse_each_spec tz1.slice 1536 _ htz1 as ⟨s5, hs5⟩
  step with Fips.len_l_spec as ⟨i5, hi5⟩
  step with key_s_spec as ⟨i6, hi6⟩
  step as ⟨s21, hs21⟩
  step with key_s_spec as ⟨i7, hi7⟩
  step as ⟨qm, hqm⟩
  step as ⟨i8, hi8⟩
  step as ⟨q, hq⟩
  step with Fips.len_k_spec as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩
  step as ⟨count, hcount⟩
  have ls21 : s21.val = (tied.val.drop 1280).take 1536 := by rw [hs21, hi5, hi6]; rfl
  have lqm : qm.val = (tied.val.drop 2816).take 1536 := by
    rw [hqm, hi7, List.take_of_length_le (by simp [hl])]
  have hc : count.val = 1536 := by
    have a1 : s21.len.val = 1536 := by
      have : s21.val.length = 1536 := by rw [ls21]; simp [hl]
      simpa using this
    have a2 : qm.len.val = 1536 := by
      have : qm.val.length = 1536 := by rw [lqm]; simp [hl]
      simpa using this
    rw [hcount, hi11]
    simp only [core.cmp.impls.OrdUsize.min]
    split_ifs <;> scalar_tac
  have hqv : Fp1 q (Common.q : Fp) := by
    rw [hi8] at hq
    simpa [field.Q, Common.q] using hq
  step with tz_last_spec { slice := s5 } s21 qm q count hc hs5 (ls21 ▸ fps_drop_take _ 1280 1536 (by omega) hg)
    (lqm ▸ fps_drop_take _ 2816 1536 (by omega) hg) hqv as ⟨r, hr⟩
  refine hr.congr fun x hx => ?_
  rw [if_pos hx]
  have hx' : x < 6 * 256 := by omega
  exact tz_value A o (fun k => valAt fpOf tied.val (0 + k)) (fun c => valAt fpOf tied.val (1280 + c))
    (fun c => valAt fpOf tied.val (2816 + c)) (fun k hk => by rw [ho1 k (by omega), Nat.zero_add])
    (fun c hc => by rw [ho1 _ (by omega)]) (fun c hc => by rw [ho2 c hc]) ⟨x, hx'⟩

end Refine.MoulinMajorityFull
