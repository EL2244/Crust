import Refine.GraupelKeygen.Proof.LateLoops
/-! # src/late.rs: an uploader's projections -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
omit X in
theorem zz_own : (∀ {Z : Type} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z),
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i x = ok (x.val, fun y => ⟨y⟩)) ∧
    (∀ {Z : Type} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z), zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i x = ok x.val) ∧
    ∀ {Z : Type} (i : zeroize.Zeroize Z) (x : Z), zeroize.Zeroizing.new i x = ok ⟨x⟩ := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
omit X in
theorem ofFn_upTo_own {α : Type} (n : ℕ) (f : ℕ → α) : (List.ofFn fun i : Fin n => f i) = upTo n f :=
  List.ext_getElem (by simp) fun i _ _ => by simp
omit X in
theorem entry_abs (row k i) : |entryOf row k i| ≤ 1 := by
  unfold entryOf; generalize (![0, 2, 1, 3] : Fin 4 → Fin 4) _ = c; revert c; decide
omit X in
theorem sum_size (row k n) (e : ℕ → ℤ) {B : ℤ} (h : ∀ i < n, |e i| ≤ B) : |∑ i ∈ Finset.range n, entryOf row k i * e i| ≤ n * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ B fun i hi => ?_).trans (by simp)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (entry_abs ..)).trans (h i (Finset.mem_range.1 hi))
omit X in
theorem sum_padded {n : ℕ} (hn : n ≤ 61440) (g t : ℕ → ℤ) : ∑ i : Fin 61440, g i * Graupel.Keygen.Checks.padded (fun k : Fin n => t k) i =
    ∑ i ∈ Finset.range n, g i * t i := by
  rw [show (∑ i : Fin 61440, g i * Graupel.Keygen.Checks.padded (fun k : Fin n => t k) i) =
    ∑ i : Fin 61440, (fun j : ℕ => g j * if j < n then t j else 0) i from Finset.sum_congr rfl fun i _ => by
      simp only [Graupel.Keygen.Checks.padded, dite_eq_ite], ← Finset.sum_range (fun j : ℕ => g j * if j < n then t j else 0)]
  symm
  refine (Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]).trans
    (Finset.sum_subset (Finset.range_subset_range.2 hn) fun i _ hi => ?_)
  rw [if_neg (fun h => hi (Finset.mem_range.2 h)), mul_zero]
omit X in
theorem own_at (f : Lines) (k : ℕ) : (k < At.bits → own f k = secretMask f k) ∧ (k < 28672 → own f (At.m + k) = projectionMask f k) ∧
    own f (At.gamma + k) = gammaShare f k := by
  unfold own
  simp only [At.bits, At.m, At.m2, At.m3, At.n, At.gamma]
  refine ⟨fun h => if_pos h, fun h => ?_, ?_⟩
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      Nat.add_sub_cancel_left]
omit X in
theorem weight_abs (k : ℕ) : |weight k| < 2 ^ 32 := by unfold weight; split <;> norm_num
omit X in
theorem tie_size (f : Lines) (k : ℕ) : |2 ^ 24 * gammaShare f k - weight k * secretMask f (At.a + k)| < 2 ^ 100 := by
  have h1 := (mask_sizes f k 0).2.2.2.2.2.2.2.1
  have h2 := (mask_sizes f (At.a + k) 0).1
  have h3 := mul_lt_mul'' (weight_abs k) h2 (abs_nonneg _) (abs_nonneg _)
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℤ) < 2 ^ 24 by norm_num)]
  omega

omit X in
theorem projected_loop_spec (w : Wide) (x : zeroize.Zeroizing (alloc.vec.Vec U64)) (fd : moulin_mpc.wire.Field) (b : Usize) (hb : b.val = 55)
    (hf : formsOf fd.entry.val = ofUploaders 26) (y : ℕ → ℕ) (hx : nats x.val.val = upTo (55 * 512) y)
    (hy : ∀ n < 55 * 512, y n < 2 ^ width (n / 512)) : late.Own.projected_loop ⟨0#usize, b⟩ x fd (alloc.vec.Vec.new U8) ⦃ r =>
      bytes r.val = write (ofUploaders 26) (upTo 55 fun b => upTo 512 fun r => y (512 * b + r)) ⦄ := by
  have lx : x.val.val.length = 55 * 512 := by simpa using congrArg List.length hx
  have lf : (ofUploaders 26).length = 55 := upTo_length _ _
  have le : fd.entry.val.length = 55 := by simpa [formsOf, lf] using congrArg List.length hf
  have p : draws.places.PROJECTION.val = 512 := by simp [draws.places.PROJECTION]
  obtain ⟨-, short, sane⟩ := uploads_sane 26
  have all : List.Forall₂ (fun (f : Form) (v : List ℕ) => v.length = f.count ∧ ∀ x ∈ v, x < 2 ^ f.bits) (ofUploaders 26)
      (upTo 55 fun b => upTo 512 fun r => y (512 * b + r)) := by
    refine List.forall₂_iff_get.2 ⟨by simp [lf], fun k h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, ofUploaders, upTo_getElem, upTo_length, true_and]
    intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
    have := List.mem_range.1 hr
    have := hy (512 * k + r) (by omega)
    rwa [show (512 * k + r) / 512 = k by omega] at this
  unfold late.Own.projected_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val =
    write ((ofUploaders 26).take k) ((upTo 55 fun b => upTo 512 fun r => y (512 * b + r)).take k)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' o hi e ho
    unfold late.Own.projected_loop.body
    simp only [e, plumb, vec_get fd.entry (i := i) (by omega), zz_own]
    step as ⟨a, ha⟩
    step as ⟨j, hj⟩
    step as ⟨c, hc⟩
    step as ⟨s, hs, _⟩
    refine spec_bind (write_turn w (k := i.val) (by omega) (by simp; omega) (by simp [← hf, formsOf]) (sane _ (List.getElem_mem _)) short
      all o ho s ?_) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    rw [p] at ha hc
    rw [hs, nats_slice hx (by omega), upTo_getElem, show c.val - a.val = 512 by omega, ha, Nat.mul_comm]
  · intro it it' o e ho
    unfold late.Own.projected_loop.body
    simp only [e, plumb]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [hb, List.take_of_length_le lf.le, List.take_of_length_le (by simp)] at ho

theorem projected_spec (hU : Lawful U) (o : late.Own) (m) (st : Late) (f) (ho : OwnIs o f)
    (he : ints o.errors.val.val = upTo (54 * 61440) (error st.errors)) (hm : MatrixIs m (U.projection st.pub.sid (st.pub.coin 1))) :
    late.Own.projected o m ⦃ r => let raised (b : ℕ) (r : Fin 512) := st.projected U f b r + 2 ^ (width b - 1)
      if ∀ b < 55, ∀ r, 0 ≤ raised b r ∧ raised b r < 2 ^ width b then ∃ y, r = .Ok y ∧
        bytes y.val = write (ofUploaders 26) (upTo 55 fun b => List.ofFn fun r => (raised b r).toNat) else r = .Err .OwnWidth ⦄ := by
  obtain ⟨w, -, -, -, hF⟩ := hU
  obtain ⟨h1, h2⟩ := ho
  have l1 : o.secrets.val.val.length = 222784 := by simpa using congrArg List.length h1
  have l2 : o.bare.val.val.length = 34188 := by simpa [At.long, At.m] using congrArg List.length h2
  have p : draws.places.PROJECTION.val = 512 := by simp [draws.places.PROJECTION]
  have big := usize_big
  set row := U.projection st.pub.sid (st.pub.coin 1) with hrow
  let A (n : ℕ) : ℤ := ∑ i ∈ Finset.range 61440, entryOf row (n % 512) i * error st.errors (61440 * (n / 512) + i)
  let t (k : ℕ) : ℤ := 2 ^ 24 * gammaShare f k - weight k * secretMask f (At.a + k)
  let B (k : ℕ) : ℤ := ∑ i ∈ Finset.range 128, entryOf row k i * t i
  let x (n : ℕ) : ℤ := if n < 54 * 512 then A n else B (n - 54 * 512)
  unfold late.Own.projected
  simp only [zz_own, plumb]
  step as ⟨a, ha⟩
  step as ⟨c, hc⟩
  refine spec_bind (of_errors_spec hm _ 54 le_rfl (error st.errors) (by simpa using he)
    fun i => (mask_sizes st.errors i 0).2.2.2.2.2.2.2.2.2.2.trans (by norm_num)) fun v1 hv1 => ?_
  have lv1 : v1.val.length = 54 * 512 := by simpa using congrArg List.length hv1
  refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp)) fun v2 hv2 => ?_
  step as ⟨r1, r1a, r1b⟩
  step as ⟨s1, hs1, _⟩
  step as ⟨r2, r2a, r2b⟩
  step as ⟨s2, hs2, _⟩
  have e1 : ints s1.val = upTo 128 (gammaShare f) := by
    rw [hs1, ints_cut h2 (by simp only [At.long, At.m]; omega), r1a, r1b]
    exact upTo_congr fun i _ => by rw [← (own_at f i).2.2]; congr 1; simp only [At.m, At.gamma]; omega
  have e2 : ints s2.val = upTo 128 fun k => secretMask f (At.a + k) := by
    rw [hs2, ints_cut h1 (by simp only [At.bits]; omega), r2a, r2b]
    exact upTo_congr fun i _ => (own_at f _).1 (by simp only [At.bits]; omega)
  refine spec_bind (tie_spec s1 s2 _ _ e1 e2) fun v3 hv3 => ?_
  refine spec_bind (of_integers_spec hm _ 128 (by norm_num) t (by rw [deref_val]; exact hv3.trans (ofFn_upTo_own 128 t))
    fun i _ => tie_size f i) fun v4 hv4 => ?_
  have lv4 : v4.val.length = 512 := by simpa using congrArg List.length hv4
  refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp [hv2]; omega)) fun v5 hv5 => ?_
  step as ⟨r3, r3a, r3b⟩
  step as ⟨s3, hs3, _⟩
  have e3 : ints s3.val = upTo (56 * 512) (projectionMask f) := by
    rw [hs3, ints_cut h2 (by simp only [At.long, At.m]; omega), r3a, r3b]
    exact upTo_congr fun i hi => by rw [Nat.zero_add]; exact (own_at f i).2.1 hi
  have e5 : ints v5.deref.val = upTo (55 * 512) x := by
    rw [deref_val, hv5, hv2, show 55 * 512 = 54 * 512 + 512 from rfl, upTo_add]
    simp only [with_capacity_val, List.nil_append, deref_val, ints, List.map_append]
    exact congrArg₂ _ (hv1.trans (upTo_congr fun i hi => (if_pos hi).symm))
      (hv4.trans (upTo_congr fun i _ => by simp only [x]; rw [if_neg (by omega), Nat.add_sub_cancel_left]))
  have sx : ∀ n < 55 * 512, |x n| < 2 ^ 110 := fun n _ => by
    simp only [x]; split
    · exact (sum_size row _ 61440 _ fun i _ => (mask_sizes st.errors _ 0).2.2.2.2.2.2.2.2.2.2.le).trans_lt (by norm_num)
    · exact (sum_size row _ 128 t fun i _ => (tie_size f i).le).trans_lt (by norm_num)
  have same (b : ℕ) (hb : b < 55) (r : Fin 512) : st.projected U f b r = x (512 * b + r) +
      (projectionMask f (512 * b + r) + if (512 * b + r) / 512 < 54 then 0 else 2 ^ 16 * projectionMask f (512 * b + r + 512)) := by
    have hr := r.2
    have d : (512 * b + r.val) / 512 = b := by omega
    rw [Late.projected, image_eq, d, ← hrow]
    by_cases c : b < 54
    · simp only [if_pos c, x, A]
      rw [if_pos (by omega), d, show (512 * b + r.val) % 512 = r by omega, Finset.sum_range]
    · obtain rfl : b = 54 := by omega
      simp only [if_neg c, x, B]
      rw [if_neg (by omega), show 512 * 54 + r.val - 54 * 512 = r by omega, show 512 * 54 + r.val + 512 = 512 * 55 + r by omega]
      rw [show tie (gammaShare f) (fun k => secretMask f (At.a + k)) = fun k : Fin 128 => t k from rfl,
        sum_padded (n := 128) (by norm_num) (entryOf row r) t]
  refine spec_bind (masked_spec _ s3 x (projectionMask f) e5 e3 sx fun n => (mask_sizes f n 0).2.2.1.trans (by norm_num)) fun q hq => ?_
  have both : (∀ n < 55 * 512, 0 ≤ x n + (projectionMask f n + if n / 512 < 54 then 0 else 2 ^ 16 * projectionMask f (n + 512)) +
        2 ^ (width (n / 512) - 1) ∧ x n + (projectionMask f n + if n / 512 < 54 then 0 else 2 ^ 16 * projectionMask f (n + 512)) +
        2 ^ (width (n / 512) - 1) < 2 ^ width (n / 512)) ↔
      ∀ b < 55, ∀ r : Fin 512, 0 ≤ st.projected U f b r + 2 ^ (width b - 1) ∧ st.projected U f b r + 2 ^ (width b - 1) < 2 ^ width b := by
    refine ⟨fun h b hb r => ?_, fun h n hn => ?_⟩
    · have hr := r.2
      have := h (512 * b + r) (by omega)
      rw [same b hb r]
      rwa [show width ((512 * b + r.val) / 512) = width b by congr 1; omega] at this
    · have := h (n / 512) (by omega) ⟨n % 512, Nat.mod_lt _ (by norm_num)⟩
      rwa [same _ (by omega), show 512 * (n / 512) + n % 512 = n from Nat.div_add_mod n 512] at this
  cases q with
  | none => exact (spec_ok _).2 (by rw [if_neg (fun h => hq (both.2 h))])
  | some raised =>
    obtain ⟨q1, q2⟩ := hq
    refine spec_bind (of_uploaders_spec hF _) fun fo hfo => ?_
    rw [if_pos (.inr (by simp [rounds.PROJECT])), show rounds.PROJECT.val = 26 by simp [rounds.PROJECT]] at hfo
    obtain ⟨fd, rfl, hfd⟩ := Option.map_eq_some_iff.1 hfo
    simp only [asks, bind_tc_ok]
    step as ⟨n, hn⟩
    refine spec_bind (projected_loop_spec w raised fd n hn (congrArg Field.entry hfd) _ q2 fun n hn => ?_) fun y hy => (spec_ok _).2 ?_
    · exact (Int.toNat_lt (q1 n hn).1).2 (by push_cast; exact (q1 n hn).2)
    rw [if_pos (both.1 q1)]
    refine ⟨_, rfl, hy.trans (congrArg _ (upTo_congr fun b hb => ?_))⟩
    rw [← ofFn_upTo_own]
    refine congrArg _ (funext fun r => ?_)
    have hr := r.2
    rw [same b hb r]; beta_reduce; rw [show width ((512 * b + r.val) / 512) = width b by congr 1; omega]
end Refine.GraupelKeygen
