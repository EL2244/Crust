import Refine.GraupelFhe.Proof.Columns
/-! # The methods of Ring -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe

variable {r : opening.Ring}

theorem limbOf_eq {i : ℕ} (hi : i < 6) (y : RQ) (k : ℕ) : limbOf i y k = down i hi (coefficient y k) := down_val hi _
theorem slotOf_congr {i s : ℕ} {c c' : ℕ → ZMod (prime i)} (h : ∀ k < 15360, c k = c' k) : slotOf i s c = slotOf i s c' :=
  valueAt_congr h
theorem coefficient_ofFirst (n : ℕ) (x : ℕ → ZQ) {k : ℕ} (hk : k < 15360) :
    coefficient (ofFirst n x) k = if k < n then x k else 0 := by
  rw [coefficient, dif_pos (show k < 60 * 256 from hk), ofFirst, LinearEquiv.apply_symm_apply]
theorem prime_size : ∀ i < 8, 11 < prime i ∧ prime i < 2 ^ 30 := by decide +kernel
theorem unit_cancel {i : ℕ} (hi : i < 6) (a b : ZMod (prime i)) : 2 ^ 32 * a * (2 ^ 32 * b) * (2 ^ 32)⁻¹ = 2 ^ 32 * (a * b) := by
  have : Fact (prime i).Prime := ⟨prime_prime i (by omega)⟩
  have h : (2 ^ 32 : ZMod (prime i)) ≠ 0 := pow_ne_zero _ (right_ne_zero_of_mul_eq_one
    (two_unit (prime_size i (by omega)).1))
  generalize (2 ^ 32 : ZMod (prime i)) = R at h ⊢
  field_simp
theorem ones (i : ℕ) (hi : i < 6) : (((Array.repeat 6#usize 1#u64).val[i]!.val : ℕ) : ZMod (prime i)) = 1 := by
  rw [show (Array.repeat 6#usize 1#u64).val[i]!.val = 1 by revert i; decide +kernel, Nat.cast_one]
/-- The inverse of Q / p modulo p. -/
def crt (i : ℕ) : ZMod (prime i) := (inverseMod (Q / prime i) (prime i) : ℕ)
theorem fractions_of_each (y : Slice U32) (count : Usize) (n : ℕ) (x : ℕ → ZQ) (hn : count.val ≤ n)
    (hy : Each n y.val fun i k => crt i * ((x k).val : ℕ)) :
    opening.sum_fractions y count ⦃ out => Fractions count.val out.val.val x ⦄ := by
  have h := (each_iff.1 hy).2
  refine spec_mono (sum_fractions_spec y count n hy.1 hn fun i hi k hk => ?_) fun out ho => ⟨ho.1, fun k hk => ?_⟩
  · have : NeZero (prime i) := ⟨(prime_prime i (by omega)).ne_zero⟩
    rw [h i hi k (by omega)]; exact ZMod.val_lt _
  · rw [ho.2 k hk, fraction]
    refine congrArg (· % 2 ^ 128) (sum_congr rfl fun i hi => ?_)
    rw [h i (mem_range.1 hi) k (by omega), crt, ← Nat.cast_mul, ZMod.val_natCast, mul_comm]
/-- The loops that list the constants crt. -/
theorem crt_loop (hr : IsRing r) (body : Rust.Span → opening.Ring → Array U64 6#usize →
      Result (ControlFlow (Rust.Span × opening.Ring × Array U64 6#usize) (opening.Ring × Array U64 6#usize)))
    (hb : body = opening.Ring.fractions_loop.body) (a : Array U64 6#usize) :
    loop (fun x => body x.1 x.2.1 x.2.2) (⟨0#usize, 6#usize⟩, r, a) ⦃ o =>
      o.1 = r ∧ ∀ i < 6, (o.2.val[i]!.val : ZMod (prime i)) = crt i ⦄ := by
  subst hb
  refine Rust.index_loop _ (fun k (x : opening.Ring × Array U64 6#usize) => x.1 = r ∧
    ∀ i < k, (x.2.val[i]!.val : ZMod (prime i)) = crt i) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨_, y⟩ hi e ⟨rfl, hy⟩
    have hi' : i.val < 6 := by simpa using hi
    simp only [opening.Ring.fractions_loop.body, e, bind_tc_ok]
    step with ring_at hr as ⟨l, hL⟩
    step as ⟨b, eb⟩
    obtain ⟨_, _, _, _, -, -, -, -, hc⟩ := hL
    refine ⟨_, rfl, rfl, fun j hj => ?_⟩
    have hl : i.val < y.val.length := by simpa using hi'
    by_cases c : j = i.val
    · subst c; rw [crt, ← hc hi', eb]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl]
    · rw [← hy j (by omega), eb]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
  · rintro it it' ⟨_, y⟩ e ⟨rfl, hy⟩
    simp only [opening.Ring.fractions_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, rfl, hy⟩

theorem Ring.new_spec : opening.Ring.new ⦃ r => IsRing r ⦄ := by
  have h : opening.Ring.new ⦃ _ => True ⦄ := by
    unfold opening.Ring.new opening.limbs
    simp only [bind_assoc]
    step with array_at as ⟨p0, e0⟩
    step with Limb.new_spec 0 (by omega) p0 (e0 ▸ primes_val 0 (by omega))
    step with array_at as ⟨p1, e1⟩
    step with Limb.new_spec 1 (by omega) p1 (e1 ▸ primes_val 1 (by omega))
    step with array_at as ⟨p2, e2⟩
    step with Limb.new_spec 2 (by omega) p2 (e2 ▸ primes_val 2 (by omega))
    step with array_at as ⟨p3, e3⟩
    step with Limb.new_spec 3 (by omega) p3 (e3 ▸ primes_val 3 (by omega))
    step with array_at as ⟨p4, e4⟩
    step with Limb.new_spec 4 (by omega) p4 (e4 ▸ primes_val 4 (by omega))
    step with array_at as ⟨p5, e5⟩
    step with Limb.new_spec 5 (by omega) p5 (e5 ▸ primes_val 5 (by omega))
  obtain ⟨r, e, -⟩ := spec_imp_exists h
  rw [e]; exact (spec_ok _).2 e

@[step] theorem Ring.from_residues_spec (hr : IsRing r) (v : Slice U32) (n : ℕ) (x : ℕ → ZQ) (hn : n ≤ 15360)
    (hv : Limbs n v.val x) : opening.Ring.from_residues r v ⦃ out => Slots out.val.val (ofFirst n x) ⦄ := by
  refine spec_mono (from_residues_each hr v n _ hn (limbs_iff.1 hv)) fun out h => slots_iff.2 (h.congr fun i hi s _ => ?_)
  rw [slotOf_congr fun k hk => ?_]
  rw [limbOf, coefficient_ofFirst n x hk]
  split_ifs <;> simp

@[step] theorem Ring.residues_spec (hr : IsRing r) (v : Slice U32) (count : Usize) (y : RQ) (hn : count.val ≤ 15360)
    (hv : Slots v.val y) : opening.Ring.residues r v count ⦃ out => Limbs count.val out.val.val (coefficient y) ⦄ := by
  unfold opening.Ring.residues opening.Ring.residues_loop
  simp only [limbs_eq]
  step with coefficients_each hr v _ _ (slots_iff.1 hv) as ⟨all, ha⟩
  step as ⟨t, et⟩
  step as ⟨o, eo⟩
  have ho : o.val.val.length = 6 * count.val := by rw [eo, List.length_replicate]; omega
  have hal := ha.1
  refine Rust.index_loop _ (fun k (x : Words) => Chunks count.val k (fun i t => Res t count.val (limbOf i y)) x.val.val o.val.val)
    _ _ _ _ (by simp) Chunks.zero ?_ ?_
  · intro i it it' x hi e hx
    have hi' : i.val < 6 := by simpa using hi
    have hxl : x.val.val.length = 6 * count.val := hx.1.trans ho
    have := limb_le (n := count.val) hi'
    have : i.val * count.val ≤ 6 * 15360 := Nat.mul_le_mul (by omega) (by omega)
    simp only [opening.Ring.residues_loop.body, e, bind_tc_ok, zz_mut, zz_ref, degree_eq]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have : i2.val * count.val ≤ 6 * 15360 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i3, e3⟩
    obtain ⟨f1, f2⟩ := mul_facts e1 e2 e3
    step with vec_chunk_mut (w := count.val) (j := i.val) as ⟨s, bk, hs, hbk⟩
    step as ⟨i5, e5⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step with vec_part_read as ⟨s1, h1⟩
    have l1 : s.val.length = count.val := by rw [hs]; exact chunk_length (by omega)
    have r1 : Res s1.val count.val (limbOf i y) := by
      rw [h1, show i8.val - i5.val = count.val by omega]
      refine ⟨by rw [List.length_take, List.length_drop]; omega, fun k hk => ?_⟩
      have := (ha.2 i hi').of_chunk k (by omega)
      beta_reduce at this
      rw [ones _ hi', one_mul] at this
      rw [← this, show i5.val = 15360 * i.val by omega]
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos hk, List.getElem?_drop]
    have l2 := r1.1
    step as ⟨s2, h2⟩
    exact ⟨_, rfl, hx.step (hbk s2 (h2 ▸ l2)) (h2 ▸ r1)⟩
  · intro it it' x e hx
    simp only [opening.Ring.residues_loop.body, e, bind_tc_ok]
    exact ⟨x, rfl, limbs_iff.2 ⟨hx.1.trans ho, hx.2.1⟩⟩

@[step] theorem Ring.mul_spec (hr : IsRing r) (a b : Slice U32) (x y : RQ) (ha : Slots a.val x) (hb : Slots b.val y) :
    opening.Ring.mul r a b ⦃ out => Slots out.val.val (x * y) ⦄ := by
  refine spec_mono (mul_each hr a b _ _ (slots_iff.1 ha) (slots_iff.1 hb)) fun out h => slots_iff.2 (h.congr fun i hi s _ => ?_)
  obtain ⟨ev, -, -, e⟩ := exists_slot i hi s
  rw [← e, ← e, ← e, map_mul, unit_cancel hi]

@[step] theorem Ring.add_spec (hr : IsRing r) (a b : Slice U32) (x y : RQ) (ha : Slots a.val x) (hb : Slots b.val y) :
    opening.Ring.add r a b ⦃ out => Slots out.val (x + y) ⦄ := by
  refine spec_mono (add_each hr a b _ _ _ (slots_iff.1 ha) (slots_iff.1 hb)) fun out h => slots_iff.2 (h.congr fun i hi s _ => ?_)
  obtain ⟨ev, -, -, e⟩ := exists_slot i hi s
  rw [← e, ← e, ← e, map_add, mul_add]

@[step] theorem Ring.scale_spec (hr : IsRing r) (a : Slice U32) (k : Array U64 6#usize) (n : ℕ) (x : ℕ → ZQ) (κ : ZQ)
    (ha : Limbs n a.val x) (hk : Scalar k κ) :
    opening.Ring.scale r a k ⦃ out => Limbs n out.val fun j => κ * x j ⦄ := by
  refine spec_mono (scale_each hr a k n _ (limbs_iff.1 ha)) fun out h => limbs_iff.2 (h.congr fun i hi j _ => ?_)
  rw [(ZMod.natCast_eq_natCast_iff' _ _ _).2 (hk i hi), down_val hi, down_val hi, down_val hi, map_mul]

@[step] theorem Ring.fractions_spec (hr : IsRing r) (v : Slice U32) (count : Usize) (y : RQ) (hn : count.val ≤ 15360)
    (hv : Slots v.val y) : opening.Ring.fractions r v count ⦃ out => Fractions count.val out.val.val (coefficient y) ⦄ := by
  unfold opening.Ring.fractions opening.Ring.fractions_loop
  simp only [limbs_eq, zz_ref, bind_tc_ok]
  apply spec_bind (crt_loop hr _ rfl _)
  rintro ⟨_, k⟩ ⟨rfl, hk⟩
  dsimp only at hk ⊢
  step with coefficients_each hr v _ _ (slots_iff.1 hv) as ⟨all, ha⟩
  exact fractions_of_each _ count 15360 _ hn (deref_val _ ▸ ha.congr fun i hi j _ => by rw [hk i hi, limbOf])

@[step] theorem Ring.residue_fractions_spec (hr : IsRing r) (v : Slice U32) (n : ℕ) (x : ℕ → ZQ) (hv : Limbs n v.val x) :
    opening.Ring.residue_fractions r v ⦃ out => Fractions n out.val.val x ⦄ := by
  unfold opening.Ring.residue_fractions opening.Ring.residue_fractions_loop
  simp only [limbs_eq, zz_ref, zz_mut, bind_tc_ok, zeroize.Zeroizing.new, alloc.vec.Vec.deref_mut, lift]
  obtain ⟨⟨w⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 v fun _ _ => rfl)
  rw [e, bind_tc_ok]
  apply spec_bind (crt_loop hr _ rfl _)
  rintro ⟨_, k⟩ ⟨rfl, hk⟩
  dsimp only at hk ⊢
  step with scale_each hr _ k n _ (limbs_iff.1 hv) as ⟨s, hs⟩
  have hl := hv.1
  step as ⟨m, em⟩
  have hm : m.val = n := by scalar_tac
  exact hm ▸ fractions_of_each _ m n _ hm.le (deref_val _ ▸ hs.congr fun i hi j _ => by rw [hk i hi])

@[step] theorem Ring.add_constant_spec (hr : IsRing r) (c : opening.Ciphertext) (num den : U64) (y : RQ)
    (hd : den.val < 2 ^ 63) (hq : Nat.Coprime den.val Q) (hc : Slots c.c0.val.val y) :
    opening.Ring.add_constant r c num den ⦃ out =>
      Slots out.c0.val.val (y + ((2 * Q * num.val + den.val) / (2 * den.val) : ℕ)) ∧ out.c1 = c.c1 ⦄ := by
  refine spec_mono (add_constant_each hr c num den _ hd hq (slots_iff.1 hc)) fun out h =>
    ⟨slots_iff.2 (h.1.congr fun i hi s _ => ?_), h.2⟩
  obtain ⟨ev, -, -, e⟩ := exists_slot i hi s
  rw [← e, ← e, map_add, map_natCast, mul_add]

theorem sum_seven {S : Type} [CommRing S] [IsDomain S] {z : S} (hz : IsPrimitiveRoot z 7) : ∑ a ∈ range 6, z ^ 3 ^ a = -1 := by
  have h := hz.geom_sum_eq_zero (by norm_num)
  simp only [sum_range_succ, sum_range_zero, pow_mod_of_pow_eq_one hz.pow_eq_one (3 ^ _)] at h ⊢
  norm_num at h ⊢
  linear_combination h
theorem sum_eleven {S : Type} [CommRing S] [IsDomain S] {u : S} (hu : IsPrimitiveRoot u 11) : ∑ b ∈ range 10, u ^ 2 ^ b = -1 := by
  have h := hu.geom_sum_eq_zero (by norm_num)
  simp only [sum_range_succ, sum_range_zero, pow_mod_of_pow_eq_one hu.pow_eq_one (2 ^ _)] at h ⊢
  norm_num at h ⊢
  linear_combination h
/-- A polynomial in X that stands on each of the 60 rows is that polynomial times the unit. -/
theorem slot_challenge {i : ℕ} (hi : i < 6) (s : ℕ) (x : Challenge) :
    slotOf i s (fun k => (x (Fin.ofNat 256 k) : ℤ)) = slotOf i s (limbOf i (challengeElement x)) := by
  have : Fact (prime i).Prime := ⟨prime_prime i (by omega)⟩
  obtain ⟨ev, e1, -, e⟩ := exists_slot i hi s
  obtain ⟨-, r2, r3⟩ := common_roots (i := i) (by omega)
  rw [← e, slotOf_eq, wholeValue, valueAt_split, challengeElement]
  simp only [map_sum, map_zsmul, map_pow, e1]
  have h (a b : ℕ) : ∑ j ∈ range 256, ((x (Fin.ofNat 256 (2560 * a + 256 * b + j)) : ℤ) : ZMod (prime i)) *
      Digest.Transform.root (root i ^ 385) (s % 256) ^ j = ∑ j, x j • Digest.Transform.root (root i ^ 385) (s % 256) ^ j.val := by
    rw [Finset.sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [zsmul_eq_mul, show Fin.ofNat 256 (2560 * a + 256 * b + j.val) = j from Fin.ext (by simp only [Fin.val_ofNat]; omega)]
  simp only [h, ← mul_sum]
  rw [sum_seven (r2.pow_of_coprime _ (Nat.Coprime.pow_left _ (by norm_num))),
    sum_eleven (r3.pow_of_coprime _ (Nat.Coprime.pow_left _ (by norm_num)))]
  ring

@[step] theorem Ring.times_x_spec (hr : IsRing r) (v : Array I64 256#usize) (c : opening.Ciphertext) (x : Challenge)
    (ct : Graupel.Ciphertext) (hv : ∀ i : Fin 256, v.val[i.val]!.val = x i) (hx : ∀ i, |x i| < 2 ^ 62)
    (hc : HoldsCiphertext c ct) : opening.Ring.times_x r v c ⦃ out =>
      HoldsCiphertext out (challengeElement x * ct.1, challengeElement x * ct.2) ⦄ := by
  unfold opening.Ring.times_x opening.Ring.times_x_loop
  simp only [degree_eq, row_eq, zz_ref, bind_tc_ok]
  step as ⟨m, em⟩
  have hm : m.val = 60 := by scalar_tac
  apply spec_bind (Pₘ := fun w : alloc.vec.Vec I64 => w.val.length = 256 * 60 ∧ ∀ k < 256 * 60, w.val[k]! = v.val[k % 256]!)
  · refine Rust.index_loop _ (fun j (w : alloc.vec.Vec I64) => w.val.length = 256 * j ∧ ∀ k < 256 * j, w.val[k]! = v.val[k % 256]!)
      _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
    · rintro j it it' w hi e ⟨h0, h1⟩
      simp only [opening.Ring.times_x_loop.body, e, bind_tc_ok, lift]
      have hl : v.to_slice.val.length = 256 := by simp
      step with Rust.extend_spec' core.clone.CloneI64 (fun _ => rfl) as ⟨w1, ew⟩
      refine ⟨_, rfl, by rw [ew, List.length_append, h0, hl]; ring, fun k hk => ?_⟩
      rw [ew]
      by_cases d : k < 256 * j.val
      · rw [← h1 k d, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getElem!_eq_getElem?_getD,
          Rust.to_slice_val, show k - w.val.length = k % 256 by omega]
    · rintro it it' w e h
      simp only [opening.Ring.times_x_loop.body, e, bind_tc_ok]
      exact ⟨w, rfl, hm ▸ h⟩
  · rintro w ⟨h0, h1⟩
    have hw (k : ℕ) (hk : k < 15360) : (alloc.vec.Vec.deref w).val[k]!.val = x (Fin.ofNat 256 k) := by
      rw [deref_val, h1 k hk]; exact hv (Fin.ofNat 256 k)
    have hl : (alloc.vec.Vec.deref w).val.length = 15360 := by rw [deref_val, h0]
    step with from_integers_each hr _ hl.le (fun k hk => hw k (hl ▸ hk) ▸ hx _) as ⟨a, ha⟩
    have hs : Slots (alloc.vec.Vec.deref a.val).val (challengeElement x) := by
      rw [deref_val]
      refine slots_iff.2 (ha.congr fun i hi s _ => ?_)
      rw [← slot_challenge hi, slotOf_congr fun k hk => by rw [hl, if_pos hk, hw k hk]]
    step with Ring.mul_spec hr _ _ _ _ hs (deref_val _ ▸ hc.1) as ⟨z, hz⟩
    step with Ring.mul_spec hr _ _ _ _ hs (deref_val _ ▸ hc.2) as ⟨z1, hz1⟩
    exact ⟨hz, hz1⟩

@[step] theorem Ring.lock_coefficients_spec (hr : IsRing r) (v : Slice U32) (y : RQ) (hv : Slots v.val y) :
    opening.Ring.lock_coefficients r v ⦃ out => Limbs 960 out.val.val fun n => coefficient y (256 * (n / 16) + n % 16) ⦄ := by
  unfold opening.Ring.lock_coefficients opening.Ring.lock_coefficients_loop
  simp only [limbs_eq, column_eq.2, bind_tc_ok]
  step with coefficients_each hr v _ _ (slots_iff.1 hv) as ⟨all, ha⟩
  step as ⟨t, et⟩
  step as ⟨o, eo⟩
  have ho : o.val.val.length = 6 * 960 := by rw [eo, List.length_replicate]; omega
  have hal := ha.1
  refine Rust.index_loop _ (fun k (x : Words) => Chunks 960 k (fun i t => Res t 960 fun n =>
    limbOf i y (256 * (n / 16) + n % 16)) x.val.val o.val.val) _ _ _ _ (by simp) Chunks.zero ?_ ?_
  · intro i it it' x hi e hx
    have hi' : i.val < 6 := by simpa using hi
    have hxl : x.val.val.length = 6 * 960 := hx.1.trans ho
    simp only [opening.Ring.lock_coefficients_loop.body, e, bind_tc_ok, zz_mut, zz_ref, degree_eq, column_eq.2]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i5, e5⟩
    step with vec_chunk_mut (w := 960) (j := i.val) as ⟨s, bk, hs, hbk⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i10, e10⟩
    step with vec_chunk_read (w := 15360) (j := i.val) as ⟨s1, h1⟩
    have l1 : s.val.length = 960 := by rw [hs]; exact chunk_length (by omega)
    have r1 := h1 ▸ ha.2 i hi'
    step with read_limb_spec s s1 l1 r1.1 as ⟨s2, h2, h3⟩
    refine ⟨_, rfl, hx.step (hbk s2 h2) ⟨h2, fun n hn => ?_⟩⟩
    rw [h3 n hn, r1.2 _ (by omega)]
    beta_reduce
    rw [ones _ hi', one_mul]
  · intro it it' x e hx
    simp only [opening.Ring.lock_coefficients_loop.body, e, bind_tc_ok]
    exact ⟨x, rfl, limbs_iff.2 ⟨hx.1.trans ho, hx.2.1⟩⟩

/-- The 960 values that lock_coefficients reads, as four polynomials, are the model's columns. -/
theorem columnsOf_lock (y : RQ) :
    columnsOf (fun n => coefficient y (256 * (n / 16) + n % 16)) = lockColumns (coefficients y) := by
  funext i
  have := i.isLt
  rw [columnsOf, lockColumns]
  split_ifs with h
  · rw [coefficient, dif_pos (by omega)]; rfl
  · rfl

theorem exists_rows (hr : IsRing r) : ∃ ψ : (i : ℕ) → ZMod (prime i), ∀ i : Usize, i.val < 6 →
    Array.index_usize r i ⦃ l => IsKernel l.row (ψ i) [] ∧ (l.crt.val : ZMod (prime i)) = crt i ⦄ := by
  have h (i : ℕ) : ∃ ψ : ZMod (prime i), ∀ h : i < 6, IsKernel (r.val[i]'(by simpa using h)).row ψ [] ∧
      ((r.val[i]'(by simpa using h)).crt.val : ZMod (prime i)) = crt i := by
    by_cases hi : i < 6
    · obtain ⟨_, _, _, ψ, -, -, -, h1, h2⟩ := hr.limb i hi
      exact ⟨ψ, fun _ => ⟨h1, by rw [h2 hi, crt]⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose ψ h using h
  exact ⟨ψ, fun i hi => spec_mono (Array.index_usize_spec r i (by simpa using hi)) fun _ e => e ▸ h i hi⟩
theorem rowValue_congr {p : ℕ} {ψ : ZMod p} {f g : ℕ → ZMod p} (h : ∀ k < 256, f k = g k) (s : ℕ) :
    rowValue ψ f s = rowValue ψ g s := sum_congr rfl fun k hk => by rw [h k (mem_range.1 hk)]
/-- The products in slots, summed over the columns, are the values of the sum of the products of rows. -/
theorem sum_columns {i : ℕ} (hi : i < 6) {ψ : ZMod (prime i)} (hψ : ψ ^ 256 = -1) (keys : ℕ) (sc : ℕ → ℕ) (B : ℕ → LockRow ℤ)
    (x : ℕ → ℕ → ZQ) (s : ℕ) :
    ∑ c ∈ range (4 * keys), 2 ^ 32 * (sc c : ZMod (prime i)) * crt i *
        rowValue ψ (fun k => (B (c / 4) (Fin.ofNat 4 c) (Fin.ofNat 256 k) : ZMod (prime i))) s *
        rowValue ψ (fun e => if e < 240 then ((x (c / 4) (240 * (c % 4) + e)).val : ℕ) else 0) s * (2 ^ 32)⁻¹ =
      rowValue ψ (fun t => crt i * ((∑ k ∈ range keys, lockDot (fun c j => (sc (4 * k + c.val) : ZQ) * (B k c j : ZQ))
        (columnsOf (x k)) (Fin.ofNat 256 t)).val : ℕ)) s := by
  have : Fact (prime i).Prime := ⟨prime_prime i (by omega)⟩
  have hR : (2 ^ 32 : ZMod (prime i)) ≠ 0 := pow_ne_zero _ (right_ne_zero_of_mul_eq_one (two_unit (prime_size i (by omega)).1))
  have e1 (t : ℕ) : ((∑ k ∈ range keys, lockDot (fun c j => (sc (4 * k + c.val) : ZQ) * (B k c j : ZQ))
      (columnsOf (x k)) (Fin.ofNat 256 t)).val : ZMod (prime i)) = ∑ k ∈ range keys, ∑ c : Fin 4, Common.ringMul
        (fun j => (sc (4 * k + c.val) : ZMod (prime i)) * (B k c j : ZMod (prime i)))
        (fun j => down i hi (columnsOf (x k) j)) c (Fin.ofNat 256 t) := by
    simp only [down_val hi, lockDot, Common.ringMul, map_sum, map_mul, apply_ite (down i hi), map_neg, map_natCast, map_intCast]
  have e2 (F : ℕ → Fin 4 → ℕ → ZMod (prime i)) : rowValue ψ (fun t => crt i * ∑ k ∈ range keys, ∑ c, F k c t) s =
      ∑ k ∈ range keys, ∑ c, crt i * rowValue ψ (F k c) s := by
    simp only [rowValue, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_comm
  simp only [e1]
  rw [e2, Nat.mul_comm 4 keys, sum_range_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun c _ => ?_
  have hc := c.isLt
  rw [rowValue_ringMul hψ, show (4 * k + c.val) / 4 = k by omega, show (4 * k + c.val) % 4 = c.val by omega,
    show Fin.ofNat 4 (4 * k + c.val) = c from Fin.ext (by simp only [Fin.val_ofNat]; omega),
    rowValue_congr (f := fun e => down i hi (columnsOf (x k) (finProdFinEquiv (c, Fin.ofNat 256 e))))
      (g := fun e => if e < 240 then ((x k (240 * c.val + e)).val : ℕ) else 0) fun e he => by
        have h1 : (finProdFinEquiv (c, Fin.ofNat 256 e) : Fin (4 * 256)).val = e + 256 * c.val := by
          simp only [finProdFinEquiv_apply_val, Fin.val_ofNat, Nat.mod_eq_of_lt he]
        simp only [columnsOf, h1, show (e + 256 * c.val) % 256 = e by omega, show (e + 256 * c.val) / 256 = c.val by omega,
          apply_ite (down i hi), map_zero, down_val hi]]
  have e3 : rowValue ψ (fun j => (sc (4 * k + c.val) : ZMod (prime i)) * (B k c (Fin.ofNat 256 j) : ZMod (prime i))) s =
      sc (4 * k + c.val) * rowValue ψ (fun j => (B k c (Fin.ofNat 256 j) : ZMod (prime i))) s := by
    simp only [rowValue, mul_sum, mul_assoc]
  rw [e3]
  generalize (2 ^ 32 : ZMod (prime i)) = R at hR ⊢
  field_simp

theorem multiply_columns_spec {ψ : (i : ℕ) → ZMod (prime i)} (hψ : ∀ i : Usize, i.val < 6 →
      Array.index_usize r i ⦃ l => IsKernel l.row (ψ i) [] ∧ (l.crt.val : ZMod (prime i)) = crt i ⦄)
    (m : opening.Multipliers) (keys : ℕ) (sc : ℕ → ℕ) (B : ℕ → ℕ → LockRow ℤ) (hrows : m.rows.val ≤ 64) (hkeys : keys ≤ 8)
    (hc : m.columns.val = 4 * keys) (hl : m.values.val.length = 6 * (256 * (m.rows.val * m.columns.val)))
    (hm : ∀ i < 6, ∀ row < m.rows.val, ∀ c < m.columns.val, ∀ s < 256,
      m.values.val[256 * (m.rows.val * m.columns.val) * i + (256 * (row * m.columns.val + c) + s)]!.val =
        (2 ^ 32 * (sc c : ZMod (prime i)) * crt i *
          rowValue (ψ i) (fun k => (B row (c / 4) (Fin.ofNat 4 c) (Fin.ofNat 256 k) : ZMod (prime i))) s).val) :
    Multiplies r m m.rows.val keys fun row k c j => (sc (4 * k + c.val) : ZQ) * (B row k c j : ZQ) := by
  intro v x hv hx
  unfold opening.Ring.multiply_columns opening.Ring.multiply_columns_loop0 opening.Ring.multiply_columns_loop1
  simp only [limbs_eq, row_eq, zz_ref, bind_tc_ok]
  step as ⟨w, ew⟩
  step as ⟨n, en⟩
  step as ⟨a1, ea1⟩
  step as ⟨x0, ex0⟩
  step as ⟨a2, ea2⟩
  step as ⟨o, eo⟩
  have hx0 : x0.val.val.length = 6 * w.val := by rw [ex0, List.length_replicate, ea1]
  have ho : o.val.val.length = 6 * n.val := by rw [eo, List.length_replicate, ea2]
  have hrc : m.rows.val * m.columns.val ≤ 64 * 32 := Nat.mul_le_mul hrows (by omega)
  apply spec_bind (Pₘ := fun y : opening.Ring × Words => y.1 = r ∧ y.2.val.val.length = 6 * w.val ∧ ∀ i < 6, ∀ c < m.columns.val,
    Res (chunk 256 c (chunk w.val i y.2.val.val)) 256
      (rowValue (ψ i) fun e => if e < 240 then ((x (c / 4) (240 * (c % 4) + e)).val : ℕ) else 0))
  · refine Rust.index_loop _ (fun k (y : opening.Ring × Words) => y.1 = r ∧ Chunks w.val k (fun i t => ∀ c < m.columns.val,
      Res (chunk 256 c t) 256 (rowValue (ψ i) fun e => if e < 240 then ((x (c / 4) (240 * (c % 4) + e)).val : ℕ) else 0))
      y.2.val.val x0.val.val) _ _ _ _ (by simp) ⟨rfl, Chunks.zero⟩ ?_ ?_
    · rintro i it it' ⟨_, y⟩ hi e ⟨rfl, hy⟩
      have hi' : i.val < 6 := by simpa using hi
      have hyl : y.val.val.length = 6 * w.val := hy.1.trans hx0
      have := limb_le (n := w.val) hi'
      have : i.val * w.val ≤ 6 * 8192 := Nat.mul_le_mul (by omega) (by omega)
      simp only [opening.Ring.multiply_columns_loop0.body, e, bind_tc_ok, zz_mut, column_eq.2]
      step with hψ as ⟨l, hK, _⟩
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      have : i2.val * w.val ≤ 6 * 8192 := Nat.mul_le_mul (by omega) (by omega)
      step as ⟨i3, e3⟩
      obtain ⟨f1, f2⟩ := mul_facts e1 e2 e3
      step with vec_chunk_mut (w := w.val) (j := i.val) as ⟨s, bk, hs, hbk⟩
      step as ⟨i5, e5⟩
      have h0 : s.val = List.replicate (256 * m.columns.val) 0#u32 := by
        rw [hs, hy.2.2 _ le_rfl, ex0, chunk_replicate (by omega), ew, Nat.mul_comm]
      step with columns_spec hK s v i5 m.columns.val (fun j k => ((x j k).val : ℕ)) h0 (by omega) (fun j h => by
        have := hx j h
        refine ⟨by have := this.1; omega, fun k hk => ?_⟩
        rw [e5, Nat.mul_comm, this.2 i hi' k hk, ZMod.val_natCast]) as ⟨s1, h1, h2⟩
      exact ⟨_, rfl, rfl, hy.step (hbk s1 (by omega)) h2⟩
    · rintro it it' ⟨_, y⟩ e ⟨rfl, hy⟩
      simp only [opening.Ring.multiply_columns_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, rfl, hy.1.trans hx0, hy.2.1⟩
  rintro ⟨_, x1⟩ ⟨rfl, hx1, hx2⟩
  dsimp only at hψ hx1 hx2 ⊢
  apply spec_bind (Pₘ := fun y : Words => Each n.val y.val.val fun i π => crt i * ((∑ k ∈ range keys,
    lockDot (fun c j => (sc (4 * k + c.val) : ZQ) * (B (π / 256) k c j : ZQ)) (columnsOf (x k)) (Fin.ofNat 256 π)).val : ℕ))
  swap
  · intro y hy
    rw [show 256 * m.rows.val = n.val by omega]
    exact fractions_of_each _ n n _ le_rfl (deref_val _ ▸ hy)
  refine Rust.index_loop _ (fun k (y : opening.Ring × Words) => y.1 = _ ∧ Chunks n.val k (fun i t => Res (p := prime i) t n.val fun π =>
    crt i * ((∑ k ∈ range keys, lockDot (fun c j => (sc (4 * k + c.val) : ZQ) * (B (π / 256) k c j : ZQ)) (columnsOf (x k))
      (Fin.ofNat 256 π)).val : ℕ)) y.2.val.val o.val.val) _ _ _ _ (by simp) ⟨rfl, Chunks.zero⟩ ?_ ?_
  · rintro i it it' ⟨_, y⟩ hi e ⟨rfl, hy⟩
    have hi' : i.val < 6 := by simpa using hi
    have hyl : y.val.val.length = 6 * n.val := hy.1.trans ho
    have := limb_le (n := n.val) hi'
    have := limb_le (n := w.val) hi'
    have := limb_le (n := 256 * (m.rows.val * m.columns.val)) hi'
    have g1 : n.val * m.columns.val = 256 * (m.rows.val * m.columns.val) := by rw [en]; ring
    have : i.val * n.val ≤ 6 * 16384 := Nat.mul_le_mul (by omega) (by omega)
    have : i.val * w.val ≤ 6 * 8192 := Nat.mul_le_mul (by omega) (by omega)
    simp only [opening.Ring.multiply_columns_loop1.body, e, bind_tc_ok, zz_mut, zz_ref]
    step as ⟨i2, e2⟩
    have g2 : i.val * i2.val = 256 * (m.rows.val * m.columns.val) * i.val := by rw [e2, g1, Nat.mul_comm]
    step as ⟨i3, e3⟩
    step with vec_from_read as ⟨vs, hvs⟩
    step with hψ as ⟨l, hK, _⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    have : i5.val * n.val ≤ 6 * 16384 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i6, e6⟩
    obtain ⟨f1, f2⟩ := mul_facts e4 e5 e6
    step with vec_chunk_mut (w := n.val) (j := i.val) as ⟨s, bk, hs, hbk⟩
    step as ⟨i7, e7⟩
    rw [Nat.mul_comm] at e7
    step with vec_from_read as ⟨s1, hs1⟩
    have h0 : s.val = List.replicate (256 * m.rows.val) 0#u32 := by
      rw [hs, hy.2.2 _ le_rfl, eo, chunk_replicate (by omega), en, Nat.mul_comm]
    step with multiply_rows_spec hK s vs s1 m.columns m.rows.val _ _
      (fun row t => crt i * ((∑ k ∈ range keys, lockDot (fun c j => (sc (4 * k + c.val) : ZQ) * (B row k c j : ZQ))
        (columnsOf (x k)) (Fin.ofNat 256 t)).val : ℕ)) h0 (by omega) hrows
      ⟨by rw [hvs, List.length_drop]; omega, fun row h1 c h2 t h3 => by
        rw [← hm i hi' row h1 c h2 t h3, hvs, e3, g2]
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]⟩
      ⟨by rw [hs1, List.length_drop]; omega, fun c h2 t h3 => by
        rw [← (hx2 i hi' c h2).of_chunk t h3, chunk_get _ (by omega), hs1, e7]
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]⟩
      (fun row _ t _ => hc ▸ sum_columns hi' hK.psi keys sc (B row) x t) as ⟨s2, h2⟩
    rw [show 256 * m.rows.val = n.val by omega] at h2
    refine ⟨_, rfl, rfl, hy.step (hbk s2 h2.1) (h2.congr fun π _ => ?_)⟩
    rw [show Fin.ofNat 256 (π % 256) = Fin.ofNat 256 π from Fin.ext (by simp only [Fin.val_ofNat]; omega)]
  · rintro it it' ⟨_, y⟩ e ⟨rfl, hy⟩
    simp only [opening.Ring.multiply_columns_loop1.body, e, bind_tc_ok]
    exact ⟨y, rfl, hy.1.trans ho, hy.2.1⟩

@[step] theorem Ring.multipliers_spec (hr : IsRing r) (a : Slice (alloc.vec.Vec (alloc.vec.Vec I64))) (scale : Slice U64)
    (keys : ℕ) (B : ℕ → ℕ → LockRow ℤ) (hrows : a.val.length ≤ 64) (hkeys : keys ≤ 8) (hs : scale.val.length = 4 * keys)
    (ha : ∀ row < a.val.length, a.val[row]!.val.length = 4 * keys ∧ ∀ k < keys, ∀ c : Fin 4,
      (a.val[row]!.val[4 * k + c.val]!).val.length = 256 ∧ ∀ i : Fin 256,
        (a.val[row]!.val[4 * k + c.val]!).val[i.val]!.val = B row k c i ∧ |B row k c i| < 2 ^ 62) :
    opening.Ring.multipliers r a scale ⦃ m => Multiplies r m a.val.length keys fun row k c i =>
      (scale.val[4 * k + c.val]!.val : ZQ) * (B row k c i : ZQ) ⦄ := by
  obtain ⟨ψ, hψ⟩ := exists_rows hr
  unfold opening.Ring.multipliers opening.Ring.multipliers_loop
  simp only [limbs_eq, row_eq]
  have hrc : a.val.length * scale.val.length ≤ 64 * 32 := Nat.mul_le_mul hrows (by omega)
  have ra : a.len.val = a.val.length := by simp
  have rs : scale.len.val = scale.val.length := by simp
  step as ⟨cnt, ec⟩
  rw [ra, rs] at ec
  step as ⟨n, en⟩
  step as ⟨t, et⟩
  step as ⟨o, eo, _⟩
  have ho : o.val.length = 6 * n.val := by rw [eo, List.length_replicate, et]
  apply spec_bind (Pₘ := fun y : alloc.vec.Vec U32 => y.val.length = 6 * n.val ∧ ∀ i < 6, ∀ x < cnt.val,
    Res (chunk 256 x (chunk n.val i y.val)) 256 fun s => (2 ^ 32 * scale.val[x % scale.val.length]!.val * crt i : ZMod (prime i)) *
      rowValue (ψ i) (fun k => (B (x / scale.val.length) (x % scale.val.length / 4) (Fin.ofNat 4 (x % scale.val.length))
        (Fin.ofNat 256 k) : ZMod (prime i))) s)
  · refine Rust.index_loop _ (fun k (y : opening.Ring × alloc.vec.Vec U32) => y.1 = r ∧ Chunks n.val k (fun i t => ∀ x < cnt.val,
      Res (chunk 256 x t) 256 fun s => (2 ^ 32 * scale.val[x % scale.val.length]!.val * crt i : ZMod (prime i)) *
      rowValue (ψ i) (fun k => (B (x / scale.val.length) (x % scale.val.length / 4) (Fin.ofNat 4 (x % scale.val.length))
        (Fin.ofNat 256 k) : ZMod (prime i))) s) y.2.val o.val) _ _ _ _ (by simp) ⟨rfl, Chunks.zero⟩ ?_ ?_
    · rintro i it it' ⟨_, y⟩ hi e ⟨rfl, hy⟩
      have hi' : i.val < 6 := by simpa using hi
      have hyl : y.val.length = 6 * n.val := hy.1.trans ho
      have := limb_le (n := n.val) hi'
      have : i.val * n.val ≤ 6 * 524288 := Nat.mul_le_mul (by omega) (by omega)
      simp only [opening.Ring.multipliers_loop.body, e, bind_tc_ok]
      step with hψ as ⟨l, hK, hcrt⟩
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      have : i2.val * n.val ≤ 6 * 524288 := Nat.mul_le_mul (by omega) (by omega)
      step as ⟨i3, e3⟩
      obtain ⟨f1, f2⟩ := mul_facts e1 e2 e3
      step with vec_chunk_mut (w := n.val) (j := i.val) as ⟨s, bk, hs1, hbk⟩
      have l1 : s.val.length = 256 * cnt.val := by rw [hs1, chunk_length (by omega)]; omega
      step with multipliers_spec hK s a scale cnt.val (fun x k => B (x / scale.val.length) (x % scale.val.length / 4)
        (Fin.ofNat 4 (x % scale.val.length)) (Fin.ofNat 256 k)) l1 (fun x hx => by
          have h0 : 0 < scale.val.length := Nat.pos_of_ne_zero fun h => by rw [ec, h] at hx; omega
          have h1 : x / scale.val.length < a.val.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
          have h2 := Nat.mod_lt x h0
          obtain ⟨b1, b2⟩ := ha _ h1
          obtain ⟨b3, b4⟩ := b2 (x % scale.val.length / 4) (by omega) (Fin.ofNat 4 (x % scale.val.length))
          rw [Fin.val_ofNat, Nat.div_add_mod] at b3 b4
          refine ⟨h0, h1, by omega, b3.ge, fun k hk => ?_⟩
          have := b4 (Fin.ofNat 256 k)
          rwa [Fin.val_ofNat, Nat.mod_eq_of_lt hk] at this) as ⟨s1, h1, h2⟩
      exact ⟨_, rfl, rfl, hy.step (hbk s1 (by omega)) (hcrt ▸ h2)⟩
    · rintro it it' ⟨_, y⟩ e ⟨rfl, hy⟩
      simp only [opening.Ring.multipliers_loop.body, e, bind_tc_ok]
      exact ⟨y, rfl, hy.1.trans ho, hy.2.1⟩
  · rintro y ⟨h1, h2⟩
    refine (spec_ok _).2 (ra ▸ multiply_columns_spec hψ ⟨y, a.len, scale.len⟩ keys (fun c => scale.val[c]!.val) B (ra ▸ hrows) hkeys
      (rs ▸ hs) (by dsimp only; rw [h1, ra, rs]; omega) fun i hi row hrow c hc s hs' => ?_)
    dsimp only at hrow hc ⊢
    rw [ra] at hrow ⊢
    rw [rs] at hc ⊢
    have hx : row * scale.val.length + c < cnt.val := by
      have := Nat.mul_le_mul_right scale.val.length (show row + 1 ≤ a.val.length from hrow)
      rw [Nat.add_mul] at this; omega
    have := (h2 i hi _ hx).of_chunk s hs'
    rw [chunk_get _ (by omega), Nat.mul_add_mod_of_lt hc, Nat.mul_comm row, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc,
      Nat.add_zero, Nat.mul_comm _ row] at this
    rw [show 256 * (a.val.length * scale.val.length) = n.val by omega, this]

theorem fraction_lt (x : ZQ) : fraction x < 2 ^ 128 := Nat.mod_lt _ (by norm_num)

/-- A fraction lies within seven units below 2 ^ 128 x / Q, modulo 2 ^ 128. -/
theorem fraction_near (x : ZQ) : ∃ j : ℤ, 0 ≤ (2 : ℝ) ^ 128 * (x.val / Q + j) - fraction x ∧
    (2 : ℝ) ^ 128 * (x.val / Q + j) - fraction x ≤ 7 := by
  have part (p y : ℕ) (hp : 0 < p) (hp' : p < 2 ^ 30) (hy : y < p) :
      0 ≤ (2 : ℝ) ^ 128 * (y / p) - partFraction p y ∧ (2 : ℝ) ^ 128 * (y / p) - partFraction p y ≤ 7 / 6 := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
    have h1 := Nat.div_add_mod (2 ^ 128 - 1) p
    have h2 := Nat.div_add_mod (((2 ^ 128 - 1) % p + 1) * 2 ^ 64) p
    have h3 := Nat.mod_lt (((2 ^ 128 - 1) % p + 1) * 2 ^ 64) hp
    have h4 := Nat.div_add_mod (y * (((2 ^ 128 - 1) % p + 1) * 2 ^ 64 / p)) (2 ^ 64)
    have h5 := Nat.mod_lt (y * (((2 ^ 128 - 1) % p + 1) * 2 ^ 64 / p)) (show 0 < 2 ^ 64 by norm_num)
    rw [partFraction]
    generalize y * (((2 ^ 128 - 1) % p + 1) * 2 ^ 64 / p) / 2 ^ 64 = d at h4 ⊢
    generalize y * (((2 ^ 128 - 1) % p + 1) * 2 ^ 64 / p) % 2 ^ 64 = d' at h4 h5
    generalize ((2 ^ 128 - 1) % p + 1) * 2 ^ 64 % p = e at h2 h3
    generalize ((2 ^ 128 - 1) % p + 1) * 2 ^ 64 / p = low at h2 h4
    generalize (2 ^ 128 - 1) % p = m at h1 h2
    generalize (2 ^ 128 - 1) / p = high at h1
    have g1 : (p : ℝ) * high + m + 1 = 2 ^ 128 := by exact_mod_cast (show p * high + m + 1 = 2 ^ 128 by omega)
    have g2 : (p : ℝ) * low + e = (m + 1) * 2 ^ 64 := by exact_mod_cast h2
    have g3 : (e : ℝ) < p := by exact_mod_cast h3
    have g4 : (2 : ℝ) ^ 64 * d + d' = y * low := by exact_mod_cast h4
    have g5 : (d' : ℝ) < 2 ^ 64 := by exact_mod_cast h5
    have g6 : (y : ℝ) < 2 ^ 30 := by exact_mod_cast hy.trans hp'
    have key : (2 : ℝ) ^ 128 * (y / p) - (y * high + d : ℕ) = (y * (e / p) + d') / 2 ^ 64 := by
      push_cast; field_simp
      linear_combination (-(y : ℝ) * 2 ^ 64) * g1 - (y : ℝ) * g2 - (p : ℝ) * g4
    have g7 : (e : ℝ) / p ≤ 1 := (div_le_one hp0).2 g3.le
    have g8 : (y : ℝ) * (e / p) ≤ 2 ^ 30 := (mul_le_of_le_one_right (Nat.cast_nonneg _) g7).trans g6.le
    rw [key]
    exact ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; linarith⟩
  let y (i : ℕ) := x.val * inverseMod (Q / prime i) (prime i) % prime i
  have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have hsum : ((∑ i ∈ range 6, y i * (Q / prime i) : ℕ) : ZQ) = x := eq_of_residues fun j hj => by
    have : NeZero (prime j) := ⟨(prime_prime j (by omega)).ne_zero⟩
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (prime_dvd_Q hj), ← ZMod.natCast_eq_natCast_iff', Nat.cast_sum,
      sum_eq_single j (fun i hi hij => by
        rw [Nat.cast_mul, (ZMod.natCast_eq_zero_iff (Q / prime i) _).2
          ((by decide +kernel : ∀ i < 6, ∀ j < 6, i ≠ j → prime j ∣ Q / prime i) i (mem_range.1 hi) j hj hij), mul_zero])
        (fun h => absurd (mem_range.2 hj) h), Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, inverseMod, ZMod.natCast_zmod_val,
      mul_assoc, ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).2
        ((by decide +kernel : ∀ j < 6, (Q / prime j).Coprime (prime j)) j hj)), mul_one]
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∑ i ∈ range 6, y i * (Q / prime i) = x.val + Q * J :=
    ⟨_, by rw [← hsum, ZMod.val_natCast]; exact (Nat.mod_add_div _ _).symm⟩
  have hreal : ∑ i ∈ range 6, (y i : ℝ) / prime i = x.val / Q + J := by
    have := congrArg (Nat.cast : ℕ → ℝ) hJ
    push_cast at this
    rw [show (x.val : ℝ) / Q + J = (x.val + Q * J) / Q by field_simp, ← this, sum_div]
    refine sum_congr rfl fun i hi => ?_
    have h0 : (prime i : ℝ) ≠ 0 := by exact_mod_cast (prime_prime i (by have := mem_range.1 hi; omega)).ne_zero
    rw [Nat.cast_div (prime_dvd_Q (mem_range.1 hi)) h0]
    field_simp
  have hb (i : ℕ) (hi : i ∈ range 6) := part (prime i) (y i) (by have := prime_size i (by have := mem_range.1 hi; omega); omega)
    (prime_size i (by have := mem_range.1 hi; omega)).2 (Nat.mod_lt _ (prime_prime i (by have := mem_range.1 hi; omega)).pos)
  have lo := sum_nonneg fun i hi => (hb i hi).1
  have up := sum_le_sum fun i hi => (hb i hi).2
  rw [sum_sub_distrib, ← mul_sum, hreal, ← Nat.cast_sum] at lo up
  have hd := congrArg (Nat.cast : ℕ → ℝ) (Nat.div_add_mod (∑ i ∈ range 6, partFraction (prime i) (y i)) (2 ^ 128))
  refine ⟨J - ((∑ i ∈ range 6, partFraction (prime i) (y i)) / 2 ^ 128 : ℕ), ?_⟩
  rw [show fraction x = (∑ i ∈ range 6, partFraction (prime i) (y i)) % 2 ^ 128 from rfl]
  generalize ∑ i ∈ range 6, partFraction (prime i) (y i) = S at *
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hd
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat] at up
  constructor <;> linarith

/-- Slots name one element. -/
theorem Slots.unique {v : List U32} {x y : RQ} (hx : Slots v x) (hy : Slots v y) : x = y := by
  refine coefficients.injective (funext fun k => eq_of_residues fun i hi => ?_)
  have : Fact (prime i).Prime := ⟨prime_prime i (by omega)⟩
  obtain ⟨r1, r2, r3⟩ := common_roots (i := i) (by omega)
  have h11 : 11 < prime i := by revert hi; generalize i = j; revert j; decide +kernel
  have := wholeValue_inj h11 (neg_one_of_primitive r1) r2 r3 (c := limbOf i x) (c' := limbOf i y) (fun s hs => by
    have h := ZMod.val_injective _ ((hx.2 i hi s hs).symm.trans (hy.2 i hi s hs))
    rw [← slotOf_eq, ← slotOf_eq]
    exact mul_left_cancel₀ (pow_ne_zero _ (right_ne_zero_of_mul_eq_one (two_unit h11))) h) k k.isLt
  rw [limbOf, limbOf, coefficient, coefficient, dif_pos k.isLt, dif_pos k.isLt] at this
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this

theorem ofFirst_coefficient (y : RQ) : ofFirst 15360 (coefficient y) = y := by
  rw [ofFirst, LinearEquiv.symm_apply_eq]
  funext k
  rw [if_pos (show k.val < 15360 from k.isLt), coefficient, dif_pos k.isLt]

theorem ofFirst_mul (n : ℕ) (κ : ZQ) (x : ℕ → ZQ) : ofFirst n (fun j => κ * x j) = κ • ofFirst n x := by
  rw [ofFirst, ofFirst, ← map_smul]
  refine congrArg _ (funext fun k => ?_)
  rw [Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero]

end Refine.GraupelFhe
