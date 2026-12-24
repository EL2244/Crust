import Refine.GraupelFhe.Proof.Ring
/-! # The methods of Ring that the dealer and resharing call -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe

variable {r : opening.Ring}

theorem subtract_each (hr : IsRing r) (a b : Slice U32) (n : ℕ) (f g : (i : ℕ) → ℕ → ZMod (prime i)) (ha : Each n a.val f)
    (hb : Each n b.val g) : opening.Ring.subtract r a b ⦃ out => Each n out.val fun i k => f i k - g i k ⦄ := by
  unfold opening.Ring.subtract opening.Ring.subtract_loop
  simp only [limbs_eq]
  have hl := ha.1
  have hl' := hb.1
  step as ⟨m, em⟩
  have hm : m.val = n := by scalar_tac
  refine Rust.index_loop _ (fun k (x : opening.Ring × Slice U32) => x.1 = r ∧ Chunks n k (fun i t => Res t n fun k =>
    f i k - g i k) x.2.val a.val) _ _ _ _ (by simp) ⟨rfl, Chunks.zero⟩ ?_ ?_
  · rintro i it it' ⟨_, y⟩ hi e ⟨rfl, hy⟩
    have hi' : i.val < 6 := by simpa using hi
    have hyl : y.val.length = 6 * n := hy.1.trans hl
    have := limb_le (n := n) hi'
    have : i.val * m.val + m.val ≤ a.val.length := by rw [hm, Nat.mul_comm]; omega
    simp only [opening.Ring.subtract_loop.body, e, bind_tc_ok]
    step with ring_at hr as ⟨l, hL⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have : i2.val * m.val ≤ a.val.length := by rw [e2, Nat.add_mul]; omega
    step as ⟨i3, e3⟩
    obtain ⟨f1, f2⟩ := mul_facts e1 e2 e3
    rw [hm] at f1 f2
    step with chunk_mut (w := n) (j := i.val) as ⟨s, bk, hs, hbk⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    have : i5.val * m.val ≤ a.val.length := by rw [e5, Nat.add_mul]; omega
    step as ⟨i6, e6⟩
    obtain ⟨f3, f4⟩ := mul_facts e4 e5 e6
    rw [hm] at f3 f4
    step with chunk_read (w := n) (j := i.val) as ⟨s1, h1⟩
    have p1 : Res s.val n (f i) := by rw [hs, hy.2.2 _ le_rfl]; exact ha.2 i hi'
    step with Portable.sub_spec hL.modulus s s1 n _ _ p1 (h1 ▸ (hb.2 i hi').pre) as ⟨s3, h3⟩
    exact ⟨_, rfl, rfl, hy.step (hbk s3 h3.1) h3⟩
  · rintro it it' ⟨_, y⟩ e ⟨rfl, hy⟩
    simp only [opening.Ring.subtract_loop.body, e, bind_tc_ok]
    exact ⟨y, rfl, hy.1.trans hl, hy.2.1⟩

theorem column_spec (k : Slice (Array U64 6#usize)) (i : Usize) (hi : i.val < 6) :
    opening.column k i ⦃ v => v.val.length = k.val.length ∧ ∀ j, ∀ h : j < k.val.length, v.val[j]! = k.val[j].val[i.val]! ⦄ := by
  unfold opening.column opening.column_loop
  refine spec_mono (push_loop _ (fun j (x : U64) => ∀ h : j < k.val.length, x = k.val[j].val[i.val]!) _ _ rfl
    (fun j it it' v hj e hv => ?_) (fun it it' v e => by simp [opening.column_loop.body, e]))
    fun v h => ⟨by simpa using h.1, fun j hj => h.2 j (by simpa using hj) hj⟩
  have hj' : j.val < k.val.length := by simpa using hj
  have := k.property
  simp only [opening.column_loop.body, e, bind_tc_ok]
  step as ⟨a, ha⟩
  step with array_at as ⟨x, hx⟩
  step as ⟨v', hv'⟩
  exact ⟨x, v', fun _ => by rw [hx, ha], rfl, hv'⟩

theorem lincomb_at_spec {p : ℕ} {K : kernel.portable.Portable} (hK : IsModulus K p) (out : Slice U32) (a : Slice Words)
    (start : Usize) (k : Slice U64) (hl : k.val.length = a.val.length) (h128 : a.val.length ≤ 128)
    (ha : ∀ j, ∀ h : j < a.val.length, start.val + out.val.length ≤ a.val[j].val.val.length ∧
      ∀ x ∈ a.val[j].val.val, x.val < 2 ^ 30) :
    kernel.portable.Portable.lincomb_at K out a start k ⦃ o => Res (p := p) o.val out.val.length fun s =>
      ∑ j ∈ range a.val.length, (k.val[j]!.val : ZMod p) *
        ((a.val[j]?.map fun w => w.val.val[start.val + s]!.val).getD 0 : ℕ) ⦄ := by
  have : Fact p.Prime := ⟨hK.prime⟩
  have := hK.small
  have := hK.large
  unfold kernel.portable.Portable.lincomb_at
  step
  step
  step as ⟨q, hq⟩
  step as ⟨c, l1, v1⟩
  rw [hq] at v1
  refine spec_mono (Portable.dot_terms_spec hK out a ⟨0#usize, 1#usize, start⟩ _ (fun j hj => ?_) fun j hj => ?_) fun o h => ?_
  · rw [deref_val] at hj ⊢
    rw [v1 j (l1 ▸ hj)]; exact Nat.mod_lt _ (by omega)
  · rw [deref_val, l1, hl] at hj
    simpa [hj] using ha j hj
  · refine h.congr fun s _ => ?_
    have h2 : (2 ^ 32 : ZMod p) ≠ 0 := pow_ne_zero _ (right_ne_zero_of_mul_eq_one (two_unit hK.large))
    rw [deref_val, l1, hl, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [v1 j (hl ▸ mem_range.1 hj), ZMod.natCast_mod]
    simp only [UScalar.ofNatCore_val_eq, Nat.zero_add, Nat.mul_one]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    generalize (2 ^ 32 : ZMod p) = R at h2 ⊢
    field_simp

theorem Limbs.small {n : ℕ} {v : List U32} {x : ℕ → ZQ} (h : Limbs n v x) : ∀ w ∈ v, w.val < 2 ^ 30 := by
  intro w hw
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hw
  have hn : 0 < n := by have := h.1; omega
  have h6 : m / n < 6 := by rw [Nat.div_lt_iff_lt_mul hn]; exact h.1 ▸ hm
  have e := h.2 (m / n) h6 (m % n) (Nat.mod_lt _ hn)
  rw [Nat.div_add_mod, getElem!_pos v m hm] at e
  have := prime_size (m / n) (by omega)
  have := Nat.mod_lt (x (m % n)).val (show 0 < prime (m / n) by omega)
  omega

theorem Ring.from_integers_spec' (hr : IsRing r) (v : Slice I64) (hn : v.val.length ≤ 15360) (hv : ∀ x ∈ v.val, |x.val| < 2 ^ 62) :
    opening.Ring.from_integers r v ⦃ out => Slots out.val.val (ofFirst v.val.length fun k => (v.val[k]!.val : ℤ)) ⦄ := by
  refine spec_mono (from_integers_each hr v hn fun k hk => hv _ (by rw [getElem!_pos v.val k hk]; exact List.getElem_mem _))
    fun out h => slots_iff.2 (h.congr fun i hi s _ => ?_)
  rw [slotOf_congr fun k hk => ?_]
  rw [limbOf_eq hi, coefficient_ofFirst _ _ hk]
  split_ifs <;> simp
theorem Ring.subtract_slots (hr : IsRing r) (a b : Slice U32) (x y : RQ) (ha : Slots a.val x) (hb : Slots b.val y) :
    opening.Ring.subtract r a b ⦃ out => Slots out.val (x - y) ⦄ := by
  refine spec_mono (subtract_each hr a b _ _ _ (slots_iff.1 ha) (slots_iff.1 hb)) fun out h =>
    slots_iff.2 (h.congr fun i hi s _ => ?_)
  obtain ⟨ev, -, -, e⟩ := exists_slot i hi s
  rw [← e, ← e, ← e, map_sub, mul_sub]
theorem Ring.add_limbs (hr : IsRing r) (a b : Slice U32) (n : ℕ) (x y : ℕ → ZQ) (ha : Limbs n a.val x) (hb : Limbs n b.val y) :
    opening.Ring.add r a b ⦃ out => Limbs n out.val fun k => x k + y k ⦄ := by
  refine spec_mono (add_each hr a b n _ _ (limbs_iff.1 ha) (limbs_iff.1 hb)) fun out h => limbs_iff.2 (h.congr fun i hi j _ => ?_)
  rw [down_val hi, down_val hi, down_val hi, map_add]
theorem Ring.subtract_limbs (hr : IsRing r) (a b : Slice U32) (n : ℕ) (x y : ℕ → ZQ) (ha : Limbs n a.val x) (hb : Limbs n b.val y) :
    opening.Ring.subtract r a b ⦃ out => Limbs n out.val fun k => x k - y k ⦄ := by
  refine spec_mono (subtract_each hr a b n _ _ (limbs_iff.1 ha) (limbs_iff.1 hb)) fun out h =>
    limbs_iff.2 (h.congr fun i hi j _ => ?_)
  rw [down_val hi, down_val hi, down_val hi, map_sub]
theorem Ring.scale_slots (hr : IsRing r) (a : Slice U32) (k : Array U64 6#usize) (y : RQ) (κ : ZQ) (ha : Slots a.val y)
    (hk : Scalar k κ) : opening.Ring.scale r a k ⦃ out => Slots out.val (κ • y) ⦄ := by
  refine spec_mono (scale_each hr a k _ _ (slots_iff.1 ha)) fun out h => slots_iff.2 (h.congr fun i hi s _ => ?_)
  obtain ⟨ev, -, e0, e⟩ := exists_slot i hi s
  rw [← e, ← e, Algebra.smul_def, map_mul, e0, (ZMod.natCast_eq_natCast_iff' _ _ _).2 (hk i hi)]
  ring
theorem Ring.combine_spec (hr : IsRing r) (a : Slice Words) (k : Slice (Array U64 6#usize)) (n : ℕ) (x : ℕ → ℕ → ZQ) (κ : ℕ → ZQ)
    (h0 : 0 < a.val.length) (h128 : a.val.length ≤ 128) (hl : k.val.length = a.val.length)
    (ha : ∀ j, ∀ h : j < a.val.length, Limbs n a.val[j].val.val (x j)) (hk : ∀ j, ∀ h : j < k.val.length, Scalar k.val[j] (κ j)) :
    opening.Ring.combine r a k ⦃ out => Limbs n out.val.val fun m => ∑ j ∈ range a.val.length, κ j * x j m ⦄ := by
  unfold opening.Ring.combine opening.Ring.combine_loop
  simp only [limbs_eq, zz_ref, bind_tc_ok]
  have hz := (ha 0 h0).1
  step as ⟨z, ez⟩
  have lz : z.val.val.length = 6 * n := by rw [ez]; exact hz
  step as ⟨m, em⟩
  have hm : m.val = n := by scalar_tac
  step as ⟨z1, ez1⟩
  have lz1 : z1.val.val.length = 6 * n := by rw [ez1]; exact hz
  step as ⟨o, eo⟩
  have ho : o.val.val.length = 6 * n := by rw [eo, List.length_replicate]; simpa using lz1
  have hb := o.val.property
  refine Rust.index_loop _ (fun j (y : opening.Ring × Words) => y.1 = r ∧ Chunks n j (fun i t => Res (p := prime i) t n fun m =>
    ((∑ j ∈ range a.val.length, κ j * x j m).val : ℕ)) y.2.val.val o.val.val) _ _ _ _ (by simp) ⟨rfl, Chunks.zero⟩ ?_ ?_
  · rintro i it it' ⟨_, y⟩ hi e ⟨rfl, hy⟩
    have hi' : i.val < 6 := by simpa using hi
    have hyl : y.val.val.length = 6 * n := hy.1.trans ho
    have := limb_le (n := n) hi'
    have : i.val * m.val + m.val ≤ o.val.val.length := by rw [hm, Nat.mul_comm]; omega
    simp only [opening.Ring.combine_loop.body, e, bind_tc_ok, zz_mut]
    step with ring_at hr as ⟨l, hL⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have : i2.val * m.val ≤ o.val.val.length := by rw [e2, Nat.add_mul]; omega
    step as ⟨i3, e3⟩
    obtain ⟨f1, f2⟩ := mul_facts e1 e2 e3
    rw [hm] at f1 f2
    step with vec_chunk_mut (w := n) (j := i.val) as ⟨s, bk, hs, hbk⟩
    step as ⟨i4, e4⟩
    have f4 : i4.val = n * i.val := by rw [e4, hm, Nat.mul_comm]
    step with column_spec k i hi' as ⟨c, c1, c2⟩
    have l1 : s.val.length = n := by rw [hs]; exact chunk_length (by omega)
    step with lincomb_at_spec hL.modulus s a i4 _ (by rw [deref_val, c1, hl]) h128
      (fun j h => ⟨by rw [(ha j h).1]; omega, (ha j h).small⟩) as ⟨s2, h2⟩
    rw [l1] at h2
    refine ⟨_, rfl, rfl, hy.step (hbk s2 h2.1) (h2.congr fun u hu => ?_)⟩
    rw [down_val hi', map_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    rw [deref_val, c2 j (hl ▸ hj'), (ZMod.natCast_eq_natCast_iff' _ _ _).2 (hk j (hl ▸ hj') i hi'), List.getElem?_eq_getElem hj',
      Option.map_some, Option.getD_some, f4, (ha j hj').2 i hi' u hu, ZMod.natCast_mod, down_val hi', down_val hi', map_mul]
  · rintro it it' ⟨_, y⟩ e ⟨rfl, hy⟩
    simp only [opening.Ring.combine_loop.body, e, bind_tc_ok]
    exact ⟨y, rfl, limbs_iff.2 ⟨hy.1.trans ho, hy.2.1⟩⟩
theorem Ring.scaled_spec' (num den : U64) (hd : den.val < 2 ^ 63) (hq : Nat.Coprime den.val Q) :
    opening.Ring.scaled r num den ⦃ k => ∀ i < 6, k.val[i]!.val = (2 * Q * num.val + den.val) / (2 * den.val) % prime i ⦄ :=
  scaled_spec num den hd hq

end Refine.GraupelFhe
