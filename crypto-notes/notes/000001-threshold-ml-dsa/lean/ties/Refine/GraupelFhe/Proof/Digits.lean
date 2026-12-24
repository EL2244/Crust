import Refine.GraupelFhe.Proof.Product
/-! # The rows of a lock, and the digits of a ciphertext -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe

variable {ρ : Roots} {l : lock.Lock}

theorem wide_eq : lock.WIDE = .ok 8#usize := by
  unfold lock.WIDE lock.SPECIAL; rw [limbs_eq]
  obtain ⟨x, e, h⟩ := spec_imp_exists (Usize.add_spec (x := 6#usize) (y := 2#usize) (by scalar_tac))
  rw [e]; congr 1; scalar_tac
theorem digit_three : lock.DIGIT = 3#usize := by unfold lock.DIGIT; rfl
theorem special_two : lock.SPECIAL = 2#usize := by unfold lock.SPECIAL; rfl
/-- The words v hold the elements y 0 to y (n - 1), each on all eight limbs. -/
def Wide (ρ : Roots) (n : ℕ) (v : List U32) (y : ℕ → RingOk) : Prop :=
  v.length = 8 * n * 15360 ∧ ∀ m < 8 * n, Own ρ (m % 8) (chunk 15360 m v) (digit (y (m / 8)))
theorem Wide.at {n v y} (h : Wide ρ n v y) {g i : ℕ} (hg : g < n) (hi : i < 8) :
    Own ρ i (chunk 15360 (8 * g + i) v) (digit (y g)) := by
  have := h.2 (8 * g + i) (by omega)
  rwa [show (8 * g + i) % 8 = i by omega, show (8 * g + i) / 8 = g by omega] at this
theorem Wide.append {n v d y} (h : Wide ρ n v y) (hd : Wide ρ 1 d fun _ => y n) : Wide ρ (n + 1) (v ++ d) y := by
  have h1 := h.1
  have h2 := hd.1
  refine ⟨by rw [List.length_append]; omega, fun m hm => ?_⟩
  by_cases c : m < 8 * n
  · rw [chunk_congr (l' := v) fun k hk => List.getElem?_append_left (by omega)]
    exact h.2 m c
  · have := hd.at (g := 0) (i := m % 8) one_pos (by omega)
    rw [show m / 8 = n by omega, show chunk 15360 m (v ++ d) = chunk 15360 (8 * 0 + m % 8) d from List.ext_getElem? fun k => by
      simp only [chunk, List.getElem?_take, List.getElem?_drop]
      split_ifs
      · rw [List.getElem?_append_right (by omega)]; congr 1; omega
      · rfl]
    exact this
/-- What a lock holds. -/
def LockInv (l : lock.Lock) (ρ : Roots) (B : ℕ → ℕ → RingOk) : Prop :=
  HasRoots l.limbs.val ρ ∧ Wide ρ 40 l.rows.val fun m => B (m / 2) (m % 2)

theorem Lock.from_rows_spec (rows : alloc.vec.Vec U32) (T : Table) (h : LockRows rows.val T) :
    lock.Lock.from_rows rows ⦃ l => ∃ ρ, LockInv l ρ (rowElement T) ⦄ := by
  have hl := h.1
  unfold lock.Lock.from_rows lock.Lock.from_rows_loop
  step as ⟨pr, hpr⟩
  obtain ⟨ρ, hρ⟩ := hpr.roots
  simp only [degree_eq, bind_tc_ok]
  step as ⟨n, en⟩
  have hn : n.val = 320 := by scalar_tac
  let P (m : ℕ) (t : List U32) : Prop := Own ρ (m % 8) t (digit (rowElement T (m / 8 / 2) (m / 8 % 2)))
  apply spec_bind (Pₘ := fun v : alloc.vec.Vec U32 => Chunks 15360 320 P v.val rows.val)
  swap
  · intro v hv
    exact (spec_ok _).2 ⟨ρ, hρ, hv.1.trans hl, hv.2.1⟩
  refine Rust.index_loop _ (fun k v => Chunks 15360 k P v.val rows.val) _ _ _ _ (by simp) Chunks.zero ?_ ?_
  · intro m it it' v hm e hv
    have hvl := hv.1
    simp only [lock.Lock.from_rows_loop.body, e, bind_tc_ok, degree_eq, wide_eq]
    step as ⟨i, ei⟩
    step with vec_limb_at hρ as ⟨L, hL⟩
    rw [ei] at hL
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i6, e6⟩
    step with vec_chunk_mut (w := 15360) (j := m.val) as ⟨s, bk, hs, hbk⟩
    have b1 := hL.modulus.large
    have : NeZero (prime (m.val % 8)) := ⟨by omega⟩
    have p1 : Res (p := prime (m.val % 8)) s.val 15360 fun k => (digit (rowElement T (m.val / 8 / 2) (m.val / 8 % 2)) k : ℤ) := by
      rw [hs, hv.2.2 _ le_rfl]
      refine res_chunk (by omega) fun k hk => ?_
      have := h.2 ⟨m.val / 8 / 2, by omega⟩ ⟨m.val / 8 % 2, by omega⟩ (m.val % 8) (by omega) ⟨k, hk⟩
      simp only [Fin.ext_iff, Fin.val_zero] at this
      rw [show 8 * (2 * (m.val / 8 / 2) + m.val / 8 % 2) + m.val % 8 = m.val by omega] at this
      refine Nat.cast_injective (R := ℤ) ?_
      beta_reduce
      rw [this, ZMod.val_intCast, rowElement, digit_element _ ⟨k, hk⟩,
        show Fin.ofNat 20 (m.val / 8 / 2) = ⟨m.val / 8 / 2, by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega))]
    step with Kernel.ntt_whole hL.whole s _ p1 as ⟨s1, h1⟩
    have q1 := hbk s1 h1.1
    have := q1.1
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i11, e11⟩
    step with vec_chunk_mut (w := 15360) (j := m.val) as ⟨s2, bk2, hs2, hbk2⟩
    step with Kernel.r_spec hL.modulus as ⟨r, hr⟩
    rw [q1.2.1] at hs2
    step with Kernel.smul_spec hL.modulus s2 r 15360 _ (by norm_num) (hs2 ▸ h1) as ⟨s3, h3⟩
    exact ⟨_, rfl, hv.step (q1.trans (hbk2 s3 h3.1)) (h3.congr fun s _ => by rw [val_two32 hr, Roots.value])⟩
  · intro it it' v e hv
    simp only [lock.Lock.from_rows_loop.body, e, bind_tc_ok]
    exact ⟨v, rfl, hn ▸ hv⟩

theorem Lock.from_rows_returns (rows : alloc.vec.Vec U32) (T : Table) (h : LockRows rows.val T) :
    ∃ l, lock.Lock.from_rows rows = .ok l :=
  (spec_imp_exists (Lock.from_rows_spec rows T h)).imp fun _ h => h.1

theorem Lock.own_limbs_spec (hρ : HasRoots l.limbs.val ρ) (half : Slice U32) (first last : Usize) (d : alloc.vec.Vec U32) (y : RQ)
    (hf : first.val ≤ last.val) (h6 : last.val ≤ 6) (hy : Slots half.val y) (hd : d.val.length = 8 * 15360) :
    lock.Lock.append_digit_loop0 ⟨first, last⟩ l half d ⦃ r => r.1 = l ∧ r.2.val.length = 8 * 15360 ∧
      ∀ i, first.val ≤ i → i < last.val → Own ρ i (chunk 15360 i r.2.val) fun k => (coefficient y k).val ⦄ := by
  have hy' := slots_iff.1 hy
  have hyl := hy.1
  unfold lock.Lock.append_digit_loop0
  refine Rust.index_loop _ (fun k v => v.val.length = 8 * 15360 ∧
    ∀ i, first.val ≤ i → i < k → Own ρ i (chunk 15360 i v.val) fun k => (coefficient y k).val) _ _ _ _ hf
    ⟨hd, fun i h1 h2 => by omega⟩ ?_ ?_
  · rintro i it it' v hi e ⟨hvl, hv⟩
    simp only [lock.Lock.append_digit_loop0.body, e, bind_tc_ok, degree_eq]
    step with vec_limb_at hρ as ⟨L, hL⟩
    step as ⟨a2, f2⟩
    step as ⟨a3, f3⟩
    step as ⟨a5, f5⟩
    step with chunk_read (w := 15360) (j := i.val) as ⟨s, hs⟩
    step as ⟨a7, f7⟩
    step as ⟨a8, f8⟩
    step as ⟨a10, f10⟩
    step with vec_chunk_mut (w := 15360) (j := i.val) as ⟨s1, bk, hs1, hbk⟩
    have l1 : s1.val.length = 15360 := by rw [hs1]; exact chunk_length (by omega)
    step with to_own_order_spec hL s s1 _ _ (hs ▸ hy'.2 i (by omega)) l1 as ⟨s2, h2⟩
    obtain ⟨p1, p2, p3⟩ := hbk s2 h2.1
    refine ⟨_, rfl, p1.trans hvl, fun j j1 j2 => ?_⟩
    by_cases d : j = i.val
    · rw [d, p2]
      exact h2.congr fun s _ => by simp only [Roots.value, Int.cast_natCast]; rfl
    · rw [p3 j d]; exact hv j j1 (by omega)
  · rintro it it' v e hv
    simp only [lock.Lock.append_digit_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, rfl, hv⟩

theorem Lock.other_limbs_spec (hρ : HasRoots l.limbs.val ρ) (first : Usize) (d : alloc.vec.Vec U32) (cen : lock.Centred 3#usize)
    (f : ℕ → ℕ) (x : ℕ → ℤ) (hf : first.val ≤ 3) (hc : IsCentred cen f x) (hd : d.val.length = 8 * 15360)
    (hx : ∀ i, first.val ≤ i → i < first.val + 3 → Own ρ i (chunk 15360 i d.val) x) :
    lock.Lock.append_digit_loop1 ⟨0#usize, 8#usize⟩ l.limbs first d cen ⦃ r => r.val.length = 8 * 15360 ∧
      ∀ i < 8, Own ρ i (chunk 15360 i r.val) x ⦄ := by
  unfold lock.Lock.append_digit_loop1
  let J (k : ℕ) (v : alloc.vec.Vec U32) : Prop := v.val.length = 8 * 15360 ∧
    ∀ i, i < k ∨ first.val ≤ i ∧ i < first.val + 3 → Own ρ i (chunk 15360 i v.val) x
  refine Rust.index_loop _ J _ _ _ _ (by simp) ⟨hd, fun i hi => hx i (by simp at hi; omega) (by simp at hi; omega)⟩ ?_ ?_
  · rintro i it it' v hi e ⟨hvl, hv⟩
    have hi' : i.val < 8 := by simpa using hi
    have away : (do
        let pl ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice opening.public.PublicLimb) l.limbs i
        let i2 ← i * 15360#usize
        let i3 ← i + 1#usize
        let i5 ← i3 * 15360#usize
        let (s, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U32) v { start := i2, «end» := i5 }
        let s1 ← lock.Centred.on cen pl s
        Result.ok (ControlFlow.cont (it', index_mut_back s1) : ControlFlow (Rust.Span × alloc.vec.Vec U32) (alloc.vec.Vec U32)))
        ⦃ r => ∃ s', r = .cont (it', s') ∧ J (i.val + 1) s' ⦄ := by
      step with vec_limb_at hρ as ⟨L, hL⟩
      step as ⟨a2, f2⟩
      step as ⟨a3, f3⟩
      step as ⟨a5, f5⟩
      step with vec_chunk_mut (w := 15360) (j := i.val) as ⟨s1, bk, hs1, hbk⟩
      have l1 : s1.val.length = 15360 := by rw [hs1]; exact chunk_length (by omega)
      step with Centred.on_spec cen L s1 _ x i.val (by simp) hc hL l1 as ⟨s2, h2⟩
      obtain ⟨p1, p2, p3⟩ := hbk s2 h2.1
      refine ⟨_, rfl, p1.trans hvl, fun j hj => ?_⟩
      by_cases d : j = i.val
      · rw [d, p2]; exact h2
      · rw [p3 j d]; exact hv j (by omega)
    simp only [lock.Lock.append_digit_loop1.body, e, bind_tc_ok, degree_eq, digit_three]
    show (if i < first then _ else _ : Result _) ⦃ _ ⦄
    split
    · exact away
    · step as ⟨a1, f1⟩
      split
      · exact away
      · refine (spec_ok _).2 ⟨v, rfl, hvl, fun j hj => hv j ?_⟩
        scalar_tac
  · rintro it it' v e hv
    simp only [lock.Lock.append_digit_loop1.body, e, bind_tc_ok]
    exact ⟨v, rfl, hv.1, fun i hi => hv.2 i (.inl hi)⟩

/-- The centred value modulo the primes of digit g. -/
def centredDigit (y : RQ) (g k : ℕ) : ℤ := ((((coefficient y k).val : ℕ) : ℤ) : ZMod (∏ j ∈ range 3, from' (3 * g) j)).valMinAbs
theorem centredDigit_eq (y : RQ) {g k : ℕ} (hg : g < 2) (hk : k < 15360) :
    centredDigit y g k = digit (RingOk.element (gswDigit (coefficients y) g)) k := by
  rw [digit_element _ ⟨k, hk⟩, centredDigit, digit_eq _ hg, Int.cast_natCast, coefficient, dif_pos (show k < 60 * 256 from hk)]
  rfl
theorem centredDigit_cast (y : RQ) {g i : ℕ} (hg : g < 2) (h1 : 3 * g ≤ i) (h2 : i < 3 * g + 3) (k : ℕ) :
    ((((coefficient y k).val : ℕ) : ℤ) : ZMod (prime i)) = centredDigit y g k := by
  have : NeZero (∏ j ∈ range 3, from' (3 * g) j) := ⟨by rw [digit_eq _ hg]; interval_cases g <;> decide +kernel⟩
  have d := digit_dvd _ hg (i - 3 * g) (by omega)
  rw [← digit_eq _ hg, show 3 * g + (i - 3 * g) = i by omega] at d
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ((Int.natCast_dvd_natCast.2 d).trans (dvd_min _ _ _ (by simp)))

theorem Lock.append_digit_spec (hρ : HasRoots l.limbs.val ρ) (half : Slice U32) (g : Usize) (digits : alloc.vec.Vec U32) (y : RQ)
    (n : ℕ) (A : ℕ → RingOk) (hg : g.val < 2) (hy : Slots half.val y) (hn : n ≤ 3) (hd : Wide ρ n digits.val A)
    (hA : A n = RingOk.element (gswDigit (coefficients y) g.val)) :
    lock.Lock.append_digit l half g digits ⦃ r => Wide ρ (n + 1) r.val A ⦄ := by
  unfold lock.Lock.append_digit
  simp only [degree_eq, wide_eq, digit_three, bind_tc_ok]
  step as ⟨first, ef⟩
  step as ⟨i2, e2⟩
  step as ⟨d0, hd0, _⟩
  have l0 : d0.val.length = 8 * 15360 := by rw [hd0, List.length_replicate]; omega
  step as ⟨i3, e3⟩
  step with Lock.own_limbs_spec hρ half first i3 d0 y (by omega) (by omega) hy l0 as ⟨l', d1, hl', l1, h1⟩
  subst l'
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step as ⟨i8, e8⟩
  step with vec_part_read as ⟨own, ho⟩
  have lo : own.val.length = 3 * 15360 := by rw [ho, List.length_take, List.length_drop]; omega
  step with Centred.from_slots_spec (ρ := ρ) 3#usize (alloc.vec.Vec.deref l.limbs) first own (fun k => (coefficient y k).val)
    (by rw [deref_val]; exact hρ) (by simp) (by simp; omega) lo (fun i hi => by
      have hi' : i < 3 := hi
      rw [show chunk 15360 i own.val = chunk 15360 (first.val + i) d1.val from List.ext_getElem? fun k => by
        simp only [ho, chunk, List.getElem?_take, List.getElem?_drop]
        split_ifs <;> first | rfl | omega | (congr 1; omega)]
      exact h1 _ (by omega) (by omega)) as ⟨cen, hc⟩
  replace hc : IsCentred cen (from' (3 * g.val)) (centredDigit y g.val) := by rw [ef] at hc; exact hc
  step with Lock.other_limbs_spec hρ first d1 cen _ _ (by omega) hc l1 fun i j1 j2 =>
    (h1 i j1 (by omega)).congr fun k _ => centredDigit_cast y hg (by omega) (by omega) k as ⟨d2, l2, h2⟩
  have := Rust.usize_big
  have := hd.1
  refine spec_mono (Rust.extend_spec' core.clone.CloneU32 (fun _ => rfl) digits _ (by rw [deref_val]; omega)) fun r hr => ?_
  rw [hr, deref_val]
  refine hd.append ⟨l2, fun m hm => ?_⟩
  rw [Nat.mod_eq_of_lt hm, hA]
  exact (h2 m hm).congr fun k hk => by rw [centredDigit_eq y hg hk]

theorem Lock.digits_spec (hρ : HasRoots l.limbs.val ρ) (c : opening.Ciphertext) (ct : Graupel.Ciphertext) (hc : HoldsCiphertext c ct) :
    lock.Lock.digits l c ⦃ r => Wide ρ 4 r.val (digitElement ct) ⦄ := by
  unfold lock.Lock.digits
  simp only [degree_eq, wide_eq, bind_tc_ok, zz_ref]
  step as ⟨i1, e1⟩
  step as ⟨i3, e3⟩
  have h0 : Slots (alloc.vec.Vec.deref c.c0.val).val ct.1 := by rw [deref_val]; exact hc.1
  have h1 : Slots (alloc.vec.Vec.deref c.c1.val).val ct.2 := by rw [deref_val]; exact hc.2
  have w0 : Wide ρ 0 (alloc.vec.Vec.with_capacity U32 i3).val (digitElement ct) := ⟨by simp, by simp⟩
  step with Lock.append_digit_spec hρ _ 0#usize _ _ 0 _ (by simp) h0 (by omega) w0 rfl as ⟨r1, w1⟩
  step with Lock.append_digit_spec hρ _ 1#usize _ _ 1 _ (by simp) h0 (by omega) w1 rfl as ⟨r2, w2⟩
  step with Lock.append_digit_spec hρ _ 0#usize _ _ 2 _ (by simp) h1 (by omega) w2 rfl as ⟨r3, w3⟩
  exact Lock.append_digit_spec hρ _ 1#usize _ _ 3 _ (by simp) h1 (by omega) w3 rfl

end Refine.GraupelFhe
