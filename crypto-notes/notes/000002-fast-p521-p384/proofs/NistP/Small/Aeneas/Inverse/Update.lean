import NistP.Small.Aeneas.Inverse.Steps
import NistP.Small.Aeneas.Inverse.Long
import NistP.Inversion.Inverse
/-! # update -/
namespace NistP.Small.Aeneas.Inverse
open _root_.Aeneas _root_.Aeneas.Std WP fastp NistP.Inversion

/-- A loop over a range of usize, with an invariant. -/
theorem range_spec {σ τ : Type} (body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) τ)) (I : ℕ → σ → Prop) (post : τ → Prop) (n : ℕ)
    (h : ∀ r s, r.end.val = n → r.start.val ≤ n → I r.start.val s → body (r, s) ⦃ y => match y with
      | .done t => post t
      | .cont x => r.start.val < n ∧ x.1.start.val = r.start.val + 1 ∧ x.1.end = r.end ∧ I (r.start.val + 1) x.2 ⦄)
    (r : core.ops.range.Range Usize) (s : σ) (h0 : r.start.val = 0) (hn : r.end.val = n) (i : I 0 s) : loop body (r, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => n - x.1.start.val) (fun x => x.1.end.val = n ∧ x.1.start.val ≤ n ∧ I x.1.start.val x.2) _ _ _ ?_ ⟨hn, by simp only; omega, h0 ▸ i⟩
  rintro ⟨r, t⟩ ⟨e, a, b⟩
  refine spec_mono (h r t e a b) fun y hy => ?_
  cases y with
  | done => exact hy
  | cont x => obtain ⟨c, d, f, g⟩ := hy; exact ⟨⟨f ▸ e, by simp only at *; omega, d ▸ g⟩, by simp only at *; omega⟩

/-- Limb l, without its alternating-bit mask, as a signed number. -/
def sv (veil : U64) (a : List U64) (l : ℕ) : ℤ := (a[l]!.bv ^^^ veil.bv).toInt

theorem signed (x : Word) : -2 ^ 63 ≤ x.toInt ∧ x.toInt < 2 ^ 63 := ⟨x.le_toInt, x.toInt_lt⟩

@[step] theorem smul_spec (x y : U64) : modulus.smul x y ⦃ r => r.val = x.bv.toInt * y.bv.toInt ⦄ := by
  unfold modulus.smul
  step*
  have e (z : U64) : (IScalar.cast .I128 (UScalar.hcast .I64 z)).val = z.bv.toInt := by
    show ((z.bv.setWidth 64).signExtend 128).toInt = _
    rw [BitVec.setWidth_eq, BitVec.toInt_signExtend_of_le (by omega)]
  have := signed x.bv; have := signed y.bv
  subst_vars
  rw [core.num.I128.wrapping_mul_val_eq, e, e]
  exact Int.bmod_eq_of_le (by simp; nlinarith) (by simp; nlinarith)

@[step] theorem mask_spec : modulus.MASK60 ⦃ r => r.bv = word (2 ^ 60 - 1) ⦄ := by
  unfold modulus.MASK60
  step*
  exact BitVec.eq_of_toNat_eq (by simp [r_post, i_post, U64.size, U64.numBits]; rfl)

theorem wide_add (x y : I128) : (2 : ℤ) ^ 128 ∣ (core.num.I128.wrapping_add x y).val - (x.val + y.val) := by
  rw [core.num.I128.wrapping_add_val_eq]; exact Int.dvd_bmod_sub_self
theorem narrow (x : I128) : U64.bv (IScalar.hcast .U64 x) = word x.val := rfl

/-- A row before step i: the limbs from i - 1 on are untouched, and if the terms t are small the rest holds their sum. -/
def Doing (veil : U64) (n : ℕ) (a₀ : Nine) (t : ℕ → ℤ) (i : ℕ) (a : Nine) (c : U64) : Prop :=
  (∀ l, i ≤ l + 1 → a.val[l]! = a₀.val[l]!) ∧ ((∀ l < n, |t l| ≤ 2 ^ 122 + 2 ^ 121) → Row t i (sv veil a.val) c.bv.toInt)

theorem Doing.step {veil n a₀ t a c} {i j : Usize} {a' : Nine} {c' w : U64} {x : I128} (h : Doing veil n a₀ t i.val a c) (hi : i.val < n) (hn : n ≤ 9)
    (hx : (2 : ℤ) ^ 128 ∣ x.val - (t i.val + c.bv.toInt)) (hc : c'.bv = word (x.val / 2 ^ 60))
    (ha : i.val = 0 ∧ a' = a ∨ j.val + 1 = i.val ∧ a' = a.set j w ∧ w.bv = word x.val &&& word (2 ^ 60 - 1) ^^^ veil.bv) : Doing veil n a₀ t (i.val + 1) a' c' := by
  have other (l) (hl : l + 1 ≠ i.val) : a'.val[l]! = a.val[l]! := by
    rcases ha with ⟨-, rfl⟩ | ⟨e, rfl, -⟩
    · rfl
    · simp_lists
  refine ⟨fun l hl => (other l (by omega)).trans (h.1 l (by omega)), fun s => ?_⟩
  have := s _ hi; have := signed c.bv; have : -2 ^ 127 ≤ x.val ∧ x.val < 2 ^ 127 := by scalar_tac
  have ex : x.val = t i.val + c.bv.toInt := by rw [abs_le] at *; omega
  rw [hc, ex, word_toInt (by rw [abs_le] at *; omega) (by rw [abs_le] at *; omega)]
  refine (h.2 s).step (fun l hl => by simp only [sv, other l (by omega)]) fun p => ?_
  obtain ⟨e, rfl, hw⟩ := ha.resolve_left (by omega)
  have : (a.set j w).val[i.val - 1]! = w := by rw [show i.val - 1 = j.val by omega]; simp_lists
  rw [sv, this, hw, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, word_and_low _ (by omega), ex, word_toInt (by omega) (by omega)]

/-- The terms of a row. -/
def terms (M : Bool) (veil : U64) (a b : Nine) (m : Slice U64) (u v j : U64) (l : ℕ) : ℤ :=
  u.bv.toInt * sv veil a.val l + v.bv.toInt * sv veil b.val l + (if M then j.bv.toInt else 0) * sv 0#u64 (m.val.drop 10) l

theorem update_loop_spec (M : Bool) (mask : U64) (n : Usize) (a b : Nine) (m : Slice U64) (veil u v q r j k : U64) (hk : mask.bv = word (2 ^ 60 - 1)) (hm : 19 ≤ m.length) (hn : n.val ≤ 9) :
    modulus.update_loop M mask ⟨0#usize, n⟩ a b m veil u v q r j k 0#u64 0#u64 ⦃ y =>
      Doing veil n.val a (terms M veil a b m u v j) n.val y.1 y.2.2.1 ∧ Doing veil n.val b (terms M veil a b m q r k) n.val y.2.1 y.2.2.2 ⦄ := by
  refine range_spec _ (fun i (y : Nine × Nine × U64 × U64) => Doing veil n.val a (terms M veil a b m u v j) i y.1 y.2.2.1 ∧ Doing veil n.val b (terms M veil a b m q r k) i y.2.1 y.2.2.2) _ n.val
    (fun it (a', b', ac, bc) e le ⟨da, db⟩ => ?_) _ (a, b, 0#u64, 0#u64) rfl rfl ⟨⟨fun _ _ => rfl, fun _ => ⟨by simp, by simp⟩⟩, ⟨fun _ _ => rfl, fun _ => ⟨by simp, by simp⟩⟩⟩
  unfold modulus.update_loop.body
  by_cases c : it.start.val < it.end.val
  swap
  · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho⟩
    subst ho; rw [show it.start.val = n.val by omega] at da db; simpa using ⟨da, db⟩
  step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, h1, h2⟩
  subst ho
  have ea : a'.val[it.start.val]'(by scalar_tac) = a.val[it.start.val]! := by rw [← da.1 _ (by omega)]; simp_lists
  have eb : b'.val[it.start.val]'(by scalar_tac) = b.val[it.start.val]! := by rw [← db.1 _ (by omega)]; simp_lists
  have ten : modulus.LIMBS.val = 10 := by simp [modulus.LIMBS, machine.SLOT]
  step*
  refine spec_bind (Pₘ := fun z : I128 × I128 => (2 : ℤ) ^ 128 ∣ z.1.val - (terms M veil a b m u v j it.start.val + ac.bv.toInt) ∧
    (2 : ℤ) ^ 128 ∣ z.2.val - (terms M veil a b m q r k it.start.val + bc.bv.toInt)) ?_ fun (x1, y1) ⟨hx, hy⟩ => ?_
  · have one : (U64.bv 1#u64).toInt = 1 := rfl
    have sa : ai.bv.toInt = sv veil a.val it.start.val := by simp only [ai_post1, i2_post, ea, sv]
    have sb : bi.bv.toInt = sv veil b.val it.start.val := by simp only [bi_post1, i3_post, eb, sv]
    have := wide_add i4 i5; have := wide_add i6 i7; have := wide_add i8 i9; have := wide_add i10 i11
    simp only [terms, ← sa, ← sb, ← i4_post, ← i5_post, ← i8_post, ← i9_post, ← i6_post, ← x_post, ← i10_post, ← y_post, one] at *
    cases M
    · simp only [Bool.false_eq_true, if_false, spec_ok]; omega
    · simp only [if_true]
      step*
      have sm : (m.val[i12.val]'(by scalar_tac)).bv.toInt = sv 0#u64 (m.val.drop 10) it.start.val := by
        rw [sv, show (m.val.drop 10)[it.start.val]! = m.val[i12.val]'(by scalar_tac) by simp_lists; simp [*]]; simp
      have := wide_add x i14; have := wide_add y i16
      simp only [i13_post, i15_post, sm, ← x2_post, ← y2_post] at *
      omega
  refine spec_bind (Pₘ := fun z : Nine × Nine => ∃ (i : Usize) (w w' : U64), (it.start.val = 0 ∧ z.1 = a' ∨ i.val + 1 = it.start.val ∧ z.1 = a'.set i w ∧ w.bv = word x1.val &&& word (2 ^ 60 - 1) ^^^ veil.bv) ∧
    (it.start.val = 0 ∧ z.2 = b' ∨ i.val + 1 = it.start.val ∧ z.2 = b'.set i w' ∧ w'.bv = word y1.val &&& word (2 ^ 60 - 1) ^^^ veil.bv)) ?_ fun (a1, b1) ⟨i, w, w', wa, wb⟩ => ?_
  · split
    · step*
      exact ⟨i18, i14, i17, .inr ⟨by omega, a2_post, by simp only [i14_post1, i13_post1, i12_post, narrow, hk]⟩, .inr ⟨by omega, a3_post, by simp only [i17_post1, i16_post1, i15_post, narrow, hk]⟩⟩
    · exact (spec_ok _).2 ⟨0#usize, veil, veil, .inl ⟨by scalar_tac, rfl⟩, .inl ⟨by scalar_tac, rfl⟩⟩
  step*
  exact ⟨by omega, h1, h2, da.step (by omega) hn hx (by simp only [ac1_post, narrow, i12_post, Int.shiftRight_eq_div_pow]; rfl) wa,
    db.step (by omega) hn hy (by simp only [bc1_post, narrow, i13_post, Int.shiftRight_eq_div_pow]; rfl) wb⟩

/-- A row of update: 2^60·z' + ρ = u·x + v·y + j·m, with ρ = 0 if M and j = 0 if not. -/
def Next (M : Bool) (n : ℕ) (l : ℕ → ℤ) (u v x y m : ℤ) : Prop :=
  ∃ z ρ j, Has n l z ∧ (0 ≤ ρ ∧ ρ < 2 ^ 60) ∧ (0 ≤ j ∧ j < 2 ^ 60) ∧ (if M then ρ else j) = 0 ∧ 2 ^ 60 * z + ρ = u * x + v * y + j * m

theorem Doing.next {M veil n a b a₀ m u v j a' c x y z} {i : Usize} {w : U64} (h : Doing veil (n + 1) a₀ (terms M veil a b m u v j) (n + 1) a' c) (hn : n < 9) (hi : i.val = n) (hw : w.bv = c.bv ^^^ veil.bv)
    (hj : j.bv = (u.bv * (a.val[0]!.bv ^^^ veil.bv) + v.bv * (b.val[0]!.bv ^^^ veil.bv)) * m.val[9]!.bv &&& word (2 ^ 60 - 1))
    (row : |u.bv.toInt| + |v.bv.toInt| ≤ 2 ^ 60) (hx : Has (n + 1) (sv veil a.val) x) (hy : Has (n + 1) (sv veil b.val) y) (bx : |x| ≤ 2 ^ (60 * n) * 2 ^ 61) (by' : |y| ≤ 2 ^ (60 * n) * 2 ^ 61)
    (hm : M → Has (n + 1) (sv 0#u64 (m.val.drop 10)) z ∧ 0 ≤ z ∧ z < 2 ^ (60 * n) * 2 ^ 60 ∧ (2 : ℤ) ^ 64 ∣ m.val[9]!.val * z + 1) :
    Next M (n + 1) (sv veil (a'.set i w).val) u.bv.toInt v.bv.toInt x y z := by
  rw [← word_of_toInt u.bv, ← word_of_toInt v.bv, ← word_of_toInt (a.val[0]!.bv ^^^ _), ← word_of_toInt (b.val[0]!.bv ^^^ _), ← word_of_toNat m.val[9]!.bv,
    word_mul, word_mul, word_add, word_mul, word_and_low _ (by omega)] at hj
  have ej := congrArg BitVec.toInt hj
  rw [word_toInt (by omega) (by omega)] at ej
  obtain ⟨r, hr, e⟩ := (h.2 fun l hl => by
    have a1 := abs_row_le row (hx.small 61 (by omega) bx l hl) (hy.small 61 (by omega) by' l hl)
    have : |(if M then j.bv.toInt else 0) * sv 0#u64 (m.val.drop 10) l| ≤ 2 ^ 120 := by
      split
      · obtain ⟨a, b, c, -⟩ := hm ‹_›
        have := a.unsigned b c l hl
        rw [abs_of_nonneg (by have : 0 ≤ j.bv.toInt := by omega
                              nlinarith)]
        have : j.bv.toInt < 2 ^ 60 := by omega
        nlinarith
      · simp
    exact (abs_add_le _ _).trans (by omega)).has (w := sv veil (a'.set i w).val) (fun l hl => by simp only [sv]; congr 3; simp_lists)
    (by rw [sv, show (a'.set i w).val[n]! = w by simp_lists, hw, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero])
  unfold terms at e
  rw [num_row, hx.2, hy.2] at e
  cases M
  · exact ⟨r, _, 0, hr, ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩, by omega, rfl, by simpa using e⟩
  · obtain ⟨m1, -, -, m2⟩ := hm rfl
    refine ⟨r, _, j.bv.toInt, hr, ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩, by omega, ?_, by simpa [m1.2] using e⟩
    have d : (2 : ℤ) ^ 60 ∣ j.bv.toInt - _ := ej ▸ Int.dvd_emod_sub_self
    refine Int.emod_eq_zero_of_dvd ?_
    convert ((d.mul_right z).add (m1.low.mul_left j.bv.toInt)).add (((by norm_num : (2 : ℤ) ^ 60 ∣ 2 ^ 64).trans m2).mul_left (u.bv.toInt * sv veil a.val 0 + v.bv.toInt * sv veil b.val 0)) using 1
    simp only [sv, if_true, U64.bv_toNat]; ring

theorem update_spec (M : Bool) (a b : Nine) (c : Std.Array U64 4#usize) (m : Slice U64) (n : Usize) (veil : U64) (hm : 19 ≤ m.length) (h0 : 0 < n.val) (hn : n.val ≤ 9) :
    modulus.update M a b c m n veil ⦃ r => (∀ l, n.val ≤ l → r.1.val[l]! = a.val[l]!) ∧ ∀ (T : Mat) x y z, wl c.val = [word T.u, word T.v, word T.q, word T.r] → T.RowsLe (2 ^ 60) →
      Has n.val (sv veil a.val) x → Has n.val (sv veil b.val) y → |x| ≤ 2 ^ (60 * (n.val - 1)) * 2 ^ 61 → |y| ≤ 2 ^ (60 * (n.val - 1)) * 2 ^ 61 →
      (M → Has n.val (sv 0#u64 (m.val.drop 10)) z ∧ 0 ≤ z ∧ z < 2 ^ (60 * (n.val - 1)) * 2 ^ 60 ∧ (2 : ℤ) ^ 64 ∣ m.val[9]!.val * z + 1) →
      Next M n.val (sv veil r.1.val) T.u T.v x y z ∧ Next M n.val (sv veil r.2.val) T.q T.r x y z ⦄ := by
  unfold modulus.update
  step*
  step with update_loop_spec as ⟨a2, b1, ac, bc, da, db⟩
  step*
  obtain ⟨k', e⟩ : ∃ k', n.val = k' + 1 := ⟨n.val - 1, by omega⟩
  refine ⟨fun l hl => by rw [← da.1 l (by omega), a3_post]; simp_lists, fun T x y z hc ⟨r1, r2⟩ hx hy bx by' hz => ?_⟩
  have fit (s : ℤ) (h : |s| ≤ 2 ^ 60) : (word s).toInt = s := by rw [abs_le] at h; exact word_toInt (by omega) (by omega)
  have := abs_nonneg T.u; have := abs_nonneg T.v; have := abs_nonneg T.q; have := abs_nonneg T.r
  have get (i : ℕ) (h : i < c.val.length) : (c.val[i]).bv = [word T.u, word T.v, word T.q, word T.r].getD i 0 := by simp [← hc, wl, List.getElem?_eq_getElem h]
  have eu : u.bv.toInt = T.u := by rw [u_post, get]; exact fit _ (by omega)
  have ev : v.bv.toInt = T.v := by rw [v_post, get]; exact fit _ (by omega)
  have eq : q.bv.toInt = T.q := by rw [q_post, get]; exact fit _ (by omega)
  have er : r.bv.toInt = T.r := by rw [r_post, get]; exact fit _ (by omega)
  rw [← eu, ← ev] at r1; rw [← eq, ← er] at r2
  rw [← eu, ← ev, ← eq, ← er, a3_post, b2_post]
  simp only [e, Nat.add_sub_cancel] at *
  have nine : m.val[9]? = some i3 := by rw [i3_post]; simp
  exact ⟨da.next (by omega) i10_post i8_post1 (by simp [*]) r1 hx hy bx by' hz, db.next (by omega) i10_post i9_post1 (by simp [*]) r2 hx hy bx by' hz⟩

end NistP.Small.Aeneas.Inverse
