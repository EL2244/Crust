import Refine.GraupelKeygen.Proof.AssemblePoints
import Refine.GraupelKeygen.Proof.Projection
/-! # src/late.rs: the loops on the reply to round 26 -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
namespace Assemble
omit X

theorem hcast128 {ty} (x : UScalar ty) (h : x.val < 2 ^ 64) : (UScalar.hcast .I128 x).val = x.val := by
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
theorem summed_at (T : ℕ) {b} (hb : b < 55) :
    formAt ((ofUploaders 26).map (·.summed T)) b = ⟨512, width b + Nat.clog 2 T, 0⟩ := by
  rw [formAt_eq (by simpa [ofUploaders] using hb)]; simp [ofUploaders, Form.summed]
theorem width_le (b : ℕ) : 16 ≤ width b ∧ width b ≤ 38 := by unfold width; split_ifs <;> omega
theorem clog_le {T : ℕ} (h : T ≤ 128) : Nat.clog 2 T ≤ 7 := Nat.clog_le_of_le_pow (by omega)
/-- Value n of the sums, less what the uploaders added. -/
def lowered (T : ℕ) (y : Bytes) (n : ℕ) : ℤ :=
  (((read ((ofUploaders 26).map (·.summed T)) y).getD (n / 512) []).getD (n % 512) 0 : ℕ) - T * 2 ^ (width (n / 512) - 1)
theorem lowered_size {T : ℕ} (hT : T ≤ 128) (y) {n} (hn : n < 55 * 512) : |lowered T y n| < 2 ^ 46 := by
  have hb : n / 512 < 55 := by omega
  have w := width_le (n / 512); have c := clog_le hT
  have h1 : ((read ((ofUploaders 26).map (·.summed T)) y).getD (n / 512) []).getD (n % 512) 0 < 2 ^ 45 := by
    rw [read_getD _ (by simpa [ofUploaders] using hb), summed_at T hb]
    exact (getD_lt (fun x hx => unpack_lt hx) (by positivity) _).trans_le (Nat.pow_le_pow_right (by norm_num) (by dsimp only; omega))
  have h2 : T * 2 ^ (width (n / 512) - 1) ≤ 128 * 2 ^ 37 := Nat.mul_le_mul hT (Nat.pow_le_pow_right (by norm_num) (by omega))
  unfold lowered
  rw [abs_lt]
  zify at h1 h2
  have : (0 : ℤ) ≤ T * 2 ^ (width (n / 512) - 1) := by positivity
  constructor <;> omega

theorem sums_loop (w : Wide) (s : late.Late) (reply : Slice U8) (forms : alloc.vec.Vec moulin_core.pack.Vector) (t n : Usize)
    (ht : t.val ≤ 128) (hn : n.val = 55) (hf : formsOf forms.val = (ofUploaders 26).map (·.summed t.val))
    (hl : len (formsOf forms.val) ≤ reply.val.length) (h0 : s.public.projected.val = []) :
    late.Late.test_lengths_loop0 ⟨0#usize, n⟩ s reply forms t 0#usize ⦃ r => r.2.val = len (formsOf forms.val) ∧ ∃ v,
      r.1 = { s with «public» := { s.public with projected := v } } ∧ ints v.val = upTo (55 * 512) (lowered t.val (bytes reply.val)) ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have lf : forms.val.length = 55 := by simpa [formsOf, ofUploaders] using congrArg List.length hf
  have big := reply.property
  unfold late.Late.test_lengths_loop0
  refine index_loop _ (fun b (p : late.Late × Usize) => p.2.val = len ((formsOf forms.val).take b) ∧ ∃ v,
    p.1 = { s with «public» := { s.public with projected := v } } ∧ ints v.val = upTo (b * 512) (lowered t.val (bytes reply.val)))
    _ _ _ _ (by simp) ⟨by simp, s.public.projected, rfl, by simp [h0, upTo, ints]⟩ ?_ ?_
  · rintro b it it' ⟨_, a⟩ hb e ⟨ha, v, rfl, hv⟩
    dsimp only at ha
    have wb := width_le b.val; have c := clog_le ht
    have l2 := len_take_succ (formsOf forms.val) b.val; have l3 := len_take_le (formsOf forms.val) (b.val + 1)
    have at' := summed_at t.val (b := b.val) (by omega)
    rw [← hf] at at'
    simp only [late.Late.test_lengths_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have ei : i.val = t.val := by rw [hi, hcast128 _ (by omega)]
    step as ⟨raise, hraise⟩
    have er : raise.val = t.val * 2 ^ (width b.val - 1) := by
      have h2 : t.val * 2 ^ (width b.val - 1) ≤ 128 * 2 ^ 37 := Nat.mul_le_mul ht (Nat.pow_le_pow_right (by norm_num) (by omega))
      zify at h2
      have : (0 : ℤ) ≤ t.val * 2 ^ (width b.val - 1) := by positivity
      rw [hraise, ei, hi2, hi1, Int.shiftLeft_eq]
      exact Int.bmod_eq_of_le (by simp [I128.size, I128.numBits]; omega) (by simp [I128.size, I128.numBits]; omega)
    step as ⟨f, hf0⟩
    step as ⟨f1, hf1⟩
    have ef : formOf f = formAt (formsOf forms.val) b.val := by
      rw [formAt_eq (by simp [formsOf]; omega), hf0]; simp [formsOf]
    have e1 : f1 = f := by rw [hf0, hf1]
    subst e1
    have cnt : f1.count.val = 512 := congrArg Form.count (ef.trans at')
    have bts : f1.bits.val = width b.val + Nat.clog 2 t.val := congrArg Form.bits (ef.trans at')
    refine spec_bind (vector_len (by rw [cnt, bts]; omega)) fun m hm => ?_
    rw [ef] at hm
    step as ⟨a', ha'⟩
    refine spec_bind (slice_range reply (by omega) (by omega)) fun x hx => ?_
    refine spec_bind (read_words (by rw [ef, at']; exact ⟨by dsimp only; omega, by dsimp only; omega, fun h => absurd rfl h⟩) (by omega)
      (by rw [← bytes_length, hx, List.length_take, List.length_drop, bytes_length, ef]; omega)) fun sums hs => ?_
    have es : nats sums.val = (read (formsOf forms.val) (bytes reply.val)).getD b.val [] := by
      rw [hs, read_getD _ (by simp [formsOf]; omega), ef, hx, ha', hm, ha, Nat.add_sub_cancel_left]
    have ls : sums.val.length = 512 := by rw [← nats_length, hs, read_count]; exact cnt
    unfold late.Late.test_lengths_loop0_loop0
    refine spec_bind (index_loop _ (fun k (p : late.Late) => ∃ v, p = { s with «public» := { s.public with projected := v } } ∧
        ints v.val = upTo (b.val * 512 + k) (lowered t.val (bytes reply.val)))
      (fun p => ∃ v, p = { s with «public» := { s.public with projected := v } } ∧
        ints v.val = upTo ((b.val + 1) * 512) (lowered t.val (bytes reply.val))) _ _ _ (by simp) ⟨v, rfl, by rw [show (0#usize).val = 0 from rfl, Nat.add_zero]; exact hv⟩ ?_ ?_) fun p hp => ?_
    · rintro k it it' _ hk e ⟨u, rfl, hu⟩
      have hk : k.val < 512 := by simpa [ls] using hk
      have lu : u.val.length = b.val * 512 + k.val := by rw [← ints_length, hu, upTo_length]
      have sz := lowered_size ht (bytes reply.val) (n := b.val * 512 + k.val) (by omega)
      simp only [late.Late.test_lengths_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨z, hz⟩
      step as ⟨z1, hz1⟩
      have ez : z1.val - raise.val = lowered t.val (bytes reply.val) (b.val * 512 + k.val) := by
        rw [lowered, show (b.val * 512 + k.val) / 512 = b.val by omega, show (b.val * 512 + k.val) % 512 = k.val by omega, ← hf, ← es,
          nats_getD (by omega), er, hz1, ← hz, hcast128 _ (by scalar_tac)]
      rw [← ez, abs_lt] at sz
      step as ⟨z2, hz2⟩
      step as ⟨u1, hu1⟩
      refine ⟨_, rfl, u1, rfl, ?_⟩
      rw [← Nat.add_assoc, upTo_succ, ← hu, ← ez, hu1, ← hz2]; simp [ints]
    · rintro it it' _ e ⟨u, rfl, hu⟩
      simp only [late.Late.test_lengths_loop0_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, u, rfl, ?_⟩
      rw [hu, show sums.len.val = 512 by simp [ls], Nat.add_mul]
    step as ⟨f2, hf2⟩
    have e2 : f2 = f1 := by rw [hf2, hf0]
    subst e2
    refine spec_bind (vector_len (by rw [cnt, bts]; omega)) fun m' hm' => ?_
    rw [ef] at hm'
    step as ⟨a2, ha2⟩
    exact ⟨_, rfl, by dsimp only; omega, hp⟩
  · rintro it it' ⟨_, a⟩ e ⟨ha, v, rfl, hv⟩
    simp only [late.Late.test_lengths_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, v, rfl, hn ▸ hv⟩
    rwa [List.take_of_length_le (by simp [formsOf]; omega)] at ha

theorem tie_loop (p : claims.Public) (tie : alloc.vec.Vec I128) (x m : ℕ → ℤ) (hx : ints p.projected.val = upTo (55 * 512) x)
    (hm : ints tie.val = upTo 512 m) (sx : ∀ n < 55 * 512, |x n| < 2 ^ 46) (sm : ∀ k, |m k| < 2 ^ 46) :
    late.Late.test_lengths_loop1 ⟨0#usize, draws.places.PROJECTION⟩ p tie ⦃ r => ∃ v, r = { p with projected := v } ∧
      ints v.val = upTo (55 * 512) fun n => x n + if n / 512 < 54 then 0 else m (n % 512) ⦄ := by
  have c512 : draws.places.PROJECTION.val = 512 := by unfold draws.places.PROJECTION; rfl
  have lt : tie.val.length = 512 := by rw [← ints_length, hm, upTo_length]
  have big := @usize_big
  unfold late.Late.test_lengths_loop1
  refine index_loop _ (fun k (r : claims.Public) => ∃ v, r = { p with projected := v } ∧
    ints v.val = upTo (55 * 512) fun n => x n + if 54 * 512 ≤ n ∧ n < 54 * 512 + k then m (n % 512) else 0) _ _ _ _ (by simp)
    ⟨p.projected, rfl, hx.trans (upTo_congr fun n _ => by rw [if_neg (by simp)]; simp)⟩ ?_ ?_
  · rintro k it it' _ hk e ⟨v, rfl, hv⟩
    have lv : v.val.length = 55 * 512 := by rw [← ints_length, hv, upTo_length]
    simp only [late.Late.test_lengths_loop1.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨g, hg⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have e3 : i3.val = 54 * 512 + k.val := by rw [hi3, hi2, hg, c512]
    step as ⟨o, back, ho, hback⟩
    have ea : a.val = m k.val := by
      have := congrArg (·[k.val]?) hm
      simp only [ints, upTo, List.getElem?_map, List.getElem?_eq_getElem (show k.val < tie.val.length by omega),
        List.getElem?_range (show k.val < 512 by omega), Option.map_some, Option.some.injEq] at this
      rw [ha, this]
    have eo : o.val = x (54 * 512 + k.val) := by
      have := congrArg (·[i3.val]?) hv
      simp only [ints, upTo, List.getElem?_map, List.getElem?_eq_getElem (show i3.val < v.val.length by omega),
        List.getElem?_range (show i3.val < 55 * 512 by omega), Option.map_some, Option.some.injEq] at this
      rw [ho, this, if_neg (by omega), e3, add_zero]
    have s1 := abs_lt.1 (sx (54 * 512 + k.val) (by omega)); have s2 := abs_lt.1 (sm k.val)
    step as ⟨z, hz⟩
    refine ⟨_, rfl, _, rfl, ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, ints, List.map_set, ← ints, hv]
    refine List.ext_getElem (by simp) fun n h1 h2 => ?_
    rw [List.getElem_set, upTo_getElem, upTo_getElem]
    split
    · rename_i c
      rw [hz, eo, ea, ← c, e3, if_pos (by omega), show (54 * 512 + k.val) % 512 = k.val by omega]
    · simp only [show (54 * 512 ≤ n ∧ n < 54 * 512 + k.val) ↔ (54 * 512 ≤ n ∧ n < 54 * 512 + (k.val + 1)) by omega]
  · rintro it it' _ e ⟨v, rfl, hv⟩
    simp only [late.Late.test_lengths_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, v, rfl, hv.trans (upTo_congr fun n hn => ?_)⟩
    rw [c512]
    by_cases c : n / 512 < 54
    · rw [if_pos c, if_neg (by omega)]
    · rw [if_neg c, if_pos (by omega)]

/-! ## The tie on the opened values -/
theorem summed_len {T : ℕ} (h : T ≤ 128) : len ((ofUploaders 26).map (·.summed T)) < 2 ^ 30 := by
  have := List.sum_le_card_nsmul (((ofUploaders 26).map (·.summed T)).map Form.len) (2 ^ 12) fun x hx => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hf
    have hb' : b < 55 := by simpa [ofUploaders] using hb
    rw [← formAt_eq hb, summed_at T hb']
    have := width_le b; have := clog_le h
    simp only [Form.len]; omega
  simp only [List.length_map, ofUploaders, upTo_length, smul_eq_mul] at this
  exact this.trans_lt (by norm_num)
def tieAt (v : Public) (i : ℕ) : ℤ := if h : i < 128 then tie v.gamma (fun k => v.opened (At.a + k)) ⟨i, h⟩ else 0
theorem tieAt_eq (v : Public) : List.ofFn (tie v.gamma fun k => v.opened (At.a + k)) = upTo 128 (tieAt v) :=
  List.ext_getElem (by rw [List.length_ofFn, upTo_length]) fun i h1 h2 => by
    rw [List.getElem_ofFn, upTo_getElem, tieAt, dif_pos (by simpa using h2)]
theorem tieAt_size (v : Public) (i : ℕ) : |tieAt v i| ≤ 2 ^ 23 := by
  unfold tieAt; split
  exacts [(opened_sizes v 0).2.2 _, by simp]
theorem entry_size (row k i) : |entryOf row k i| ≤ 1 := by
  unfold entryOf
  generalize (![0, 2, 1, 3] _ : Fin 4) = c
  revert c; decide
theorem more_size (row) (v : Public) (k : ℕ) : |∑ i ∈ Finset.range 128, entryOf row k i * tieAt v i| < 2 ^ 46 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_card_nsmul _ _ (2 ^ 23) fun i _ => ?_).trans_lt (by norm_num))
  rw [abs_mul]
  simpa using mul_le_mul (entry_size row k i) (tieAt_size v i) (abs_nonneg _) zero_le_one
theorem more_eq (v : Public) (r : Fin 512) :
    Projection.image (v.bits U) (Graupel.Keygen.Checks.padded (tie v.gamma fun k => v.opened (At.a + k))) 0 r =
      ∑ i ∈ Finset.range 128, entryOf (U.projection v.sid (v.coin 1)) r i * tieAt v i := by
  rw [image_eq, Pi.zero_apply, add_zero, Finset.sum_subset (Finset.range_subset_range.2 (show 128 ≤ 61440 by omega))
    fun i _ hi => by rw [tieAt, dif_neg (by simpa using hi), mul_zero], Finset.sum_range]
  rfl
/-- The summed projections that the reply y shows. -/
def shownOf (U : Outside) (v : Public) (T : ℕ) (fs : List Form) (y : Bytes) (b : Fin 55) (r : Fin 512) : ℤ :=
  (((read fs y).getD b []).getD r 0 : ℕ) - T * 2 ^ (width b - 1) + if b.val < 54 then 0 else
    Projection.image (v.bits U) (Graupel.Keygen.Checks.padded (tie v.gamma fun k => v.opened (At.a + k))) 0 r
theorem shown_eq (v : Public) {T : ℕ} (hT : T ≤ 128) (y : Bytes) :
    (upTo (55 * 512) fun n => lowered T y n + if n / 512 < 54 then 0 else
      ∑ i ∈ Finset.range 128, entryOf (U.projection v.sid (v.coin 1)) (n % 512) i * tieAt v i) =
      List.ofFn (flat (shownOf U v T ((ofUploaders 26).map (·.summed T)) y)) ∧
    ∀ b r, |shownOf U v T ((ofUploaders 26).map (·.summed T)) y b r| < 2 ^ 50 := by
  refine ⟨List.ext_getElem (by rw [List.length_ofFn, upTo_length]) fun n h1 h2 => ?_, fun b r => ?_⟩
  · rw [List.getElem_ofFn, upTo_getElem, flat]
    simp only [shownOf, more_eq]
    rfl
  · have h1 := lowered_size hT y (n := b.val * 512 + r.val) (by omega)
    have h2 := more_size (U.projection v.sid (v.coin 1)) v r
    rw [lowered, show (b.val * 512 + r.val) / 512 = b.val by omega, show (b.val * 512 + r.val) % 512 = r.val by omega] at h1
    simp only [shownOf, more_eq]
    rw [abs_lt] at h1 h2 ⊢
    split <;> constructor <;> omega
end Assemble
end Refine.GraupelKeygen
