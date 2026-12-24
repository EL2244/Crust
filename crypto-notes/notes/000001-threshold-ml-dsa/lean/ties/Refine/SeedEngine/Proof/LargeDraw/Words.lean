import Refine.SeedEngine.Proof.Draw.Order
import Refine.SeedEngine.Proof.Draw.Room
import Refine.SeedEngine.Proof.Large
/-! # The loops on words of draw/large.rs -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.LargeDraw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Draw
open Refine.SeedEngine.Large (P room)
open Common (Bytes)
open Refine.Mldsa (read)

theorem at_spec {T : Type} [Inhabited T] (a : Slice T) (i : Usize) (h : i.val < a.val.length) :
    Slice.index_usize a i ⦃ r => r = a.val[i.val]! ⦄ :=
  spec_mono (Slice.index_usize_spec a i h) fun _ e => by rw [e, getElem!_pos]
theorem put_at {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) (j : ℕ) (x : α) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  split
  · subst_vars; simp [List.getElem!_eq_getElem?_getD, h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]
theorem cast128 (x : U64) : (UScalar.cast .U128 x).val = x.val := by scalar_tac
/-- A loop that writes place i in turn i, up to place n. -/
theorem each {T : Type} [Inhabited T] (body : Span × Slice T → Result (ControlFlow (Span × Slice T) (Slice T))) (Q : ℕ → T → Prop)
    (s : Slice T) (n : Usize) (hn : n.val ≤ s.val.length)
    (hs : ∀ (i : Usize) it it' (x : Slice T), i.val < n.val → nextOf it = ok (some i, it') → x.val.length = s.val.length →
      x.val[i.val]! = s.val[i.val]! → body (it, x) ⦃ r => ∃ y : Slice T, r = .cont (it', y) ∧ ∃ v, Q i.val v ∧ y.val = x.val.set i.val v ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (.done x)) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => r.val.length = s.val.length ∧ (∀ j < n.val, Q j r.val[j]!) ∧ ∀ j, n.val ≤ j → r.val[j]! = s.val[j]! ⦄ := by
  refine index_loop _ (fun k (x : Slice T) => x.val.length = s.val.length ∧ (∀ j < k, Q j x.val[j]!) ∧ ∀ j, k ≤ j → x.val[j]! = s.val[j]!)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨l, q, o⟩
    refine spec_mono (hs i it it' x hi e l (o _ le_rfl)) ?_
    rintro _ ⟨y, rfl, v, hv, ey⟩
    refine ⟨y, rfl, by simp [ey, l], fun j hj => ?_, fun j hj => ?_⟩ <;> rw [ey, put_at (by omega)]
    · split
      · subst j; exact hv
      · exact q j (by omega)
    · rw [if_neg (by omega), o j (by omega)]
  · rintro it it' x e h
    rw [hd it it' x e]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

/-- The sink holds the first words of the run. -/
theorem keeps (W : Words64) (t : Tape) (first count len : ℕ) (h : 2 * count ≤ len) :
    Keeps draw.large.Strings.Insts.Seed_engineExtSink t first count
      fun n s => s.val.val.length = len ∧ ∀ j < 2 * n, (s.val.val[j]!).val = wordAt t (2 * first + j) := by
  rintro s place b m h1 h2 ⟨l, q⟩ hb
  have um := umax W
  have lb : b.val.length = 16 * m := by simpa using congrArg List.length hb
  have hb' : bytes b.val = read t (8 * (2 * (first + place.val))) (8 * (2 * m)) := by rw [hb]; congr 1 <;> omega
  have := s.val.property
  show draw.large.Strings.Insts.Seed_engineExtSink.take s place b ⦃ _ ⦄
  unfold draw.large.Strings.Insts.Seed_engineExtSink.take
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair]
  step as ⟨i, hi⟩
  step as ⟨x, back, h3, h4, h5⟩
  step as ⟨n, hn⟩
  have hn : n.val = 2 * m := by simp at hn; omega
  have lx : n.val ≤ x.length := by rw [h4]; show _ ≤ s.val.val.length - _; omega
  step as ⟨y, back1, h6, h7, h8⟩
  have h7 : y.val.length = n.val := h7
  unfold draw.large.Strings.Insts.Seed_engineExtSink.take_loop
  refine spec_bind (each _ (fun j (v : U64) => v.val = wordAt t (2 * (first + place.val) + j)) y y.len (by simp) ?_ ?_) fun z ⟨lz, qz, _⟩ => ?_
  · intro j it it' v hj e lv _
    have hj : j.val < y.val.length := by simpa using hj
    simp only [draw.large.Strings.Insts.Seed_engineExtSink.take_loop.body, e, bind_tc_ok]
    step with word_spec b hb' j (by omega) as ⟨w, hw⟩
    step as ⟨u, hu⟩
    exact ⟨_, rfl, w, hw, by simp [hu]⟩
  · intro it it' v e
    simp [draw.large.Strings.Insts.Seed_engineExtSink.take_loop.body, e]
  have e : (back (back1 z)).val = s.val.val.setSlice! i.val z.val := by rw [h5, h8, h3, Reader.put_twice _ _ _ (by omega)]
  refine (spec_ok _).2 ⟨by show (back (back1 z)).val.length = _; rw [e, List.length_setSlice!, l], fun j hj => ?_⟩
  show ((back (back1 z)).val[j]!).val = _
  rw [e]
  by_cases c : j < i.val
  · rw [List.getElem!_setSlice!_prefix _ _ _ _ c]; exact q j (by omega)
  · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), qz _ (by simp; omega)]; congr 1; omega

theorem over_top (x bound : U64) (h : 2 ^ 63 ≤ bound.val) (hx : bound.val ≤ x.val) :
    2 ^ 63 ≤ (x &&& ~~~ core.num.U64.wrapping_sub x bound).val := by
  have bx : x.val < 2 ^ 64 := x.hBounds
  have hw : (core.num.U64.wrapping_sub x bound).val = x.val - bound.val := by
    rw [core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, Scalar.size_eq]
    simp only [UScalarTy.numBits]; omega
  have hn : (~~~ core.num.U64.wrapping_sub x bound).val = 2 ^ 64 - 1 - (x.val - bound.val) := by
    rw [← hw]; exact BitVec.toNat_not
  rw [UScalar.val_and]
  refine Nat.ge_two_pow_of_testBit ?_
  rw [Nat.testBit_and, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) bx,
    Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by omega)]
  rfl
/-- A string, or its spare. -/
def mended (aes : Cipher) (form : keys.Long) (κ : Bytes) (v s : ℕ) : ℕ := if v < room P then v else spareUnder aes form κ s (room P)
theorem mend_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) (form : keys.Long) (key : Array U8 64#usize) (block : Usize) (x : Slice U64)
    (hb : block.val < 2 ^ 56) (hx : x.val.length < 2 ^ 56) : draw.large.mend form key block x ⦃ r => r.val.length = x.val.length ∧
      ∀ j < x.val.length, (r.val[j]!).val = mended aes form (bytes key.val) (x.val[j]!).val (4 * block.val + 2 * j) ⦄ := by
  have um := umax W
  have top : 2 ^ 63 ≤ room P := by rw [Large.room_eq]; norm_num
  unfold draw.large.mend draw.large.mend_loop0
  refine spec_bind (index_loop _ (fun k (o : U64) => o.val < 2 ^ 63 → ∀ j < k, (x.val[j]!).val < room P)
    (fun o => o.val < 2 ^ 63 → ∀ j < x.val.length, (x.val[j]!).val < room P) _ _ _ (by simp) (by simp) ?_ ?_) fun o ho => ?_
  · intro i it it' o hi e q
    have hi : i.val < x.val.length := by simpa using hi
    simp only [draw.large.mend_loop0.body, e, bind_tc_ok, lift]
    step with at_spec x i hi as ⟨a, ha⟩
    step with at_spec x i hi as ⟨b, hb⟩
    step with Large.room_spec as ⟨ρ, hρ⟩
    refine ⟨_, rfl, fun c j hj => ?_⟩
    rw [UScalar.val_or] at c
    have c1 := lt_of_le_of_lt Nat.left_le_or c
    have c2 := lt_of_le_of_lt Nat.right_le_or c
    by_cases g : j = i.val
    · subst g
      by_contra n
      have := over_top a ρ (by omega) (by rw [ha]; omega)
      rw [hb, ← ha] at c2; omega
    · exact q c1 j (by omega)
  · intro it it' o e q
    simp only [draw.large.mend_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using q⟩
  step as ⟨t, ht⟩
  step as ⟨u, hu⟩
  have key : ∀ n : Usize, n.val ≤ x.val.length → (∀ j, n.val ≤ j → j < x.val.length → (x.val[j]!).val < room P) →
      draw.large.mend_loop1 ⟨0#usize, n⟩ form key block x ⦃ r => r.val.length = x.val.length ∧
        ∀ j < x.val.length, (r.val[j]!).val = mended aes form (bytes key.val) (x.val[j]!).val (4 * block.val + 2 * j) ⦄ := by
    intro n hn rest
    unfold draw.large.mend_loop1
    refine spec_mono (each _ (fun j (v : U64) => v.val = mended aes form (bytes key.val) (x.val[j]!).val (4 * block.val + 2 * j)) x n hn ?_ ?_)
      fun r ⟨l, q, o⟩ => ⟨l, fun j hj => ?_⟩
    · intro i it it' y hi e l same
      simp only [draw.large.mend_loop1.body, e, bind_tc_ok]
      step with at_spec y i (by omega) as ⟨v, hv⟩
      rw [same] at hv
      step with Large.room_spec as ⟨ρ, hρ⟩
      step as ⟨c, hc⟩
      split
      · have g : ρ.val ≤ v.val := by simpa [hc] using ‹c = true›
        step as ⟨i2, e2⟩
        step as ⟨i3, e3⟩
        step as ⟨i4, e4⟩
        step with Large.room_spec as ⟨ρ', hρ'⟩
        step with spare_under_spec A form key i4 ρ' as ⟨z, hz⟩
        step as ⟨s, hs⟩
        exact ⟨_, rfl, z, by rw [mended, ← hv, if_neg (by omega), hz, e4, e2, e3, hρ']; rfl, by simp [hs]⟩
      · have g : v.val < ρ.val := by simpa [hc] using ‹¬ c = true›
        refine (spec_ok _).2 ⟨_, rfl, v, by rw [mended, ← hv, if_pos (by omega)], ?_⟩
        rw [hv, ← same, getElem!_pos y.val _ (by omega), List.set_getElem_self]
    · intro it it' y e
      simp [draw.large.mend_loop1.body, e]
    · by_cases c : j < n.val
      · exact q j c
      · rw [o j (by omega), mended, if_pos (rest j (by omega) hj)]
  split <;> rw [bind_tc_ok]
  · exact key _ (by simp) fun j h1 h2 => by simp at h1; omega
  · refine key _ (by simp) fun j _ hj => ho ?_ j hj
    have bo : o.val < 2 ^ 64 := o.hBounds
    by_contra n
    exact ‹¬ u = 1#u64› (UScalar.eq_of_val_eq (by rw [hu, ht, Nat.shiftRight_eq_div_pow]; simp; omega))

theorem add_spec (sums : Slice U128) (x : Slice U64) (w : U64) (hw : w.val < 2 ^ 49) (hl : x.val.length ≤ sums.val.length)
    (h : ∀ j < x.val.length, (sums.val[j]!).val ≤ 2 ^ 127) : draw.large.add sums x w ⦃ r => r.val.length = sums.val.length ∧
      ∀ j < x.val.length, (r.val[j]!).val = (sums.val[j]!).val + (x.val[j]!).val * w.val ⦄ := by
  unfold draw.large.add draw.large.add_loop
  refine spec_mono (each _ (fun j (v : U128) => v.val = (sums.val[j]!).val + (x.val[j]!).val * w.val) sums x.len (by simpa) ?_ ?_)
    fun r ⟨l, q, _⟩ => ⟨l, by simpa using q⟩
  · intro i it it' y hi e l same
    have hi : i.val < x.val.length := by simpa using hi
    simp only [draw.large.add_loop.body, e, bind_tc_ok, lift]
    step with at_spec y i (by omega) as ⟨u, hu⟩
    step with at_spec x i hi as ⟨v, hv⟩
    step as ⟨s, hs⟩
    refine ⟨_, rfl, _, ?_, by rw [hs, Slice.set_val_eq]⟩
    have bv : v.val < 2 ^ 64 := v.hBounds
    have pv : v.val * w.val < 2 ^ 64 * 2 ^ 49 := Nat.mul_lt_mul'' bv hw
    have := h _ hi
    rw [← same, ← hu] at this
    rw [core.num.U128.wrapping_add, UScalar.wrapping_add_val_eq, core.num.U128.wrapping_mul, UScalar.wrapping_mul_val_eq, Large.size128'',
      cast128, cast128, Nat.mod_eq_of_lt (a := v.val * w.val) (by omega), Nat.mod_eq_of_lt (by omega), ← same, ← hu, ← hv]
  · intro it it' y e
    simp [draw.large.add_loop.body, e]
theorem shorten_spec (s : Slice U128) :
    draw.large.shorten s ⦃ r => r.val.length = s.val.length ∧ ∀ j < s.val.length, (r.val[j]!).val = (s.val[j]!).val % P ⦄ := by
  unfold draw.large.shorten draw.large.shorten_loop
  refine spec_mono (each _ (fun j (v : U128) => v.val = (s.val[j]!).val % P) s s.len (by simp) ?_ ?_) fun r ⟨l, q, _⟩ => ⟨l, by simpa using q⟩
  · intro i it it' y hi e l same
    have hi : i.val < s.val.length := by simpa using hi
    simp only [draw.large.shorten_loop.body, e, bind_tc_ok, lift]
    step with at_spec y i (by omega) as ⟨v, hv⟩
    step with Large.reduce_long_spec v as ⟨z, hz⟩
    step as ⟨u, hu⟩
    exact ⟨_, rfl, UScalar.cast .U128 z, by rw [← same, ← hv, ← hz, cast128], by simp [hu]⟩
  · intro it it' y e
    simp [draw.large.shorten_loop.body, e]
theorem reduce_spec (x : Slice U64) (s : Slice U128) (h : x.val.length ≤ s.val.length) :
    draw.large.reduce x s ⦃ r => r.val.length = x.val.length ∧ ∀ j < x.val.length, (r.val[j]!).val = (s.val[j]!).val % P ⦄ := by
  unfold draw.large.reduce draw.large.reduce_loop
  refine spec_mono (each _ (fun j (v : U64) => v.val = (s.val[j]!).val % P) x x.len (by simp) ?_ ?_) fun r ⟨l, q, _⟩ => ⟨l, by simpa using q⟩
  · intro i it it' y hi e l same
    have hi : i.val < x.val.length := by simpa using hi
    simp only [draw.large.reduce_loop.body, e, bind_tc_ok]
    step with at_spec s i (by omega) as ⟨v, hv⟩
    step with Large.reduce_long_spec v as ⟨z, hz⟩
    step as ⟨u, hu⟩
    exact ⟨_, rfl, z, by rw [← hv, hz], by simp [hu]⟩
  · intro it it' y e
    simp [draw.large.reduce_loop.body, e]

/-! ## Weights -/
theorem product_spec (factors : Slice U64) (g : ℕ → Large.Fp) (U : U32) {n : ℕ} (hU : U.val < 2 ^ n) (hl : factors.val.length = n)
    (h : ∀ u < n, Large.IsP factors.val[u]! (g u)) : draw.large.product factors U ⦃ r => Large.IsP r (∏ u ∈ members U.val, g u) ⦄ := by
  unfold draw.large.product draw.large.product_loop
  refine loop.spec_decr_nat (fun z => z.1.val) (fun z => z.1.val < 2 ^ n ∧ ∃ y, Large.IsP z.2 y ∧
    y * ∏ u ∈ members z.1.val, g u = ∏ u ∈ members U.val, g u) _ _ _ ?_ ⟨hU, 1, Large.isP_one, one_mul _⟩
  rintro ⟨left, w⟩ ⟨lt, y, hy, e⟩
  dsimp only at lt hy e
  simp only [draw.large.product_loop.body, lift, bind_tc_ok]
  split
  · have ne : left.val ≠ 0 := fun c => by simp [show left = 0#u32 from UScalar.eq_of_val_eq c] at *
    step with low32_spec left ne as ⟨u, u1, u2, u3⟩
    have cu : (UScalar.cast .Usize u).val = u.val := by scalar_tac
    have un : u.val < n := by
      by_contra c
      rw [Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at u2
      cases u2
    step with at_spec factors (UScalar.cast .Usize u) (by omega) as ⟨f, hf⟩
    rw [cu] at hf
    step with Large.mulP w f hy (hf ▸ h _ un) as ⟨w', hw'⟩
    step as ⟨d, hd⟩
    have v : (left &&& d).val = left.val &&& (left.val - 1) := by rw [UScalar.val_and, hd]
    have le : left.val &&& (left.val - 1) ≤ left.val - 1 := Nat.and_le_right
    refine ⟨by omega, ⟨_, hw', ?_⟩, by omega⟩
    rw [v, members_clear u2 u3, mul_assoc, Finset.mul_prod_erase _ _ (mem_members.2 ⟨u1, u2⟩), e]
  · have z : left.val = 0 := by simpa [UScalar.eq_equiv] using ‹¬ (left != 0#u32) = true›
    rw [z, show members 0 = ∅ by simp [members], Finset.prod_empty, mul_one] at e
    exact (spec_ok _).2 (e ▸ hy)
theorem weights_spec (W : Words64) {k : keys.Keys} (hk : Keyed k) : draw.large.weights k ⦃ r => r.val.length = k.sets.val.length ∧
    ∀ i < k.sets.val.length, Large.IsP r.val[i]! (phi Large.pointP 0 (setAt k i) k.me.val) ⦄ := by
  have um := umax W
  have hn := hk.valid.2.2.1
  have hme := hk.me
  have := k.sets.property
  unfold draw.large.weights draw.large.weights_loop0
  refine spec_bind (index_loop _ (fun i (v : alloc.vec.Vec U64) => v.val.length = i ∧ ∀ u < i, Large.IsP v.val[u]! (phi Large.pointP 0 (2 ^ u) k.me.val))
    (fun v => v.val.length = k.terms.n.val ∧ ∀ u < k.terms.n.val, Large.IsP v.val[u]! (phi Large.pointP 0 (2 ^ u) k.me.val)) _ _ _ (by simp)
    (by simp) ?_ ?_) fun f ⟨lf, qf⟩ => ?_
  · rintro i it it' v hi e ⟨l, q⟩
    simp only [draw.large.weights_loop0.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    have hb : b.val = 2 ^ i.val := by
      rw [hb, Nat.one_shiftLeft]
      exact Nat.mod_eq_of_lt ((Nat.pow_lt_pow_right (by norm_num) (show i.val < 32 by omega)).trans_eq (by simp [U32.size, U32.numBits]))
    step with Large.phiP_spec b k.me (by omega) as ⟨y, hy⟩
    step as ⟨v', hv⟩
    refine ⟨_, rfl, by simp [hv, l], fun u hu => ?_⟩
    rw [hv]
    by_cases c : u < i.val
    · rw [List.getElem!_append_left _ _ _ (by omega)]; exact q u c
    · obtain rfl : u = i.val := by omega
      rw [List.getElem!_append_right _ _ _ (by omega), l, Nat.sub_self, ← hb]; exact hy
  · rintro it it' v e h
    simp only [draw.large.weights_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  unfold draw.large.weights_loop1
  refine index_loop _ (fun i (v : alloc.vec.Vec U64) => v.val.length = i ∧ ∀ j < i, Large.IsP v.val[j]! (phi Large.pointP 0 (setAt k j) k.me.val))
    _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro i it it' v hi e ⟨l, q⟩
    have hi : i.val < k.sets.val.length := by simpa using hi
    simp only [draw.large.weights_loop1.body, e, bind_tc_ok]
    step as ⟨U, hU⟩
    have eU : U.val = setAt k i.val := by rw [hU, setAt, Residue.nats_get, getElem!_pos k.sets.val _ hi]
    have lt : U.val < 2 ^ k.terms.n.val := eU ▸ setAt_lt hk hi
    step with product_spec f.deref (fun u => phi Large.pointP 0 (2 ^ u) k.me.val) U lt (by simpa using lf) (by simpa using qf) as ⟨y, hy⟩
    step as ⟨v', hv⟩
    refine ⟨_, rfl, by simp [hv, l], fun u hu => ?_⟩
    rw [hv]
    by_cases c : u < i.val
    · rw [List.getElem!_append_left _ _ _ (by omega)]; exact q u c
    · obtain rfl : u = i.val := by omega
      rw [List.getElem!_append_right _ _ _ (by omega), l, Nat.sub_self, ← eU, phi_members]
      exact hy
  · rintro it it' v e h
    simp only [draw.large.weights_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

end Refine.SeedEngine.Batch.Proof.LargeDraw
