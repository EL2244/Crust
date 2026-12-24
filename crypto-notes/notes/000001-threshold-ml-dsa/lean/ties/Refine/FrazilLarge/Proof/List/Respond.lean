import Refine.FrazilLarge.Proof.List.Point
/-! # The response -/
noncomputable section
namespace Refine.FrazilLarge.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.list (Signer Position)
open frazil_large.stock (Attempt Kit Load)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
open Refine.Frazil (Ident Chosen challengeBytes under)
open Finset

/-- The place that the response reads for bundle i and coefficient e. -/
def placeOf (n i e : ℕ) : ℕ := 2 * n * (5 * (e % (256 / n)) + i / n) + n + i % n - e / (256 / n)
theorem taps_spec (r : moulin_core.pick.Pick) (v : Slice U32) (each turns i : Usize) (sum : U64) {s : ℕ} (hs : s ≤ 4) (he : each.val = 256 / 2 ^ s)
    (ht : turns.val = 256 / each.val) (hi : i.val < 5 * each.val) (hv : Sized 2560 q v.val) (hc : ∀ x ∈ r.c.val, |x.val| ≤ 1) (h0 : sum.val < q) :
    list.respond_loop0_loop0 ⟨0#usize, 256#usize⟩ r v each turns i sum ⦃ r' y => r' = r ∧ y.val ≤ 257 * 8380417 ∧ (y.val : Fq) = sum.val +
      ∑ e ∈ range 256, ((ints r.c.val).getD e 0 : Fq) * res v.val[placeOf each.val i.val e]! ⦄ := by
  have big := usize_big
  have prod : each.val * turns.val = 256 ∧ 0 < each.val ∧ 0 < turns.val ∧ each.val ≤ 256 ∧ turns.val ≤ 16 := by
    rw [ht, he]; interval_cases s <;> simp
  unfold list.respond_loop0_loop0
  refine index_loop _ (fun k (y : U64) => y.val ≤ (k + 1) * 8380417 ∧ (y.val : Fq) = sum.val +
    ∑ e ∈ range k, ((ints r.c.val).getD e 0 : Fq) * res v.val[placeOf each.val i.val e]!) _ _ _ _ (by simp) ⟨by simpa using h0.le, by simp⟩ ?_ ?_
  · rintro k it it' y hk e ⟨h1, h2⟩
    have hk : k.val < 256 := by simpa using hk
    have l : k.val < r.c.val.length := by simpa using hk
    have one := abs_le.1 (hc _ (List.getElem_mem l))
    simp only [list.respond_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨c, ec⟩
    rw [← ec] at one
    rw [sum_range_succ, ← add_assoc, ← h2, ints_getD _ l, ← ec]
    split
    · rename_i nz
      have m1 := Nat.mod_lt k.val prod.2.2.1
      have m2 := Nat.mod_lt i.val prod.2.1
      have d1 : i.val / each.val < 5 := (Nat.div_lt_iff_lt_mul prod.2.1).2 hi
      have d2 : k.val / turns.val < each.val := (Nat.div_lt_iff_lt_mul prod.2.2.1).2 (by omega)
      have b : 2 * each.val * (5 * (k.val % turns.val) + i.val / each.val + 1) ≤ 2 * each.val * (5 * turns.val) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ, show 2 * each.val * (5 * turns.val) = 10 * (each.val * turns.val) by ring, prod.1] at b
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      refine spec_bind (Usize.mul_spec (by rw [e2, e6, e4, e3, e5]; omega)) fun i7 e7 => ?_
      rw [e2, e6, e4, e3, e5] at e7
      step as ⟨i8, e8⟩
      step as ⟨i9, e9⟩
      step as ⟨i10, e10⟩
      step as ⟨i11, e11⟩
      step as ⟨i12, e12⟩
      have at12 : i12.val = placeOf each.val i.val k.val := by rw [placeOf, ← ht]; omega
      have lt : i12.val < v.val.length := by rw [hv.1]; omega
      have red : v.val[i12.val].val < 8380417 := hv.2 _ (List.getElem_mem lt)
      rw [slice_index_eq v i12 lt, bind_tc_ok, ← at12, getElem!_pos v.val _ lt]
      step as ⟨c', ec'⟩
      rw [← ec] at ec'
      subst ec'
      refine spec_bind (Pₘ := fun x => x.val ≤ 8380417 ∧ (x.val : Fq) = (c'.val : Fq) * res v.val[i12.val]) ?_ fun x ⟨x1, x2⟩ => (spec_ok _).2 ?_
      · split
        · have ev : (core.num.U32.wrapping_sub mldsa.ring.Q v.val[i12.val]).val = q - v.val[i12.val].val := by
            simp only [core.num.U32.wrapping_sub, UScalar.wrapping_sub_val_eq, Refine.Mldsa.size32, Refine.Mldsa.Q_val, q] at red ⊢
            omega
          rw [spec_ok, ev, Nat.cast_sub red.le, ZMod.natCast_self, show c'.val = -1 by scalar_tac]
          exact ⟨Nat.sub_le _ _, by simp [res]⟩
        · rw [spec_ok, show c'.val = 1 by scalar_tac]
          exact ⟨red.le, by simp [res]⟩
      · have es : (core.num.U64.wrapping_add y (UScalar.cast .U64 x)).val = y.val + x.val := by
          rw [core.num.U64.wrapping_add_val_eq, size64, show (UScalar.cast .U64 x).val = x.val by scalar_tac]; omega
        exact ⟨_, rfl, es ▸ by omega, (congrArg Nat.cast es).trans ((Nat.cast_add _ _).trans (congrArg _ x2))⟩
    · exact (spec_ok _).2 ⟨_, rfl, h1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), by rw [show c.val = 0 by scalar_tac]; simp⟩
  · rintro it it' y e ⟨h1, h2⟩
    simp only [list.respond_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h1, h2⟩

theorem respond_spec (r : moulin_core.pick.Pick) (μ v z : Slice U32) {s : ℕ} (hs : s ≤ 4) (hμ : Sized (1280 / 2 ^ s) q μ.val)
    (hv : Sized 2560 q v.val) (hc : ∀ x ∈ r.c.val, |x.val| ≤ 1) (hz : z.val.length = μ.val.length) :
    list.respond r μ v z ⦃ y => nats y.val = respond (ints r.c.val) μ.val v.val ⦄ := by
  have five : μ.val.length = 5 * (256 / 2 ^ s) ∧ 0 < 256 / 2 ^ s := by rw [hμ.1]; interval_cases s <;> simp
  unfold list.respond list.respond_loop0
  step as ⟨each, he⟩
  have he : each.val = μ.val.length / 5 := by simpa using he
  step as ⟨turns, ht⟩
  refine index_loop _ (fun k (x : moulin_core.pick.Pick × Slice U32) => x.1 = r ∧ x.2.val.length = μ.val.length ∧ ∀ i < k, (x.2.val[i]!).val =
    (res μ.val[i]! + ∑ e ∈ range 256, ((ints r.c.val).getD e 0 : Fq) * res v.val[placeOf each.val i e]!).val) _ _ _ _ (by simp)
    ⟨rfl, hz, by simp⟩ ?_ ?_
  · rintro i it it' ⟨_, x⟩ hi e ⟨rfl, h1, h2⟩
    have hi : i.val < μ.val.length := by simpa [hz] using hi
    dsimp only at h1 h2 hc ⊢
    simp only [list.respond_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, slice_index_eq μ i hi]
    have c : (UScalar.cast .U64 μ.val[i.val]).val = μ.val[i.val].val := by scalar_tac
    refine spec_bind (taps_spec _ v each turns i _ hs (by omega) ht (by omega) hv hc (c ▸ hμ.2 _ (List.getElem_mem hi))) ?_
    rintro ⟨_, y⟩ ⟨rfl, y1, y2⟩
    refine spec_bind (Refine.Mldsa.reduce_spec y (by omega)) fun w hw => ?_
    step as ⟨x', ex⟩
    refine ⟨_, rfl, rfl, by simp [ex, h1], fun j hj => ?_⟩
    simp only [ex, Slice.set_val_eq]
    by_cases k : j = i.val
    · rw [k, set_self! _ _ (by omega), hw, getElem!_pos μ.val _ hi, res, ← c, ← y2]
      exact (ZMod.val_natCast (n := q) _).symm
    · rw [set_ne! _ _ (Ne.symm k)]; exact h2 j (by omega)
  · rintro it it' ⟨_, x⟩ e ⟨rfl, h1, h2⟩
    simp only [list.respond_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simpa [respond] using h1) fun j j1 j2 => ?_⟩
    have j1 : j < x.val.length := by simpa using j1
    have := h2 j (by simp [hz]; dsimp only at h1; omega)
    rw [getElem!_pos x.val j j1] at this
    simp only [nats, respond, List.getElem_map, List.getElem_range, this, he, placeOf]

theorem pack_length (w : ℕ) (l : List ℕ) : (pack w l).length = (l.length * w + 7) / 8 := by simp [pack]
theorem response_spec [G : Given] (r : moulin_core.pick.Pick) (a : Attempt) (x : Load) (out : alloc.vec.Vec U8) {k p : Profile} (ha : FitAttempt k a)
    (hx : FitLoad p x) (hc : ∀ x ∈ r.c.val, |x.val| ≤ 1) (ho : out.val.length < 2 ^ 50) : Signer.response r a x out ⦃ v =>
      bytes v.val = bytes out.val ++ pack 23 (respond (ints r.c.val) a.mu.val x.turns.val.val) ⦄ := by
  obtain ⟨s, hs, hμ⟩ := ha.mu
  have le : a.mu.val.length ≤ 1280 := hμ.1 ▸ Nat.div_le_self _ _
  unfold Signer.response
  step with alloc.vec.from_elem_spec as ⟨z, _, hz⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
  refine spec_bind (respond_spec r _ _ _ hs (by simpa using hμ) (by simpa using hx.turns) hc (show z.val.length = _ by simpa using hz)) fun y hy => ?_
  simp only [deref_val] at hy
  have len := congrArg List.length hy
  simp only [nats_length, respond, List.length_map, List.length_range] at len
  refine spec_mono (put_values_spec G.words out _ 23#usize (by omega) (by simp; omega) (by simp) fun w hw => ?_) fun v hv => by simpa [hy] using hv
  have : w.val ∈ respond (ints r.c.val) a.mu.val x.turns.val.val := hy ▸ List.mem_map_of_mem (by simpa using hw)
  obtain ⟨i, -, e⟩ := List.mem_map.1 this
  exact e ▸ (ZMod.val_lt _).trans (by decide)

end Refine.FrazilLarge.Lists
