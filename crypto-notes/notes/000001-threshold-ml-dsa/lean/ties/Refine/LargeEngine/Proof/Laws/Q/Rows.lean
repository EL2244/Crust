import Refine.LargeEngine.Proof.Laws.Q.Scalars
/-! # Residues: two rows of a matrix times a block -/
noncomputable section
namespace Refine.LargeEngine.Proof.OnQ
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Proof Turns
open large_engine.base.Q.Insts

/-- The word w is a sum of k products of residues, with the value y. -/
def Sum (k : ℕ) (w : U64) (y : R) : Prop := w.val ≤ k * 2 ^ 46 ∧ (w.val : R) = y
theorem Sum.next {k w y u x} {s : U64} {t : R} (h : Sum k w y) (hk : k < 2 ^ 17) (hu : Is u x) (hs : s.val < q ∧ (s.val : R) = t) :
    Sum (k + 1) (core.num.U64.wrapping_add w (core.num.U64.wrapping_mul (UScalar.cast .U64 u) s)) (y + t * x) := by
  have p : u.val * s.val < 2 ^ 23 * 2 ^ 23 := Nat.mul_lt_mul'' (lt_trans hu.1 (by decide)) (lt_trans hs.1 (by decide))
  have := h.1
  have e : (core.num.U64.wrapping_add w (core.num.U64.wrapping_mul (UScalar.cast .U64 u) s)).val = w.val + u.val * s.val := by
    simp only [core.num.U64.wrapping_add, core.num.U64.wrapping_mul, UScalar.wrapping_add_val_eq, UScalar.wrapping_mul_val_eq, widen,
      Refine.Mldsa.size64]
    omega
  rw [Sum, e]
  exact ⟨by omega, by rw [Nat.cast_add, Nat.cast_mul, h.2, hu.2, hs.2, mul_comm]⟩

theorem block_loop {k} (a b : Array U64 16#usize) (first second : U64) (block : Array U32 16#usize) (f g x : ℕ → R) (s t : R)
    (hk : k < 2 ^ 17) (h : ∀ j < 16, Sum k a.val[j]! (f j) ∧ Sum k b.val[j]! (g j)) (hx : ∀ j < 16, Is block.val[j]! (x j))
    (hs : first.val < q ∧ (first.val : R) = s) (ht : second.val < q ∧ (second.val : R) = t) :
    base.residue_rows_loop0_loop0 ⟨0#usize, 16#usize⟩ a b first second block ⦃ r =>
      ∀ j < 16, Sum (k + 1) r.1.val[j]! (f j + s * x j) ∧ Sum (k + 1) r.2.val[j]! (g j + t * x j) ⦄ := by
  unfold base.residue_rows_loop0_loop0
  refine pair_loop _ (fun j v => Sum (k + 1) v (f j + s * x j)) (fun j v => Sum (k + 1) v (g j + t * x j)) a b ?_ ?_
  · intro i it it' y z hi e hy hz
    simp only [base.residue_rows_loop0_loop0.body, e, bind_tc_ok, lift]
    refine spec_bind (array_at _ _ hi) ?_; rintro _ rfl
    refine spec_bind (array_at _ _ hi) ?_; rintro _ rfl
    refine spec_bind (array_put _ _ _ hi) fun y' hy' => ?_
    refine spec_bind (array_at _ _ hi) ?_; rintro _ rfl
    refine spec_bind (array_at _ _ hi) ?_; rintro _ rfl
    refine spec_bind (array_put _ _ _ hi) fun z' hz' => (spec_ok _).2 ⟨y', z', _, _, rfl, hy', hz', ?_, ?_⟩
    · exact (hy ▸ (h _ hi).1).next hk (hx _ hi) hs
    · exact (hz ▸ (h _ hi).2).next hk (hx _ hi) ht
  · intro it it' y z e
    simp only [base.residue_rows_loop0_loop0.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl

theorem add_rows (out x : Slice U32) (a b : Slice U64) (f g : ℕ → ℤ) (cols : ℕ) (hc : cols < 2 ^ 17) (ho : out.val.length = 2 * blockOf .Q)
    (hl : x.val.length = cols * blockOf .Q) (ha : a.val.length = cols) (hb : b.val.length = cols) (ro : Reduced .Q out.val)
    (rx : Reduced .Q x.val) (hf : IsRow .Q a.val f) (hg : IsRow .Q b.val g) :
    Large_engineBaseBaseU32.add_rows out (a, b) x ⦃ r => Became .Q out.val r.val fun i =>
      see .Q out.val i + ∑ c ∈ range cols, ((if i < 16 then f c else g c : ℤ) : R) * see .Q x.val (c * 16 + i % 16) ⦄ := by
  simp only [blockOf] at ho hl
  obtain ⟨y, rest, e, ly, hy⟩ := chunks 16#usize (by simp) x cols hl
  unfold Large_engineBaseBaseU32.add_rows base.residue_rows
  simp only [e, bind_tc_ok]
  step as ⟨a', a1, a2⟩
  step as ⟨b', b1, b2⟩
  have a1 : a'.val = a.val := by rw [a1]; exact List.take_of_length_le (by simp; omega)
  have b1 : b'.val = b.val := by rw [b1]; exact List.take_of_length_le (by simp; omega)
  let I := fun k (r : Array U64 16#usize × Array U64 16#usize) => ∀ j < 16,
    Sum k r.1.val[j]! (∑ c ∈ range k, (f c : R) * see .Q x.val (c * 16 + j)) ∧
    Sum k r.2.val[j]! (∑ c ∈ range k, (g c : R) * see .Q x.val (c * 16 + j))
  refine spec_bind (Pₘ := I cols) ?_ ?_
  · unfold base.residue_rows_loop0
    refine index_loop _ I _ _ _ _ (by simp) (fun j hj => ?_) ?_ ?_
    · have : Sum 0 (Array.repeat 16#usize 0#u64).val[j]! 0 := by
        rw [Array.repeat_val, getElem!_pos _ _ (by simpa using hj), List.getElem_replicate]; exact ⟨by simp, by simp⟩
      exact ⟨this, this⟩
    · rintro i it it' ⟨u, v⟩ hi e h
      have hi : i.val < cols := by simpa [ly] using hi
      simp only [base.residue_rows_loop0.body, e, bind_tc_ok, lift]
      step as ⟨s, hs⟩
      step as ⟨t, ht⟩
      step as ⟨z, hz⟩
      have hs : IsScalar .Q s (f i.val) := by simpa only [hs, a1] using hf i.val (by omega)
      have ht : IsScalar .Q t (g i.val) := by simpa only [ht, b1] using hg i.val (by omega)
      refine spec_bind (block_loop u v _ _ z _ _ (fun j => see .Q x.val (i.val * 16 + j)) (f i.val) (g i.val) (by omega) h
        (fun j hj => ?_) (by rw [widen]; exact cast_is hs) (by rw [widen]; exact cast_is ht)) ?_
      · rw [hz, hy _ (by omega), chunk_get _ _ _ _ (by simpa using hj), mul_comm]; exact is_at rx _
      · rintro ⟨u', v'⟩ h'
        exact (spec_ok _).2 ⟨_, rfl, fun j hj => by simpa only [sum_range_succ] using h' j hj⟩
    · rintro it it' ⟨u, v⟩ e h
      simp only [base.residue_rows_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [ly] using h⟩
  · rintro ⟨u, v⟩ h
    show base.residue_rows_loop1 _ out u v ⦃ _ ⦄
    unfold base.residue_rows_loop1
    refine spec_mono (halves_loop _ (fun j w => Is w (see .Q out.val j + (u.val[j]!).val))
      (fun j w => Is w (see .Q out.val (16 + j) + (v.val[j]!).val)) 16#usize out ho ?_ ?_) fun r hr => became hr.1 fun i hi => ?_
    · intro i it it' w hi e h0 h1 h2
      have hi' : i.val < 16 := hi
      simp only [base.residue_rows_loop1.body, e, bind_tc_ok]
      refine spec_bind (slice_at _ _ (by omega)) ?_; rintro _ rfl
      refine spec_bind (array_at _ _ hi) ?_; rintro _ rfl
      refine spec_bind (reduce_is _) fun m hm => ?_
      refine spec_bind (add_is _ _ (h1 ▸ is_at ro _) hm) fun p hp => ?_
      refine spec_bind (slice_put _ _ _ (by omega)) fun w1 hw1 => ?_
      have l1 : w1.val.length = 32 := by simp [hw1, h0, ho]
      step as ⟨k, hk⟩
      refine spec_bind (slice_at _ _ (by omega)) ?_; rintro _ rfl
      refine spec_bind (array_at _ _ hi) ?_; rintro _ rfl
      refine spec_bind (reduce_is _) fun m' hm' => ?_
      have : w1.val[k.val]! = out.val[16 + i.val]! := by rw [hw1, get_set _ _ _ (by omega), if_neg (by omega), hk]; exact h2
      refine spec_bind (add_is _ _ (this ▸ is_at ro _) hm') fun p' hp' => ?_
      step as ⟨k', hk'⟩
      refine spec_bind (slice_put _ _ _ (by omega)) fun w2 hw2 => (spec_ok _).2 ⟨w2, p, p', rfl, by rw [hw2, hw1, hk']; rfl, hp, hp'⟩
    · intro it it' y e
      simp only [base.residue_rows_loop1.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
    · by_cases c : i < 16
      · simp only [c, if_true, Nat.mod_eq_of_lt c]
        rw [← (h i c).1.2]; exact (hr.2 i c).1
      · obtain ⟨j, rfl⟩ : ∃ j, i = 16 + j := ⟨i - 16, by omega⟩
        have hj : j < 16 := by omega
        simp only [c, if_false, show (16 + j) % 16 = j by omega]
        rw [← (h j hj).2.2]; exact (hr.2 j hj).2

end Refine.LargeEngine.Proof.OnQ
