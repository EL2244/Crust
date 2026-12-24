import Refine.LargeEngine.Proof.Laws.Bit.Words
/-! # Bits: two rows of a matrix times a block, and runs of lanes -/
noncomputable section
namespace Refine.LargeEngine.Proof.OnBit
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Proof Turns
open large_engine.base.Bit.Insts

theorem block_loop (a b : Array U64 8#usize) (first second : U64) (block : Array U64 8#usize) (f g x : ℕ → ℕ → R) (s t : R)
    (h : ∀ k < 8, Is a.val[k]! (f k) ∧ Is b.val[k]! (g k)) (hx : ∀ k < 8, Is block.val[k]! (x k))
    (hs : Is first fun _ => s) (ht : Is second fun _ => t) :
    base.bit_rows_loop0_loop0 ⟨0#usize, 8#usize⟩ a b first second block ⦃ r =>
      ∀ k < 8, (Is r.1.val[k]! fun j => f k j + s * x k j) ∧ Is r.2.val[k]! fun j => g k j + t * x k j ⦄ := by
  unfold base.bit_rows_loop0_loop0
  refine pair_loop _ (fun k v => Is v fun j => f k j + s * x k j) (fun k v => Is v fun j => g k j + t * x k j) a b ?_ ?_
  · intro i it it' y z hi e hy hz
    simp only [base.bit_rows_loop0_loop0.body, e, bind_tc_ok, lift]
    refine spec_bind (array_at _ _ hi) ?_; rintro _ rfl
    refine spec_bind (array_at _ _ hi) ?_; rintro _ rfl
    refine spec_bind (array_put _ _ _ hi) fun y' hy' => ?_
    refine spec_bind (array_at _ _ hi) ?_; rintro _ rfl
    refine spec_bind (array_at _ _ hi) ?_; rintro _ rfl
    refine spec_bind (array_put _ _ _ hi) fun z' hz' => (spec_ok _).2 ⟨y', z', _, _, rfl, hy', hz', ?_, ?_⟩
    · exact ((hy ▸ (h _ hi).1).xor ((hx _ hi).and hs)).congr fun j _ => by rw [mul_comm]
    · exact ((hz ▸ (h _ hi).2).xor ((hx _ hi).and ht)).congr fun j _ => by rw [mul_comm]
  · intro it it' y z e
    simp only [base.bit_rows_loop0_loop0.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl

theorem add_rows (out x : Slice U64) (a b : Slice U64) (f g : ℕ → ℤ) (cols : ℕ) (ho : out.val.length = 2 * blockOf .Bit)
    (hl : x.val.length = cols * blockOf .Bit) (ha : a.val.length = cols) (hb : b.val.length = cols)
    (hf : IsRow .Bit a.val f) (hg : IsRow .Bit b.val g) :
    Large_engineBaseBaseU64.add_rows out (a, b) x ⦃ r => Became .Bit out.val r.val fun i =>
      see .Bit out.val i + ∑ c ∈ range cols, ((if i < 512 then f c else g c : ℤ) : R) * see .Bit x.val (c * 512 + i % 512) ⦄ := by
  simp only [blockOf] at ho hl
  obtain ⟨y, rest, e, ly, hy⟩ := chunks 8#usize (by simp) x cols hl
  unfold Large_engineBaseBaseU64.add_rows base.bit_rows
  simp only [e, bind_tc_ok]
  step as ⟨a', a1, a2⟩
  step as ⟨b', b1, b2⟩
  have a1 : a'.val = a.val := by rw [a1]; exact List.take_of_length_le (by simp; omega)
  have b1 : b'.val = b.val := by rw [b1]; exact List.take_of_length_le (by simp; omega)
  let I := fun n (r : Array U64 8#usize × Array U64 8#usize) => ∀ k < 8,
    (Is r.1.val[k]! fun j => ∑ c ∈ range n, (f c : R) * see .Bit x.val (c * 512 + (64 * k + j))) ∧
    Is r.2.val[k]! fun j => ∑ c ∈ range n, (g c : R) * see .Bit x.val (c * 512 + (64 * k + j))
  refine spec_bind (Pₘ := I cols) ?_ ?_
  · unfold base.bit_rows_loop0
    refine index_loop _ I _ _ _ _ (by simp) (fun k hk => ?_) ?_ ?_
    · have : Is (Array.repeat 8#usize 0#u64).val[k]! fun _ => 0 := by
        rw [Array.repeat_val, getElem!_pos _ _ (by simpa using hk), List.getElem_replicate]; intro j _; simp [val_false]
      exact ⟨this, this⟩
    · rintro i it it' ⟨u, v⟩ hi e h
      have hi : i.val < cols := by simpa [ly] using hi
      simp only [base.bit_rows_loop0.body, e, bind_tc_ok]
      step as ⟨s, hs⟩
      have hs : IsScalar .Bit s (f i.val) := by simpa only [hs, a1] using hf i.val (by omega)
      refine spec_bind (spread _ hs.1) fun s' hs' => ?_
      step as ⟨t, ht⟩
      have ht : IsScalar .Bit t (g i.val) := by simpa only [ht, b1] using hg i.val (by omega)
      refine spec_bind (spread _ ht.1) fun t' ht' => ?_
      step as ⟨z, hz⟩
      refine spec_bind (block_loop u v _ _ z _ _ (fun k j => see .Bit x.val (i.val * 512 + (64 * k + j))) (f i.val) (g i.val) h
        (fun k hk => ?_) ((scalar_is.1 hs).2 ▸ hs') ((scalar_is.1 ht).2 ▸ ht')) ?_
      · rw [hz, hy _ (by omega), chunk_get _ _ _ _ (by simpa using hk)]
        exact (is_at _ _).congr fun j _ => congrArg _ (by simp; omega)
      · rintro ⟨u', v'⟩ h'
        exact (spec_ok _).2 ⟨_, rfl, fun j hj => by simpa only [sum_range_succ] using h' j hj⟩
    · rintro it it' ⟨u, v⟩ e h
      simp only [base.bit_rows_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [ly] using h⟩
  · rintro ⟨u, v⟩ h
    show base.bit_rows_loop1 _ out u v ⦃ _ ⦄
    unfold base.bit_rows_loop1
    refine spec_mono (halves_loop _ (fun k w => w = out.val[k]! ^^^ u.val[k]!) (fun k w => w = out.val[8 + k]! ^^^ v.val[k]!) 8#usize out ho
      ?_ ?_) fun r hr => became_words hr.1 fun k hk => ?_
    · intro i it it' w hi e h0 h1 h2
      have hi' : i.val < 8 := hi
      simp only [base.bit_rows_loop1.body, e, bind_tc_ok, lift]
      refine spec_bind (array_at _ _ hi) ?_; rintro _ rfl
      refine spec_bind (slice_at _ _ (by omega)) ?_; rintro _ rfl
      refine spec_bind (slice_put _ _ _ (by omega)) fun w1 hw1 => ?_
      have l1 : w1.val.length = 16 := by simp [hw1, h0, ho]
      refine spec_bind (array_at _ _ hi) ?_; rintro _ rfl
      step as ⟨k, hk⟩
      refine spec_bind (slice_at _ _ (by omega)) ?_; rintro _ rfl
      have : w1.val[k.val]! = out.val[8 + i.val]! := by rw [hw1, get_set _ _ _ (by omega), if_neg (by omega), hk]; exact h2
      refine spec_bind (slice_put _ _ _ (by omega)) fun w2 hw2 => (spec_ok _).2 ⟨w2, _, _, rfl, ?_, rfl, rfl⟩
      rw [hw2, this, hw1, hk, h1]; rfl
    · intro it it' y e
      simp only [base.bit_rows_loop1.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
    · by_cases c : k < 8
      · rw [(hr.2 k c).1]
        refine ((is_at _ _).xor (h k c).1).congr fun j hj => ?_
        simp only [show 64 * k + j < 512 by omega, if_true, show (64 * k + j) % 512 = 64 * k + j by omega]
      · obtain ⟨m, rfl⟩ : ∃ m, k = 8 + m := ⟨k - 8, by omega⟩
        have hm : m < 8 := by omega
        rw [show r.val[8 + m]! = _ from (hr.2 m hm).2]
        refine ((is_at _ _).xor (h m hm).2).congr fun j hj => ?_
        simp only [show ¬ 64 * (8 + m) + j < 512 by omega, if_false, show (64 * (8 + m) + j) % 512 = 64 * m + j by omega]

/-- r is out with the first d lanes of the run added. -/
def Done (out x : List U64) (t f d : ℕ) (r : List U64) : Prop :=
  r.length = out.length ∧ ∀ i, bit r i = (bit out i ^^ (decide (t ≤ i ∧ i < t + d) && bit x (f + (i - t))))

theorem add_lanes (W : Words64) (out x : Slice U64) (t f len : Usize) (h1 : t.val + len.val ≤ 64 * out.val.length)
    (h2 : f.val + len.val ≤ 64 * x.val.length) (c1 : t.val + len.val < 2 ^ 63) (c2 : f.val + len.val < 2 ^ 63) :
    Large_engineBaseBaseU64.add_lanes out t x f len ⦃ r => Became .Bit out.val r.val fun i =>
      see .Bit out.val i + if t.val ≤ i ∧ i < t.val + len.val then see .Bit x.val (f.val + (i - t.val)) else 0 ⦄ := by
  have M := Copy.usize_max W
  refine spec_mono (P₀ := fun r => Done out.val x.val t.val f.val len.val r.val) ?_ fun r h => became h.1 fun i _ => ?_
  swap
  · rw [h.2, val_xor, see_eq, see_eq]
    split <;> simp [*, val_false]
  unfold Large_engineBaseBaseU64.add_lanes Large_engineBaseBaseU64.add_lanes_loop
  refine loop.spec_decr_nat (fun s => len.val - s.2.val)
    (fun s => s.2.val ≤ len.val ∧ Done out.val x.val t.val f.val s.2.val s.1.val) _ _ _ ?_
    ⟨by simp, rfl, fun i => by rw [decide_eq_false (by simp)]; simp⟩
  rintro ⟨r, d⟩ ⟨hd, hl, hr⟩
  dsimp only at hd hl hr
  simp only [Large_engineBaseBaseU64.add_lanes_loop.body]
  split
  · rename_i c
    have c : d.val < len.val := by scalar_tac
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨i, hi⟩
    step as ⟨room, hroom⟩
    step as ⟨i1, hi1⟩
    step as ⟨k, hk⟩
    have hk : k.val = min (64 - b.val % 64) (len.val - d.val) := by scalar_tac
    step as ⟨i2, hi2⟩
    step as ⟨w, hw⟩
    step as ⟨i4, hi4⟩
    step as ⟨y, hy⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    have xb : ∀ j, a.val % 64 + j < 64 → y.val.testBit j = bit x.val (a.val + j) := fun j hj => by
      rw [hy, Nat.testBit_shiftRight, hw, Copy.bit_at _ _ _ _ (by omega)]; congr 1; omega
    apply WP.spec_bind (Pₘ := fun (x1 : U64) => ∀ j < k.val, x1.val.testBit j = bit x.val (a.val + j))
    · split
      · rename_i c1
        have c1 : 64 < i6.val := by scalar_tac
        step as ⟨i7, hi7⟩
        step as ⟨i8, hi8⟩
        step as ⟨w1, hw1⟩
        step as ⟨i10, hi10⟩
        step as ⟨i11, hi11⟩
        step as ⟨z, hz⟩
        intro j hj
        rw [UScalar.val_or, Nat.testBit_or, Copy.shl_bit hz j (by omega)]
        by_cases c2 : a.val % 64 + j < 64
        · rw [xb j c2, decide_eq_false (by omega)]; simp
        · have : w.val < 2 ^ 64 := w.hBounds
          rw [hy, Nat.testBit_shiftRight, Nat.testBit_lt_two_pow (this.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
            decide_eq_true (by omega), hw1, Copy.bit_at _ _ _ _ (by omega), Bool.false_or, Bool.true_and]
          congr 1; omega
      · rename_i c1
        have c1 : i6.val ≤ 64 := by scalar_tac
        rw [WP.spec_ok]
        exact fun j hj => xb j (by omega)
    intro x1 hx1
    refine spec_bind (mask k (by omega) (by omega)) fun m hm => ?_
    simp only [lift, bind_tc_ok]
    have hx2 : ∀ j, (x1 &&& m).val.testBit j = (decide (j < k.val) && bit x.val (a.val + j)) := fun j => by
      rw [UScalar.val_and, hm, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
      by_cases c2 : j < k.val
      · rw [hx1 j c2]; simp [c2]
      · simp [c2]
    step as ⟨i7, hi7⟩
    step as ⟨z, hz⟩
    step as ⟨i9, hi9⟩
    step as ⟨u, hu⟩
    refine spec_bind (slice_put _ _ _ (by omega)) fun s es => ?_
    step as ⟨d2, hd2⟩
    refine ⟨by omega, ⟨by simpa [es] using hl, fun j => ?_⟩, by omega⟩
    rw [es, Copy.bit_set _ _ _ (by omega)]
    by_cases c1 : j / 64 = i9.val
    · rw [if_pos c1, UScalar.val_xor, Nat.testBit_xor, Copy.shl_bit hz _ (by omega), hx2, hu, Copy.bit_at _ _ _ _ (by omega),
        show 64 * i9.val + j % 64 = j by omega, hr j]
      by_cases c2 : j < b.val
      · rw [decide_eq_false (p := i7.val ≤ _) (by omega), Bool.false_and, Bool.xor_false]
        congr 2; exact decide_eq_decide.2 (by omega)
      · rw [decide_eq_false (p := t.val ≤ j ∧ j < t.val + d.val) (by omega), decide_eq_true (p := i7.val ≤ _) (by omega),
          show a.val + (j % 64 - i7.val) = f.val + (j - t.val) by omega, Bool.false_and, Bool.xor_false, Bool.true_and]
        congr 2; exact decide_eq_decide.2 (by omega)
    · rw [if_neg c1, hr j]
      congr 2; exact decide_eq_decide.2 (by omega)
  · rename_i c
    have c : d.val = len.val := by scalar_tac
    rw [WP.spec_ok]
    exact ⟨hl, c ▸ hr⟩

end Refine.LargeEngine.Proof.OnBit
