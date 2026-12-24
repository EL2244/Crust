import Refine.Graupel.Proof.WireBase
/-! # Reading a vector -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset

/-- The start of an array, to be written. -/
theorem index_mut_to {T : Type} {N : Usize} (a : Std.Array T N) (e : Usize) (h : e.val ≤ N.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice T)) a ⟨e⟩
      ⦃ r => r.1.val = a.val.take e.val ∧ ∀ s : Slice T, s.val.length = e.val → (r.2 s).val = s.val ++ a.val.drop e.val ⦄ := by
  have ha : a.val.length = N.val := a.property
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut]
  rw [if_pos (by simpa [ha] using h)]
  simp only [bind_tc_ok]
  refine (spec_ok _).2 ⟨by simp [List.slice], fun s hs => ?_⟩
  have : (a.val.setSlice! 0 s.val) = s.val ++ a.val.drop e.val := by
    simp [List.setSlice!, hs, ha, h, List.take_of_length_le hs.le]
  simp [Array.from_slice, this, hs, ha, h]

@[step] theorem word_spec (x : Slice U8) (a : Usize) (ha : a.val + 8 ≤ Usize.max) :
    wire.word x a ⦃ r => r.val = number (bytes x.val) / 256 ^ a.val % 2 ^ 64 ⦄ := by
  have key : ∀ e : Std.Array U8 8#usize, e.val = (x.val.drop a.val).take 8 ++ List.replicate (8 - ((x.val.drop a.val).take 8).length) 0#u8 →
      (core.num.U64.from_le_bytes e).val = number (bytes x.val) / 256 ^ a.val % 2 ^ 64 := fun e h => by
    rw [u64_from_le, h, bytes_append, show bytes (List.replicate _ 0#u8) = List.replicate _ 0 from List.map_replicate ..,
      number_zeros, bytes_take, bytes_drop, number_part]; norm_num
  unfold wire.word
  dsimp only
  split
  · rename_i lt
    have lt' : a.val < x.val.length := by scalar_tac
    simp only [bind_assoc]
    step as ⟨d, ed⟩
    have stop : (if d < 8#usize then ok x.len else a + 8#usize) ⦃ e => e.val = min x.val.length (a.val + 8) ⦄ := by
      split
      · exact (spec_ok _).2 (by scalar_tac)
      · step as ⟨e, ee⟩; scalar_tac
    step with stop as ⟨e, ee⟩
    step as ⟨n, en⟩
    refine spec_bind (index_mut_to _ n (by scalar_tac)) ?_
    rintro ⟨s, back⟩ ⟨es, eback⟩
    dsimp only at es eback ⊢
    have ls : s.val.length = n.val := by rw [es]; simp; omega
    step as ⟨s1, es1, ls1⟩
    step as ⟨s2, es2⟩
    refine key _ ?_
    have e1 : s1.val = (x.val.drop a.val).take 8 := by
      rw [es1, List.slice, ee]
      rcases le_total x.val.length (a.val + 8) with h | h
      · rw [min_eq_left h, List.take_of_length_le (by simp), List.take_of_length_le (by simp; omega)]
      · rw [min_eq_right h, Nat.add_sub_cancel_left]
    rw [eback _ (by rw [es2]; scalar_tac), es2, ← e1, show s1.val.length = n.val by scalar_tac]
    exact congrArg _ (List.drop_replicate (n := 8))
  · simp only [bind_tc_ok]
    refine (spec_ok _).2 (key _ ?_)
    rename_i lt
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl

/-- The top bit of an or. -/
theorem or_top (x y : U64) : (x ||| y).val / 2 ^ 63 = 0 ↔ x.val / 2 ^ 63 = 0 ∧ y.val / 2 ^ 63 = 0 := by
  rw [UScalar.val_or, Nat.or_div_two_pow]; simp

/-- The reader has given k values of the number N. -/
def Took (b m n N k : ℕ) (s : zeroize.Zeroizing (alloc.vec.Vec U64) × U128 × U32 × Usize × U64) : Prop :=
  ∃ c, s.2.2.2.1.val = 8 * c ∧ k * b + s.2.2.1.val = 64 * c ∧ s.2.2.1.val < 64 ∧
    s.2.1.val = N % 2 ^ (64 * c) / 2 ^ (k * b) ∧ s.1.val.val.length = n ∧ (nats s.1.val.val).take k = fields b k N ∧
    (s.2.2.2.2.val / 2 ^ 63 = 0 ↔ ∀ x ∈ fields b k N, x < m)

theorem read_loop_spec (x : Slice U8) (count : Usize) (m : U64) (bits : U32) (hm : 2 ≤ m.val ∧ m.val ≤ 2 ^ 62)
    (hc : count.val ≤ 2 ^ 24) (eb : bits.val = (m.val - 1).size) (v : zeroize.Zeroizing (alloc.vec.Vec U64))
    (hv : v.val.val.length = count.val) :
    wire.read_loop ⟨0#usize, count⟩ x m bits v 0#u128 0#u32 0#usize 0#u64 ⦃ r => ∃ held a,
      Took bits.val m.val count.val (number (bytes x.val)) count.val (r.1, r.2.1, held, a, r.2.2) ⦄ := by
  obtain ⟨b1, b2⟩ := size_bound hm
  rw [← eb] at b1 b2
  have := usize_big
  generalize hN : number (bytes x.val) = N
  refine index_loop _ (Took bits.val m.val count.val N) _ _ _ _ (by simp) ⟨0, by simp [fields, hv, Nat.mod_one]⟩ ?_ ?_
  · rintro i it it' ⟨v, pending, held, a, flag⟩ hi e ⟨c, h1, h2, h3, h4, h5, h6, h7⟩
    dsimp only at h1 h2 h3 h4 h5 h6 h7
    have hib : i.val * bits.val ≤ 2 ^ 24 * 62 := Nat.mul_le_mul (by omega) b2
    unfold wire.read_loop.body
    simp only [e, bind_tc_ok]
    have fill : (if held < bits then do
          let i1 ← wire.word x a
          let i2 ← lift (UScalar.cast .U128 i1)
          let i3 ← i2 <<< held
          let pending2 ← lift (pending ||| i3)
          let held2 ← held + 64#u32
          let at2 ← a + 8#usize
          ok (pending2, held2, at2)
        else ok (pending, held, a)) ⦃ r => ∃ c, r.2.2.val = 8 * c ∧ i.val * bits.val + r.2.1.val = 64 * c ∧
          bits.val ≤ r.2.1.val ∧ r.2.1.val < 64 + bits.val ∧ r.1.val = N % 2 ^ (64 * c) / 2 ^ (i.val * bits.val) ⦄ := by
      split
      · rename_i lt
        have lt' : held.val < bits.val := by scalar_tac
        have ep : 2 ^ (64 * c) = 2 ^ (i.val * bits.val) * 2 ^ held.val := by rw [← pow_add, h2]
        have hp : pending.val < 2 ^ held.val := by
          rw [h4]; exact Nat.div_lt_of_lt_mul (ep ▸ Nat.mod_lt _ (by positivity))
        step as ⟨w, ew⟩
        rw [hN, h1, pow_64] at ew
        have hw : w.val < 2 ^ 64 := by scalar_tac
        have fit : w.val * 2 ^ held.val < 2 ^ 128 :=
          (Nat.mul_lt_mul_of_pos_right hw (by positivity)).trans_le (by
            rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
        step as ⟨y, ey⟩
        have ey' : y.val = w.val := by scalar_tac
        step as ⟨z, ez⟩
        have ez' : z.val = w.val * 2 ^ held.val := by
          rw [ez, ey', Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (fit.trans_eq (by simp [U128.size, U128.numBits]))
        step as ⟨p, ep1⟩
        step as ⟨h', eh⟩
        step as ⟨a', ea⟩
        refine ⟨c + 1, by omega, by omega, by omega, by omega, ?_⟩
        rw [Nat.mul_add, pow_add, Nat.mod_mul, ← ew]
        conv_rhs => rw [ep, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity), ← ep, ← h4, Nat.mul_comm]
        rw [← Rust.Scalar.or_high hp ez']; exact ep1
      · rename_i ge
        exact (spec_ok _).2 ⟨c, h1, h2, by scalar_tac, by dsimp only; omega, h4⟩
    refine spec_bind fill ?_
    rintro ⟨p, h', a'⟩ ⟨c', g1, g2, g3, g4, g5⟩
    dsimp only at g1 g2 g3 g4 g5 ⊢
    step as ⟨low, el⟩
    step as ⟨d, ed⟩
    step as ⟨mask, em⟩
    have em' : mask.val = 2 ^ bits.val - 1 := by
      rw [em, ed, Nat.shiftRight_eq_div_pow, show U64.rMax = 2 ^ bits.val * 2 ^ (64 - bits.val) - 1 by
        rw [← pow_add, show bits.val + (64 - bits.val) = 64 by omega]; simp [U64.rMax]]
      have p1 : 0 < 2 ^ bits.val := by positivity
      have p2 : 0 < 2 ^ (64 - bits.val) := by positivity
      rw [Nat.div_eq_iff p2, Nat.sub_mul]
      have := Nat.le_mul_of_pos_left (2 ^ (64 - bits.val)) p1
      omega
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step as ⟨old, back, eo, eback⟩
    step as ⟨val, ev⟩
    have ev' : val.val = N / 2 ^ (i.val * bits.val) % 2 ^ bits.val := by
      have : val.val = p.val % 2 ^ bits.val := by
        rw [show val.val = (low &&& mask).val from ev, Rust.Scalar.and_low em', el, UScalar.cast_val_eq]
        exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by simp [UScalarTy.numBits]; omega))
      rw [this, g5, ← g2, pow_add, Nat.mod_mul_right_div_self]
      exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ g3)
    step as ⟨p2, ep2⟩
    step as ⟨h2', eh2⟩
    step as ⟨top, et⟩
    subst eback
    step as ⟨again, eag⟩
    have eag' : again = val := by rw [eag]; simp
    step as ⟨diff, edf⟩
    step as ⟨flag', eov⟩
    refine ⟨_, rfl, c', g1, by dsimp only; rw [Nat.add_mul]; omega, by dsimp only; omega, ?_, by simpa using h5, ?_, ?_⟩ <;> dsimp only
    · rw [ep2, g5, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_mul, Nat.one_mul]
    · rw [fields_succ, ← h6, ← ev', List.take_add_one]
      simp only [nats, alloc.vec.Vec.set_val_eq, List.map_set]
      rw [List.take_set_of_le le_rfl, List.getElem?_set_self (by simp; omega)]; rfl
    · have lt62 : val.val < 2 ^ 62 := ev' ▸ (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by norm_num) b2)
      have : diff.val / 2 ^ 63 = 0 ↔ val.val < m.val := by
        rw [edf, core.num.U64.wrapping_sub_val_eq, eag', et, show UScalar.size .U64 = 2 ^ 64 by simp [U64.size, U64.numBits]]
        omega
      rw [show flag'.val = (flag ||| diff).val from eov, or_top, h7, this, fields_succ, ← ev']
      simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
  · rintro it it' ⟨v, pending, held, a, flag⟩ e h
    unfold wire.read_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, held, a, h⟩

@[step] theorem read_spec (x : Slice U8) (count : Usize) (m : U64) (hm : 2 ≤ m.val ∧ m.val ≤ 2 ^ 62)
    (hc : count.val ≤ 2 ^ 24) : wire.read x count m ⦃ r => match r with
      | .Ok v => v.val.length = count.val ∧ (∀ y ∈ v.val.val, y.val < m.val) ∧ pack m.val (nats v.val.val) = bytes x.val
      | .Err k => k = .Malformed ∧ ∀ l : List ℕ, l.length = count.val → (∀ y ∈ l, y < m.val) → pack m.val l ≠ bytes x.val ⦄ := by
  unfold wire.read
  step as ⟨n, en⟩
  split
  · rename_i ne
    refine (spec_ok _).2 ⟨rfl, fun l hl _ h => ?_⟩
    have := congrArg List.length h
    rw [pack_length, hl, bytes_length, ← en] at this
    scalar_tac
  rename_i eq
  have len : (bytes x.val).length = (count.val * (m.val - 1).size + 7) / 8 := by rw [bytes_length, ← en]; scalar_tac
  step as ⟨bits, eb⟩
  step as ⟨v0, ev0, lv0⟩
  step as ⟨v, ev⟩
  refine spec_bind (read_loop_spec x count m bits hm hc eb v (by rw [ev]; simpa using lv0)) ?_
  rintro ⟨v1, pending, flag⟩ ⟨held, a, c, -, h2, -, h4, h5, h6, h7⟩
  dsimp only at h2 h4 h5 h6 h7 ⊢
  rw [List.take_of_length_le (by simp [h5]), eb] at h6
  rw [eb] at h2 h4 h7
  have whole : number (bytes x.val) < 2 ^ (64 * c) := by
    rw [← pow_64]; exact (number_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [Nat.mod_eq_of_lt whole] at h4
  have zero : pending.val = 0 ↔ number (bytes x.val) < 2 ^ (count.val * (m.val - 1).size) := by
    rw [h4, Nat.div_eq_zero_iff]; simp
  have refuse : ¬ (flag.val / 2 ^ 63 = 0 ∧ pending.val = 0) → ∀ l : List ℕ, l.length = count.val → (∀ y ∈ l, y < m.val) →
      pack m.val l ≠ bytes x.val := fun no l hl hy h => no ⟨h7.2 (by rw [← h, ← hl, fields_pack hy]; exact hy), zero.2 (by
        rw [← h, number_pack hy, ← hl]; exact ofDigits_lt fun y hy' => lt_size (hy y hy'))⟩
  step as ⟨o, eo⟩
  step as ⟨t, et⟩
  rw [eo, Nat.shiftRight_eq_div_pow] at et
  split
  · rename_i t0
    have t0' : flag.val / 2 ^ 63 = 0 := by rw [← et, t0]; rfl
    split
    · rename_i p0
      have p0' : pending.val = 0 := by rw [p0]; rfl
      refine (spec_ok _).2 ⟨h5, fun y hy => h7.1 t0' _ (h6 ▸ List.mem_map.2 ⟨y, hy, rfl⟩), ?_⟩
      rw [h6, pack_fields len (zero.1 p0')]
    · rename_i p0
      exact (spec_ok _).2 ⟨rfl, refuse fun h => p0 (by scalar_tac)⟩
  · rename_i t0
    exact (spec_ok _).2 ⟨rfl, refuse fun h => t0 (by have := h.1; scalar_tac)⟩
end Refine.Graupel
