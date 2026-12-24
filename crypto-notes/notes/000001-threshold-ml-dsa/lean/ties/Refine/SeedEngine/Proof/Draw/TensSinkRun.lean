import Refine.SeedEngine.Proof.Draw.TensSinkMend
/-! # Runs of groups join the sums -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw.Tens
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

variable {len N n a : ℕ} {σ : ℕ → ℕ} {s0 : draw.tens.Sums} {B : ℕ → Prop}

/-- The bytes hold n groups, with the strings from number 3 a on. -/
def Carries (b : List U8) (σ : ℕ → ℕ) (a n : ℕ) : Prop := b.length = 4 * n ∧ ∀ i < n, ∀ k < 3, tenOf b i k = σ (3 * (a + i) + k)

theorem both_val {x i1 i2 i3 i4 both : U32} (e1 : i1.val = (x &&& 1023#u32).val) (e2 : i2.val = x.val <<< 6 % U32.size)
    (e3 : i3.val = 1023 <<< 16 % U32.size) (e4 : i4.val = (i2 &&& i3).val) (e5 : both.val = (i1 ||| i4).val) :
    both.val = x.val % 2 ^ 10 + 2 ^ 16 * (x.val / 2 ^ 10 % 2 ^ 10) := by
  have hx : x.val < 2 ^ 32 := x.hBounds
  have sz : U32.size = 2 ^ 32 := by rw [U32.size, U32.numBits]; rfl
  have t3 : i3.val = 67043328 := by rw [e3, sz]; decide
  have t4 : i4.val = 2 ^ 16 * (x.val / 2 ^ 10 % 2 ^ 10) := by
    rw [e4, UScalar.val_and, t3, ← Nat.mod_add_div (i2.val &&& 67043328) (2 ^ 16), Nat.and_mod_two_pow, Nat.and_div_two_pow,
      show 67043328 % 2 ^ 16 = 0 by norm_num, show 67043328 / 2 ^ 16 = 2 ^ 10 - 1 by norm_num, Nat.and_zero,
      Nat.and_two_pow_sub_one_eq_mod, e2, sz, Nat.shiftLeft_eq]
    omega
  rw [e5, UScalar.val_or, e1, and_1023, t4, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega), Nat.add_comm]

theorem run_loop_spec (b : Slice U8) (stop : Usize) (hb : Carries b.val σ a stop.val) (low high : Slice U32)
    (l1 : low.val.length = stop.val) (l2 : high.val.length = stop.val) :
    draw.tens.Sums.run_loop ⟨0#usize, stop⟩ b 0#u32 low high ⦃ r => r.2.1.val.length = stop.val ∧ r.2.2.val.length = stop.val ∧
      (∀ w < stop.val, ((r.2.1.val[w]!).val : ZMod (2 ^ 32)) = (low.val[w]!).val + σ (3 * (a + w)) + 2 ^ 16 * σ (3 * (a + w) + 1) ∧
        ((r.2.2.val[w]!).val : ZMod (2 ^ 32)) = (high.val[w]!).val + σ (3 * (a + w) + 2)) ∧
      ∀ j, 3 * a ≤ j → j < 3 * (a + stop.val) → 1021 ≤ σ j → r.1.val.testBit 10 = true ∨ r.1.val.testBit 26 = true ⦄ := by
  unfold draw.tens.Sums.run_loop
  refine index_loop _ (fun k (r : U32 × Slice U32 × Slice U32) => r.2.1.val.length = stop.val ∧ r.2.2.val.length = stop.val ∧
      (∀ w < stop.val, (w < k → ((r.2.1.val[w]!).val : ZMod (2 ^ 32)) = (low.val[w]!).val + σ (3 * (a + w)) + 2 ^ 16 * σ (3 * (a + w) + 1) ∧
        ((r.2.2.val[w]!).val : ZMod (2 ^ 32)) = (high.val[w]!).val + σ (3 * (a + w) + 2)) ∧
        (k ≤ w → r.2.1.val[w]! = low.val[w]! ∧ r.2.2.val[w]! = high.val[w]!)) ∧
      ∀ j, 3 * a ≤ j → j < 3 * (a + k) → 1021 ≤ σ j → r.1.val.testBit 10 = true ∨ r.1.val.testBit 26 = true) _ _ _ _ (by simp)
    ⟨l1, l2, by simp, fun j => by simp; omega⟩ ?_ ?_
  · rintro w it it' ⟨o, x, y⟩ hw e ⟨m1, m2, p1, p2⟩
    dsimp only at p1 p2 m1 m2
    have lb := hb.1
    simp only [draw.tens.Sums.run_loop.body, e, bind_tc_ok]
    step with group_spec b w (by omega) as ⟨v, hv⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨both, e5⟩
    step as ⟨i5, e6⟩
    step as ⟨third, e7⟩
    step as ⟨i6, e8⟩
    step as ⟨i7, e9⟩
    step as ⟨i8, e10⟩
    step as ⟨o1, e11⟩
    step with Residue.slice_at_spec x w (by omega) as ⟨i9, e12⟩
    step as ⟨i10, e13⟩
    step as ⟨x1, e14⟩
    step with Residue.slice_at_spec y w (by omega) as ⟨i11, e15⟩
    step as ⟨i12, e16⟩
    step as ⟨y1, e17⟩
    have s0 := hb.2 w.val hw 0 (by omega)
    have s1 := hb.2 w.val hw 1 (by omega)
    have s2 := hb.2 w.val hw 2 (by omega)
    have u0 := tenOf_lt b.val w.val 0
    have u1 := tenOf_lt b.val w.val 1
    have u2 := tenOf_lt b.val w.val 2
    rw [s0, Nat.add_zero] at u0
    rw [s1] at u1
    rw [s2] at u2
    have tb : both.val = σ (3 * (a + w.val)) + 2 ^ 16 * σ (3 * (a + w.val) + 1) := by
      rw [both_val e1 e2 e3 e4 e5, hv, ← s1, ← Nat.add_zero (3 * (a + w.val)), ← s0]; simp [tenOf]
    have tt : third.val = σ (3 * (a + w.val) + 2) := by rw [e7, and_1023, e6, hv, ← s2, Nat.shiftRight_eq_div_pow]; rfl
    have t6 : i6.val = σ (3 * (a + w.val)) + 2 ^ 16 * σ (3 * (a + w.val) + 1) + 196611 := by
      rw [e8, core.num.U32.wrapping_add_val_eq, size32, tb]; exact Nat.mod_eq_of_lt (by show _ + 196611 < _; omega)
    have t7 : i7.val = σ (3 * (a + w.val) + 2) + 3 := by
      rw [e9, core.num.U32.wrapping_add_val_eq, size32, tt]; exact Nat.mod_eq_of_lt (by show _ + 3 < _; omega)
    refine ⟨_, rfl, by simp [e14, m1], by simp [e17, m2], fun u hu => ?_, fun j h1 h2 h3 => ?_⟩
    · dsimp only
      by_cases d : u = w.val
      · subst d
        obtain ⟨g1, g2⟩ := (p1 _ hu).2 le_rfl
        refine ⟨fun _ => ⟨?_, ?_⟩, fun c => by omega⟩
        · rw [show x1.val[w.val]! = i10 by rw [e14]; simp_lists, e13, cast_add32, e12, g1, tb]; push_cast; ring
        · rw [show y1.val[w.val]! = i12 by rw [e17]; simp_lists, e16, cast_add32, e15, g2, tt]
      · rw [show x1.val[u]! = x.val[u]! by rw [e14]; simp_lists, show y1.val[u]! = y.val[u]! by rw [e17]; simp_lists]
        exact ⟨fun c => (p1 u hu).1 (by omega), fun c => (p1 u hu).2 (by omega)⟩
    · show o1.val.testBit _ = true ∨ o1.val.testBit _ = true
      simp only [e11, e10, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true]
      by_cases c : j < 3 * (a + w.val)
      · exact (p2 j h1 c h3).imp .inl .inl
      · obtain rfl | rfl | rfl : j = 3 * (a + w.val) ∨ j = 3 * (a + w.val) + 1 ∨ j = 3 * (a + w.val) + 2 := by omega
        · refine .inl (.inr (.inl ?_))
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, t6]; omega
        · refine .inr (.inr (.inl ?_))
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, t6]; omega
        · refine .inl (.inr (.inr ?_))
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, t7]; omega
  · rintro it it' ⟨o, x, y⟩ e ⟨m1, m2, p1, p2⟩
    simp only [draw.tens.Sums.run_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, m1, m2, fun w hw => (p1 w hw).1 hw, p2⟩

theorem run_spec (b : Slice U8) (a : Usize) (hb : Carries b.val σ a.val n) (hl : a.val + n ≤ len) (s : draw.tens.Sums)
    (h : At σ s0 s len (3 * a.val) B) :
    draw.tens.Sums.run s a b ⦃ r s' => At σ s0 s' len (3 * (a.val + n)) B ∧ r.val ≤ 1 ∧
      (r.val = 0 → ∀ j, 3 * a.val ≤ j → j < 3 * (a.val + n) → σ j < 1021) ⦄ := by
  have lb := hb.1
  obtain ⟨k1, k2⟩ := h.1.1
  have big := s.both.property
  unfold draw.tens.Sums.run
  step as ⟨stop, e1⟩
  obtain rfl : n = stop.val := by simp only [Slice.len_val, Slice.length] at e1; omega
  step as ⟨i1, e2⟩
  step as ⟨low, back, g1, g2, g3⟩
  step as ⟨i2, e3⟩
  step as ⟨high, back1, g4, g5, g6⟩
  have g2 : low.val.length = stop.val := by have : low.val.length = _ := g2; omega
  have g5 : high.val.length = stop.val := by have : high.val.length = _ := g5; omega
  refine spec_bind (run_loop_spec b stop hb low high g2 g5) ?_
  rintro ⟨x, low1, high1⟩ ⟨m1, m2, p1, p2⟩
  dsimp only at m1 m2 p1 p2 ⊢
  step as ⟨i3, e4⟩
  step as ⟨i4, e5⟩
  step as ⟨i5, e6⟩
  step as ⟨i6, e7⟩
  have b1 : (back low1).val = s.both.val.setSlice! a.val low1.val := by rw [g3]; simp [alloc.vec.Vec.setSlice!]; rfl
  have b2 : (back1 high1).val = s.third.val.setSlice! a.val high1.val := by rw [g6]; simp [alloc.vec.Vec.setSlice!]; rfl
  have t6 : i6.val = i5.val % 2 := by rw [e7, UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
  refine ⟨⟨h.1.trans (s'' := { s with both := back low1, third := back1 high1 })
    (d' := fun j => if 3 * a.val ≤ j ∧ j < 3 * (a.val + stop.val) then σ j else 0)
    ⟨⟨by show (back low1).val.length = _; rw [b1, List.length_setSlice!, k1],
      by show (back1 high1).val.length = _; rw [b2, List.length_setSlice!, k2]⟩, fun g hg => ?_⟩ fun j _ => ?_,
    h.2.1, fun j c => by have := h.2.2 j c; omega⟩, by omega, fun z j h1 h2 => by_contra fun c => ?_⟩
  · dsimp only
    rw [b1, b2]
    by_cases d : a.val ≤ g ∧ g < a.val + stop.val
    · obtain ⟨q1, q2⟩ := p1 (g - a.val) (by omega)
      rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), List.getElem!_setSlice!_middle _ _ _ _ (by omega), q1, q2, g1, g4,
        List.getElem!_slice _ _ _ _ (by omega), List.getElem!_slice _ _ _ _ (by omega), show a.val + (g - a.val) = g by omega,
        if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      exact ⟨rfl, rfl⟩
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), mul_zero, add_zero, add_zero, add_zero]
      by_cases c : g < a.val
      · rw [List.getElem!_setSlice!_prefix _ _ _ _ c, List.getElem!_setSlice!_prefix _ _ _ _ c]; exact ⟨rfl, rfl⟩
      · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega), List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]; exact ⟨rfl, rfl⟩
  · by_cases c : j < 3 * a.val
    · simp [c, show j < 3 * (a.val + stop.val) by omega, show ¬ 3 * a.val ≤ j by omega]
    · have : ¬ B j := fun d => c (h.2.2 j d)
      simp [c, this, show 3 * a.val ≤ j by omega]
  · have : i5.val.testBit 0 = true := by
      rw [e6, UScalar.val_or, Nat.testBit_or, e4, e5, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Bool.or_eq_true]
      exact p2 j h1 h2 (by omega)
    rw [Nat.testBit_zero, decide_eq_true_eq] at this
    omega

theorem tail_spec (W : Words64) (b : Slice U8) (a : Usize) (hb : Carries b.val σ a.val n) (hn : n ≤ 32) (hl : a.val + n ≤ len)
    (hc : a.val + n < 2 ^ 58) (s : draw.tens.Sums) (h : At σ s0 s len (3 * a.val) B) :
    draw.tens.Sums.tail s a b ⦃ s' => At σ s0 s' len (3 * (a.val + n)) fun j => B j ∨ (3 * a.val ≤ j ∧ j < 3 * (a.val + n)) ⦄ := by
  have lb := hb.1
  unfold draw.tens.Sums.tail
  step with run_spec b a hb hl s h as ⟨r, s1, p1, p2, p3⟩
  step as ⟨o, e1⟩
  subst e1
  split
  · step as ⟨x, back, g1, g2, g3⟩
    step as ⟨y, e2⟩
    step as ⟨z, e3⟩
    have e : z.val = b.val ++ List.replicate (128 - 4 * n) 0#u8 := by
      rw [e3, Array.val_to_slice, g3, e2, Array.repeat_val, List.setSlice!, lb]
      simp only [List.take_zero, List.nil_append, List.length_replicate, Nat.sub_zero, Nat.zero_add, List.drop_replicate,
        show (128#usize : Usize).val = 128 from rfl, Nat.min_eq_left (show 4 * n ≤ 128 by omega), List.take_of_length_le lb.le]
    refine mend_spec W z a ⟨by rw [e]; simp; omega, hn, fun i hi k hk => ⟨fun c => ?_, fun c => ?_⟩⟩ le_rfl (by omega) (by omega) s1 p1
      fun j h1 _ d => by have := h.2.2 j d; omega
    · rw [e, tenOf_left _ _ (by omega)]; exact hb.2 i c k hk
    · rw [e, tenOf_zeros _ (by omega)]; omega
  · rename_i c
    have c : o.val = 0 := by_contra fun d => c (UScalar.eq_of_val_eq (show o.val = 1 by omega))
    exact (spec_ok _).2 (p1.congr (fun j hj => ⟨fun d => d.elim id fun d => by have := p3 c j d.1 d.2; omega, .inl⟩)
      fun j d => d.elim (p1.2.2 j) fun d => d.2)

theorem Carries.part {b : List U8} (h : Carries b σ a n) {r m : ℕ} (hm : r + m ≤ n) :
    Carries ((b.drop (4 * r)).take (4 * m)) σ (a + r) m :=
  ⟨by rw [List.length_take, List.length_drop, h.1]; omega, fun i hi k hk => by
    rw [tenOf_take _ (by omega), tenOf_drop, h.2 _ (by omega) k hk, Nat.add_assoc a]⟩

theorem runs_spec (W : Words64) (b : Slice U8) (a : Usize) (hb : Carries b.val σ a.val n) (hn : n ≤ 1024) (hl : a.val + n ≤ len)
    (hc : a.val + n < 2 ^ 58) (s : draw.tens.Sums) (h : At σ s0 s len (3 * a.val) (· < 3 * a.val)) :
    draw.tens.Sums.runs s a b ⦃ s' => At σ s0 s' len (3 * (a.val + n)) (· < 3 * (a.val + n)) ⦄ := by
  have um := umax W
  have run := run_val
  have lb := hb.1
  unfold draw.tens.Sums.runs
  step as ⟨i1, e1⟩
  step as ⟨whole, e2⟩
  have e2 : whole.val = n / 32 := by
    simp only [Slice.len_val, Slice.length] at e2; rw [e2, lb, show i1.val = 128 by omega]; omega
  have first : draw.tens.Sums.runs_loop0 ⟨0#usize, whole⟩ s a b 0#u32 ⦃ s' m => At σ s0 s' len (3 * (a.val + 32 * whole.val)) (· < 3 * a.val) ∧
      (∀ i, m.val.testBit i = true → i < whole.val) ∧
      ∀ j, 3 * a.val ≤ j → j < 3 * (a.val + 32 * whole.val) → 1021 ≤ σ j → m.val.testBit ((j / 3 - a.val) / 32) = true ⦄ := by
    unfold draw.tens.Sums.runs_loop0
    refine index_loop _ (fun r (z : draw.tens.Sums × U32) => At σ s0 z.1 len (3 * (a.val + 32 * r)) (· < 3 * a.val) ∧
      (∀ i, z.2.val.testBit i = true → i < r) ∧
      ∀ j, 3 * a.val ≤ j → j < 3 * (a.val + 32 * r) → 1021 ≤ σ j → z.2.val.testBit ((j / 3 - a.val) / 32) = true) _ _ _ _ (by simp)
      ⟨h, by simp, fun j => by simp; omega⟩ ?_ ?_
    · rintro r it it' ⟨s, m⟩ hr e ⟨p1, p2, p3⟩
      dsimp only at p1 p2 p3
      simp only [draw.tens.Sums.runs_loop0.body, e, bind_tc_ok]
      step as ⟨i, e3⟩
      step as ⟨i1, e4⟩
      step as ⟨i2, e5⟩
      have e5 : i2.val = 128 := by omega
      have : i2.val * r.val ≤ Usize.max := by rw [e5]; omega
      step as ⟨i3, e6⟩
      rw [e5] at e6
      step as ⟨x, e7, e7'⟩
      step as ⟨i4, e8⟩
      have : i4.val ≤ x.length := by simp only [Slice.length] at *; omega
      step as ⟨y, e9, e9'⟩
      have e4 : i1.val = a.val + 32 * r.val := by rw [e4, e3, run]
      have hy : Carries y.val σ i1.val 32 := by
        have := hb.part (r := 32 * r.val) (m := 32) (by omega)
        rw [e9, e7, e4, show i3.val = 4 * (32 * r.val) by omega, show i4.val = 4 * 32 by omega]
        simpa [List.slice] using this
      step with run_spec y i1 hy (by omega) s (e4 ▸ p1) as ⟨o, s1, q1, q2, q3⟩
      step as ⟨i6, e10⟩
      step as ⟨m1, e11⟩
      have t6 : ∀ i, i6.val.testBit i = true ↔ o.val = 1 ∧ i = r.val := fun i => by
        rw [e10, U32.size, U32.numBits, show UScalarTy.U32.numBits = 32 from rfl, Nat.shiftLeft_eq]
        obtain c | c : o.val = 0 ∨ o.val = 1 := by omega
        · simp [c]
        · rw [c, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (show r.val < 32 by omega)), Nat.testBit_two_pow]
          simp [eq_comm]
      refine ⟨_, rfl, by rwa [show a.val + 32 * (r.val + 1) = i1.val + 32 by omega], fun i hi => ?_, fun j h1 h2 h3 => ?_⟩
      · change m1.val.testBit i = true at hi
        rw [e11, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, t6] at hi
        exact hi.elim (fun c => by have := p2 i c; omega) fun c => by omega
      · show m1.val.testBit _ = true
        rw [e11, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, t6]
        by_cases c : j < 3 * (a.val + 32 * r.val)
        · exact .inl (p3 j h1 c h3)
        · exact .inr ⟨by_contra fun d => by have := q3 (by omega) j (by omega) (by omega); omega, by omega⟩
    · rintro it it' ⟨s, m⟩ e I
      simp only [draw.tens.Sums.runs_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I⟩
  step with first as ⟨s1, m, p1, p2, p3⟩
  step as ⟨i2, e3⟩
  step as ⟨i3, e4⟩
  step as ⟨i4, e5⟩
  have e5 : i4.val = 128 := by omega
  have : i4.val * whole.val ≤ Usize.max := by rw [e5]; omega
  step as ⟨i5, e6⟩
  rw [e5] at e6
  step as ⟨x, e7, e7'⟩
  have e4 : i3.val = a.val + 32 * whole.val := by rw [e4, e3, run]
  have hx : Carries x.val σ i3.val (n - 32 * whole.val) := by
    have := hb.part (r := 32 * whole.val) (m := n - 32 * whole.val) (by omega)
    rwa [List.take_of_length_le (by rw [List.length_drop]; omega), ← e4, show 4 * (32 * whole.val) = i5.val by omega, ← e7] at this
  step with tail_spec W x i3 hx (by omega) (by omega) (by omega) s1 (e4 ▸ p1) as ⟨s2, q⟩
  rw [show i3.val + (n - 32 * whole.val) = a.val + n by omega, e4] at q
  step as ⟨m1, e8⟩
  subst e8
  unfold draw.tens.Sums.runs_loop1
  refine loop.spec_decr_nat (fun z => z.2.val) (fun z => (∀ i, z.2.val.testBit i = true → i < whole.val) ∧
    At σ s0 z.1 len (3 * (a.val + n)) fun j => j < 3 * a.val ∨ (j < 3 * (a.val + n) ∧
      (3 * (a.val + 32 * whole.val) ≤ j ∨ z.2.val.testBit ((j / 3 - a.val) / 32) = false)))
    _ _ _ ?_ ⟨p2, q.congr (fun j hj => ⟨fun c => ?_, fun c => c.imp id fun c => ⟨c.2, .inl c.1⟩⟩) fun j c => by omega⟩
  swap
  · rcases c with c | ⟨c, d | d⟩
    · exact .inl c
    · exact .inr ⟨d, c⟩
    · by_contra g
      rw [p3 j (by omega) (by omega) hj] at d
      exact absurd d (by simp)
  rintro ⟨s, x⟩ ⟨q1, q2⟩
  dsimp only at q1 q2
  simp only [draw.tens.Sums.runs_loop1.body]
  split
  · rename_i c
    have c := (ne_zero32 x).1 c
    step with low_bit32 x c as ⟨i, z1, z2, z3⟩
    have z4 := q1 _ z2
    step as ⟨r, e9⟩
    have e9 : r.val = i.val := by rw [e9]; scalar_tac
    step as ⟨j1, e10⟩
    step as ⟨j2, e11⟩
    step as ⟨j3, e12⟩
    have e12 : j3.val = 128 := by omega
    have : j3.val * r.val ≤ Usize.max := by rw [e12]; omega
    step as ⟨j4, e13⟩
    rw [e12] at e13
    step as ⟨y, e14, e14'⟩
    have e11 : j2.val = a.val + 32 * i.val := by rw [e11, e10, run, e9]
    have hy : Holds32 y.val σ j2.val 32 := by
      refine ⟨by rw [e14, List.length_drop]; omega, le_rfl, fun g hg k hk => ⟨fun _ => ?_, fun d => by omega⟩⟩
      rw [e14, show j4.val = 4 * (32 * i.val) by omega, tenOf_drop, hb.2 _ (by omega) k hk, e11, Nat.add_assoc a.val]
    step with mend_spec W y j2 hy (by omega) (by omega) (by omega) s q2 (fun j h1 h2 d => by
      rw [show (j / 3 - a.val) / 32 = i.val by omega, z2] at d
      exact d.elim (by omega) fun d => d.2.elim (by omega) (by simp)) as ⟨s3, q3⟩
    step as ⟨j5, e15⟩
    step as ⟨x1, e16⟩
    have z5 : ∀ v, x1.val.testBit v = (x.val.testBit v && decide (v ≠ i.val)) := fun v => by rw [e16, UScalar.val_and, e15, z3]
    refine ⟨fun v hv => q1 v (by rw [z5] at hv; simp at hv; exact hv.1), q3.congr (fun j _ => ?_) fun j d => by omega, ?_⟩
    · simp only [z5, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not]
      constructor
      · rintro (d | ⟨d, d' | d' | d'⟩)
        · exact .inl (.inl d)
        · exact .inl (.inr ⟨d, .inl d'⟩)
        · exact .inl (.inr ⟨d, .inr d'⟩)
        · by_cases g : j < 3 * a.val
          · exact .inl (.inl g)
          · exact .inr (by omega)
      · rintro ((d | ⟨d, d' | d'⟩) | d)
        · exact .inl d
        · exact .inr ⟨d, .inl d'⟩
        · exact .inr ⟨d, .inr (.inl d')⟩
        · exact .inr ⟨by omega, .inr (.inr (by omega))⟩
    · have : x1.val ≤ j5.val := by rw [e16, UScalar.val_and]; exact Nat.and_le_right
      show x1.val < x.val
      omega
  · rename_i c
    have c : x.val = 0 := by_contra fun d => c ((ne_zero32 x).2 d)
    exact (spec_ok _).2 (q2.congr (fun j _ => by simp [c]; omega) fun j d => d)

end Refine.SeedEngine.Batch.Proof.Draw.Tens
