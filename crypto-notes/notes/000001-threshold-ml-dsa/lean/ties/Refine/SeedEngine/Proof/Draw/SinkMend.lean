import Refine.SeedEngine.Proof.Draw.SinkAdd
/-! # Refused strings leave the sums again -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

variable {OWN : Bool} {len N n : ℕ} {σ : ℕ → ℕ} {s0 : draw.Sums OWN} {B B' : ℕ → Prop}

/-- The strings σ below N are added, and the refused ones among B are taken out again and listed. -/
def At (σ : ℕ → ℕ) (s0 s : draw.Sums OWN) (len N : ℕ) (B : ℕ → Prop) : Prop :=
  Adds s0 s len (fun j => if j < N ∧ ¬ (B j ∧ q ≤ σ j) then σ j else 0) ∧ Marks (nats s.refused.val) (fun j => B j ∧ q ≤ σ j) ∧
    ∀ j, B j → j < N
theorem At.congr {s : draw.Sums OWN} (h : At σ s0 s len N B) (e : ∀ j, q ≤ σ j → (B' j ↔ B j)) (hb : ∀ j, B' j → j < N) :
    At σ s0 s len N B' := by
  have e' : ∀ j, (B' j ∧ q ≤ σ j) ↔ (B j ∧ q ≤ σ j) := fun j => and_congr_left (e j)
  exact ⟨h.1.congr fun j _ => if_congr (by rw [e']) rfl rfl, fun j => (h.2.1 j).trans (by simp only [e']; congr), hb⟩
/-- A refused string leaves the sums and joins the list. -/
theorem At.check {s s1 : draw.Sums OWN} (h : At σ s0 s len N B) {i : ℕ} {x : ZMod (2 ^ 64)} (hi : i < N) (hB : ¬ B i) (hq : q ≤ σ i)
    (a : Adds s s1 len fun j => if j = i then x else 0) (hx : x = - σ i) {r : alloc.vec.Vec Usize} (hr : nats r.val = nats s.refused.val ++ [i])
    (e : ∀ j, B' j ↔ B j ∨ j = i) : At σ s0 { s1 with refused := r } len N B' := by
  refine ⟨h.1.trans (s'' := { s1 with refused := r }) a fun j _ => ?_, fun j => ?_, fun j c => ((e j).1 c).elim (h.2.2 j) fun d => d ▸ hi⟩
  · by_cases d : j = i
    · subst d; simp [e, hB, hq, hi, hx]
    · simp [e, d]
  · show (nats r.val).count j = _
    rw [hr, List.count_append, h.2.1 j, List.count_singleton]
    by_cases d : j = i
    · subst d; simp [e, hB, hq]
    · simp [e, d, Ne.symm d]
/-- The bytes hold n words, with the strings from number 2 a on. -/
def Carries (b : Slice U8) (σ : ℕ → ℕ) (a n : ℕ) : Prop := b.val.length = 8 * n ∧ (∀ j, σ j < 2 ^ 23) ∧ ∀ w : Usize, w.val < n →
  lanes.word b w ⦃ v => (v &&& draw.BOTH).val = σ (2 * (a + w.val)) + 2 ^ 32 * σ (2 * (a + w.val) + 1) ⦄

theorem mend_inner (W : Words64) (b : Slice U8) (a half first stop : Usize) (hb : Carries b σ a.val n) (hN : 2 * (a.val + n) ≤ N)
    (hl : N ≤ 2 * len) (hc : N < 2 ^ 60) (h2 : half.val < 2) (hs : stop.val ≤ n) (s : draw.Sums OWN) (h : At σ s0 s len N B)
    (hB : ∀ w, first.val ≤ w → w < stop.val → ¬ B (2 * (a.val + w) + half.val)) :
    draw.Sums.mend_loop1_loop0 ⟨first, stop⟩ s a b half ⦃ s' =>
      At σ s0 s' len N fun j => B j ∨ ∃ w, first.val ≤ w ∧ w < stop.val ∧ j = 2 * (a.val + w) + half.val ⦄ := by
  have um := umax W
  have hq : mldsa.ring.Q.val = q := by unfold mldsa.ring.Q; rfl
  unfold draw.Sums.mend_loop1_loop0
  refine span_loop stepsSize _ (fun k s => At σ s0 s len N fun j => B j ∨ ∃ w, first.val ≤ w ∧ w < k ∧ w < stop.val ∧
    j = 2 * (a.val + w) + half.val) _ _ _ _ (h.congr (fun j _ => ⟨fun c => c.elim id fun ⟨w, c⟩ => by omega, .inl⟩)
      fun j c => c.elim (h.2.2 j) fun ⟨w, c⟩ => by omega) ?_ ?_
  · intro w it it' s h1 h3 e I
    have lt : ∀ j, (B j ∨ ∃ v, first.val ≤ v ∧ v < w.val + 1 ∧ v < stop.val ∧ j = 2 * (a.val + v) + half.val) → j < N :=
      fun j c => c.elim (h.2.2 j) fun ⟨w, c⟩ => by omega
    have nw : ∀ j, (B j ∨ ∃ v, first.val ≤ v ∧ v < w.val + 1 ∧ v < stop.val ∧ j = 2 * (a.val + v) + half.val) ↔
        (B j ∨ ∃ v, first.val ≤ v ∧ v < w.val ∧ v < stop.val ∧ j = 2 * (a.val + v) + half.val) ∨ j = 2 * (a.val + w.val) + half.val := fun j =>
      ⟨fun c => c.elim (fun c => .inl (.inl c)) fun ⟨v, c⟩ => if d : v = w.val then .inr (d ▸ c.2.2.2) else .inl (.inr ⟨v, by omega⟩),
        fun c => c.elim (fun c => c.elim .inl fun ⟨v, c⟩ => .inr ⟨v, by omega⟩) fun c => .inr ⟨w.val, by omega⟩⟩
    have fresh : ¬ (B (2 * (a.val + w.val) + half.val) ∨ ∃ v, first.val ≤ v ∧ v < w.val ∧ v < stop.val ∧
        2 * (a.val + w.val) + half.val = 2 * (a.val + v) + half.val) := fun c => c.elim (hB _ h1 h3) fun ⟨v, c⟩ => by omega
    simp only [draw.Sums.mend_loop1_loop0.body, e, bind_tc_ok]
    step with hb.2.2 w (by omega) as ⟨v, hv⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨x, e4⟩
    have hx : x.val = σ (2 * (a.val + w.val) + half.val) := by
      have l1 := hb.2.1 (2 * (a.val + w.val))
      have l2 := hb.2.1 (2 * (a.val + w.val) + 1)
      rw [e4, UScalar.cast_val_eq, e3, e1, hv, e2, Nat.shiftRight_eq_div_pow, show UScalarTy.U32.numBits = 32 from rfl]
      obtain c | c : half.val = 0 ∨ half.val = 1 := by omega
      · simp only [c, Nat.add_zero, Nat.mul_zero, pow_zero]; omega
      · rw [c]; omega
    step as ⟨o, e5⟩
    split
    · rename_i c
      have c : q ≤ σ (2 * (a.val + w.val) + half.val) := by rw [← hx, ← hq]; simpa [e5] using c
      step as ⟨i4, e6⟩
      step as ⟨i5, e7⟩
      step as ⟨i6, e8⟩
      step as ⟨i7, e9⟩
      step as ⟨i8, e10⟩
      have e9 : i7.val = σ (2 * (a.val + w.val) + half.val) := by rw [e9, ← hx]; scalar_tac
      have e8 : i6.val = 2 * (a.val + w.val) + half.val := by omega
      step with sums_add_spec W s I.1.1 i6 (by omega) i8 as ⟨s1, a1, a2⟩
      step as ⟨i9, e11⟩
      step as ⟨i10, e12⟩
      step as ⟨i11, e13⟩
      have ll := I.2.1.length (N := N) fun j c => I.2.2 j c.1
      rw [nats_length, ← a2] at ll
      step as ⟨r, e14⟩
      refine .inl ⟨_, rfl, I.check (by omega) fresh c (e8 ▸ a1) (cast_neg (by have := hb.2.1 (2 * (a.val + w.val) + half.val); omega) (e9 ▸ e10))
        ?_ nw⟩
      rw [e14, a2, nats_append, show nats [i11] = [2 * (a.val + w.val) + half.val] by simp [nats]; omega]
    · rename_i c
      have c : ¬ q ≤ σ (2 * (a.val + w.val) + half.val) := by rw [← hx, ← hq]; simpa [e5] using c
      exact (spec_ok _).2 (.inl ⟨_, rfl, I.congr (fun j hj => (nw j).trans ⟨fun d => d.elim id fun d => absurd (d ▸ hj) c, .inl⟩) lt⟩)
  · intro it it' s e I
    simp only [draw.Sums.mend_loop1_loop0.body, e, bind_tc_ok]
    have : ∀ j, (B j ∨ ∃ w, first.val ≤ w ∧ w < stop.val ∧ j = 2 * (a.val + w) + half.val) ↔ (B j ∨ ∃ w, first.val ≤ w ∧
      w < max first.val stop.val ∧ w < stop.val ∧ j = 2 * (a.val + w) + half.val) := fun j =>
      or_congr_right (exists_congr fun w => by omega)
    exact (spec_ok _).2 ⟨_, rfl, I.congr (fun j _ => this j) fun j c => I.2.2 j ((this j).1 c)⟩

/-- The place of the mark of string j. -/
def markOf (a j : ℕ) : ℕ := 32 * (j % 2) + 23 - (j / 2 - a) / 8

theorem markOf_eq (a w h : ℕ) (hh : h < 2) : markOf a (2 * (a + w) + h) = 32 * h + 23 - w / 8 := by
  rw [markOf, show (2 * (a + w) + h) % 2 = h by omega, show (2 * (a + w) + h) / 2 - a = w by omega]
theorem mark_iff {w h i : ℕ} (hh : h < 2) (hw : w < 128) (hi : i < 64) (h23 : i % 32 ≤ 23) :
    32 * h + 23 - w / 8 = i ↔ h = i / 32 ∧ 8 * (23 - i % 32) ≤ w ∧ w < 8 * (23 - i % 32) + 8 := by
  obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
  all_goals rcases Nat.lt_or_ge i 32 with c | c
  · rw [Nat.mod_eq_of_lt c] at *; omega
  · omega
  · rw [Nat.mod_eq_of_lt c] at *; omega
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le c
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (show i < 32 by omega)] at *; omega

theorem mend_marks (b : Slice U8) {a : ℕ} (stop : Usize) (hb : Carries b σ a stop.val) (hn : stop.val ≤ 128) :
    draw.Sums.mend_loop0 ⟨0#usize, stop⟩ b 0#u64 ⦃ x => (∀ i, x.val.testBit i = true → i % 32 ≤ 23) ∧
      ∀ j, 2 * a ≤ j → j < 2 * (a + stop.val) → q ≤ σ j → x.val.testBit (markOf a j) = true ⦄ := by
  unfold draw.Sums.mend_loop0
  refine index_loop _ (fun k (x : U64) => (∀ i, x.val.testBit i = true → i % 32 ≤ 23) ∧
      ∀ j, 2 * a ≤ j → j < 2 * (a + k) → q ≤ σ j → x.val.testBit (markOf a j) = true) _ _ _ _ (by simp) ⟨by simp, fun j => by simp; omega⟩ ?_ ?_
  · rintro w it it' x hw e ⟨p1, p2⟩
    simp only [draw.Sums.mend_loop0.body, e, bind_tc_ok]
    step with hb.2.2 w hw as ⟨v, hv⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨y, e7⟩
    obtain ⟨g1, g2⟩ := gap_bits (e1.trans hv) (hb.2.1 _) (hb.2.1 _) e2
    have bit : ∀ i, y.val.testBit i = true ↔ x.val.testBit i = true ∨
        (i2.val.testBit (i5.val + i) = true ∧ (i5.val + i = 23 ∨ i5.val + i = 55)) := fun i => by
      rw [e7, UScalar.val_or, Nat.testBit_or, e6, Nat.testBit_shiftRight, e3, UScalar.val_and, Nat.testBit_and, Bool.or_eq_true,
        Bool.and_eq_true, over_bit]
    refine ⟨_, rfl, fun i hi => ((bit i).1 hi).elim (p1 i) fun c => by omega, fun j h1 h2 h3 => (bit _).2 ?_⟩
    by_cases c : j < 2 * (a + w.val)
    · exact .inl (p2 j h1 c h3)
    · obtain rfl | rfl : j = 2 * (a + w.val) ∨ j = 2 * (a + w.val) + 1 := by omega
      · have : i5.val + markOf a (2 * (a + w.val)) = 23 := by unfold markOf; omega
        exact .inr ⟨this ▸ g1 h3, .inl this⟩
      · have : i5.val + markOf a (2 * (a + w.val) + 1) = 55 := by unfold markOf; omega
        exact .inr ⟨this ▸ g2 h3, .inr this⟩
  · intro it it' x e I
    simp only [draw.Sums.mend_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem mend_spec (W : Words64) (b : Slice U8) (a : Usize) (hb : Carries b σ a.val n) (hn : n ≤ 128) (hl : a.val + n ≤ len)
    (hc : a.val + n < 2 ^ 58) (s : draw.Sums OWN) (h : At σ s0 s len (2 * (a.val + n)) (· < 2 * a.val)) :
    draw.Sums.mend s a b ⦃ s' => At σ s0 s' len (2 * (a.val + n)) (· < 2 * (a.val + n)) ⦄ := by
  have um := umax W
  have lb := hb.1
  unfold draw.Sums.mend
  step as ⟨stop, e1⟩
  obtain rfl : n = stop.val := by simp only [Slice.len_val, Slice.length] at e1; omega
  step with mend_marks b stop hb hn as ⟨x, p1, p2⟩
  step as ⟨y, e2⟩
  subst e2
  unfold draw.Sums.mend_loop1
  refine loop.spec_decr_nat (fun z => z.2.val) (fun z => (∀ i, z.2.val.testBit i = true → i % 32 ≤ 23) ∧
    At σ s0 z.1 len (2 * (a.val + stop.val)) fun j => j < 2 * a.val ∨ (j < 2 * (a.val + stop.val) ∧ z.2.val.testBit (markOf a.val j) = false))
    _ _ _ ?_ ⟨p1, h.congr (fun j hj => ⟨fun c => c.elim id fun c => by_contra fun d => by
      rw [p2 j (by omega) c.1 hj] at c; exact absurd c.2 (by simp), .inl⟩) fun j c => by omega⟩
  rintro ⟨s, x⟩ ⟨q1, q2⟩
  dsimp only at q1 q2
  simp only [draw.Sums.mend_loop1.body]
  split
  · rename_i c
    have c : x.val ≠ 0 := (nums.2.2.2.2.2.1 x 0#u64).1 c
    obtain ⟨z1, z2, z3⟩ := lowest_bit c x.hBounds
    step as ⟨i, e3⟩
    rw [← e3] at z1 z2 z3
    have z4 := q1 _ z2
    step as ⟨bit, e4⟩
    have e4 : bit.val = i.val := by rw [e4]; scalar_tac
    step as ⟨i1, e5⟩
    step as ⟨i2, e6⟩
    step as ⟨first, e7⟩
    step as ⟨half, e8⟩
    step as ⟨i3, e9⟩
    step as ⟨i5, e10⟩
    have e10 : i5.val = stop.val := by simp only [Slice.len_val, Slice.length] at e10; omega
    have k : (if i3 < i5 then first + 8#usize else let i6 := Slice.len b; i6 / 8#usize) ⦃ (r : Usize) => r.val = min (first.val + 8) stop.val ⦄ := by
      split
      · rename_i d
        have d : i3.val < i5.val := d
        step as ⟨r, hr⟩
        omega
      · rename_i d
        have d : ¬ i3.val < i5.val := d
        step as ⟨r, hr⟩
        simp only [Slice.len_val, Slice.length] at hr; omega
    step with k as ⟨fin, e11⟩
    have hh : half.val = i.val / 32 := by rw [e8, e4]
    have hf : first.val = 8 * (23 - i.val % 32) := by rw [e7, e6, e5, e4]
    have mk : ∀ w h, h < 2 → w < stop.val → (markOf a.val (2 * (a.val + w) + h) = i.val ↔ h = half.val ∧ first.val ≤ w ∧ w < fin.val) :=
      fun w h h2 hw => by rw [markOf_eq _ _ _ h2, mark_iff h2 (by omega) z1 z4, ← hh, ← hf]; omega
    step with mend_inner W b a half first fin hb le_rfl (by omega) (by omega) (by omega) (by omega) s q2 (fun w h1 h2 d => by
      rw [(mk w _ (by omega) (by omega)).2 ⟨rfl, h1, h2⟩, z2] at d
      exact d.elim (by omega) fun d => absurd d.2 (by simp)) as ⟨s1, q3⟩
    step as ⟨i6, e12⟩
    step as ⟨x1, e13⟩
    have z5 : ∀ k, x1.val.testBit k = (x.val.testBit k && decide (k ≠ i.val)) := fun k => by rw [e13, UScalar.val_and, e12, z3]
    refine ⟨fun k hk => q1 k (by rw [z5] at hk; simp at hk; exact hk.1), q3.congr (fun j _ => ?_) fun j d => by omega, ?_⟩
    · simp only [z5, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not]
      constructor
      · rintro (d | ⟨d, d' | d'⟩)
        · exact .inl (.inl d)
        · exact .inl (.inr ⟨d, d'⟩)
        · by_cases d'' : j < 2 * a.val
          · exact .inl (.inl d'')
          · rw [show j = 2 * (a.val + (j / 2 - a.val)) + j % 2 by omega, mk _ _ (by omega) (by omega)] at d'
            exact .inr ⟨j / 2 - a.val, by omega⟩
      · rintro ((d | d) | ⟨w, d⟩)
        · exact .inl d
        · exact .inr ⟨d.1, .inl d.2⟩
        · exact .inr ⟨by omega, .inr (d.2.2 ▸ (mk w _ (by omega) (by omega)).2 ⟨rfl, d.1, d.2.1⟩)⟩
    · have : x1.val ≤ i6.val := by rw [e13, UScalar.val_and]; exact Nat.and_le_right
      show x1.val < x.val
      omega
  · rename_i c
    have c : x.val = 0 := by_contra fun d => c ((nums.2.2.2.2.2.1 x 0#u64).2 d)
    exact (spec_ok _).2 (q2.congr (fun j _ => by simp [c]; omega) fun j d => d)

end Refine.SeedEngine.Batch.Proof.Draw
