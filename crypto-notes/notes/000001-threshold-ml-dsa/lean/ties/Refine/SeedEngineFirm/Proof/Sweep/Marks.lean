import Refine.SeedEngineFirm.Proof.Sweep.Kit
import Refine.SeedEngine.Proof.Draw.TensSinkBits
/-! # Marks of refused strings -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)


/-- The strings of a word, string k of the word x, and the bound on good strings. -/
def each (short : Bool) : ℕ := if short then 3 else 1
def field (short : Bool) (x k : ℕ) : ℕ := if short then x / 2 ^ (10 * k) % 2 ^ 10 else x % 2 ^ 23
def bound (short : Bool) : ℕ := if short then 1021 else q
theorem run_val : firm.sweep.RUN.val = 32 := by unfold firm.sweep.RUN; rfl
theorem side_val : firm.sweep.SIDE.val = 16 := by unfold firm.sweep.SIDE; rfl
theorem and_23 (x : U32) : (x &&& 8388607#u32).val = x.val % 2 ^ 23 := Scalar.and_low (k := 23) rfl
theorem wadd32 (a b : U32) : (core.num.U32.wrapping_add a b).val = (a.val + b.val) % 2 ^ 32 := by
  rw [core.num.U32.wrapping_add_val_eq, Draw.Tens.size32]
theorem flag_ten {y a b c d : U32} (ha : a.val = (y &&& 1023#u32).val) (hb : b = core.num.U32.wrapping_add a 3#u32) (hc : c.val = b.val <<< 21 % U32.size)
    (hd : d.val = c.val >>> 31) : d.val = (decide (1021 ≤ y.val % 2 ^ 10)).toNat := by
  rw [hd, hc, hb, wadd32, ha, Draw.Tens.and_1023, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, U32.size, U32.numBits, UScalarTy.numBits]
  by_cases h : 1021 ≤ y.val % 2 ^ 10 <;> simp only [h, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;> simp <;> omega
theorem put_mark {old f g r : U32} {p : Bool} {i : ℕ} (hi : i < 32) (hf : f.val = p.toNat) (hg : g.val = f.val <<< i % U32.size) (hr : r.val = (old ||| g).val) (j : ℕ) :
    r.val.testBit j = (old.val.testBit j || decide (j = i) && p) := by
  rw [hr, UScalar.val_or, Nat.testBit_or, hg, hf, U32.size, U32.numBits, UScalarTy.numBits, Nat.testBit_mod_two_pow]
  cases p
  · simp
  · rw [Bool.toNat_true, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : j = i <;> simp only [h, decide_true, decide_false, Bool.and_true, hi, Bool.or_false]
    rw [decide_eq_false (Ne.symm h), Bool.and_false, Bool.or_false]
theorem mark_next {old : Bool} (p : ℕ → Prop) [DecidablePred p] {i j : ℕ} {c : Prop} [Decidable c] (h : old = decide (j < i ∧ p j)) (e : c ↔ p i) :
    (old || decide (j = i) && decide c) = decide (j < i + 1 ∧ p j) := by
  rw [h, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, e]
  exact ⟨fun h => h.elim (fun h => ⟨by omega, h.2⟩) fun h => ⟨by omega, h.1 ▸ h.2⟩,
    fun h => if c : j = i then .inr ⟨c, c ▸ h.2⟩ else .inl ⟨by omega, h.2⟩⟩
theorem marks_loop (x : Array U32 32#usize) (short : Bool) : firm.sweep.marks_loop ⟨0#usize, firm.sweep.RUN⟩ x short (Array.repeat 3#usize 0#u32)
    ⦃ out => ∀ k < 3, ∀ j, (out.val[k]!).val.testBit j = decide (j < 32 ∧ k < each short ∧ bound short ≤ field short (x.val[j]!).val k) ⦄ := by
  have r := run_val
  unfold firm.sweep.marks_loop
  refine index_loop _ (fun n (s : Bool × Array U32 3#usize) => s.1 = short ∧ ∀ k < 3, ∀ j, (s.2.val[k]!).val.testBit j =
    decide (j < n ∧ k < each short ∧ bound short ≤ field short (x.val[j]!).val k)) _ _ _ _ (by simp)
    ⟨rfl, fun k hk j => by rw [Gr.repeat_at _ _ hk]; simp⟩ ?_ ?_
  · rintro i it it' ⟨_, out⟩ hi nx ⟨rfl, h⟩
    dsimp only at h
    have g := getElem!_pos x.val i.val (by simp; omega)
    have g0 := getElem!_pos out.val 0 (by simp)
    simp only [firm.sweep.marks_loop.body, nx, bind_tc_ok]
    split <;> rename_i c
    · subst c
      step*
      refine ⟨_, rfl, rfl, fun k hk j => ?_⟩
      have m0 := put_mark (by omega) (flag_ten i2_post i3_post i4_post i5_post) i6_post i8_post j
      have m1 := put_mark (by omega) (flag_ten i11_post i12_post i13_post i14_post) i15_post i17_post j
      have m2 := put_mark (by omega) (flag_ten i20_post i21_post i22_post i23_post) i24_post i26_post j
      rw [← getElem!_pos out1.val 1 (by simp), out1_post, set_get _ _ _ _ (by simp), if_neg (by simp)] at i16_post
      rw [← getElem!_pos out2.val 2 (by simp), out2_post, set_get _ _ _ _ (by simp), if_neg (by simp), out1_post, set_get _ _ _ _ (by simp),
        if_neg (by simp)] at i25_post
      rw [← g] at i1_post i9_post i18_post
      dsimp only
      rw [a_post, set_get _ _ _ _ (by simp), out2_post, set_get _ _ _ _ (by simp), out1_post, set_get _ _ _ _ (by simp)]
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      · exact m0.trans (mark_next (fun j => 0 < each true ∧ bound true ≤ field true (x.val[j]!).val 0) (by rw [i7_post, ← g0]; exact h 0 hk j) (by simp [each, bound, field, i1_post]))
      · exact m1.trans (mark_next (fun j => 1 < each true ∧ bound true ≤ field true (x.val[j]!).val 1) (i16_post ▸ h 1 hk j) (by simp [each, bound, field, i10_post, i9_post, Nat.shiftRight_eq_div_pow]))
      · exact m2.trans (mark_next (fun j => 2 < each true ∧ bound true ≤ field true (x.val[j]!).val 2) (i25_post ▸ h 2 hk j) (by simp [each, bound, field, i19_post, i18_post, Nat.shiftRight_eq_div_pow]))
    · obtain rfl : _ = false := by simpa using c
      step*
      refine ⟨_, rfl, rfl, fun k hk j => ?_⟩
      have f : i4.val = (decide (q ≤ i1.val % 2 ^ 23)).toNat := by
        rw [i4_post, i3_post, wadd32, i2_post, and_23, Nat.shiftRight_eq_div_pow]
        by_cases h : q ≤ i1.val % 2 ^ 23 <;> simp only [h, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;> simp [q] at h ⊢ <;> omega
      dsimp only
      rw [a_post, set_get _ _ _ _ (by simp)]
      by_cases c : k = 0
      · subst c
        exact (put_mark (by omega) f i5_post i7_post j).trans (mark_next (fun j => 0 < each false ∧ bound false ≤ field false (x.val[j]!).val 0)
          (by rw [i6_post, ← g0]; exact h 0 hk j) (by simp [each, bound, field, i1_post, g]))
      · rw [if_neg (by simpa using c), h k hk j]; simp [each, c]
  · rintro it it' ⟨_, out⟩ nx ⟨_, h⟩
    simp only [firm.sweep.marks_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [r] at h⟩
/-- Bit 32 k + j of the marks is set if string k of word j is refused. -/
def AreMarks (short : Bool) (x : List U32) (m : ℕ) : Prop :=
  ∀ v, m.testBit v = decide (v / 32 < each short ∧ bound short ≤ field short (x[v % 32]!).val (v / 32))
theorem shifted {a : U32} {b c : U128} {n : ℕ} (hb : b = UScalar.cast .U128 a) (hc : c.val = b.val <<< n % U128.size) (hn : n ≤ 64) (v : ℕ) :
    c.val.testBit v = (decide (n ≤ v) && a.val.testBit (v - n)) := by
  have : b.val = a.val := by rw [hb]; scalar_tac
  rw [hc, this, Large.size128', Nat.mod_eq_of_lt, Nat.testBit_shiftLeft]
  rw [Nat.shiftLeft_eq]
  calc _ < 2 ^ 32 * 2 ^ n := Nat.mul_lt_mul_of_pos_right a.hBounds (Nat.two_pow_pos _)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
theorem marks_spec (x : Array U32 32#usize) (short : Bool) : firm.sweep.marks x short ⦃ m => AreMarks short x.val m.val ⦄ := by
  have r := run_val
  have hb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  unfold firm.sweep.marks
  refine spec_bind (marks_loop x short) fun out h => spec_bind (Residue.at_spec out _ (by simp)) fun a ha => ?_
  step as ⟨i1, e1⟩
  refine spec_bind (Residue.at_spec out _ (by simp)) fun b hb => ?_
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  refine spec_bind (Residue.at_spec out _ (by simp)) fun c hc => ?_
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  step as ⟨m, em⟩
  intro v
  have e1 : i1.val = a.val := by rw [e1]; scalar_tac
  have e : each short ≤ 3 := by unfold each; split <;> omega
  rw [em, e10, UScalar.val_or, Nat.testBit_or, e5, UScalar.val_or, Nat.testBit_or, e1, shifted e3 e4 (by omega), shifted e7 e9 (by omega), ha, hb, hc,
    h _ (by simp), h _ (by simp), h _ (by simp), e8, r, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
  · rintro ((h | h) | h)
    · rw [show v / 32 = 0 by omega, show v % 32 = v by omega]; exact h.2
    · rw [show v / 32 = 1 by omega, show v % 32 = v - 32 by omega]; exact h.2.2
    · rw [show v / 32 = 2 by omega, show v % 32 = v - 2 * 32 by omega]; exact h.2.2
  · obtain c | c | c : v / 32 = 0 ∨ v / 32 = 1 ∨ v / 32 = 2 := by omega
    · rw [c] at h1 h2; exact .inl (.inl ⟨by omega, h1, by rwa [show v % 32 = v by omega] at h2⟩)
    · rw [c] at h1 h2; exact .inl (.inr ⟨by omega, by omega, h1, by rwa [show v % 32 = v - 32 by omega] at h2⟩)
    · rw [c] at h1 h2; exact .inr ⟨by omega, by omega, h1, by rwa [show v % 32 = v - 2 * 32 by omega] at h2⟩

/-- One of the two bits of the shared test is set. -/
def Over (v : ℕ) : Prop := v.testBit 10 = true ∨ v.testBit 30 = true
theorem Over.or {a b c : U32} (e : c.val = (a ||| b).val) (h : Over a.val ∨ Over b.val) : Over c.val := by
  simp only [Over, e, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true] at *; tauto
theorem over_short (x : Array U32 32#usize) (n : Usize) (hn : n.val ≤ 32) : firm.sweep.refusals_loop0 ⟨0#usize, n⟩ x 0#u32
    ⦃ o => ∀ j < n.val, ∀ k < 3, 1021 ≤ field true (x.val[j]!).val k → Over o.val ⦄ := by
  unfold firm.sweep.refusals_loop0
  refine index_loop _ (fun n (o : U32) => ∀ j < n, ∀ k < 3, 1021 ≤ field true (x.val[j]!).val k → Over o.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi nx h
    have g := getElem!_pos x.val i.val (by simp; omega)
    simp only [firm.sweep.refusals_loop0.body, nx, bind_tc_ok]
    step*
    refine ⟨_, rfl, fun j hj k hk c => Over.or over1_post ?_⟩
    by_cases d : j = i.val
    · refine .inr (Over.or i7_post ?_)
      have a1 : i2.val % 2 ^ 20 = i1.val % 2 ^ 10 := by
        rw [i2_post, UScalar.val_and, Nat.and_mod_two_pow, show (1072694271#u32).val % 2 ^ 20 = 2 ^ 10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
      have a2 : i2.val / 2 ^ 20 = i1.val / 2 ^ 20 % 2 ^ 10 := by
        rw [i2_post, UScalar.val_and, Nat.and_div_two_pow, show (1072694271#u32).val / 2 ^ 20 = 2 ^ 10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      have a3 : i5.val = i1.val / 2 ^ 10 % 2 ^ 10 := by rw [i5_post, Draw.Tens.and_1023, i4_post, i3_post, i1_post, Nat.shiftRight_eq_div_pow]
      rw [d, g, ← i1_post] at c
      simp only [Over, both_post, i6_post, wadd32, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, field, if_true] at c ⊢
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      all_goals simp at c ⊢; omega
    · exact .inl (h j (by omega) k hk c)
  · rintro it it' o nx h
    simp only [firm.sweep.refusals_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem over_long (x : Array U32 32#usize) (n : Usize) (hn : n.val ≤ 32) (o : U32) : firm.sweep.refusals_loop1 ⟨0#usize, n⟩ x o
    ⦃ r => (Over o.val → Over r.val) ∧ ∀ j < n.val, q ≤ (x.val[j]!).val % 2 ^ 23 → Over r.val ⦄ := by
  unfold firm.sweep.refusals_loop1
  refine index_loop _ (fun n (r : U32) => (Over o.val → Over r.val) ∧ ∀ j < n, q ≤ (x.val[j]!).val % 2 ^ 23 → Over r.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi nx h
    have g := getElem!_pos x.val i.val (by simp; omega)
    simp only [firm.sweep.refusals_loop1.body, nx, bind_tc_ok]
    step*
    refine ⟨_, rfl, fun c => Over.or over1_post (.inl (h.1 c)), fun j hj c => Over.or over1_post ?_⟩
    by_cases d : j = i.val
    · rw [d, g, ← i1_post] at c
      refine .inr (.inl ?_)
      rw [i4_post, i3_post, wadd32, i2_post, and_23, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
      simp [q] at c ⊢; omega
    · exact .inl (h.2 j (by omega) c)
  · rintro it it' o nx h
    simp only [firm.sweep.refusals_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem refusals_spec (x : Array U32 32#usize) (short : Bool) : firm.sweep.refusals x short ⦃ m => AreMarks short x.val m.val ⦄ := by
  have r := run_val
  unfold firm.sweep.refusals
  refine spec_bind (Pₘ := fun n : Usize => n.val = if short then 32 else 0) (by cases short <;> simp [r]) fun n hn =>
    spec_bind (over_short x n (by split at hn <;> omega)) fun o ho =>
    spec_bind (Pₘ := fun n : Usize => n.val = if short then 0 else 32) (by cases short <;> simp [r]) fun n' hn' =>
    spec_bind (over_long x n' (by split at hn' <;> omega) o) fun o' ho' => ?_
  step as ⟨i2, e2⟩
  step as ⟨b, eb⟩
  split <;> rename_i c
  · exact marks_spec x short
  · refine (spec_ok _).2 fun v => (Nat.zero_testBit v).trans (decide_eq_false fun ⟨h1, h2⟩ => c ?_).symm
    have : Over o'.val := by
      cases short
      · exact ho'.2 _ (by simp at hn'; omega) h2
      · exact ho'.1 (ho _ (by simp at hn; omega) _ h1 h2)
    rw [eb, bne_iff_ne]
    intro z
    have := congrArg (fun u : U32 => (u.val.testBit 10, u.val.testBit 30)) z
    simp only [e2, UScalar.val_and, Nat.testBit_and, Prod.mk.injEq] at this
    rcases ‹Over _› with h | h <;> rw [h] at this
    exacts [absurd this.1 (by decide), absurd this.2 (by decide)]

end Refine.SeedEngineFirm.Proof.Pass
