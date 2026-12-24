import Refine.SeedEngineFirm.Proof.Sweep.Read
/-! # Adding rows of residues -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open seed_engine.firm.sweep (Sums Read)
variable {J : Job}

theorem wmul32 (a b : U32) : (core.num.U32.wrapping_mul a b).val = a.val * b.val % 2 ^ 32 := by
  rw [core.num.U32.wrapping_mul_val_eq, Draw.Tens.size32]
theorem size64 : UScalar.size .U64 = 2 ^ 64 := by simp [UScalar.size, Large.size64']
theorem mul_add32 {o y a w b c : U32} {v : ℕ} (ha : a.val = (y &&& 1023#u32).val) (hb : b = core.num.U32.wrapping_mul a w) (hc : c = core.num.U32.wrapping_add o b)
    (hv : v = y.val % 2 ^ 10) : c.val = (o.val + w.val * v) % 2 ^ 32 := by
  rw [hc, wadd32, hb, wmul32, ha, Draw.Tens.and_1023, hv, Nat.add_mod_mod, mul_comm]
theorem thirds_spec (a b c x : Slice U32) (w : U32) (ha : a.val.length = x.val.length) (hb : b.val.length = x.val.length) (hc : c.val.length = x.val.length) :
    firm.sweep.add_thirds a b c x w ⦃ a' b' c' => (a'.val.length = x.val.length ∧ b'.val.length = x.val.length ∧ c'.val.length = x.val.length) ∧ ∀ j < x.val.length,
      (a'.val[j]!).val = ((a.val[j]!).val + w.val * field true (x.val[j]!).val 0) % 2 ^ 32 ∧
      (b'.val[j]!).val = ((b.val[j]!).val + w.val * field true (x.val[j]!).val 1) % 2 ^ 32 ∧
      (c'.val[j]!).val = ((c.val[j]!).val + w.val * field true (x.val[j]!).val 2) % 2 ^ 32 ⦄ := by
  unfold firm.sweep.add_thirds firm.sweep.add_thirds_loop
  refine index_loop _ (fun i (y : Slice U32 × Slice U32 × Slice U32) =>
    (y.1.val.length = x.val.length ∧ y.2.1.val.length = x.val.length ∧ y.2.2.val.length = x.val.length) ∧ ∀ j,
      (y.1.val[j]!).val = (if j < i then ((a.val[j]!).val + w.val * field true (x.val[j]!).val 0) % 2 ^ 32 else (a.val[j]!).val) ∧
      (y.2.1.val[j]!).val = (if j < i then ((b.val[j]!).val + w.val * field true (x.val[j]!).val 1) % 2 ^ 32 else (b.val[j]!).val) ∧
      (y.2.2.val[j]!).val = (if j < i then ((c.val[j]!).val + w.val * field true (x.val[j]!).val 2) % 2 ^ 32 else (c.val[j]!).val))
    _ _ _ _ (by simp) ⟨⟨ha, hb, hc⟩, by simp⟩ ?_ ?_
  · rintro i it it' ⟨a', b', c'⟩ hi nx ⟨⟨l1, l2, l3⟩, g⟩
    have hi : i.val < x.val.length := hi
    dsimp only at *
    simp only [firm.sweep.add_thirds_loop.body, nx, bind_tc_ok]
    step*
    rw [← getElem!_pos a'.val i.val (by omega)] at i1_post
    rw [← getElem!_pos b'.val i.val (by omega)] at i6_post
    rw [← getElem!_pos c'.val i.val (by omega)] at i12_post
    rw [← getElem!_pos x.val i.val hi] at i2_post i7_post i13_post
    refine ⟨_, rfl, by simp [s_post, l1], by simp [s1_post, l2], by simp [s2_post, l3], fun j => ?_⟩
    have := g j
    simp only [s_post, s1_post, s2_post, Slice.set_val_eq, get_set _ (l1 ▸ hi), get_set _ (l2 ▸ hi), get_set _ (l3 ▸ hi)]
    by_cases e : j = i.val
    · subst e
      simp only [lt_irrefl, if_false, if_true, Nat.lt_succ_self] at this ⊢
      rw [← this.1, ← this.2.1, ← this.2.2, ← i1_post, ← i6_post, ← i12_post]
      exact ⟨mul_add32 i3_post i4_post i5_post (by simp [field, i2_post]), mul_add32 i9_post i10_post i11_post
        (by simp [field, i8_post, i7_post, Nat.shiftRight_eq_div_pow]), mul_add32 i15_post i16_post i17_post (by simp [field, i14_post, i13_post, Nat.shiftRight_eq_div_pow])⟩
    · simpa only [if_neg e, show j < i.val + 1 ↔ j < i.val by omega] using this
  · rintro it it' ⟨a', b', c'⟩ nx ⟨l, g⟩
    simp only [firm.sweep.add_thirds_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, fun j hj => by simpa only [if_pos (show j < x.len.val from hj)] using g j⟩
theorem split_mut {T : Type} (s : Slice T) (n : Usize) (h : n.val ≤ s.val.length) : core.slice.Slice.split_at_mut s n ⦃ p back =>
    p.1.val = s.val.take n.val ∧ p.2.val = s.val.drop n.val ∧ ∀ a b : Slice T, a.val.length = n.val → b.val.length = s.val.length - n.val →
      (back (a, b)).val = a.val ++ b.val ⦄ :=
  spec_mono (core.slice.Slice.split_at_mut.spec s n h) fun ⟨_, _⟩ h => ⟨h.2.2.1, h.2.2.2.1, fun a b p q => (h.2.2.2.2 a b p q).1⟩
theorem short_spec (s : Slice U32) {third : ℕ} (hs : s.val.length = 3 * third) (first : Usize) (x : Slice U32) (h : first.val + x.val.length ≤ third) (w : U32)
    (hw : w.val < 2 ^ 10) : firm.sweep.add_short s first x w ⦃ r => r.val.length = s.val.length ∧ ∀ k < 3, ∀ i < third, (r.val[k * third + i]!).val =
      if first.val ≤ i ∧ i < first.val + x.val.length then ((s.val[k * third + i]!).val + w.val * field true (x.val[i - first.val]!).val k) % 2 ^ 32
      else (s.val[k * third + i]!).val ⦄ := by
  unfold firm.sweep.add_short
  step as ⟨n, hn⟩
  have hn : n.val = third := by rw [hn, Slice.len_val, Slice.length, hs]; omega
  refine spec_bind (split_mut s n (by omega)) fun ⟨⟨a, rest⟩, back⟩ ⟨ea, er, hb⟩ => ?_
  have lr : rest.val.length = 2 * third := by rw [er]; simp; omega
  refine spec_bind (split_mut rest n (by omega)) fun ⟨⟨b, c⟩, back1⟩ ⟨eb, ec, hb1⟩ => ?_
  dsimp only at ea er eb ec
  have la : a.val.length = third := by rw [ea]; simp; omega
  have lb : b.val.length = third := by rw [eb]; simp; omega
  have lc : c.val.length = third := by rw [ec]; simp; omega
  have ex : x.len.val = x.val.length := rfl
  refine part_slice a first x.len (by omega) fun s1 p1 p0 l1 g1 h1 => part_slice b first x.len (by omega) fun s3 p3 p2 l3 g3 h3 =>
    part_slice c first x.len (by omega) fun s5 p5 p4 l5 g5 h5 => ?_
  step as ⟨w', ew⟩
  have ew : w'.val = w.val := by rw [ew, Draw.Tens.and_1023, Nat.mod_eq_of_lt hw]
  refine spec_bind (thirds_spec s1 s3 s5 x w' l1 l3 l5) fun ⟨s6, s7, s8⟩ ⟨⟨l6, l7, l8⟩, g⟩ => (spec_ok _).2 ?_
  obtain ⟨m1, f1⟩ := h1 s6 l6
  obtain ⟨m3, f3⟩ := h3 s7 l7
  obtain ⟨m5, f5⟩ := h5 s8 l8
  have e1 := hb1 _ _ (m3.trans (by omega)) (m5.trans (by omega))
  rw [hb _ _ (by omega) (by rw [e1]; simp; omega), e1]
  refine ⟨by simp; omega, fun k hk i hi => ?_⟩
  have sa : a.val[i]! = s.val[0 * third + i]! := by rw [ea, get_take _ (by omega)]; simp
  have sb : b.val[i]! = s.val[1 * third + i]! := by rw [eb, get_take _ (by omega), er, get_drop, hn, one_mul]
  have sc : c.val[i]! = s.val[2 * third + i]! := by rw [ec, get_drop, er, get_drop, hn]; congr 1; omega
  rw [ew] at g
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · rw [List.getElem!_append_left _ _ _ (by omega), zero_mul, zero_add, f1, ex]
    split
    · rw [(g _ (by omega)).1, g1 _ (by omega), show first.val + (i - first.val) = i by omega, sa, zero_mul, zero_add]
    · rw [sa, zero_mul, zero_add]
  · rw [List.getElem!_append_right _ _ _ (by omega), List.getElem!_append_left _ _ _ (by omega), show 1 * third + i - _ = i by omega, f3, ex]
    split
    · rw [(g _ (by omega)).2.1, g3 _ (by omega), show first.val + (i - first.val) = i by omega, sb]
    · rw [sb]
  · rw [List.getElem!_append_right _ _ _ (by omega), List.getElem!_append_right _ _ _ (by omega), show 2 * third + i - _ - _ = i by omega, f5, ex]
    split
    · rw [(g _ (by omega)).2.2, g5 _ (by omega), show first.val + (i - first.val) = i by omega, sc]
    · rw [sc]
theorem long_spec (into : Slice U64) (x : Slice U32) (w : U32) (h : x.val.length ≤ into.val.length) : firm.sweep.add_long into x w
    ⦃ r => r.val.length = into.val.length ∧ ∀ j < x.val.length, (r.val[j]!).val = ((into.val[j]!).val + w.val * field false (x.val[j]!).val 0) % 2 ^ 64 ⦄ := by
  unfold firm.sweep.add_long firm.sweep.add_long_loop
  refine spec_mono (each_loop _ (fun j (v : U64) => v.val = ((into.val[j]!).val + w.val * field false (x.val[j]!).val 0) % 2 ^ 64) _ into h ?_ ?_)
    fun r h => ⟨h.1, h.2.1⟩
  · intro i it it' y hi nx l g
    have hi : i.val < x.val.length := hi
    simp only [firm.sweep.add_long_loop.body, nx, bind_tc_ok, lift]
    refine spec_bind (at_slice y i (by omega)) fun a ha => spec_bind (at_slice x i hi) fun b hb => ?_
    step as ⟨s, hs⟩
    refine ⟨_, by rw [hs], ?_⟩
    rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, size64, Nat.add_mod_mod, ha, g, U32.cast_U64_val_eq, U32.cast_U64_val_eq, and_23, hb,
      mul_comm]
    rfl
  · intro it it' y nx
    simp only [firm.sweep.add_long_loop.body, nx, bind_tc_ok]; rfl
theorem own_spec (plain : Slice U64) (x : U32) (i : Usize) (short : Bool) (h : each short * i.val + each short ≤ plain.val.length) :
    firm.sweep.add_own plain x i short ⦃ r => r.val.length = plain.val.length ∧
      (∀ k < each short, (r.val[each short * i.val + k]!).val = ((plain.val[each short * i.val + k]!).val + field short x.val k) % 2 ^ 64) ∧
      ∀ j, j < each short * i.val ∨ each short * i.val + each short ≤ j → r.val[j]! = plain.val[j]! ⦄ := by
  have := plain.property
  unfold firm.sweep.add_own firm.sweep.add_own_loop
  refine spec_bind (Pₘ := fun n : Usize => n.val = each short) (by cases short <;> simp [each]) fun n hn => ?_
  refine spec_mono (put_loop (·.val) (·.val) (fun _ => True) _ (fun k (v : U64) => v.val = ((plain.val[each short * i.val + k]!).val + field short x.val k) % 2 ^ 64)
    (each short * i.val) n plain (by omega) trivial ?_ ?_) fun r h => by rwa [hn] at h
  · intro k it it' y hk nx l _ g
    simp only [firm.sweep.add_own_loop.body, nx, bind_tc_ok]
    refine spec_bind (Pₘ := fun z : Usize × U32 => z.1.val = each short * i.val + k.val ∧ z.2 = if short then 1023#u32 else 8388607#u32) ?_ ?_
    · cases short <;> simp only [each, Bool.false_eq_true, if_false, if_true] at *
      · exact (spec_ok _).2 ⟨by dsimp only; omega, rfl⟩
      · step*
    rintro ⟨a, bits⟩ ⟨ea, eb⟩
    dsimp only at ea eb
    have : each short ≤ 3 := by unfold each; split <;> omega
    refine spec_bind (at_slice y a (by omega)) fun o ho => ?_
    step*
    refine ⟨_, _, rfl, by rw [s_post, Slice.set_val_eq, ea], ?_⟩
    rw [i6_post, core.num.U64.wrapping_add_val_eq, size64, ho, ea, g, i5_post, U32.cast_U64_val_eq, i4_post, eb]
    cases short <;> simp only [each, Bool.false_eq_true, if_false, if_true, field] at *
    · rw [and_23, i3_post, i2_post, show k.val = 0 by omega]; rfl
    · rw [Draw.Tens.and_1023, i3_post, i2_post, Nat.shiftRight_eq_div_pow]
  · intro it it' y nx
    simp only [firm.sweep.add_own_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
theorem owns_spec (plain : Slice U64) (x : Slice U32) (n : Usize) (short : Bool) (h : each short * n.val ≤ plain.val.length) (hx : n.val ≤ x.val.length) :
    firm.sweep.add_owns plain x n short ⦃ r => r.val.length = plain.val.length ∧ ∀ j < n.val, ∀ k < each short,
      (r.val[each short * j + k]!).val = ((plain.val[each short * j + k]!).val + field short (x.val[j]!).val k) % 2 ^ 64 ⦄ := by
  unfold firm.sweep.add_owns firm.sweep.add_owns_loop
  refine index_loop _ (fun i (r : Slice U64) => r.val.length = plain.val.length ∧ (∀ j < i, ∀ k < each short,
    (r.val[each short * j + k]!).val = ((plain.val[each short * j + k]!).val + field short (x.val[j]!).val k) % 2 ^ 64) ∧
      ∀ j, each short * i ≤ j → r.val[j]! = plain.val[j]!) _ _ _ _ (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' r hi nx ⟨l, g, f⟩
    have := Nat.mul_le_mul_left (each short) (show i.val + 1 ≤ n.val from hi)
    rw [Nat.mul_succ] at this
    simp only [firm.sweep.add_owns_loop.body, nx, bind_tc_ok]
    refine spec_bind (at_slice x i (by omega)) fun a ha => spec_bind (own_spec r a i short (by omega)) fun r' ⟨l', g', f'⟩ =>
      (spec_ok _).2 ⟨_, rfl, l'.trans l, fun j hj k hk => ?_, fun j hj => by rw [Nat.mul_succ] at hj; rw [f' j (.inr hj), f j (by omega)]⟩
    by_cases c : j = i.val
    · rw [c, g' k hk, f _ (by omega), ha]
    · have := Nat.mul_le_mul_left (each short) (show j + 1 ≤ i.val by omega)
      rw [Nat.mul_succ] at this
      rw [f' _ (.inl (by omega)), g j (by omega) k hk]
  · rintro it it' r nx ⟨l, g, _⟩
    simp only [firm.sweep.add_owns_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, g⟩

end Refine.SeedEngineFirm.Proof.Pass
