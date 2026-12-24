import NistP.Small.Aeneas.Units
/-! # Loops over ranges, arrays and slices -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp Result

abbrev Nine := Std.Array U64 9#usize
abbrev Range := core.ops.range.Range Usize
abbrev next (r : Range) := core.iter.range.IteratorRange.next core.iter.range.StepUsize r

/-- for i in lo..hi, with the invariant inv i. -/
theorem range_loop {σ β : Type} {body : Range × σ → Result (ControlFlow (Range × σ) β)} {lo hi : Usize} {s : σ} (inv : ℕ → σ → Prop) {post : β → Prop}
    (le : lo.val ≤ hi.val) (first : inv lo.val s)
    (more : ∀ (i : Usize) r s, lo.val ≤ i.val → i.val < hi.val → next ⟨i, hi⟩ = ok (some i, r) → inv i.val s →
      body (⟨i, hi⟩, s) ⦃ x => ∃ t, x = .cont (r, t) ∧ inv (i.val + 1) t ⦄)
    (last : ∀ r s, next ⟨hi, hi⟩ = ok (none, r) → inv hi.val s → body (⟨hi, hi⟩, s) ⦃ x => ∃ y, x = .done y ∧ post y ⦄) :
    loop body (⟨lo, hi⟩, s) ⦃ post ⦄ := by
  apply loop.spec_decr_nat (fun x => hi.val - x.1.start.val) (fun x => x.1.end = hi ∧ lo.val ≤ x.1.start.val ∧ x.1.start.val ≤ hi.val ∧ inv x.1.start.val x.2)
  · rintro ⟨⟨i, e⟩, t⟩ ⟨rfl, h1, h2, h3⟩
    by_cases c : i.val < e.val
    · obtain ⟨⟨o, r⟩, n, rfl, n1, n2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec ⟨i, e⟩ c)
      apply spec_mono (more i r t h1 c n h3)
      rintro _ ⟨u, rfl, hu⟩
      simp only at n1 n2 h1 h2 ⊢
      exact ⟨⟨n2, by omega, by omega, n1 ▸ hu⟩, by omega⟩
    · obtain rfl : i = e := UScalar.eq_of_val_eq (by simp only at h2; omega)
      obtain ⟨⟨o, r⟩, n, rfl, -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec ⟨i, i⟩ (le_refl _))
      apply spec_mono (last r t n h3)
      rintro _ ⟨u, rfl, hu⟩; exact hu
  · exact ⟨rfl, le_refl _, le, first⟩

theorem array_spec {T F : Type} [Inhabited T] (N : Usize) (cp : core.marker.Copy T) (df : core.default.Default T) (inst : core.ops.function.Fn F Usize T) (f : F)
    (post : ℕ → T → Prop) (hd : df.default ⦃ _ => True ⦄) (h : ∀ i : Usize, i.val < N.val → inst.call f i ⦃ r => post i.val r ⦄) :
    modulus.array N cp df inst f ⦃ a => ∀ j < N.val, post j a.val[j]! ⦄ := by
  unfold modulus.array modulus.array_loop
  apply spec_bind hd; intro t _
  apply range_loop (fun i (a : Std.Array T N) => ∀ j < i, post j a.val[j]!) (by simp) (by simp)
  · intro i r s _ hi e inv
    simp only [modulus.array_loop.body, e, bind_tc_ok]
    apply spec_bind (h i hi); intro x hx
    step as ⟨a, ha⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    by_cases c : j = i.val
    · subst c; simpa [ha, hi] using hx
    · simpa [ha, List.getElem?_set_ne (Ne.symm c)] using inv j (by omega)
  · intro r s e inv
    simpa [modulus.array_loop.body, e] using inv

@[step] theorem div_ceil_spec (a b : Usize) (h : 0 < b.val) : core.num.Usize.div_ceil a b ⦃ r => r.val = (a.val + b.val - 1) / b.val ⦄ := by
  unfold core.num.Usize.div_ceil Usize.div Usize.rem
  have e := Nat.div_add_mod a.val b.val
  have l := Nat.mod_lt a.val h
  step*
  · have r0 : 0 < a.val % b.val := by scalar_tac
    have : a.val / b.val ≤ b.val * (a.val / b.val) := Nat.le_mul_of_pos_left _ h
    rw [Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt (by have := a.hBounds; simp only [UScalar.size, show (1#usize).val = 1 from rfl]; rcases Nat.lt_or_ge 1 b.val with c | c <;> [nlinarith; omega]), d_post]
    exact (Nat.div_eq_of_lt_le (by rw [show (1#usize).val = 1 from rfl, Nat.add_mul, Nat.mul_comm _ b.val]; omega)
      (by rw [show (1#usize).val = 1 from rfl, Nat.add_mul, Nat.add_mul, Nat.mul_comm _ b.val]; omega)).symm
  · have r0 : a.val % b.val = 0 := by scalar_tac
    rw [d_post]
    exact (Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.add_mul, Nat.mul_comm _ b.val]; omega)).symm

@[step] theorem put_spec (w x : Slice U64) (a : Usize) (h : a.val + x.length ≤ w.length) :
    modulus.put w a x ⦃ r => r.val = w.val.take a.val ++ x.val ++ w.val.drop (a.val + x.length) ⦄ := by
  unfold modulus.put
  step as ⟨s, b, hs, ls, hb⟩
  have : x.len.val ≤ s.length := by scalar_tac
  step as ⟨s1, b1, hs1, ls1, hb1⟩; step as ⟨s2, e⟩; subst e
  simp only [Slice.length] at h
  have m : min s2.val.length (w.val.length - a.val) = s2.val.length := by omega
  have m2 : min (s2.val.length + (w.val.length - (a.val + s2.val.length))) (w.val.length - a.val) = w.val.length - a.val := by omega
  simp [hb, hb1, hs, List.setSlice!, m, m2, Slice.length]
  rw [show a.val + (w.val.length - a.val) = w.val.length by omega, List.drop_length, List.append_nil]
  apply List.take_of_length_le; simp; omega

@[step] theorem element_spec (L : Usize) (w : Slice U64) (a : Usize) (h : a.val + L.val ≤ w.length) : machine.element L w a ⦃ r => r.val = (w.val.drop a.val).take L.val ⦄ := by
  unfold machine.element
  step as ⟨s, hs, ls⟩
  have : L.val ≤ s.val.length := by scalar_tac
  simp only [core.slice.Slice.first_chunk, dif_pos this, bind_tc_ok, core.option.Option.unwrap, Result.ofOption, spec_ok, Array.from_val, ← hs]

theorem ext_get {T : Type} [Inhabited T] {l k : List T} (e : l.length = k.length) (h : ∀ j < l.length, l[j]! = k[j]!) : l = k :=
  List.ext_getElem e fun j a b => by simpa [a, b] using h j a

@[step] theorem number_spec (w : Slice U64) (a : Usize) (h : a.val + 9 ≤ w.length) : modulus.number w a ⦃ r => r.val = (w.val.drop a.val).take 9 ⦄ := by
  unfold modulus.number
  step as ⟨i, hi⟩; step as ⟨s, hs, hl⟩
  apply spec_mono (array_spec _ _ _ _ _ (fun j x => x = s.val[j]!) (by simp [core.default.DefaultU64]) ?_)
  · intro r hr
    rw [show (w.val.drop a.val).take 9 = s.val by simp [hs, List.slice, hi]]
    exact ext_get (by scalar_tac) fun j hj => hr j (by simpa using hj)
  · intro j hj
    simp only [modulus.number.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
    step as ⟨r, hr⟩
    rw [hr, getElem!_pos]

@[step] theorem memory_number_spec (m : machine.Memory) (a : Usize) (h : a.val + 9 ≤ 7704) : machine.Memory.number m a ⦃ r => r.val = (m.val.drop a.val).take 9 ⦄ := by
  unfold machine.Memory.number; step*

@[step] theorem set_number_spec (m : machine.Memory) (a : Usize) (x : Nine) (h : a.val + 9 ≤ 7704) :
    machine.Memory.set_number m a x ⦃ r => r.val = m.val.take a.val ++ x.val ++ m.val.drop (a.val + 9) ⦄ := by
  unfold machine.Memory.set_number
  step as ⟨s, b, hs, e⟩; subst e; step as ⟨s1, hs1⟩; step as ⟨s2, hs2⟩
  have : s1.length = 9 := by scalar_tac
  rw [Array.from_slice_val _ _ (by simp [hs2, hs, hs1]; omega), hs2, hs, this, hs1]; simp

theorem slot_words (m : machine.Memory) (i : Usize) (h : i.val < 770) : machine.Memory.slot m i ⦃ r => r.val = (m.val.drop (10 * i.val)).take 9 ⦄ := by
  unfold machine.Memory.slot machine.SLOT; step*

theorem set_slot_words (m : machine.Memory) (i : Usize) (x : Nine) (h : i.val < 770) :
    machine.Memory.set_slot m i x ⦃ r => r.val = m.val.take (10 * i.val) ++ x.val ++ m.val.drop (10 * i.val + 9) ⦄ := by
  unfold machine.Memory.set_slot machine.SLOT; step*

@[step] theorem digit_spec (m : machine.Memory) (i : Usize) (h : i.val < 4 * 7454) :
    machine.Memory.digit m i ⦃ r => r.val = (m.val[250 + i.val / 4]!).val / 2 ^ (16 * (i.val % 4)) % 2 ^ 15 ⦄ := by
  unfold machine.Memory.digit machine.DIGITS_AT machine.SLOT machine.SLOTS
  step*
  have e : i3.val = 250 + i.val / 4 := by omega
  rw [UScalar.val_and, show (32767#u64).val = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, i7_post, Nat.shiftRight_eq_div_pow, i6_post, i5_post, i4_post,
    ← e, getElem!_pos, Nat.mul_comm]

@[step] theorem prefetch_spec (w : Slice U64) (h : 0 < w.length) : system.prefetch w ⦃ _ => True ⦄ := by
  unfold system.prefetch system.prefetch_loop arch.prefetch_line
  step as ⟨n, hn⟩
  have : loop (fun r => system.prefetch_loop.body w r) ⟨0#usize, n⟩ ⦃ _ => True ⦄ := by
    apply loop.spec_decr_nat (fun r => n.val - r.start.val) (fun r => r.end = n) _ _ _ _ rfl
    rintro r rfl
    unfold system.prefetch_loop.body arch.prefetch_line
    step as ⟨o, r', h1, h2⟩
    split at h1
    · obtain ⟨rfl, h1⟩ := h1
      step*
    · simp [h1.1]
  step*

end NistP.Small.Aeneas
