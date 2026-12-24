import Refine.LargeEngine.Proof.Numbers.Ring
/-! # Terms -/
noncomputable section
namespace Refine.LargeEngine.Proof.Numbers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Refine.SeedEngine Classical
open large_engine.base (Ring)
open large_engine.points (Terms)

theorem numbers_length (t : Terms) : t.numbers.val.length = 256 := t.numbers.property
theorem numberAt_lt (t : Terms) (j : ℕ) : numberAt t j < 256 := (t.numbers.val[j % 256]!).hBounds
theorem numberAt_eq (t : Terms) {j : ℕ} (h : j < 256) : numberAt t j = (t.numbers.val[j]!).val := by rw [numberAt, Nat.mod_eq_of_lt h]
theorem low_byte (x : Usize) : (UScalar.cast .U8 x).val = x.val % 256 := by rw [UScalar.cast_val_eq]; rfl
theorem le_low (x : Usize) : le 1 x.val = [byte (UScalar.cast .U8 x)] := by
  rw [le_succ]; simp only [le, List.range_zero, List.map_nil, List.cons.injEq, and_true]
  exact Fin.ext (low_byte x).symm
theorem numbers_ext {a b : Terms} (h : ∀ j < 256, numberAt a j = numberAt b j) : a.numbers = b.numbers := by
  refine Aeneas.Std.Array.ext _ _ (List.ext_getElem (by rw [numbers_length, numbers_length]) fun j h1 h2 => UScalar.eq_of_val_eq ?_)
  have := h j (by rwa [numbers_length] at h1)
  rwa [numberAt_eq _ (by rwa [numbers_length] at h1), numberAt_eq _ (by rwa [numbers_length] at h1), getElem!_pos a.numbers.val _ h1,
    getElem!_pos b.numbers.val _ h2] at this

theorem new_spec (n f slots : Usize) : Terms.new n f slots ⦃ r => r.n = n ∧ r.f = f ∧ r.slots = slots ∧ Whole r ⦄ := by
  unfold Terms.new
  apply spec_bind (Pₘ := fun (r : Array U8 256#usize) => ∀ j < 256, (r.val[j]!).val = j)
  · unfold Terms.new_loop
    refine loop.spec_decr_nat (fun s => 256 - s.2.val) (fun s => s.2.val ≤ 256 ∧ ∀ j < s.2.val, (s.1.val[j]!).val = j) _ _ _ ?_
      ⟨Nat.zero_le _, fun j h => absurd h (Nat.not_lt_zero _)⟩
    rintro ⟨a, j⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [Terms.new_loop.body]
    split
    · rename_i c
      have c : j.val < 256 := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨b, hb⟩
      step as ⟨k, hk⟩
      refine ⟨by omega, fun m hm => ?_, by omega⟩
      have hl : j.val < a.val.length := by have := a.property; scalar_tac
      by_cases e : m = j.val
      · subst e; simp [hb, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl, hi, low_byte, Nat.mod_eq_of_lt c]
      · have := h2 m (by omega)
        simpa [hb, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)] using this
    · rename_i c
      have c : j.val = 256 := by scalar_tac
      exact (spec_ok _).2 fun m hm => h2 m (by omega)
  · intro r hr
    exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl, fun j hj => by rw [numberAt_eq _ hj]; exact hr j hj⟩
theorem eq_spec (t t' : Terms) : points.Terms.Insts.CoreCmpPartialEqTerms.eq t t' ⦃ r => (r = true ↔ t = t') ⦄ := by
  unfold points.Terms.Insts.CoreCmpPartialEqTerms.eq
  rw [array_eq]
  cases t; cases t'
  split_ifs <;> simp_all
theorem whole_spec (t : Terms) : Terms.whole t ⦃ r => (r = true ↔ Whole t) ⦄ := by
  unfold Terms.whole
  refine spec_bind (new_spec _ _ _) fun u ⟨h1, h2, h3, h4⟩ => spec_mono (eq_spec t u) fun r hr => hr.trans ⟨fun e => e ▸ h4, fun h => ?_⟩
  have := numbers_ext (a := t) (b := u) fun j hj => (h.2 j hj).trans (h4.2 j hj).symm
  have h5 := h4.1
  have h6 := h.1
  cases t; cases u; simp_all
theorem number_spec (t : Terms) (a : Usize) : Terms.number t a ⦃ r => r.val = numberAt t a.val ⦄ := by
  unfold Terms.number
  step as ⟨i, hi⟩
  step as ⟨x, hx⟩
  rw [numberAt, ← hi, getElem!_pos t.numbers.val _ (by rw [numbers_length]; omega), ← hx]
  simp
theorem ends_spec (t : Terms) (a b : Usize) : Terms.ends t a b ⦃ r => bytes r.val = ends t a.val b.val ⦄ := by
  unfold Terms.ends
  step with number_spec as ⟨i, hi⟩
  step as ⟨x, hx⟩
  step with number_spec as ⟨j, hj⟩
  step as ⟨y, hy⟩
  rw [ends, ← hi, ← hj, le_low, le_low, hx, hy]; rfl
theorem sizes {t : Terms} (h : Valid t) : t.n.val ≤ 254 ∧ t.f.val + t.slots.val ≤ 128 ∧ t.base.val < 256 := by
  have := h.apart; have := h.slots; have := h.majority; have := h.corrupt
  simp only [deg] at *
  omega
theorem degree_spec' (t : Terms) (h : 1 ≤ t.f.val) (h1 : t.f.val ≤ 256) (h2 : t.slots.val ≤ 256) : Terms.degree t ⦃ r => r.val = deg t ⦄ := by
  unfold Terms.degree
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [deg, hj, hi]
theorem values_spec (t : Terms) (h : Valid t) (ρ : Ring) : Terms.values t ρ ⦃ r => r.val = t.slots.val * lanes ρ ⦄ := by
  unfold Terms.values
  have := sizes h
  step with lanes_spec as ⟨i, hi⟩
  have : lanes ρ ≤ 4 := by cases ρ <;> simp [lanes]
  have : t.slots.val * i.val ≤ 128 * 4 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨j, hj⟩
  rw [hj, hi]
theorem most_spec (W : Words64) (n f : Usize) (hn : n.val < 2 ^ 63) (hf : f.val < 2 ^ 63) :
    Terms.most n f ⦃ r => IsList r n.val f.val (min ((n.val + 1 - 2 * f.val) / 2) (256 - n.val)) ⦄ := by
  unfold Terms.most
  have := usize_max W
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  simp only [lift, bind_tc_ok]
  step as ⟨i3, h3⟩
  step as ⟨i5, h5⟩
  refine spec_mono (new_spec _ _ _) fun r ⟨g1, g2, g3, g4⟩ => ⟨by rw [g1], by rw [g2], ?_, g4⟩
  have e : ∀ a b : Usize, (core.num.Usize.saturating_sub a b).val = a.val - b.val := fun a b => by
    simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub]
    have := usize_mk_val (a.val - b.val) (by scalar_tac)
    simpa using this
  rw [g3, ← hi, ← h1, ← e, ← h3, h5]
  have := e 256#usize n
  scalar_tac
theorem encode_spec (t : Terms) : Terms.encode t ⦃ r => bytes r.val = termBytes t ⦄ := by
  unfold Terms.encode
  have := usize_big
  simp only [lift, bind_tc_ok]
  step with whole_spec as ⟨b, hb⟩
  split
  · rename_i c
    rw [spec_ok, termBytes, if_pos (hb.1 c), le_low, le_low, le_low]
    simp [alloc.slice.Slice.into_vec]
  · rename_i c
    apply spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [alloc.slice.Slice.into_vec]; omega))
    intro v hv
    step as ⟨m, hm⟩
    have em : m.val = min t.n.val 256 := by rw [hm]; scalar_tac
    step as ⟨s, hs, hs'⟩
    have ev : v.val = [t.n, t.f, t.slots, t.base].map (UScalar.cast .U8) := by rw [hv]; simp [alloc.slice.Slice.into_vec]
    refine spec_mono (extend_spec v s (by rw [ev]; simp at hs' ⊢; omega)) fun r hr => ?_
    unfold termBytes
    rw [if_neg (mt hb.2 c), le_low, le_low, le_low, le_low, hr, ev, hs, bytes_append, ← em]
    have : (List.range m.val).flatMap (fun j => le 1 (numberAt t j)) = bytes (t.numbers.val.take m.val) := by
      rw [List.flatMap_congr (g := fun j => [byte t.numbers.val[j]!]) fun j hj => by
        rw [numberAt_eq _ (by have := List.mem_range.1 hj; omega), le_one], ← List.map_eq_flatMap]
      have := numbers_length t
      refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
      have : j < t.numbers.val.length := by simp at h1; omega
      simp [bytes, List.getElem?_eq_getElem this]
    rw [this]
    simp [List.slice]

theorem valid_spec (W : Words64) (t : Terms) (hb : t.base.val < 2 ^ 63 ∨ t.base = t.slots) : Terms.valid t ⦃ r => (r = true ↔ Valid t) ⦄ := by
  unfold Terms.valid
  have := usize_max W
  apply spec_bind (Pₘ := fun (small : Bool) => small = true ↔ t.n.val ≤ 256 ∧ t.f.val ≤ 256 ∧ t.slots.val ≤ 256)
  · split_ifs <;> simp <;> scalar_tac
  intro small hs
  apply spec_bind (Pₘ := fun (i : Usize) => i.val = if small then t.n.val else 0)
  · split_ifs <;> simp
  intro i hi
  apply spec_bind (Pₘ := fun (r : Bool) => r = true ↔ small = true ∧ ∀ j, j + 1 < t.n.val → numberAt t j < numberAt t (j + 1))
  · unfold Terms.valid_loop
    refine span_loop stepsSize _ (fun k x => (x = true ↔ small = true ∧ ∀ j, j + 1 < k → numberAt t j < numberAt t (j + 1))) _ _ _ _
      (by simp) ?_ ?_
    · intro k it it' x h1 h2 e hx
      have h1 : 1 ≤ k.val := h1
      have : k.val < 256 := by split_ifs at hi with c <;> [have := hs.1 c; skip] <;> omega
      simp only [Terms.valid_loop.body, e, bind_tc_ok]
      step as ⟨j, hj⟩
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      refine .inl ⟨_, rfl, ?_⟩
      have ea : a.val = numberAt t j.val := by rw [numberAt_eq _ (by omega), getElem!_pos t.numbers.val _ (by rw [numbers_length]; omega), ha]
      have eb : b.val = numberAt t (j.val + 1) := by
        rw [show j.val + 1 = k.val by omega, numberAt_eq _ (by omega), getElem!_pos t.numbers.val _ (by rw [numbers_length]; omega), hb]
      rw [Bool.and_eq_true, hx, decide_eq_true_iff, UScalar.lt_equiv, ea, eb, and_assoc]
      refine and_congr_right fun _ => ⟨fun ⟨u, v⟩ m hm => ?_, fun u => ⟨fun m hm => u m (by omega), u _ (by omega)⟩⟩
      by_cases c : m = j.val
      · exact c ▸ v
      · exact u m (by omega)
    · intro it it' x e hx
      simp only [Terms.valid_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨x, rfl, hx.trans (and_congr_right fun c => forall_congr' fun j => imp_congr_left ?_)⟩
      rw [if_pos c] at hi
      have : (1#usize : Usize).val = 1 := rfl
      omega
  intro small1 h1
  apply spec_bind (Pₘ := fun (r : Bool) => r = true ↔ small1 = true ∧ 1 ≤ t.f.val ∧ 1 ≤ t.slots.val ∧ 2 ≤ t.base.val ∧ t.slots.val ≤ t.base.val)
  · split_ifs <;> simp <;> scalar_tac
  intro sz h2
  have back : Valid t → sz = true := fun h => by
    have := sizes h
    exact h2.2 ⟨h1.2 ⟨hs.2 (by omega), h.rising⟩, h.corrupt, h.slots.1, h.slots.2.2, h.slots.2.1⟩
  split
  · rename_i c
    obtain ⟨c1, c2, c3, c4, c5⟩ := h2.1 c
    obtain ⟨c6, c7⟩ := h1.1 c1
    obtain ⟨c8, c9, c10⟩ := hs.1 c6
    have : t.base.val < 2 ^ 63 := by rcases hb with h | h <;> [exact h; rw [h]]; omega
    step with degree_spec' as ⟨d, hd⟩
    have : d.val ≤ 512 := by rw [hd, deg]; omega
    step as ⟨d2, hd2⟩
    split
    · rename_i m
      have m : 2 * deg t < t.n.val := by scalar_tac
      step as ⟨k, hk⟩
      step with number_spec as ⟨x, hx⟩
      have := numberAt_lt t k.val
      step as ⟨y, hy⟩
      rw [hk] at hx
      split
      · rename_i a
        step as ⟨z, hz⟩
        rw [decide_eq_true_iff]
        exact ⟨fun h => ⟨c7, c2, ⟨c3, c5, c4⟩, m, by scalar_tac, by scalar_tac⟩, fun h => by have := h.apart; scalar_tac⟩
      · rename_i a
        exact (spec_ok _).2 ⟨by simp, fun h => by have := h.apart; scalar_tac⟩
    · exact (spec_ok _).2 ⟨by simp, fun h => by have := h.majority; scalar_tac⟩
  · rename_i c
    exact (spec_ok _).2 ⟨by simp, fun h => absurd (back h) c⟩

end Refine.LargeEngine.Proof.Numbers
