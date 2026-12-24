import Sylvanite.Proof.Impl.FpLanesDefs
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {L : Usize} {p : ℕ}

private theorem lc_low (x : U64) : fp_lanes.low x ⦃ r => r.val = x.val % 2 ^ 29 ⦄ := by
  unfold fp_lanes.low
  have : lift (x &&& fp_lanes.M29) ⦃ r => r.val = x.val % 2 ^ 29 ⦄ := by
    simp only [lift, WP.spec_ok, UScalar.val_and]
    unfold fp_lanes.M29
    exact Nat.and_two_pow_sub_one_eq_mod x.val 29
  step with this as ⟨w, hw⟩
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (show w.val < 2 ^ 32 by omega), hw]

private theorem lc_row32 (a : L32 L) (i : Usize) (hi : i.val < L.val) :
    a.index_usize i ⦃ x => ∀ l, g32 x l = l32 a l i.val ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, g32, l32, getElem!_pos a.val]

private theorem lc_row64 (a : L64 L) (i : Usize) (hi : i.val < L.val) :
    a.index_usize i ⦃ x => ∀ l, g64 x l = l64 a l i.val ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, g64, l64, getElem!_pos a.val]

private theorem lc_upd32 (a : L32 L) (i : Usize) (x : Array U32 8#usize) (hi : i.val < L.val) :
    a.update i x ⦃ r => ∀ l j, l32 r l j = if j = i.val then g32 x l else l32 a l j ⦄ := by
  step as ⟨r, hr⟩
  subst hr
  simp only [l32, g32, Array.set_val_eq]
  rw [get_set' _ _ (by simpa using hi)]; split_ifs <;> rfl

private theorem lc_carry_row (t c : Array U64 8#usize) (h : ∀ l < 8, g64 t l + g64 c l < 2 ^ 64) :
    fp_lanes.carry_row t c ⦃ r c' => ∀ l < 8, g32 r l = (g64 t l + g64 c l) % 2 ^ 29 ∧
      g64 c' l = (g64 t l + g64 c l) / 2 ^ 29 ⦄ := by
  unfold fp_lanes.carry_row fp_lanes.carry_row_loop
  apply loop.spec_decr_nat (fun (s : Array U64 8#usize × Array U32 8#usize × Usize) => 8 - s.2.2.val)
    (fun s => s.2.2.val ≤ 8 ∧ (∀ l, s.2.2.val ≤ l → g64 s.1 l = g64 c l) ∧ ∀ l < s.2.2.val,
      g32 s.2.1 l = (g64 t l + g64 c l) % 2 ^ 29 ∧ g64 s.1 l = (g64 t l + g64 c l) / 2 ^ 29)
  · rintro ⟨d, r, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold fp_lanes.carry_row_loop.body
    split
    · have hi : i.val < 8 := by scalar_tac
      have := h _ hi; have := h2 _ le_rfl
      step with idx64 as ⟨x, hx⟩
      step with idx64 as ⟨y, hy⟩
      step with add64 as ⟨s, hs⟩
      step with lc_low as ⟨w, hw⟩
      step with upd32 as ⟨r', hr⟩
      step with shr_spec 29 as ⟨z, hz⟩
      step with upd64 as ⟨d', hd⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, fun l hl => ?_, fun l hl => ?_, by omega⟩
      · rw [hd, if_neg (by omega)]; exact h2 l (by omega)
      · rw [hd, hr]
        split_ifs with e
        · subst e; omega
        · exact h3 l (by omega)
    · have e : i.val = 8 := by scalar_tac
      simp only [WP.spec_ok]
      exact fun l hl => h3 l (by omega)
  · simp

theorem lanes_carry_spec (t : L64 L) (ht : ∀ l < 8, ∀ u, l64 t l u + 2 ^ 35 < 2 ^ 64)
    (h : ∀ l < 8, val29 (l64 t l) L.val < 2 ^ (29 * L.val)) :
    fp_lanes.carry t ⦃ r => ∀ l < 8, (∀ u, l32 r l u < 2 ^ 29) ∧ val29 (l32 r l) L.val = val29 (l64 t l) L.val ⦄ := by
  unfold fp_lanes.carry fp_lanes.carry_loop
  apply loop.spec_decr_nat (fun (s : L32 L × Array U64 8#usize × Usize) => L.val - s.2.2.val)
    (fun s => s.2.2.val ≤ L.val ∧ ∀ l < 8, g64 s.2.1 l ≤ 2 ^ 35 ∧ (∀ j < s.2.2.val, l32 s.1 l j < 2 ^ 29) ∧
      val29 (l32 s.1 l) s.2.2.val + g64 s.2.1 l * 2 ^ (29 * s.2.2.val) = val29 (l64 t l) s.2.2.val)
  · rintro ⟨r, c, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold fp_lanes.carry_loop.body
    split
    · have hi : i.val < L.val := by scalar_tac
      step with lc_row64 as ⟨x, hx⟩
      have hb : ∀ l < 8, g64 x l + g64 c l < 2 ^ 64 := fun l hl => by
        have := ht l hl i.val; have := (h2 l hl).1; rw [hx]; omega
      step with lc_carry_row x c hb as ⟨w, c', hw⟩
      step with lc_upd32 as ⟨r', hr⟩
      step as ⟨i', hi'⟩
      rw [hi']
      refine ⟨by omega, fun l hl => ?_, by omega⟩
      obtain ⟨a1, a2, a3⟩ := h2 l hl
      obtain ⟨b1, b2⟩ := hw l hl
      have := hb l hl
      have e0 := hx l
      refine ⟨by omega, lt_write (hr l) a2 (by omega), ?_⟩
      have e : g32 w l + g64 c' l * 2 ^ 29 = l64 t l i.val + g64 c l := by omega
      rw [val29_write (hr l), val29_succ, pow29_succ]
      zify at e a3 ⊢
      linear_combination a3 + 2 ^ (29 * i.val) * e
    · obtain e : i.val = L.val := by scalar_tac
      simp only [WP.spec_ok]
      intro l hl
      obtain ⟨-, a2, a3⟩ := h2 l hl
      rw [e] at a2 a3
      refine ⟨fun u => ?_, carry_zero a3 (h l hl)⟩
      by_cases c : u < L.val
      · exact a2 u c
      · rw [l32_of_le _ _ (by omega)]; norm_num
  · simp [g64_repeat]

private theorem lc_twice_row (a : Array U32 8#usize) (h : ∀ l < 8, g32 a l < 2 ^ 29) :
    fp_lanes.twice_row a ⦃ r => ∀ l < 8, g32 r l = 2 * g32 a l ⦄ := by
  unfold fp_lanes.twice_row fp_lanes.twice_row_loop
  apply loop.spec_decr_nat (fun (s : Array U32 8#usize × Usize) => 8 - s.2.val)
    (fun s => s.2.val ≤ 8 ∧ ∀ l < s.2.val, g32 s.1 l = 2 * g32 a l)
  · rintro ⟨r, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold fp_lanes.twice_row_loop.body
    split
    · have hi : i.val < 8 := by scalar_tac
      have := h _ hi
      step with idx32 as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step with upd32 as ⟨r', hr⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, fun l hl => ?_, by omega⟩
      rw [hr]
      split_ifs with e
      · subst e; omega
      · exact h2 l (by omega)
    · have e : i.val = 8 := by scalar_tac
      simp only [WP.spec_ok]
      exact fun l hl => h2 l (by omega)
  · simp

theorem lanes_twice_spec (a : L32 L) (ha : ∀ l < 8, ∀ u, l32 a l u < 2 ^ 29) :
    fp_lanes.twice a ⦃ r => ∀ l < 8, ∀ u, l32 r l u = 2 * l32 a l u ⦄ := by
  unfold fp_lanes.twice fp_lanes.twice_loop
  apply loop.spec_decr_nat (fun (s : L32 L × Usize) => L.val - s.2.val)
    (fun s => s.2.val ≤ L.val ∧ ∀ l < 8, ∀ u < s.2.val, l32 s.1 l u = 2 * l32 a l u)
  · rintro ⟨r, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold fp_lanes.twice_loop.body
    split
    · have hi : i.val < L.val := by scalar_tac
      step with lc_row32 as ⟨x, hx⟩
      step with lc_twice_row x (fun l hl => hx l ▸ ha l hl _) as ⟨y, hy⟩
      step with lc_upd32 as ⟨r', hr⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, fun l hl u hu => ?_, by omega⟩
      rw [hr]
      split_ifs with e
      · rw [hy l hl, hx, e]
      · exact h2 l hl u (by omega)
    · have e : i.val = L.val := by scalar_tac
      simp only [WP.spec_ok]
      intro l hl u
      by_cases c : u < L.val
      · exact h2 l hl u (by omega)
      · rw [l32_of_le _ _ (by omega), l32_of_le _ _ (by omega)]
  · simp

end Sylvanite.Impl
