import Refine.GlazeLasting.Proof.Arith.Grid
/-! # Four residues into lanes, and sums and differences of lanes -/
noncomputable section
namespace Refine.GlazeLasting.Arith.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open MoulinUnaided.Ring (big three lt64)

theorem four_zero : IsFour 1 zq.four.Four.ZERO 0 := by
  have z (i l) (hi : i < 5) (hl : l < 4) : cell zq.four.Four.ZERO i l = 0 := by unfold zq.four.Four.ZERO; exact cell_repeat _ rfl (by simpa using hi) hl
  exact isFour_iff.2 fun l hl => ⟨fun i hi => by rw [z i l hi hl]; omega, by simp [z, hl]⟩
theorem sums_zero : IsSums 0 zq.four.Sums.ZERO 0 := by
  have z (i l) (hi : i < 9) (hl : l < 4) : cell zq.four.Sums.ZERO i l = 0 := by unfold zq.four.Sums.ZERO; exact cell_repeat _ rfl (by simpa using hi) hl
  refine isSums_iff.2 fun l hl => ⟨fun i hi => by rw [z i l hi hl], ?_⟩
  rw [sum_eq_zero fun i hi => by rw [z i l (mem_range.1 hi) hl, Nat.mul_zero]]; simp
theorem of_lanes {v : ℕ → ZQ} (x : Array zq.Zq 4#usize) (hx : ∀ l < 4, IsZ x.val[l]! (v l)) : zq.four.Four.of x ⦃ r => IsFour (2 ^ 27) r v ⦄ := by
  unfold zq.four.Four.of zq.four.Four.of_loop
  refine spec_bind (lanes_loop _ (fun i l => (v l).val / 2 ^ (27 * i) % 2 ^ 27) (fun _ => True) _ ?_ ?_) fun r hr => (spec_ok _).2 ?_
  · intro k it it' out hk e _
    have hk' : k.val < (4#usize).val := by simpa using hk
    obtain ⟨a, b, c, ez, ha, hb, hc, ev, lt⟩ := IsZ.parts (hx _ hk)
    simp (disch := first | assumption | decide) only [zq.four.Four.of_loop.body, e, bind_tc_ok, uncurry_apply_pair, idx, imut, upd, lift, low27_eq, srl_27, srl_10, srl_37, srl_20, sll_17, sll_7, ez]
    refine (spec_ok _).2 ⟨_, rfl, fun i hi l hl => ?_⟩
    simp (disch := first | assumption | decide) only [cell_set]
    by_cases c : l = k.val
    · subst c
      rw [← ev]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by scalar_tac
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [to32, and27, srl_val, sll_val, UScalar.val_or, -UScalar.val_and]
      · omega
      · rw [Nat.mod_eq_of_lt (a := b.val * _) (by omega), show 131072 = 2 ^ 17 from rfl, or_up (by omega)]; clear * - ha hb hc; omega
      · omega
      · rw [Nat.mod_eq_of_lt (a := c.val * _) (by omega), show 128 = 2 ^ 7 from rfl, or_up (by omega)]; clear * - ha hb hc; omega
      · omega
    · simp [c]
  · intro it it' x e
    simp only [zq.four.Four.of_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  · simp only [if_true, show (5#usize).val = 5 by simp] at hr
    refine isFour_iff.2 fun l hl => ⟨fun i hi => by rw [hr i hi l hl]; exact Nat.mod_lt _ (by norm_num), ?_⟩
    rw [hr 0 (by omega) l hl, hr 1 (by omega) l hl, hr 2 (by omega) l hl, hr 3 (by omega) l hl, hr 4 (by omega) l hl]
    refine Eq.trans (congrArg _ ?_) (cast_val (v l))
    have : (v l).val < 2 ^ 132 - 10239 := ZMod.val_lt _
    generalize (v l).val = n at *
    omega
theorem get_z! {x v} (h : AreZ x v) {i} (hi : i < x.length) : IsZ x[i]! v[i]! := by rw [getElem!_pos x i hi]; exact get_z h hi
theorem of_spec {v} (x : Array zq.Zq 4#usize) (hx : AreZ x.val v) : zq.four.Four.of x ⦃ r => IsFour (2 ^ 27) r (v[·]!) ⦄ :=
  of_lanes x fun l hl => get_z! hx (by simpa using hl)
theorem at_spec {v} (x : Slice zq.Zq) (first : Usize) (hx : AreZ x.val v) (h : first.val + 4 ≤ x.length) :
    zq.four.Four.at x first ⦃ r => IsFour (2 ^ 27) r fun l => v[first.val + l]! ⦄ := by
  unfold zq.four.Four.at
  rw [lanes_eq]
  step as ⟨s, back, h1, h2⟩
  step as ⟨j, hj⟩
  step as ⟨t, ht, ht'⟩
  step as ⟨y, hy⟩
  refine of_lanes _ fun l hl => ?_
  have lt : t.val.length = 4 := by scalar_tac
  have : (back y).val = t.val := by rw [h2, hy]; simp [Array.from_slice, lt]
  rw [this, getElem!_pos _ l (by omega)]
  simp only [ht, List.slice, List.getElem_take, List.getElem_drop]
  exact get_z hx (by scalar_tac)
theorem gather_spec {v} (x : Slice zq.Zq) (first step : Usize) (hx : AreZ x.val v) (h : first.val + step.val * 3 ≤ Usize.max) :
    zq.four.Four.gather x first step ⦃ r => IsFour (2 ^ 27) r fun l => v.getD (first.val + step.val * l) 0 ⦄ := by
  have hl := List.Forall₂.length_eq hx
  unfold zq.four.Four.gather zq.four.Four.gather_loop
  rw [lanes_eq]
  refine spec_bind (index_loop _ (fun m (y : Array zq.Zq 4#usize) => ∀ l < 4, IsZ y.val[l]! (if l < m then v.getD (first.val + step.val * l) 0 else 0))
    (fun y => ∀ l < 4, IsZ y.val[l]! (v.getD (first.val + step.val * l) 0)) _ _ _ (by simp) ?_ ?_ ?_) fun y hy => of_lanes y hy
  · intro l hl
    rw [Array.repeat_val, getElem!_pos _ l (by simpa using hl), List.getElem_replicate, if_neg (by simp)]; exact zero
  · intro k it it' y hk e h1
    simp only [zq.four.Four.gather_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [four_val] at hk
    have m : step.val * k.val ≤ step.val * 3 := Nat.mul_le_mul_left _ (by omega)
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    split
    · have lt : first.val + step.val * k.val < x.val.length := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      step as ⟨z, hz⟩
      step as ⟨a, ha⟩
      refine ⟨_, rfl, fun l hl => ?_⟩
      rw [ha, Array.set_val_eq, get_set _ _ _ _ (by simpa using hk)]
      split
      · next c =>
        subst c; rw [if_pos (by omega), hz, List.getD_eq_getElem _ _ (by omega), ← getElem!_pos v _ (by omega)]
        simpa only [hj, hi] using get_z hx lt
      · have := h1 l hl; rwa [if_congr (show l < k.val ↔ l < k.val + 1 by omega) rfl rfl] at this
    · have lt : x.val.length ≤ first.val + step.val * k.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, fun l hl => ?_⟩
      have := h1 l hl
      by_cases c : l = k.val
      · subst c; rw [if_neg (by omega)] at this; rwa [if_pos (by omega), List.getD_eq_default _ _ (by omega)]
      · rwa [if_congr (show l < k.val ↔ l < k.val + 1 by omega) rfl rfl] at this
  · intro it it' y e h1
    simp only [zq.four.Four.gather_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, fun l hl => by simpa [hl] using h1 l hl⟩
theorem twice_spec {x v} (hx : IsFour (2 ^ 27) x v) : zq.four.Four.twice x ⦃ r => IsFour (2 ^ 28) r (2 * v ·) ⦄ := by
  rw [isFour_iff] at hx
  unfold zq.four.Four.twice zq.four.Four.twice_loop0
  refine spec_bind (index_loop _ (fun m (y : Grid .U32 5#usize) => ∀ i < 5, ∀ l < 4, cell y i l = if i < m then 2 * cell x i l else cell x i l)
    (fun y => ∀ i < 5, ∀ l < 4, cell y i l = 2 * cell x i l) _ _ _ (by simp) (by simp) ?_ ?_) fun y hy => (spec_ok _).2 ?_
  · intro j it it' y hj e h1
    simp only [zq.four.Four.twice_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    unfold zq.four.Four.twice_loop0_loop0
    have hj' : j.val < 5 := by simpa using hj
    refine spec_bind (lanes_loop _ (fun i l => 2 * cell x i l) (· = j.val) _ ?_ ?_) fun r hr => (spec_ok _).2 ⟨_, rfl, fun i hi l hl => ?_⟩
    · intro k it it' out hk e ho
      have hk' : k.val < (4#usize).val := by simpa using hk
      simp (disch := first | assumption | decide) only [zq.four.Four.twice_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, idx, imut, upd]
      step as ⟨w, hw, _⟩
      refine ⟨_, rfl, fun i hi l hl => ?_⟩
      rw [cell_set _ _ _ hj hk', if_congr and_comm rfl rfl]
      split
      · next c =>
        have := ho _ hj; have b := (hx _ hk).1 _ hj'
        rw [h1 _ hj' _ hk, if_neg (by omega)] at this
        rw [c.1, c.2, hw, ← this, Nat.shiftLeft_eq, show U32.size = 2 ^ 32 by simp [U32.size, U32.numBits]]
        rw [← this] at b; unfold cell at *; omega
      · rfl
    · intro it it' x e
      simp only [zq.four.Four.twice_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    · rw [hr i (by simpa using hi) l hl, h1 i hi l hl]
      by_cases c : i = j.val <;> simp [c, show i ≠ j.val → (i < j.val + 1 ↔ i < j.val) by omega]
  · intro it it' y e h1
    simp only [zq.four.Four.twice_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, fun i hi l hl => by simpa [hi] using h1 i hi l hl⟩
  · refine isFour_iff.2 fun l hl => ⟨fun i hi => by rw [hy i hi l hl]; have := (hx l hl).1 i hi; omega, ?_⟩
    rw [hy 0 (by omega) l hl, hy 1 (by omega) l hl, hy 2 (by omega) l hl, hy 3 (by omega) l hl, hy 4 (by omega) l hl, ← (hx l hl).2]
    push_cast; ring
end Refine.GlazeLasting.Arith.Own
