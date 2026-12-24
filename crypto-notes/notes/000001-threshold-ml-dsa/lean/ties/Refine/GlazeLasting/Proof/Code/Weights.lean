import Rust.GlazeLastingRing.Funs
import Refine.GlazeLasting.Proof.Use.Arith
import Refine.GlazeLasting.Proof.Code.Math
/-! # The tables of weights -/
namespace Refine.GlazeLasting.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting

theorem get_set {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (a : α) : (l.set i a)[j]! = if j = i ∧ i < l.length then a else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h; by_cases h' : i < l.length <;> simp [h']
  · simp [h, Ne.symm h]

theorem rep_get {α : Type} [Inhabited α] (a : α) {n j : ℕ} (h : j < n) : (List.replicate n a)[j]! = a := by
  rw [getElem!_pos _ j (by simpa using h), List.getElem_replicate]

theorem choose_spec (n k : U64) (hn : n.val ≤ 43) (hk : k.val ≤ n.val) : code.choose n k ⦃ r => r.val = ch n.val k.val ⦄ := by
  rw [ch_eq]
  unfold code.choose code.choose_loop
  refine loop.spec_decr_nat (fun x => k.val - x.2.val) (fun x => x.2.val ≤ k.val ∧ x.1.val = n.val.choose x.2.val) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro ⟨out, i⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold code.choose_loop.body
  split
  · next h =>
    have h : i.val < k.val := h
    have small : out.val ≤ 2 ^ 43 := h2 ▸ (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by omega) hn)
    step as ⟨i1, e1⟩
    have fit : out.val * i1.val ≤ 2 ^ 43 * 43 := Nat.mul_le_mul small (by omega)
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨o1, e4⟩
    step as ⟨i4, e5⟩
    refine ⟨by omega, ?_, by omega⟩
    rw [e4, e2, e3, e5, h2, show i1.val = n.val - i.val by omega, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]
  · next h =>
    have h : ¬ i.val < k.val := h
    simp only [spec_ok]
    rw [h2, show i.val = k.val by omega]

theorem weight_spec (m j x : Usize) (h1 : 1 ≤ j.val) (h2 : j.val ≤ m.val) (h3 : m.val < x.val) (h4 : x.val ≤ 44)
    (fit : wt m.val j.val x.val < 2 ^ 50) : code.weight m j x ⦃ r => r.val = wt m.val j.val x.val ⦄ := by
  unfold code.weight
  have c := usize_cast_u64
  simp only [lift, bind_tc_ok]
  have c1 := c x; have c2 := c j
  step as ⟨i1, e1⟩
  step as ⟨i3, e3⟩
  step with choose_spec i1 i3 (by omega) (by omega) as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step as ⟨i8, e8⟩
  have c3 := c i6; have c4 := c i8
  step with choose_spec (UScalar.cast .U64 i6) (UScalar.cast .U64 i8) (by omega) (by omega) as ⟨i10, e10⟩
  have e : i4.val * i10.val = wt m.val j.val x.val := by
    rw [e4, e10, c3, c4, wt, show i1.val = x.val - 1 by omega, show i3.val = j.val - 1 by omega, show i6.val = x.val - j.val - 1 by omega,
      show i8.val = m.val - j.val by omega]
  step as ⟨r, hr⟩
  rw [hr, e]

/-- The table holds the sizes of the weights at the points above the first M. -/
def Sized (M C : Usize) (a : Std.Array (Std.Array U64 M) C) : Prop :=
  ∀ c < C.val, ∀ j < M.val, (a.val[c]!.val[j]!).val = wt M.val (j + 1) (M.val + 1 + c)
theorem weights_spec (M C : Usize) (m0 : 0 < M.val) (top : M.val + C.val ≤ 43)
    (fit : ∀ c < C.val, ∀ j < M.val, wt M.val (j + 1) (M.val + 1 + c) < 2 ^ 50) : code.weights M C ⦃ a => Sized M C a ⦄ := by
  unfold code.weights code.weights_loop
  have big := usize_big
  have mc : M.val * C.val ≤ 43 * 43 := Nat.mul_le_mul (by omega) (by omega)
  refine loop.spec_decr_nat (fun x => M.val * C.val - x.2.val) (fun x => x.2.val ≤ M.val * C.val ∧
    ∀ c < C.val, ∀ j < M.val, M.val * c + j < x.2.val → (x.1.val[c]!.val[j]!).val = wt M.val (j + 1) (M.val + 1 + c)) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro ⟨out, i⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold code.weights_loop.body
  step as ⟨i1, e1⟩
  split
  · next h =>
    have h : i.val < M.val * C.val := e1 ▸ h
    have r1 : i.val % M.val < M.val := Nat.mod_lt _ m0
    have q1 : i.val / M.val < C.val := Nat.div_lt_of_lt_mul h
    have dm := Nat.div_add_mod i.val M.val
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step with weight_spec M i3 i6 (by omega) (by omega) (by omega) (by omega) (by rw [e3, e2, e6, e4, e5]; exact fit _ q1 _ r1) as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨a, back, ea, eb⟩
    step as ⟨a1, ea1⟩
    step as ⟨i10, e10⟩
    refine ⟨by omega, fun c hc j hj lt => ?_, by omega⟩
    have lo : out.val.length = C.val := out.property
    have la : a.val.length = M.val := a.property
    rw [eb, Array.set_val_eq, get_set]
    by_cases same : c = i8.val
    · rw [if_pos ⟨same, by omega⟩, ea1, Array.set_val_eq, get_set]
      by_cases s2 : j = i9.val
      · rw [if_pos ⟨s2, by omega⟩, e7, e3, e2, e6, e4, e5, same, s2, e8, e9]
      · rw [if_neg (by tauto), ea, ← getElem!_pos out.val i8.val (by omega), ← same]
        refine h2 c hc j hj ?_
        rw [same, e8] at lt ⊢; rw [e9] at s2; omega
    · rw [if_neg (by tauto)]
      refine h2 c hc j hj ?_
      by_contra ge
      have : M.val * c + j = i.val := by omega
      exact same (by rw [e8, ← this, Nat.mul_add_div m0, Nat.div_eq_of_lt hj, Nat.add_zero])
  · next h =>
    have h : ¬ i.val < M.val * C.val := e1 ▸ h
    simp only [spec_ok]
    intro c hc j hj
    refine h2 c hc j hj ?_
    have : M.val * (c + 1) ≤ M.val * C.val := Nat.mul_le_mul_left _ hc
    rw [Nat.mul_add] at this; omega

theorem from_row : ∃ a, code.FROM_ROW = ok a ∧ Sized 12#usize 31#usize a := by
  refine spec_imp_exists ?_
  unfold code.FROM_ROW
  exact weights_spec _ _ (by simp) (by simp) fun c hc j hj => row_small c (by simpa using hc) j (by simpa using hj)
theorem from_opened : ∃ a, code.FROM_OPENED = ok a ∧ Sized 23#usize 8#usize a := by
  refine spec_imp_exists ?_
  unfold code.FROM_OPENED
  exact weights_spec _ _ (by simp) (by simp) fun c hc j hj => opened_small c (by simpa using hc) j (by simpa using hj)

theorem opened_ok : params.OPENED = ok 23#usize := by
  obtain ⟨r, e, h⟩ := spec_imp_exists opened_spec
  rw [e]; congr 1; exact UScalar.eq_of_val_eq h
theorem free_ok : params.FREE = ok 22#usize := by
  obtain ⟨r, e, h⟩ := spec_imp_exists free_spec
  rw [e]; congr 1; exact UScalar.eq_of_val_eq h
theorem tot_succ (j n : ℕ) : tot j (n + 1) = tot j n + wt 23 (23 - j) (24 + n) := by simp [tot, List.range_succ]
theorem total_table : ∃ a, code.TOTAL = ok a ∧ ∀ j < 23, (a.val[j]!).val = tot j 12 := by
  refine spec_imp_exists ?_
  unfold code.TOTAL code.TOTAL_loop
  have big := usize_big
  have w := width_val
  refine loop.spec_decr_nat (fun x => 276 - x.2.val) (fun x => x.2.val ≤ 276 ∧
    ∀ j < 23, (x.1.val[j]!).val = tot j (min 12 (x.2.val - 12 * j))) _ _ _ ?_ ⟨by simp, fun j hj => ?_⟩
  · rintro ⟨out, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold code.TOTAL_loop.body
    simp only [opened_ok, bind_tc_ok]
    step as ⟨i2, e2⟩
    split
    · next h =>
      have h : i.val < 276 := by have : i.val < i2.val := h; simp at e2; omega
      step as ⟨i3, e3⟩
      rw [w] at e3
      step as ⟨i5, e5⟩
      step as ⟨i7, e7⟩
      step as ⟨i8, e8⟩
      rw [w] at e8
      step as ⟨i9, e9⟩
      have s1 := tot_small (i.val / 12) (by omega) (i.val % 12 + 1) (by omega)
      rw [tot_succ] at s1
      have v5 : i5.val = 23 - i.val / 12 := by omega
      have v9 : i9.val = 24 + i.val % 12 := by omega
      step with weight_spec 23#usize i5 i9 (by omega) (by simp; omega) (by simp; omega) (by omega) (by rw [v5, v9]; show wt 23 _ _ < _; omega) as ⟨i11, e11⟩
      step as ⟨i12, e12⟩
      rw [w] at e12
      have lo : out.val.length = 23 := by simpa using out.property
      step as ⟨i13, e13⟩
      have v13 : i13.val = tot (i.val / 12) (i.val % 12) := by
        rw [e13, ← getElem!_pos out.val i12.val (by omega), e12, h2 _ (by omega), show min 12 (i.val - 12 * (i.val / 12)) = i.val % 12 by omega]
      have v11 : i11.val = wt 23 (23 - i.val / 12) (24 + i.val % 12) := by rw [e11, v5, v9]
      step as ⟨i14, e14⟩
      step as ⟨a, ea⟩
      step as ⟨i15, e15⟩
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      rw [ea, Array.set_val_eq, get_set]
      by_cases same : j = i12.val
      · rw [if_pos ⟨same, by omega⟩, e14, v13, v11, same, e12, show min 12 (i15.val - 12 * (i.val / 12)) = i.val % 12 + 1 by omega, tot_succ]
      · rw [if_neg (by tauto), h2 j hj, show min 12 (i15.val - 12 * j) = min 12 (i.val - 12 * j) by omega]
    · next h =>
      have h : ¬ i.val < 276 := by have : ¬ i.val < i2.val := h; simp at e2; omega
      simp only [spec_ok]
      intro j hj
      rw [h2 j hj, show min 12 (i.val - 12 * j) = 12 by omega]
  · have : (Array.repeat 23#usize 0#u64).val[j]! = 0#u64 := by rw [Array.repeat_val]; exact rep_get _ hj
    dsimp only; rw [this]; simp [tot]
end Refine.GlazeLasting.Code
