import Refine.MoulinLines.Proof.Base
/-! # Facts on the two profiles of the model -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

/-! ## Digits -/
theorem Digit.unique {q a b x y : ℕ} (hx : x < q) (hy : y < q) (h : q * a + x = q * b + y) : a = b ∧ x = y := by
  have h1 := congrArg (· / q) h
  have h2 := congrArg (· % q) h
  simp only [Nat.mul_add_div (show q > 0 by omega), Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1 h2
  exact ⟨by omega, h2⟩
theorem Digit.lt {q a n x : ℕ} (ha : a < n) (hx : x < q) : q * a + x < q * n :=
  (Nat.add_lt_add_left hx _).trans_le (Nat.mul_le_mul_left q ha)
theorem Digit.join (q m : ℕ) : q ^ 2 * (m / q ^ 2) + q * (m % q ^ 2 / q) + m % q ^ 2 % q = m := by
  rw [add_assoc, Nat.div_add_mod, Nat.div_add_mod]
theorem Digit.middle_lt {q : ℕ} (hq : q ≠ 0) (m : ℕ) : m % q ^ 2 / q < q :=
  Nat.div_lt_of_lt_mul (by rw [← sq]; exact Nat.mod_lt _ (by positivity))

/-! ## The two profiles -/
section
variable {M : Profile} {first : Fin 3 → M.Line}
/-- The class of line number l. -/
def classOf (first : Fin 3 → M.Line) (l : ℕ) : Fin 3 := if l < first 1 then 0 else if l < first 2 then 1 else 2
theorem class_listed (h : (first 1).val ≤ first 2 ∧ (first 2).val ≤ M.skip.1 ∧ M.skip.1 ≤ M.lines) (l : M.Line) :
    classAt M first (listed M l) = classOf first l := by
  unfold classAt listed classOf
  split_ifs <;> first | rfl | omega
/-- The facts on all lines follow from those on the first line of each class. -/
theorem good_of (q : M.q < 256) (length : 4 ≤ M.length ∧ M.length < 128) (dir : directions M < 64)
    (all : M.lines + M.skip.2 = directions M * M.q ^ 2)
    (classes : (first 1).val ≤ first 2 ∧ (first 2).val ≤ M.skip.1 ∧ M.skip.1 ≤ M.lines)
    (runs : ∀ l, M.runs l = M.runs (first (classOf first l)))
    (small : ∀ c, ∀ k < M.length, 0 ≤ M.weight (first c) k ∧ M.weight (first c) k ≤ 12) (own : 0 ≤ M.own ∧ M.own ≤ 40)
    (even : ∀ c, Even (M.own + ∑ k : Fin M.length with 4 ≤ k.val, M.weight (first c) k))
    (order : (M.lines - 1).Prime ∧ M.lines % 4 = 0 ∧ M.lines ≤ 2 ^ 20) : Good M first := by
  have e (l : M.Line) : M.weight l = M.weight (first (classOf first l)) := funext fun k => by
    rw [Profile.weight, Profile.weight, runs l]
  refine ⟨q, length, dir, all, classes, fun l k h4 hk => ?_, fun c k => ?_, own, fun l => e l ▸ even _, order⟩
  · rw [class_listed classes, levelWeight, dif_pos (classOf first l).isLt, if_pos ⟨h4, hk⟩, e]
  · unfold levelWeight
    split_ifs with h1 h2
    exacts [small _ k h2.2, by decide, by decide]
end

theorem good18 : Good p18 first18 := by
  refine good_of (by decide) (by decide) (by decide) (by decide) (by decide) (fun l => ?_) (by decide +kernel) (by decide)
    (by decide +kernel) ⟨by norm_num, by decide, by decide⟩
  unfold classOf
  show _ = p18.runs (first18 (if l < 422512 then 0 else if l < 445897 then 1 else 2))
  split_ifs with h1 h2
  exacts [if_pos h1, (if_neg h1).trans (if_pos h2), (if_neg h1).trans (if_neg h2)]
theorem good35 : Good p35 first35 := by
  refine good_of (by decide) (by decide) (by decide) (by decide) (by decide) (fun l => ?_) (by decide +kernel) (by decide)
    (by decide +kernel) ⟨by norm_num, by decide, by decide⟩
  unfold classOf
  show _ = p35.runs (first35 (if l < 407345 then 0 else if l < 407345 then 1 else 2))
  split_ifs with h
  exacts [if_pos h, if_neg h]

section
variable {M : Profile} {first : Fin 3 → M.Line} (G : Good M first)
include G
theorem Good.listed_lt (l : M.Line) : listed M l < MoulinLines.directions M * M.q ^ 2 := by
  have := G.all; have := l.isLt
  unfold listed; split <;> omega
omit G in
theorem listed_injective : Function.Injective (listed M) := fun l l' h => by
  unfold listed at h
  exact Fin.ext (by split_ifs at h <;> omega)
/-- The places of classes 0 to 2 are those of the lines in use. -/
theorem Good.kept {m : ℕ} (hm : m < MoulinLines.directions M * M.q ^ 2) : classAt M first m < 3 ↔ ∃ l, listed M l = m := by
  refine ⟨fun h => ?_, fun ⟨l, h⟩ => by rw [← h, class_listed G.classes]; exact Fin.isLt _⟩
  have := G.all; have := G.classes
  by_cases c : m < M.skip.1
  · exact ⟨⟨m, by omega⟩, if_pos c⟩
  have : M.skip.1 + M.skip.2 ≤ m := by unfold classAt at h; split_ifs at h <;> omega
  refine ⟨⟨m - M.skip.2, by omega⟩, ?_⟩
  unfold listed; dsimp only; split <;> omega
omit G in
theorem classAt_le (m : ℕ) : classAt M first m ≤ 3 := by
  unfold classAt; split_ifs <;> omega
omit G in
theorem points_apart : Function.Injective (pointNo M) ∧ ∀ p, pointNo M p < pointCount M := by
  refine ⟨fun ⟨k, y, z⟩ ⟨k', y', z'⟩ h => ?_, fun ⟨k, y, z⟩ => ?_⟩
  · simp only [pointNo, mul_comm _ M.q] at h
    obtain ⟨h, hz⟩ := Digit.unique z.isLt z'.isLt h
    obtain ⟨hk, hy⟩ := Digit.unique y.isLt y'.isLt h
    rw [Fin.ext hk, Fin.ext hy, Fin.ext hz]
  · have := Digit.lt (Digit.lt k.isLt y.isLt) z.isLt
    simp only [pointNo, pointCount]
    calc _ = _ := by rw [mul_comm _ M.q]
      _ < _ := this
      _ = _ := by ring
theorem Good.bits_apart : Function.Injective (Function.uncurry (bitNo M)) ∧ ∀ l k, bitNo M l k < 8 * publicBytes M := by
  have e (l : M.Line) (k : Fin M.length) : bitNo M l k = 8 * rowBytes M * (M.q * M.length * (listed M l / M.q ^ 2) +
      (M.q * k + listed M l % M.q ^ 2 / M.q)) + listed M l % M.q ^ 2 % M.q := by
    simp only [bitNo, rowAt, directionBytes]; ring
  have low (m : ℕ) : m % M.q < 8 * rowBytes M := by
    have := Nat.mod_lt m (Nat.pos_of_ne_zero M.q_ne)
    unfold rowBytes; omega
  have mid (m : ℕ) (k : Fin M.length) := Digit.lt k.isLt (Digit.middle_lt M.q_ne m)
  refine ⟨fun ⟨l, k⟩ ⟨l', k'⟩ h => ?_, fun l k => ?_⟩
  · simp only [Function.uncurry, e] at h
    obtain ⟨h, hc⟩ := Digit.unique (low _) (low _) h
    obtain ⟨ha, h⟩ := Digit.unique (mid _ k) (mid _ k') h
    obtain ⟨hk, hb⟩ := Digit.unique (Digit.middle_lt M.q_ne _) (Digit.middle_lt M.q_ne _) h
    rw [Fin.ext hk, listed_injective (a₁ := l) (a₂ := l') (by rw [← Digit.join M.q (listed M l), ha, hb, hc, Digit.join])]
  · have ha : listed M l / M.q ^ 2 < MoulinLines.directions M := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact G.listed_lt l)
    rw [e]
    refine (Digit.lt (Digit.lt ha (mid _ k)) (low _)).trans_eq ?_
    simp only [publicBytes, directionBytes]; ring
end
end Refine.MoulinLines
