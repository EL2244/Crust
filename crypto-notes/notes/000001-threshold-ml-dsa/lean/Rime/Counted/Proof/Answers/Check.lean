import Rime.Counted.Proof.Answers.Cover
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Answers
open Rime (Row)
variable {n a g q w k Y : ℕ} {up sis : Bool}
theorem covered_at (h : 2 ≤ n ∧ n ≤ 5) (hs : sis → up) : covered n up sis := by
  have m : n ∈ [2, 3, 4, 5] := by simp only [List.mem_cons, List.not_mem_nil]; omega
  cases up <;> cases sis
  exacts [List.all_eq_true.1 covered_low n m, absurd (hs rfl) nofun, List.all_eq_true.1 covered_key n m, List.all_eq_true.1 covered_sis n m]
theorem span_of (h : 2 ≤ n ∧ n ≤ 5) (w : ℕ) : ∃ p ∈ spans n sis, p.1 ≤ w ∧ min w 6657 ≤ p.2 := by
  cases sis <;> simp only [spans, marks, rhoBits, if_true, Bool.false_eq_true, if_false, List.tail, List.map, List.cons_append, List.nil_append, List.zip_cons_cons,
    List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] <;> omega
theorem tier_coins : (tier n up sis k Y).at a g q = (tier n up sis 0 Y).at a g q + if dead n up sis Y then 0 else (coins k).at a g q := by
  unfold tier dead coins Tier.at; dsimp only; split_ifs <;> ring
theorem more_ge : (if sis then 57200 else 0) + (if w < rhoBits n then 0 else (coins k).at a g q) ≤ (upto ((marks n sis).zip (more sis k)) w).at a g q := by
  cases sis <;> simp only [marks, more, if_true, Bool.false_eq_true, if_false, List.zip_cons_cons, upto_cons, at_zero, ite_self, Nat.not_lt_zero]
  · omega
  · have : (⟨57200, 0, 0, 0, 0, 0, 0⟩ : Tier).at a g q = 57200 := by simp [Tier.at]
    omega
theorem more_len : (more sis 0).length = (more sis k).length := by cases sis <;> simp [more]
theorem table_ge {ρ : Row} (h : 2 ≤ ρ.n ∧ ρ.n ≤ 5) (hs : sis → up) (w : ℕ) : ∃ Y, good ρ.n up sis Y ∧ min w 6657 ≤ Y ∧ ∀ a g q,
    (tier ρ.n up sis k Y).at a g q + 10 + (if sis then 57200 + if w < pubBits ρ then 0 else 2250000 else 0) ≤ (upto (table ρ up sis k) w).at a g q := by
  have c := covered_at h hs
  simp only [covered, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at c
  obtain ⟨p, m, h1, h2⟩ := span_of (sis := sis) h w
  obtain ⟨⟨g1, g2⟩, g3⟩ := c.2 p m
  refine ⟨p.2, g1, h2, fun a g q => ?_⟩
  have l : (adds ρ.n up sis).length = (more sis k).length := c.1.2.trans more_len
  have x1 := (at_le (a := a) (g := g) (q := q) g2).trans (upto_mono h1 _); have x2 := more_ge (n := ρ.n) (a := a) (g := g) (q := q) (w := w) (k := k) (sis := sis)
  have x3 : (if dead ρ.n up sis p.2 then 0 else (coins k).at a g q) ≤ if w < rhoBits ρ.n then 0 else (coins k).at a g q := by
    split_ifs with u v <;> first | omega | exact absurd (g3.resolve_left (by omega)) u
  rw [table, upto_append, upto_zip _ _ _ l, tier_coins]
  cases sis
  · simp only [Bool.false_eq_true, if_false] at *; omega
  · have : (⟨2250000, 0, 0, 0, 0, 0, 0⟩ : Tier).at a g q = 2250000 := by simp [Tier.at]
    simp only [if_true, upto_cons, this] at *; omega
theorem table_len {ρ : Row} : (table ρ up sis k).length ≤ 6 := by
  cases sis <;> simp only [table, marks, List.length_append, List.length_zip, if_true, Bool.false_eq_true, if_false, List.length_cons, List.length_nil] <;> omega
end Rime.Counted.Answers
