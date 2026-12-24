import Pingo.Robust.Proof.Design.Served

/-! # Honest entries meet the new equations and the table -/
noncomputable section
namespace Pingo.Robust.Proof.Design
open Finset Coin Scores
open Pingo.Relation hiding left Holds allowed Sound
open Squares (Secrets share distance Table)

variable {r : Row} {P : Relation.Public} {s : Shared ℤ} {g : Fin 4 → ℤ} {g' : Fin 3 → ℤ}

theorem holds_reroot (H : Relation.Holds r P s) (h3 : ∑ j, g j ^ 2 = left r P s .r3) (h4 : ∑ j, g' j ^ 2 = left r P s .r4) :
    Holds r P (reroot s g g') := fun ρ => by
  have base := H ρ
  cases ρ
  case r3 => exact h3.symm
  case r4 => exact h4.symm
  all_goals exact base

theorem table_reroot {known} (T : Table known s) (r3 : ∑ j, g j ^ 2 ≤ 2 ^ 60 + 1) (three : ∑ j : Fin 3, g j.succ ^ 2 ≤ 14880000000)
    (r4 : ∑ j, g' j ^ 2 ≤ 4725500000) : Table known (reroot s g g') := by
  have small : ∀ {D : ℤ} {k : ℕ} {b : ℤ}, D ^ 2 ≤ b → b < (2 ^ k) ^ 2 → |D - 0| < 2 ^ k := fun h1 h2 => by
    rw [sub_zero]; exact abs_lt_of_sq_lt_sq (h1.trans_lt h2) (by positivity)
  have t12 : share known (reroot s g g') (.inr (.root3 0)) ≤ (1 : ℕ) / (1 : ℕ) :=
    Squares.one_le (D := g 0 - 0) (m := 31) one_pos (by have := Squares.sq_le_sum g 0; simp only [sub_zero]; omega)
  have t13 : ∑ j : Fin 3, share known (reroot s g g') (.inr (.root3 j.succ)) ≤ (347 : ℕ) / (100 : ℕ) :=
    Squares.many_le (D := fun j : Fin 3 => g j.succ - 0) (m := 16) (by norm_num) (by simp only [sub_zero]; omega)
  have t14 : ∑ j, share known (reroot s g g') (.inr (.root4 j)) ≤ (441 : ℕ) / (100 : ℕ) :=
    Squares.many_le (D := fun j => g' j - 0) (m := 15) (by norm_num) (by simp only [sub_zero]; omega)
  have others : ∀ e, (∀ t, e ≠ .inl (.dir t)) → |distance known (reroot s g g') e| < 2 ^ (e.size + 2) := fun e he => by
    have base := T.others e he
    rcases e with _ | e
    · exact base
    cases e
    case root3 j =>
      refine Fin.cases ?_ (fun j => ?_) j
      · exact small (k := 33) ((Squares.sq_le_sum g 0).trans r3) (by omega)
      · exact small (k := 18) ((Squares.sq_le_sum (fun j : Fin 3 => g j.succ) j).trans three) (by norm_num)
    case root4 j => exact small (k := 17) ((Squares.sq_le_sum g' j).trans r4) (by omega)
    all_goals exact base
  push_cast at t12 t13 t14
  set s' := reroot s g g'
  have t1 : ∑ t, share known s' (.inl (.dir t)) ≤ 256.51 := T.dir
  have t2 : share known s' (.inl .u) ≤ 1 := T.u
  have t3 : share known s' (.inr .wrap) ≤ 1 := T.wrap
  have t4 : ∑ l, share known s' (.inr (.shell l)) ≤ 1 := T.shell
  have t5 : share known s' (.inr .radius) ≤ 1.01 := T.radius
  have t6 : share known s' (.inr .pad) ≤ 1 := T.pad
  have t7 : share known s' (.inr .product) ≤ 0.97 := T.product
  have t8 : share known s' (.inr .gap) + share known s' (.inr .y1) ≤ 5.88 := T.gap
  have t9 : ∑ l, share known s' (.inr (.half l)) ≤ 13 := T.half
  have t10 : share known s' (.inr .carry) ≤ 1 := T.carry
  have t11 : ∑ j, share known s' (.inr (.root1 j)) ≤ 4 := T.root1
  have t15 : ∑ j, share known s' (.inr (.root5 j)) + ∑ j, share known s' (.inr (.root6 j)) ≤ 1.97 := T.root56
  have t16 : share known s' (.inr .y2) ≤ 2.43 := T.y2
  have t17 : share known s' (.inr .z) ≤ 2.43 := T.z
  refine ⟨fun e => ?_, others, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, ⟨by linarith, by linarith⟩, by linarith, t15, t16, t17,
    by rw [Squares.sum_entry]; linarith⟩
  by_cases he : ∃ t, e = .inl (.dir t)
  · obtain ⟨t, rfl⟩ := he
    exact T.each (.inl (.dir t))
  · exact (others e fun t e' => he ⟨t, e'⟩).le.trans (pow_le_pow_right₀ one_le_two (by omega))

theorem filled_eq (x : Secrets) (r : Row) (P : Relation.Public) : filled x r P = reroot (x.filled r P)
    (Squares.four (4 * ((x.rank P - start (x.shell P + 1)) * (start (x.shell P) - 1 - x.rank P)) + 1))
    (Squares.scan (4 * ((x.radius - lows (x.shell P)) * (ends (x.shell P) - x.radius)) + 1) 34 98) :=
  Shared.ext rfl rfl (funext fun u => by cases u <;> rfl) rfl

theorem filledHolds : Filled := by
  intro r P x h hp lo
  obtain ⟨l16, a, b⟩ := x.shell_mem P
  obtain ⟨s1, -, s2⟩ := starts ⟨_, l16⟩
  obtain ⟨s3, -, s4⟩ := lows_mem ⟨_, l16⟩
  obtain ⟨p0, p1⟩ := product_le (w := 2 ^ 30) a (show x.rank P ≤ start (x.shell P) - 1 by omega) (by simp only [] at s1 s2; omega)
  obtain ⟨-, p2⟩ := product_le (w := 2 ^ 16) lo h.radius.2 (by simp only [] at s3 s4; omega)
  have r4 := ((served.2 _ l16).2 _ lo h.radius.2).1
  rw [filled_eq]
  set n := 4 * ((x.rank P - start (x.shell P + 1)) * (start (x.shell P) - 1 - x.rank P)) + 1
  have n1 : n ≤ 2 ^ 60 + 1 := by omega
  obtain ⟨⟨r3, -⟩, f2⟩ := Squares.fourSquares n (by omega) (by omega) (by omega)
  refine ⟨fun hr => ?_, fun O known tu hn ha hk => table_reroot (Squares.sizes r P x O known tu hn h ha hk hp).1 (r3.trans_le n1) ?_
    (r4.trans_le (by omega))⟩
  · obtain ⟨H, s⟩ := Squares.meets r P x hr h hp
    refine ⟨holds_reroot H (r3.trans ?_) (r4.trans ?_), s⟩
    · rw [left, Secrets.filled_rank, Shared.lastRank, Secrets.sum_e fun l => start l - 1, firstRank, Secrets.sum_e fun l => start (l + 1)]
    · rw [left, Shared.lastRadius, Secrets.sum_e fun l => ends l, firstRadius, Secrets.sum_e fun l => lows l]; rfl
  · have : √(n : ℝ) ≤ 3719600000 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, le_trans (by exact_mod_cast n1 : _ ≤ (2 ^ 60 + 1 : ℝ)) (by norm_num)⟩
    have : ((∑ j : Fin 3, Squares.four n j.succ ^ 2 : ℤ) : ℝ) ≤ 14880000000 := by linarith
    exact_mod_cast this

end Pingo.Robust.Proof.Design
