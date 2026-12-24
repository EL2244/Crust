import Rime.Counted.Kept.Proof.Shake.Lay
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Kept
open Rime.Counted Rime.Counted.Answers
open Rime (Row)
variable {n a g q w k l c m r : ℕ} {up sis : Bool} {ρ : Row}

def setCovered (n : ℕ) (sis : Bool) : Bool := let l := lines n true sis .zero true
  goodL n true sis l 6657 && (l.map Line.erase).all (·.dead (parts 6657) (gam (parts 6657) l)) &&
    (tierL n true l 0 6657).le (((adds n true sis).headD .zero).add (setTier sis))
theorem set_covered : ∀ n ∈ [2, 3, 4, 5], ∀ sis, setCovered n sis := by decide +kernel
def paid (T : List (ℕ × ℕ × Tier)) (l a g q : ℕ) : ℕ := (T.map fun e => if e.1 ≤ l ∧ l ≤ e.2.1 then e.2.2.at a g q else 0).sum
theorem upto_paid (h : w = 0 ∨ w = 8 * l + 1 ∧ l ≤ c) : ∀ T : List (ℕ × Tier), (∀ e ∈ T, 1 ≤ e.1) →
    (upto T w).at a g q ≤ paid (T.map fun e => (e.1 / 8, c, e.2)) l a g q
  | [], _ => at_zero.le
  | e :: T, u => by
    have := upto_paid h T fun e q => u e (List.mem_cons_of_mem _ q); have := u e List.mem_cons_self
    simp only [upto_cons, paid, List.map_cons, List.sum_cons] at *; split_ifs <;> omega
theorem at_flat {u} : (flat u).at a g q = u := by simp [flat, Tier.at]
theorem table_le (h : 2 ≤ ρ.n ∧ ρ.n ≤ 5) (hs : sis → up) (e : w = 0 ∨ w = 8 * l + 1 ∧ l ≤ cutBytes ρ.n) : (upto (table ρ up sis k) w).at a g q ≤
    ((adds ρ.n up sis).headD .zero).at a g q + paid (mids ρ.n up sis k) l a g q + if sis then 57200 + if w < pubBits ρ then 0 else 2250000 else 0 := by
  have c := covered_at h hs; have f := cut_facts h
  simp only [covered, Bool.and_eq_true, decide_eq_true_eq] at c
  have u := upto_paid (a := a) (g := g) (q := q) e ((marks ρ.n sis).zip (List.zipWith Tier.add (adds ρ.n up sis) (more sis k))).tail.dropLast
  rw [table, upto_append, mids]
  have len := c.1.2
  generalize adds ρ.n up sis = A at *
  have x : ∃ x y : Tier, ((marks ρ.n sis).zip (List.zipWith Tier.add A (more sis k))) = (0, (A.headD .zero).add x) ::
      (((marks ρ.n sis).zip (List.zipWith Tier.add A (more sis k))).tail.dropLast ++ [(6657, y)]) ∧ x = flat (if sis then 57200 else 0) ∧
      ∀ e ∈ ((marks ρ.n sis).zip (List.zipWith Tier.add A (more sis k))).tail.dropLast, 1 ≤ e.1 := by
    cases sis
    · replace len : A.length = 6 := len
      rcases A with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩ <;> try (simp only [List.length_cons, List.length_nil] at len; omega)
      exact ⟨_, _, rfl, rfl, by simp [marks, more, rhoBits]⟩
    · replace len : A.length = 5 := len
      rcases A with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ <;> try (simp only [List.length_cons, List.length_nil] at len; omega)
      exact ⟨_, _, rfl, rfl, by simp [marks, more, rhoBits]⟩
  obtain ⟨_, y, x1, rfl, x2⟩ := x
  have := u x2
  generalize ((marks ρ.n sis).zip (List.zipWith Tier.add A (more sis k))).tail.dropLast = T at *
  rw [x1, upto_cons, upto_append, upto_cons, if_neg (Nat.not_lt_zero _), if_pos (show w < 6657 by omega), at_add, at_flat, show upto [] w = .zero from rfl, at_zero]
  cases sis
  · simp only [Bool.false_eq_true, if_false, show upto [] w = .zero from rfl, at_zero]; omega
  · simp only [if_true, upto_cons, show upto [] w = .zero from rfl, at_zero, show (⟨2250000, 0, 0, 0, 0, 0, 0⟩ : Tier) = flat 2250000 from rfl, at_flat]; omega
theorem tiers_ge (h : 2 ≤ ρ.n ∧ ρ.n ≤ 5) (hs : sis → up) (l : ℕ) : ∃ (b : Bool) (Y : ℕ), (b ↔ setBit up l ≠ 0) ∧ goodL ρ.n up sis (lines ρ.n up sis .zero b) Y ∧
    readBits ρ.n up l ≤ Y ∧ ∀ a g q, (tierL ρ.n up (lines ρ.n up sis .zero b) k Y).at a g q + 10 ≤
      ((adds ρ.n up sis).headD .zero).at a g q + paid (mids ρ.n up sis k) l a g q + if up ∧ l = 832 then (setTier sis).at a g q else 0 := by
  have f := cut_facts h
  by_cases c : up ∧ l = 832
  · obtain ⟨rfl, rfl⟩ := c
    have s := set_covered ρ.n (by simp only [List.mem_cons, List.not_mem_nil]; omega) sis
    simp only [setCovered, Bool.and_eq_true] at s
    refine ⟨true, 6657, by simp [setBit], s.1.1, by simp [readBits], fun a g q => ?_⟩
    have := at_le (a := a) (g := g) (q := q) s.2
    rw [show tierL ρ.n true (lines ρ.n true sis .zero true) k 6657 = tierL ρ.n true (lines ρ.n true sis .zero true) 0 6657 by simp only [tierL, s.1.2, if_true], if_pos ⟨rfl, rfl⟩]
    rw [at_add] at this; omega
  · obtain ⟨Y, y1, y2, y3⟩ := table_ge (k := k) h hs (readBits ρ.n up l)
    have e : readBits ρ.n up l = 0 ∨ readBits ρ.n up l = 8 * l + 1 ∧ l ≤ cutBytes ρ.n := by
      unfold readBits; split_ifs with z; exacts [.inr ⟨rfl, z.resolve_right c⟩, .inl rfl]
    refine ⟨false, Y, by simp only [setBit, if_neg c]; decide, y1, by omega, fun a g q => ?_⟩
    have := (y3 a g q).trans (table_le h hs e)
    change (tier ρ.n up sis k Y).at a g q + 10 ≤ _
    omega
theorem ends_ge {q₀ u u' v₀ v₁ p x : ℕ} (h : 2 ≤ ρ.n ∧ ρ.n ≤ 5) (hs : sis → up) (hr : r < 136) (e : x + 10 ≤ ((adds ρ.n up sis).headD .zero).at a g (p - 1) +
      paid (mids ρ.n up sis k) (136 * m + r) a g (p - 1) + if up ∧ 136 * m + r = 832 then (setTier sis).at a g (p - 1) else 0) :
    v₀ + v₁ * m.size + 1 + 14 * m.size + 16 * r + sis.toNat * (8 * r + 1601) + sumUnits ρ.n up sis m r + 1956 + x ≤
      (shaBill ρ up sis k q₀ u u' v₀ v₁).ends 1 a g m r p := by
  have f := cut_facts h
  change _ ≤ (16 + 8 * sis.toNat) * r + (v₁ + 14) * m.size + 0 * g * _ + (Tier.add _ _).at a g _ + paid (_ ++ _ ++ _) (136 * m + r) a g (p - 1)
  rw [at_add, at_flat, Nat.add_mul v₁]
  simp only [paid, List.map_append, List.sum_append] at e ⊢
  generalize (List.map (β := ℕ) _ (mids ρ.n up sis k)).sum = z at e ⊢
  unfold sumUnits readBits blocks
  cases sis <;> cases up <;> simp only [if_true, Bool.false_eq_true, if_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, at_add, at_flat, Bool.toNat_true,
    Bool.toNat_false, true_and, false_and, true_or, false_or, or_false, forall_const] at * <;> split_ifs at * <;> omega
end Rime.Counted.Kept
