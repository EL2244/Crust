import Moulin.Proof.Engine.FactsMaps
import Moulin.Proof.Engine.KerTop
import Moulin.Proof.Engine.RunLaw
import Moulin.Proof.Engine.Tail
import MoulinUnaided.Proof.EngineWitness.CtlShape
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal

abbrev four : Setup := ⟨4, 1, 1, 1, 1, ∅, (·.val / 2), (·.val % 2 + 1), fun _ => 2⟩
def task : Moulin.Engine.Task four := ⟨.batch {0, 1} 0 0 4⟩
def first (s : Crs four) : Scene four := ⟨s, task, lay, 0, 0, 0, 0⟩
theorem on_zero : four.on 0 = {0, 1} := by
  ext j; fin_cases j <;> simp [Setup.on]
theorem on_one : four.on 1 = {2, 3} := by
  ext j; fin_cases j <;> simp [Setup.on]
theorem on_big {ρ : ℕ} (h : 2 ≤ ρ) : four.on ρ = ∅ := by
  ext j; fin_cases j <;> simp [Setup.on] <;> omega
theorem head_zero {P : Finset (Party four)} (h0 : 0 ∈ P) : (honest P).head? = some 0 := by
  unfold honest
  have hm : (0 : Party four) ∈ (P \ four.C).sort (· ≤ ·) := by rw [Finset.mem_sort]; simpa using h0
  have hs : List.Pairwise (· ≤ ·) ((P \ four.C).sort (· ≤ ·)) := Finset.pairwise_sort _ _
  cases hl : (P \ four.C).sort (· ≤ ·) with
  | nil => rw [hl] at hm; simp at hm
  | cons a t =>
    rw [hl] at hm hs
    rcases List.mem_cons.1 hm with h | h
    · simp [h]
    · have := List.rel_of_pairwise_cons hs h
      simp [Fin.le_zero_iff.1 this]
theorem four_ok : four.Ok := by
  refine ⟨fun j => ⟨by simp, by simp; omega⟩, fun ρ => ⟨?_, by simp, by simp, by simp, ?_⟩⟩
  · intro a ha b hb hab
    simp only [Setup.on, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    have := a.isLt; have := b.isLt
    simp only [four] at *; omega
  · rcases Nat.lt_or_ge ρ 2 with h | h
    · right; interval_cases ρ
      · rw [on_zero]; decide
      · rw [on_one]; decide
    · left; exact on_big h
theorem task_ok : task.Ok := by
  refine ⟨nofun, ?_, ?_, le_rfl, by norm_num, dvd_rfl⟩
  · show ({0, 1} : Finset (Party four)) ⊆ four.on 0; rw [on_zero]
  · show 2 ≤ #({0, 1} : Finset (Party four)); decide
theorem first_old (s : Crs four) : (first s).t.old = {0, 1} := rfl
theorem start_ok {s : Crs four} (hs : s.Rings) : (first s).Ok 0 :=
  ⟨four_ok, task_ok, lay_fits rfl, head_zero (by simp [first, task, Task.old]), rfl, hs⟩
theorem start_least (s : Crs four) : ∀ i ∈ (first s).t.old, (0 : Party four) ≤ i := fun i _ => Fin.zero_le i
theorem start_T (s : Crs four) : (first s).T = 2 := by
  show #({0, 1} : Finset (Party four)) = 2; decide
theorem exists_lt_one {α : Type} {p : PMF α} {g : α → ℝ≥0∞} (h : mean p g < 1) : ∃ a ∈ p.support, g a < 1 := by
  by_contra hn
  push Not at hn
  exact absurd ((Moulin.Base.mean_const p 1).symm.le.trans (Moulin.Base.mean_mono p hn)) (not_le.2 h)
theorem inv_pow_le {n : ℕ} (h : 2 ≤ n) : (1 : ℝ≥0∞) / 2 ^ n ≤ .ofReal (1 / 4) := by
  rw [show ENNReal.ofReal (1 / 4) = 1 / 2 ^ 2 by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
  exact ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) h) 1
theorem tail_le : 8 * (3 * pow2 (-138)) ≤ .ofReal (1 / 4) := by
  unfold pow2
  rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (2 : ℝ) ^ (-138 : ℝ) ≤ 1 / 2 ^ 100 := Tail.two_rpow_le (by norm_num)
  linarith [show (1 : ℝ) / 2 ^ 100 ≤ 1 / 96 by norm_num]
theorem exists_string : ∃ s : Crs four, s.Rings ∧ s.Binding ∧ long false s ≤ 1 / 8 := by
  have hlt : mean (Shared.Circuit.Stock.lawH 0 (crs (G := four))) (fun s => (if s.Binding then 0 else 1) + 8 * long false s) < 1 := by
    rw [Moulin.Base.mean_add, Moulin.Base.mean_mul]
    refine lt_of_le_of_lt (add_le_add ((kernels four).trans (inv_pow_le (by norm_num)))
      (le_trans (by gcongr; exact (Tail.tails four).1 false) tail_le)) ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_lt_one]; norm_num
  obtain ⟨s, hs, hg⟩ := exists_lt_one hlt
  refine ⟨s, rings_string hs, ?_, ?_⟩
  · by_contra hb; rw [if_neg hb] at hg; exact absurd hg (not_lt.2 le_self_add)
  · rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num), mul_comm]
    exact (lt_of_le_of_lt le_add_self hg).le
theorem rounded_zero : rounded Θ (cen Q0 0) = 0 := by
  rw [cen_self (by rw [size_eq_zero.2 rfl]; norm_num)]
  simpa using rounded_add (b := Θ) 0 0 (by rw [size_eq_zero.2 rfl]; norm_num)
theorem pos_zero (N : ℕ) : pos N 0 = 0 := ext_co fun i _ => by rw [co_pos_eq, co_zero, Int.zero_emod]
theorem first_zero {G : Setup} (D : Scene G) (x : FirstDraws G) (hw : x.w = 0) (he : x.e = 0) (l : Relation G)
    (hl : (∃ i e, l = .ua i e) ∨ ∃ g, l = .ub g) : D.first x 0 (.line l) = 0 := by
  have hp : D.plain 0 l = 0 := by simpa using plain_mul D (In_zero (d := 128) (by norm_num)) 0 l
  have h : pos Q0 (D.plain x.w l + x.e l + (0 : Moulin.Engine.Field G → O) (.line l)) = 0 := by
    rw [hw, he, hp, Pi.zero_apply, Pi.zero_apply, add_zero, add_zero, pos_zero]
  rcases hl with ⟨i, e, rfl⟩ | ⟨g, rfl⟩ <;> exact h
theorem first_null {G : Setup} (D : Scene G) (l : Relation G) (hl : (∃ i e, l = .ua i e) ∨ ∃ g, l = .ub g) :
    D.first (plainTape (G := G) 0 0).x 0 (.line l) = 0 :=
  first_zero D _ (funext fun p => by cases p <;> first | rfl | exact Int.cast_zero) rfl l hl
theorem reads (hN : Nulls) (s : Crs four) {V m : Moulin.Engine.Field four → O} (hub : ∀ g, V (.line (.ub g)) = m (.line (.ub g)))
    (hua : ∀ e, V (.line (.ua 1 e)) = 0) : (first s).Reads 0 V m (0, 0) := by
  let x := (plainTape (G := four) 0 0).x
  have hS : ((first s).t.old \ four.C) = {0, 1} := sdiff_empty
  have hC : (first s).t.old ∩ four.C = ∅ := inter_empty _
  have he : ({0, 1} : Finset (Party four)).erase 0 = {1} := by decide
  refine ⟨0, fun _ => x, fun i => if i = 0 then m else (first s).first x, ⟨fun _ _ _ =>
    ⟨In_zero (by norm_num), In_zero (by norm_num)⟩, fun g => by rw [hC]; simp⟩, fun c hc => by simp [hC] at hc, ?_,
    if_pos rfl, fun i hi => ?_⟩
  · have hk (g : Fin 32) : rounded Θ (cen Q0 (V (.line (.ub g)) - (m (.line (.ub g)) +
        (first s).first x 0 (.line (.ub g))) - 0)) = 0 := by
      rw [hub, first_null _ _ (.inr ⟨g, rfl⟩)]; simpa using rounded_zero
    have h0 (n : ℕ) : nth (fun _ : Fin 32 => (0 : O)) n = 0 := by unfold nth; split_ifs <;> rfl
    simp only [readKeys, hS, hC, he, sum_empty, sum_singleton, sum_pair (show (0 : Party four) ≠ 1 by decide), if_true,
      if_neg (show (1 : Party four) ≠ 0 by decide), hk, h0, mul_zero, sum_const_zero, zero_add]
    simp [x, plainTape]
  · rw [hS, he, mem_singleton] at hi
    subst hi
    refine ⟨(hN four 1 0 rfl 0 (by simp)).2, if_neg (by decide), fun e => ?_⟩
    rw [hua]
    exact (first_null _ _ (.inl ⟨1, e, rfl⟩)).symm.trans (congrFun (if_neg (by decide)).symm _)
end MoulinUnaided.Engine.Witness.Ctl
