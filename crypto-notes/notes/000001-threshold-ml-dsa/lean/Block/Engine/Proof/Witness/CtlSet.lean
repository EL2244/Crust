import Block.Engine.Proof.FactsMaps
import Block.Engine.Proof.KerTop
import Block.Engine.Proof.RunLaw
import Block.Engine.Proof.Tail
import Block.Engine.Proof.Witness.CtlShape
import MoulinUnaided.Proof.EngineWitness.CtlSet
open _root_.Common Moulin.Base MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (In_zero)
export MoulinUnaided.Engine (Witness.Ctl.exists_lt_one Witness.Ctl.four Witness.Ctl.four_ok Witness.Ctl.head_zero
  Witness.Ctl.inv_pow_le Witness.Ctl.on_zero Witness.Ctl.pos_zero Witness.Ctl.rounded_zero Witness.Ctl.tail_le)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal

def task : Task four := ⟨.batch {0, 1} 0 0 238⟩
def first (s : Crs four) : Scene four := ⟨s, task, lay, 0, 0, 0, 0⟩
theorem task_ok : task.Ok := by
  refine ⟨nofun, ?_, ?_, rfl⟩
  · show ({0, 1} : Finset (Party four)) ⊆ four.on 0; rw [on_zero]
  · show 2 ≤ #({0, 1} : Finset (Party four)); decide
theorem first_old (s : Crs four) : (first s).t.old = {0, 1} := rfl
theorem start_ok {s : Crs four} (hs : s.Rings) : (first s).Ok 0 :=
  ⟨four_ok, task_ok, lay_fits rfl, head_zero (by simp [first, task, Task.old]), rfl, hs⟩
theorem start_least (s : Crs four) : ∀ i ∈ (first s).t.old, (0 : Party four) ≤ i := fun i _ => Fin.zero_le i
theorem start_T (s : Crs four) : (first s).T = 2 := by
  show #({0, 1} : Finset (Party four)) = 2; decide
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
theorem first_zero {G : Setup} (D : Scene G) (x : FirstDraws G) (hw : x.w = 0) (he : x.e = 0) (l : Relation G)
    (hl : (∃ i e, l = .ua i e) ∨ ∃ g, l = .ub g) : D.first x 0 (.line l) = 0 := by
  have hp : D.plain 0 l = 0 := by simpa using plain_mul D (In_zero (d := 128) (by norm_num)) 0 l
  have h : pos Q0 (D.plain x.w l + x.e l + (0 : Field G → O) (.line l)) = 0 := by
    rw [hw, he, hp, Pi.zero_apply, Pi.zero_apply, add_zero, add_zero, pos_zero]
  rcases hl with ⟨i, e, rfl⟩ | ⟨g, rfl⟩ <;> exact h
theorem first_null {G : Setup} (D : Scene G) (l : Relation G) (hl : (∃ i e, l = .ua i e) ∨ ∃ g, l = .ub g) :
    D.first (plainTape (G := G) 0 0).x 0 (.line l) = 0 :=
  first_zero D _ (funext fun p => by cases p <;> first | rfl | exact Int.cast_zero) rfl l hl
theorem reads (hN : Nulls) (s : Crs four) {V m : Field four → O} (hub : ∀ g, V (.line (.ub g)) = m (.line (.ub g)))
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
    refine ⟨(hN four 1 _ 0 rfl 0 (by simp)).2, if_neg (by decide), fun e => ?_⟩
    rw [hua]
    exact (first_null _ _ (.inl ⟨1, e, rfl⟩)).symm.trans (congrFun (if_neg (by decide)).symm _)
end MoulinBlock.Engine.Witness.Ctl
