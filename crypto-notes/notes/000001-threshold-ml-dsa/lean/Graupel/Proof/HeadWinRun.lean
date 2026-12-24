import Graupel.Proof.GLawGVGPlanA
import Graupel.Proof.GPlanHead
import Graupel.Proof.HeadSpec
open Graupel.Rejection
namespace Graupel.Proof.Head.Win
open Finset Mldsa.LawG.VG Mldsa.LawG.VG.VgplanP

def evenCheck (bound : ℕ) : Bool := (List.range 4096).all fun i =>
  decide (4096 * planMask i ≤ i * 349707832321 + bound) && decide (i * 349707832321 ≤ 4096 * planMask i + bound)
def first (g : ℕ) : ℕ := 128 * ((g + 27) % 32) + 127
def lowest (g : ℕ) : ℤ := ((rangeEdge g : ℤ) - planMask (first g) - 7661000000) % 349707832321
def startCheck (lo hi : ℤ) : Bool := (List.range 32).all fun g =>
  decide (lo ≤ lowest g) && decide (lowest g + rangeEdge (g + 1) - 1 - rangeEdge g ≤ hi)
theorem even_ok : evenCheck 8192 = true := by decide +kernel
theorem start_ok : startCheck 36137856928 47506772152 = true := by decide +kernel

theorem even_fact {i : ℕ} (h : i < 4096) :
    4096 * planMask i ≤ i * 349707832321 + 8192 ∧ i * 349707832321 ≤ 4096 * planMask i + 8192 := by
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.1 even_ok i (List.mem_range.2 h)
theorem start_fact {g : ℕ} (h : g < 32) :
    36137856928 ≤ lowest g ∧ lowest g + rangeEdge (g + 1) - 1 - rangeEdge g ≤ 47506772152 := by
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.1 start_ok g (List.mem_range.2 h)

def index (g j : ℕ) : ℕ := (first g + 4096 - j) % 4096
def step (g j : ℕ) : ℤ := (planMask (first g) : ℤ) - planMask (index g j) + if first g < j then 349707832321 else 0
theorem step_near (g : ℕ) {j : ℕ} (h : j < 2688) : |4096 * step g j - j * 349707832321| ≤ 16384 := by
  have a := even_fact (i := first g) (by unfold first; omega)
  have b := even_fact (i := index g j) (Nat.mod_lt _ (by norm_num))
  have c : first g < 4096 := by unfold first; omega
  have d : index g j = (first g + 4096 - j) % 4096 := rfl
  rw [step, abs_le]
  split_ifs <;> omega
theorem step_zero (g : ℕ) : step g 0 = 0 := by
  have d : index g 0 = first g := by unfold index first; omega
  rw [step, d, if_neg (Nat.not_lt_zero _), sub_self, add_zero]
theorem accept (l i : ℕ) : planAccepts 36052479040 282000000000 7661000000 l i = true ↔
    5 ≤ (rangeGroup l + 32 - i / 128) % 32 ∧ (rangeGroup l + 32 - i / 128) % 32 ≤ 25 := by
  rw [planAccepts, Plan.window_eq _ (Nat.mod_lt _ (by norm_num)), decide_eq_true_eq]
theorem wrap {l e m n x d : ℤ} (hx : x = (e - m - 7661000000) % 349707832321)
    (hd : d = m - n + 0 ∨ d = m - n + 349707832321) (h0 : 0 ≤ x + l - e + d) (h1 : x + l - e + d < 349707832321) :
    x + l - e + d = (l - n - 7661000000) % 349707832321 := by omega
end Graupel.Proof.Head.Win

namespace Graupel.Proof.Head
open Graupel.Proof.Head.Win Finset Mldsa.LawG.VG Mldsa.LawG.VG.VgplanP
theorem run_ok : Run := by
  intro l hl
  obtain ⟨g1, g2, g3⟩ := group_edge (l := l) hl
  obtain ⟨s1, s2⟩ := start_fact g1
  refine ⟨lowest (rangeGroup l) + l - rangeEdge (rangeGroup l), step (rangeGroup l), by omega, by omega, step_zero _,
    fun j hj => step_near _ hj, fun f => ?_⟩
  refine (Fin.sum_univ_eq_sum_range (fun i => if planAccepts 36052479040 282000000000 7661000000 l i = true then
    f (((l : ℤ) - planMask i - 7661000000) % 349707832321) else 0) 4096).trans ?_
  simp only [accept]
  rw [← sum_filter]
  generalize rangeGroup l = g at *
  symm
  refine sum_nbij' (index g) (index g) (fun j hj => ?_) (fun i hi => ?_) (fun j hj => ?_) (fun i hi => ?_) fun j hj => ?_
  · simp only [mem_filter, mem_range, index, first] at hj ⊢; omega
  · simp only [mem_filter, mem_range, index, first] at hi ⊢; omega
  · simp only [mem_range, index, first] at hj ⊢; omega
  · simp only [mem_filter, mem_range, index, first] at hi ⊢; omega
  · have hj := mem_range.1 hj
    have a := abs_le.1 (step_near g hj)
    have z := step_zero g
    refine congrArg f (wrap (m := planMask (first g)) rfl (by unfold step; split_ifs; exacts [.inr rfl, .inl rfl]) ?_ ?_)
    all_goals
      generalize lowest g = x at *
      generalize step g = O at *
      rcases j with _ | j <;> omega
end Graupel.Proof.Head
