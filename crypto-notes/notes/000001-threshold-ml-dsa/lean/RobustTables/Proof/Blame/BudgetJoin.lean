import RobustTables.Proof.Blame.BudgetRare
import RobustTables.Proof.Luck.Join

/-! # Progress within a budget from its parts -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open Luck Luck.Join
open MoulinCores (bits)
open scoped ENNReal

/-- An end within the budget is sound but for the five tests. -/
theorem union_at (copy : Sound.Copy) (steady : Sound.Steady) {p : Profile} {X : Firm p} {C C' : Finset p.Party} (Z : X.Cheats) (Q : ℕ) {ε : ℝ} (H : Bytes → Out)
    (ν : Shares → PMF Pair) (key : Key) (next : Books p → Turn p) (n : ℕ) (b : Count) (fine : X.Fine C C' ε) :
    mean (lazy (cellLaw H ν) (idealRun C C' Q key H Z next n) fun _ => none) (fun r => ind (r.1 ∧ r.2 ≤ b)) ≤ ∑ i, chanceAt C C' Q key Z next n H ν b i := by
  simp only [chanceAt]
  refine lazy_le_sum_sure (P := Beside) univ (sure H ν) (fun z hz => ?_) _ _ _ _ fun g hg => ?_
  · rcases z with ((z | z) | z) | z <;> first | rfl | exact (hz trivial).elim
  have hH : H = fun x => g (.inl (.inl (.inl x))) := funext fun x => (hg (.inl (.inl (.inl x))) id).symm
  let φ (r : (Books p × X.Net Z.σ × X.Log) × X.State) : ℝ≥0∞ := mean (fixed g (honestly C' key r.2.1 r.2.2.2 (r.1.1.given.map (·.attempt))))
    fun m => ind (¬ Firm.Sound C next H key r.1.1 r.1.2.1 r.2 m)
  have one := counted_le (fee := moveFee) (h := fun x s => fixed g (host C C' Q key x s)) (noted C Z Q next n) 0 b ({}, {}, {}) φ
  rw [zero_add, ← fixed_serve, ← fixed_serve, ← played_eq, ← played_eq] at one
  refine le_trans (le_of_eq ?_) (one.trans ?_)
  · rw [idealRun, ← (copy p X C Z Q next n).1, serve_map, played_eq, serve_map, ← played_eq]
    simp only [fixed_bind, bind_map_left, mean_bind]
    refine mean_congr _ fun r _ => ?_
    split
    · next e => exact mean_congr _ fun m _ => (mean_pure _ _).trans (congrArg ind (propext (and_iff_left e)))
    · next e => exact le_antisymm (mean_le _ fun m _ => mean_le _ fun y hy => (ind_neg fun k => e (mem_fixed_pure.1 hy ▸ k).2).le) zero_le
  simp only [fixed_bind, mean_bind]
  rw [← mean_sum]
  refine mean_mono _ fun r hr => ?_
  obtain ⟨_ | a, s⟩ := r
  · exact zero_le
  have hr' : (a, s) ∈ (fixed g (played C C' Q key (noted C Z Q next n))).support := by
    rw [played_eq] at hr ⊢; exact mem_fixed_cut hr rfl
  by_cases h : ∀ i, False ∈ (fixed g (lucky C C' key (a, s) i)).support
  · refine (mean_le _ fun m hm => ?_).trans zero_le
    exact (ind_neg fun e => e (hH ▸ steady p X C C' Z Q ε g key next n fine _ hr' h m hm)).le
  · obtain ⟨i, hi⟩ := not_forall.1 h
    refine (mean_ind_le_one _ _).trans (le_trans (le_mean _ fun a ha => ?_)
      (single_le_sum (f := fun i => mean (fixed g (lucky C C' key (a, s) i)) ind) (fun _ _ => zero_le) (mem_univ i)))
    exact (ind_pos (by_contra fun e => hi (eq_false e ▸ ha))).ge

theorem budget_of (shut : KeysShut) (copy : Sound.Copy) (steady : Sound.Steady) (timely : Sound.Timely) (twice : Sound.Twice) (hk : Sound.Keeps)
    (hn : Sound.KeepsNet) (hl : LoggedAt) : Budget := by
  intro p X C C' Z Q ε H ν key next n h h' m fine
  have hε : 0 ≤ ε := le_trans (by unfold bits; positivity) fine.ok.salts
  have b (x : ℝ) : 0 ≤ bits x := by unfold bits; positivity
  refine (union_at copy steady Z Q H ν key next n _ fine).trans ?_
  rw [Fin.sum_univ_five]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (tagAt_of hk timely hl p X C C' Z Q ε H ν key next n h h' m fine)
    (keyAt_of shut hl p X C C' Z Q ε H ν key next n h h' m fine)) (rowAt_of hk timely hl p X C C' Z Q ε H ν key next n h h' m fine))
    (laneAt_of hk hn twice hl p X C C' Z Q ε H ν key next n h h' m fine)) (leafAt_of hl p X C C' Z Q ε H ν key next n h h' m fine)).trans ?_
  have := b 127; have := b 511
  rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add] <;> try positivity
  refine ENNReal.ofReal_le_ofReal ?_
  have e : bits 511 ≤ bits 510 := by unfold bits; gcongr <;> norm_num
  have : ((h' : ℝ) + 1) ^ 2 * bits 511 ≤ (h' + 1) ^ 2 * bits 510 := by gcongr
  have : 0 ≤ ((h' : ℝ) + m) * ε := by positivity
  unfold slip; linarith

end RobustTables.Blame
