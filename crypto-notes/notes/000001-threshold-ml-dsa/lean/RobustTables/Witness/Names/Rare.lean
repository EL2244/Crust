import RobustTables.Witness.Names.Plan
import RobustTables.Proof.Luck

/-! # What holds on each run that meets no luck holds but for the terms of progress -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Luck Luck.Join Sound
open MoulinCores (bits)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Z : X.Cheats} {Q : ℕ} {ε : ℝ} {H : Bytes → Out} {ν : Shares → PMF Pair} {key : Key}
  {next : Books p → Turn p} {n h h' m : ℕ}

/-- The five lucky events together have a chance under the bound of progress. -/
theorem luck_le (fine : X.Fine C C' ε) (calls : (together C Z Q next n).Calls h h' m) : ∑ i, chance C Z C' key Q H ν next n i ≤ .ofReal (X.slip ε h' m) := by
  have c := (copy p X C Z Q next n).2 h h' m calls
  have hε : 0 ≤ ε := le_trans (by unfold bits; positivity) fine.ok.salts
  have b (x : ℝ) : 0 ≤ bits x := by unfold bits; positivity
  rw [Fin.sum_univ_five]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (rareTag_of keeps timely logged p X C C' Z Q ε H ν key next n h h' m fine c)
    (rareKey_of (keysShut_of aheadStep afterStep) logged p X C C' Z Q ε H ν key next n h h' m fine c))
    (rareRow_of keeps timely logged p X C C' Z Q ε H ν key next n h h' m fine c)) (rareLane_of keeps keepsNet twice logged p X C C' Z Q ε H ν key next n h h' m fine c))
    (rareLeaf_of logged p X C C' Z Q ε H ν key next n h h' m fine c)).trans ?_
  have := b 127; have := b 511
  rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add] <;> try positivity
  refine ENNReal.ofReal_le_ofReal ?_
  have e : bits 511 ≤ bits 510 := by unfold bits; gcongr <;> norm_num
  have : ((h' : ℝ) + 1) ^ 2 * bits 511 ≤ (h' + 1) ^ 2 * bits 510 := by gcongr
  have : 0 ≤ ((h' : ℝ) + m) * ε := by positivity
  unfold slip; linarith

/-- **From runs to chances.** Let a property hold at the end of each run under fixed functions that meets no luck. Then it fails with a chance under the bound of progress. -/
theorem rare_of_runs (fine : X.Fine C C' ε) (calls : (together C Z Q next n).Calls h h' m) (P : (Books p × X.Net Z.σ) × X.State × (Name → p.Party → Sent) → Prop)
    (hP : ∀ (g : X.Fixed) B (u : Both' Z) y, H = g.hash → Runs' C C' Q key g Z (coordinator' X Q next n) ({ own := Z.start }, {}, {}, {}) B u →
      Firm.Sound C next H key B u.1 u.2 y → (∀ x ∈ B.given, y x.attempt = g.honest C' key u.2.1 u.2.2.2 x.attempt) → P ((B, u.1), u.2, y)) :
    mean (ends C Z C' Q H ν key next n) (fun r => ind (¬ P r)) ≤ .ofReal (X.slip ε h' m) := by
  refine le_trans ?_ (luck_le (H := H) (ν := ν) (key := key) fine calls)
  simp only [ends, chance, flat, ← mean_ind_true]
  refine lazy_le_sum_sure (P := Join.Beside) univ (sure H ν) (fun z hz => ?_) _ _ _ _ fun g hg => ?_
  · rcases z with ((z | z) | z) | z <;> first | rfl | exact (hz trivial).elim
  have hH : H = fun x => g (.inl (.inl (.inl x))) := funext fun x => (hg (.inl (.inl (.inl x))) id).symm
  rw [← (copy p X C Z Q next n).1, played_eq, serve_map, ← played_eq]
  simp only [fixed_bind, bind_map_left, mean_bind]
  rw [← mean_sum]
  refine mean_mono _ fun r hr => ?_
  by_cases h : ∀ i, False ∈ (fixed g (lucky C C' key r i)).support
  · refine (mean_le _ fun y hy => ?_).trans zero_le
    exact (mean_pure _ _).le.trans (ind_neg fun e => e (hP g r.1.1 (r.1.2.1, r.2) y hH (unlucky p X C C' Z Q ε g key next n fine r hr h)
      (hH ▸ steady p X C C' Z Q ε g key next n fine r hr h y hy) fun x hx => Session.mem_honestly hy _ (List.mem_map_of_mem hx))).le
  · obtain ⟨i, hi⟩ := not_forall.1 h
    refine (mean_le_one _ fun m => mean_ind_le_one _ _).trans (le_trans (le_mean _ fun a ha => ?_)
      (single_le_sum (f := fun i => mean (fixed g (lucky C C' key r i)) ind) (fun _ _ => zero_le) (mem_univ i)))
    exact (ind_pos (by_contra fun e => hi (eq_false e ▸ ha))).ge

end RobustTables.Witness.Names
