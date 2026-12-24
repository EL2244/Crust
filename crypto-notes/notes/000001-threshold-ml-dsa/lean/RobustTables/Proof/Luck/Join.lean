import RobustTables.Proof.Luck.Flat
import RobustTables.Proof.Sound.Paths

/-! # Progress from its parts -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open MoulinCores (bits)
open scoped ENNReal
namespace Join

section General
variable {Z α β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {P : Z → Prop}
/-- If the cells that are drawn have sure values, all cells are fixed. -/
theorem mixed_sure {g g' : (z : Z) → V z} (hP : ∀ z, P z → g' z = g z) (hν : ∀ z, ¬ P z → ν z = .pure (g' z)) (c : Prog Z V α) (T : Tab V)
    (hT : ∀ z v, T z = some v → v = g' z) : (lawWith (mixed ν P g) c T).map Prod.fst = fixed g' c := by
  induction c generalizing T with
  | ret a => exact PMF.pure_map _ _
  | draw l k ih => simp only [lawWith, fixed, PMF.map_bind, fun b => ih b T hT]
  | ask x k ih =>
    simp only [lawWith, fixed]
    by_cases h : P x
    · rw [mixed_fixed ν P g h, PMF.pure_bind, hP x h]; exact ih _ T hT
    · cases e : T x with
      | some v => rw [mixed_some ν P g h e, PMF.pure_bind, ← hT x v e]; exact ih _ T hT
      | none =>
        rw [mixed_none ν P g h e, hν x h, PMF.pure_map, PMF.pure_bind]
        refine ih _ (update T x (some (g' x))) fun z v hz => ?_
        by_cases a : z = x
        · subst a; rw [update_self] at hz; exact (Option.some.inj hz).symm
        · rw [update_of_ne a] at hz; exact hT z v hz
/-- A bound by a sum, for all whole tables with the sure values. -/
theorem lazy_le_sum_sure [∀ z, Countable (V z)] {ι : Type} (I : Finset ι) (f : (z : Z) → V z) (hν : ∀ z, ¬ P z → ν z = .pure (f z)) (c : Prog Z V α)
    (c' : ι → Prog Z V β) (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞)
    (h : ∀ g, (∀ z, ¬ P z → g z = f z) → mean (fixed g c) F ≤ ∑ i ∈ I, mean (fixed g (c' i)) F') :
    mean (lazy ν c fun _ => none) F ≤ ∑ i ∈ I, mean (lazy ν (c' i) fun _ => none) F' := by
  have e {γ : Type} (c : Prog Z V γ) : (lazy ν c fun _ => none) = lazy ν (Prod.fst <$> c.serve (passes ν P) fun _ => none) fun _ => none := by
    rw [lazy_passes]; simp
  rw [e c, sum_congr rfl fun i _ => by rw [e (c' i)]]
  refine lazy_le_sum_of_fixed ν I _ _ _ _ fun g => ?_
  have e' {γ : Type} (c : Prog Z V γ) : fixed g (Prod.fst <$> c.serve (passes ν P) fun _ => none) = fixed (fun z => if P z then g z else f z) c := by
    rw [← mixed_sure (ν := ν) (P := P) (g := g) (fun z h => if_pos h) (fun z h => by rw [if_neg h, hν z h]) c (fun _ => none) (by simp), ← fixed_passes,
      ← bind_pure_comp, fixed_bind]
    rfl
  simp only [e']
  exact h _ fun z hz => if_neg hz
end General

variable {p : Profile} {X : Firm p}
/-- The cells beside those of `H`. -/
def Beside : Cell X → Prop | .inl (.inl (.inl _)) => False | _ => True
/-- Functions with `H` at its cells. -/
def sure (H : Bytes → Out) (ν : Shares → PMF Pair) : X.Fixed
  | .inl (.inl (.inl z)) => H z
  | z => (cellLaw H ν z).support_nonempty.choose
end Join
open Join

theorem union_of (copy : Sound.Copy) (steady : Sound.Steady) : Sound.Union := by
  intro p X C C' Z Q ε H ν key next n fine
  rw [← mean_ind]
  simp only [ends, chance, flat, ← mean_ind_true]
  refine lazy_le_sum_sure (P := Beside) univ (sure H ν) (fun z hz => ?_) _ _ _ _ fun g hg => ?_
  · rcases z with ((z | z) | z) | z <;> first | rfl | exact (hz trivial).elim
  have hH : H = fun x => g (.inl (.inl (.inl x))) := funext fun x => (hg (.inl (.inl (.inl x))) id).symm
  rw [← (copy p X C Z Q next n).1, played_eq, serve_map, ← played_eq]
  simp only [fixed_bind, bind_map_left, mean_bind]
  rw [← mean_sum]
  refine mean_mono _ fun r hr => ?_
  by_cases h : ∀ i, False ∈ (fixed g (lucky C C' key r i)).support
  · refine (mean_le _ fun m hm => ?_).trans zero_le
    exact (mean_pure _ _).le.trans (ind_neg fun e => e (hH ▸ steady p X C C' Z Q ε g key next n fine r hr h m hm)).le
  · obtain ⟨i, hi⟩ := not_forall.1 h
    refine (mean_le_one _ fun m => mean_ind_le_one _ _).trans (le_trans (le_mean _ fun a ha => ?_)
      (single_le_sum (f := fun i => mean (fixed g (lucky C C' key r i)) ind) (fun _ _ => zero_le) (mem_univ i)))
    exact (ind_pos (by_contra fun e => hi (eq_false e ▸ ha))).ge

theorem join : Sound.Join := by
  intro copy union tag keys row lane leaf p X C C' Z Q ε H ν key next n h h' m fine calls
  have c := (copy p X C Z Q next n).2 h h' m calls
  have hε : 0 ≤ ε := le_trans (by unfold bits; positivity) fine.ok.salts
  have b (x : ℝ) : 0 ≤ bits x := by unfold bits; positivity
  refine (union p X C C' Z Q ε H ν key next n fine).trans ?_
  rw [Fin.sum_univ_five]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (tag p X C C' Z Q ε H ν key next n h h' m fine c) (keys p X C C' Z Q ε H ν key next n h h' m fine c))
    (row p X C C' Z Q ε H ν key next n h h' m fine c)) (lane p X C C' Z Q ε H ν key next n h h' m fine c)) (leaf p X C C' Z Q ε H ν key next n h h' m fine c)).trans ?_
  have := b 127; have := b 511
  rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add] <;> try positivity
  refine ENNReal.ofReal_le_ofReal ?_
  have e : bits 511 ≤ bits 510 := by unfold bits; gcongr <;> norm_num
  have : ((h' : ℝ) + 1) ^ 2 * bits 511 ≤ (h' + 1) ^ 2 * bits 510 := by gcongr
  have : 0 ≤ ((h' : ℝ) + m) * ε := by positivity
  unfold slip; linarith

end RobustTables.Luck
