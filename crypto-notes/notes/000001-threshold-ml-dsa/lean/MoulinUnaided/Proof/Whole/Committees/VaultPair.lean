import MoulinUnaided.Proof.Whole.Committees.VaultPairRun
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Pair
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} {T : Kinds} {N : Hosts G} (H : Bytes → Out)

theorem mean_flat_one {ι α : Type} [Fintype ι] [d : DecidableEq ι] [Fintype α] [Nonempty α] (i : ι) (g : α → ℝ≥0∞) :
    mean (unif (ι → α)) (fun m => g (m i)) = mean (unif α) g := by
  obtain rfl : d = fun _ _ => propDecidable _ := Subsingleton.elim _ _
  rw [mean_flat_update i]
  simp only [update_self, mean_const]
theorem mean_flat_two {ι α : Type} [Fintype ι] [d : DecidableEq ι] [Fintype α] [Nonempty α] {i j : ι} (hij : i ≠ j)
    (g : α → α → ℝ≥0∞) :
    mean (unif (ι → α)) (fun m => g (m i) (m j)) = mean (unif α) fun a => mean (unif α) fun b => g a b := by
  obtain rfl : d = fun _ _ => propDecidable _ := Subsingleton.elim _ _
  rw [mean_flat_update i]
  simp only [update_self, update_of_ne hij.symm]
  rw [mean_comm]
  refine mean_congr _ fun a _ => ?_
  rw [mean_flat_update j]
  simp only [update_self, mean_const]
variable (K : Kem) (f : Public N → Prf G T) (D : Caller N T)
def tabOf (km : (Host N → Bytes × Bytes) × (Slot N → Block)) (s : Slot N) : Bytes := (table K (km.1 · |>.1) km.2 s).1
theorem setup_law (g : (Host N → Bytes × Bytes) × (Slot N → Block) → ℝ≥0∞) : mean (distM H (setup (N := N) K)) g =
    mean (unif (Host N → Wide)) fun w => mean (unif (Slot N → Block)) fun m => g (K.gen ∘ w, m) := by
  unfold setup
  simp only [lawM_bind, lawM_unif, mean_bind, lawM_pure, mean_pure]
theorem clash_pair (s s' : Slot N) (hs : s ≠ s') (hh : s.1 = s'.1) :
    mean (distM H (setup (N := N) K)) (fun km => if tabOf K km s = tabOf K km s' then 1 else 0) = .ofReal K.clash := by
  let g (w : Wide) (a b : Block) : ℝ≥0∞ := if (K.enc (K.gen w).1 a).1 = (K.enc (K.gen w).1 b).1 then 1 else 0
  have e (w : Host N → Wide) (m : Slot N → Block) : (if tabOf K (K.gen ∘ w, m) s = tabOf K (K.gen ∘ w, m) s' then 1 else 0) =
      g (w s.1) (m s) (m s') := by
    refine if_congr ?_ rfl rfl
    simp only [tabOf, table, Function.comp_apply]
    rw [← hh]
  rw [setup_law]
  simp only [e]
  rw [mean_congr _ fun w _ => mean_flat_two hs (g (w s.1)),
    mean_flat_one s.1 fun w => mean (unif Block) fun a => mean (unif Block) fun b => g w a b]
  unfold Kem.clash
  rw [PrM_eq, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun b => by split <;> simp))]
  simp only [lawM_bind, lawM_unif, lawM_pure, mean_bind, mean_pure, decide_eq_true_eq, g]
theorem clash_le : mean (distM H (setup (N := N) K)) (fun km => if Apart (tabOf K km) then 0 else 1) ≤
    #{p : Slot N × Slot N | place p.1 < place p.2 ∧ p.1.1 = p.2.1} * ENNReal.ofReal K.clash := by
  set S := ({p : Slot N × Slot N | place p.1 < place p.2 ∧ p.1.1 = p.2.1} : Finset _)
  have hle (km : (Host N → Bytes × Bytes) × (Slot N → Block)) : (if Apart (tabOf K km) then 0 else 1 : ℝ≥0∞) ≤
      ∑ p ∈ S, if tabOf K km p.1 = tabOf K km p.2 then 1 else 0 := by
    split_ifs with hA
    · exact bot_le
    · unfold Apart at hA; push Not at hA
      obtain ⟨s, s', hh, ht, hne⟩ := hA
      have hp : place s ≠ place s' := fun e => hne ((Fintype.equivFin _).injective (Fin.ext (by simpa [place] using e)))
      rcases lt_or_gt_of_ne hp with hl | hl
      · exact (le_of_eq (by rw [if_pos ht])).trans (single_le_sum (f := fun p : Slot N × Slot N =>
          if tabOf K km p.1 = tabOf K km p.2 then (1 : ℝ≥0∞) else 0) (fun _ _ => bot_le)
          (mem_filter.2 ⟨mem_univ (s, s'), hl, hh⟩))
      · exact (le_of_eq (by rw [if_pos ht.symm])).trans (single_le_sum (f := fun p : Slot N × Slot N =>
          if tabOf K km p.1 = tabOf K km p.2 then (1 : ℝ≥0∞) else 0) (fun _ _ => bot_le)
          (mem_filter.2 ⟨mem_univ (s', s), hl, hh.symm⟩))
  refine (mean_mono _ fun km _ => hle km).trans ?_
  rw [mean_sum, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hl, hh⟩ := (mem_filter.1 hp).2
  exact (clash_pair H K p.1 p.2 (fun e => by rw [e] at hl; exact lt_irrefl _ hl) hh).le
variable {K f D} in
theorem lazy_eq : lazy K f H D 1 = (mean (distM H (setup (N := N) K)) fun km =>
    wins H (f (km.1 · |>.1)) (tabOf K km) (random K (km.1 · |>.2)) 1 (D (km.1 · |>.1) (tabOf K km)) Vault.empty fun _ => none).toReal := by
  unfold lazy; rw [PrM_eq, lawM_bind, mean_bind]
  rfl
variable {K f D} in
theorem named_eq : named K f H D = (mean (distM H (setup (N := N) K)) fun km =>
    wins H (f (km.1 · |>.1)) (tabOf K km) (drawing K (f (km.1 · |>.1)) (km.1 · |>.2)) 2 (D (km.1 · |>.1) (tabOf K km)) Vault.empty
      (fun _ => none, fun _ => none)).toReal := by
  unfold named; rw [PrM_eq, lawM_bind, mean_bind]
  rfl
theorem hopPair : HopPair := by
  intro G T N K f H D
  rw [lazy_eq, named_eq]
  set S := ({p : Slot N × Slot N | place p.1 < place p.2 ∧ p.1.1 = p.2.1} : Finset _)
  set w₁ := fun km : (Host N → Bytes × Bytes) × (Slot N → Block) =>
    wins H (f (km.1 · |>.1)) (tabOf K km) (random K (km.1 · |>.2)) 1 (D (km.1 · |>.1) (tabOf K km)) Vault.empty fun _ => none
  set w₂ := fun km : (Host N → Bytes × Bytes) × (Slot N → Block) =>
    wins H (f (km.1 · |>.1)) (tabOf K km) (drawing K (f (km.1 · |>.1)) (km.1 · |>.2)) 2 (D (km.1 · |>.1) (tabOf K km))
      Vault.empty (fun _ => none, fun _ => none)
  have hb (km) : w₁ km ≤ w₂ km + if Apart (tabOf K km) then 0 else 1 := by
    split_ifs with hA
    · exact (wins_rel (H := H) hA _ rel_init).trans le_self_add
    · exact (wins_le ..).trans le_add_self
  have h2 : mean (distM H (setup (N := N) K)) w₂ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => wins_le ..)
  have h3 : (#S : ℝ≥0∞) * ENNReal.ofReal K.clash ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  calc (mean (distM H (setup (N := N) K)) w₁).toReal
      ≤ (#S * ENNReal.ofReal K.clash + mean (distM H (setup (N := N) K)) w₂).toReal := by
        refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h3, h2⟩) ((mean_mono _ fun km _ => hb km).trans ?_)
        rw [mean_add, add_comm]
        exact add_le_add_left (clash_le H K) _
    _ = #S * K.clash + (mean (distM H (setup (N := N) K)) w₂).toReal := by
        rw [ENNReal.toReal_add h3 h2, ENNReal.toReal_mul, ENNReal.toReal_natCast,
          ENNReal.toReal_ofReal (by unfold Kem.clash PrM; exact ENNReal.toReal_nonneg)]
end MoulinUnaided.Whole.Pairwise.OnHosts.Pair
