import Rime.Proof.Figures.Even
import Rime.Proof.Figures.Rows
open Common
noncomputable section
namespace Rime.Constants
open Finset Shared.Games
open scoped ENNReal
def Met : Prop := (∃ N : Pair, N ≠ 0 ∧ ∀ s nb, Checked s nb → keyCheck nb s.nom s.lam s.off N) ∧ (∃ A, Good A) ∧ (∃ g, EvenTable g) ∧ ∃ c, Picked c
def unit : Pair := (fun i => if i = 0 then 1 else 0, 0)
theorem gram_unit (m : Fin 256) : gram unit m = if m = 0 then 1 else 0 := by
  have z : ∀ b, times 0 b m = 0 := fun b => by simp [times]
  have p0 : part (n := 5) unit.1 0 = fun k => if k = 0 then 1 else 0 := funext fun k => by
    simp only [part, unit, Fin.ext_iff, finProdFinEquiv_apply_val, Fin.val_zero, mul_zero, add_zero]
  have p1 : ∀ l : Fin 5, l ≠ 0 → part (n := 5) unit.1 l = 0 := fun l hl => funext fun k => by
    have : l.val ≠ 0 := fun e => hl (Fin.ext e)
    simp only [part, unit, Pi.zero_apply, Fin.ext_iff, finProdFinEquiv_apply_val, Fin.val_zero]
    exact if_neg (by omega)
  have p2 : ∀ l : Fin 6, part (n := 6) unit.2 l = 0 := fun l => rfl
  unfold gram
  rw [sum_eq_single 0 (fun l _ hl => by rw [p1 l hl, z]) (by simp), p0, sum_eq_zero fun l _ => by rw [p2, z]]
  unfold times
  rw [sum_eq_single 0 (fun e _ he => by simp [conj, he]) (by simp)]
  simp [conj]
theorem step_flat (a : Vector ℤ 128) (h : ∀ m : Fin 128, m ≠ 0 → a[m] = 0) (b : ℤ) (k : ℕ) :
    mgfStep (a, b, true) k = (.ofFn fun _ => 0, b + (k - 1), true) := by
  have hv : (Vector.ofFn fun m : Fin 128 => if m = 0 then 0 else max (-2 ^ 27) (min a[m] (2 ^ 27))) = .ofFn fun _ => (0 : ℤ) := by
    congr 1; funext m; split_ifs with e
    · rfl
    · rw [h m e]; rfl
  have ha : (List.finRange 128).all (fun m => decide (m = 0 ∨ |a[m]| ≤ 2 ^ 27)) = true := by
    rw [List.all_eq_true]; intro m _; by_cases e : m = 0
    · simp [e]
    · simp [h m e]
  have hm : mirror (.ofFn fun _ => 0) = .ofFn fun _ => 0 := by unfold mirror; congr 1; funext m; split_ifs <;> simp
  have hs : squared (.ofFn fun _ => 0) = .ofFn fun _ => 0 :=
    congrArg Vector.ofFn (funext fun m => sum_eq_zero fun e _ => by simp only [Fin.getElem_fin, Vector.getElem_ofFn, mul_zero])
  simp only [mgfStep, hv, ha, hm, hs]
  simp
theorem fold_flat (l : List ℕ) (b : ℤ) :
    l.foldl mgfStep (.ofFn fun _ => 0, b, true) = (.ofFn fun _ => 0, b + (l.map fun k : ℕ => (k : ℤ) - 1).sum, true) := by
  induction l generalizing b with
  | nil => simp
  | cons k l ih => rw [List.foldl_cons, step_flat _ (by simp), ih, List.map_cons, List.sum_cons, add_assoc]
theorem log_flat (a : Vector ℤ 128) (h : ∀ m : Fin 128, m ≠ 0 → a[m] = 0) : logMgf a = (1176, true) := by
  unfold logMgf
  rw [show (List.range 48).map (49 - ·) = 49 :: (List.range 47).map (48 - ·) by decide, List.foldl_cons, step_flat a h, fold_flat]
  decide
theorem check_unit {nb nom lam : ℕ} {off : ℤ} (h : let mean : ℤ := 49 * (2 ^ 88 / nom / 2 ^ 48) / 2 ^ 10 + 1
    0 < nb ∧ off + lam * mean + 1176 ≤ 0 ∧ mean ≠ 4 * 2 ^ 30) : keyCheck nb nom lam off unit := by
  have two : (1 : ℤ) < 2 ^ nb := one_lt_pow₀ one_lt_two h.1.ne'
  have off' : ∀ m : Fin 128, m ≠ 0 → gram unit (m.castLE (by decide)) = 0 := fun m e => by
    rw [gram_unit]; exact if_neg fun x : m.castLE _ = 0 => e (Fin.ext (congrArg (fun i : Fin 256 => i.val) x))
  unfold keyCheck spread
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [log_flat _ fun m e => by simp [off' m e], sum_eq_zero fun m e => by simp [off' m (ne_of_mem_erase e)]]
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, ⟨rfl, ?_⟩, ?_⟩
  · simp only [unit]; split_ifs <;> constructor <;> linarith
  · simp only [unit, Pi.zero_apply]; constructor <;> linarith
  · simpa [gram_unit] using h.2.1
  · simpa [gram_unit, sub_eq_zero] using h.2.2.symm
theorem exists_of_chance {α : Type} {p : PMF α} {E : α → Prop} {r : ℝ} (h : chance p (¬ E ·) ≤ .ofReal r) (hr : r < 1) : ∃ x, E x := by
  by_contra n
  have : chance p (¬ E ·) = 1 := by
    unfold chance; rw [show {x | ¬ E x} = Set.univ from Set.eq_univ_of_forall fun x e => n ⟨x, e⟩]
    exact (p.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _)
  rw [this, ENNReal.one_le_ofReal] at h; linarith
theorem met_of (bad : FewBad) : Met := by
  obtain ⟨g, hg⟩ := exists_of_chance fewUneven ((two_le 250 (by norm_num)).trans_lt (by norm_num))
  refine ⟨⟨unit, fun e => by simpa [unit] using congrFun (congrArg Prod.fst e) 0, ?_⟩,
    exists_of_chance bad ((two_le 219 (by norm_num)).trans_lt (by norm_num)), ⟨g, hg⟩, ?_⟩
  · have r : ∀ ρ ∈ rows, let mean : ℤ := 49 * (2 ^ 88 / ρ.nom / 2 ^ 48) / 2 ^ 10 + 1
        0 < ρ.nb ∧ ρ.off + ρ.tilt * mean + 1176 ≤ 0 ∧ mean ≠ 4 * 2 ^ 30 := by decide +kernel
    have l : ∀ ℓ ∈ lines, ∀ P ∈ ℓ.places, let mean : ℤ := 49 * (2 ^ 88 / P.nom / 2 ^ 48) / 2 ^ 10 + 1
        0 < P.nb ∧ ℓ.off + ℓ.tilt * mean + 1176 ≤ 0 ∧ mean ≠ 4 * 2 ^ 30 := by decide +kernel
    rintro s nb (⟨ρ, hρ, rfl, rfl⟩ | ⟨ℓ, hℓ, P, hP, rfl, rfl⟩)
    · exact check_unit (r ρ hρ)
    · exact check_unit (l ℓ hℓ P hP)
  · obtain ⟨h1, h2, -⟩ := picks g 0 0 ⟨0, 0, 0⟩ hg
    by_contra n
    have : chance (pickLaw g 0 0 ⟨0, 0, 0⟩) (·.isSome) = 0 := by
      unfold chance
      refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun o ho hs => ?_)
      obtain ⟨c, rfl⟩ := Option.isSome_iff_exists.1 hs
      exact n ⟨c, h1 c ho⟩
    rw [this, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h2
    unfold p0 at h2; linarith
end Rime.Constants
