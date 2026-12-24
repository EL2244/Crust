import Rime.Estimates.Proof.ShownNoiseBase
import Rime.Estimates.Proof.ShownNoisePlace
open Rime.Estimates.Masked
noncomputable section
namespace Rime.Estimates.Shown
open Classical Finset Function Shared.Games Common Rime.Tool
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Gs ρ W)} {i j : Fin ρ.n} {s : Pair} {E : PieceSet (Gs ρ W) → Pair}
  {X : Draw ρ} {lab : Dig} {k : Fin ρ.n → Key} {Y : Fin ρ.n → Strings}
def cellOf (p : Fin ρ.n × Fin ρ.n) : Option (Fin ρ.n) × Fin ρ.n := (if p.2 = p.1 then none else some p.1, p.2)
theorem cellOf_inj : Injective (cellOf (ρ := ρ)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  obtain ⟨h, rfl⟩ := Prod.mk.inj h
  dsimp only at h
  split_ifs at h with u v
  · rw [← u, ← v]
  · cases h; rfl
theorem strings_cell (h : j = i ∨ j ∉ W.C) : strings (W := W) X lab i k j = X (cellOf (min i j, max i j)) := by
  unfold strings cellOf
  rcases eq_or_ne j i with rfl | n
  · simp
  · rw [if_neg n, if_pos (h.resolve_left n), if_neg fun q => n (le_antisymm
      ((le_max_right i j).trans (q.le.trans (min_le_left ..))) ((le_max_left i j).trans (q.le.trans (min_le_right ..))))]
theorem scaled_add (x y : Pair) : scaled (x + y) = scaled x + scaled y := Prod.ext rfl (funext fun _ => mul_add ..)
theorem starred_ne {C} (h : C ≠ C') : starred C' s i E C = E C := by
  unfold starred; split_ifs
  exacts [rfl, update_of_ne h ..]
theorem starred_self (h : i ∉ C'.1) : starred C' s i E C' = s := by unfold starred; rw [if_neg h, update_self]
theorem hint_off (h : (min i j, max i j) ∉ places C') : estimate i (starred C' s i E) Y j = estimate i E Y j := by
  unfold estimate
  rcases n : ρ.noise i j with _ | v
  · simp only [Option.elim_none]
  rw [Option.elim_some, Option.elim_some, sum_congr rfl fun C hC => starred_ne (C' := C') (s := s) (i := i) (E := E) fun q => ?_]
  subst q; exact h (place_iff.2 ⟨(mem_filter.1 hC).2.1, (mem_filter.1 hC).2.2, by rw [n]; rfl⟩)
theorem hint_on {v} (a : i ∉ C'.1) (b : j ∉ C'.1) (n : ρ.noise i j = some v) : estimate i (starred C' s i E) Y j =
    (noiseOf v (Y j)).map fun x => x + scaled s +
      scaled (∑ C ∈ univ.filter fun C : PieceSet (Gs ρ W) => i ∉ C.1 ∧ j ∉ C.1 ∧ C ≠ C', E C) := by
  have e : (univ.filter fun C : PieceSet (Gs ρ W) => i ∉ C.1 ∧ j ∉ C.1 ∧ C ≠ C') =
      (univ.filter fun C : PieceSet (Gs ρ W) => i ∉ C.1 ∧ j ∉ C.1).erase C' := by
    ext C; simp only [mem_filter, mem_univ, true_and, mem_erase]; tauto
  have d : ∑ C ∈ univ.filter fun C : PieceSet (Gs ρ W) => i ∉ C.1 ∧ j ∉ C.1, starred C' s i E C =
      s + ∑ C ∈ univ.filter fun C : PieceSet (Gs ρ W) => i ∉ C.1 ∧ j ∉ C.1 ∧ C ≠ C', E C := by
    rw [e, ← add_sum_erase _ _ (mem_filter.2 ⟨mem_univ C', a, b⟩), starred_self a]
    exact congrArg _ (sum_congr rfl fun C hC => starred_ne (ne_of_mem_erase hC))
  unfold estimate
  rw [n, Option.elim_some, d]
  simp only [scaled_add, add_assoc]
theorem hints_update {p y a} (h : p ∈ places C') (b : Strings) :
    hints C' y (update X (cellOf p) b) lab i a j = hints C' y X lab i a j := by
  unfold hints
  split_ifs with q
  · rfl
  have e : strings (W := W) (update X (cellOf p) b) lab i a.2 j = strings (W := W) X lab i a.2 j := by
    by_cases c : j = i ∨ j ∉ W.C
    · rw [strings_cell c, strings_cell c, update_of_ne fun r => q (by rw [cellOf_inj r]; exact h)]
    · simp only [strings, if_neg (not_or.1 c).1, if_neg (not_or.1 c).2]
  simp only [estimate, e]
theorem getD_ofFn {n : ℕ} (f : Fin n → Pair) (m : Fin n) : (List.ofFn f).getD m 0 = f m := by simp
theorem noises : Noises := fun ρ W C' s lab a Φ h h' sub => by
  have fam := family_places (C' := C') h h'
  have len : (places C').length = ρ.family.length := by simpa using congrArg List.length fam
  let p (m : Fin ρ.family.length) := (places C')[m.1]'(m.2.trans_eq len.symm)
  have noise (m) : ρ.noise (p m).1 (p m).2 = some ρ.family[m] := by
    simpa [p, len] using congrArg (·[m.1]?) fam
  refine le_trans (Hyb.avg_mono _ fun X => ?_) ((cells_le 0 _ (fun m => cellOf (p m))
    (fun m m' q => Fin.ext (nodup_places.getElem_inj_iff.1 (cellOf_inj q))) (fun m => noiseOf ρ.family[m]) _
    (fun m => noise_le _) (fun z X => Φ fun i => hints C' (.ofFn fun m => z m + scaled s) X lab i (a i))
    fun z X m b => congrArg Φ (funext₂ fun i j => hints_update (List.getElem_mem _) b)).trans_eq
    (by unfold Rest.hintLaw; rw [Hyb.avg_map]))
  dsimp only
  split_ifs with c c'
  · refine le_of_eq (congrArg Φ (funext₂ fun i j => ?_))
    unfold hints
    split_ifs with q
    · let m : Fin ρ.family.length := ⟨(places C').idxOf (min i j, max i j), (List.idxOf_lt_length_of_mem q).trans_eq len⟩
      have e : p m = (min i j, max i j) := List.getElem_idxOf _
      obtain ⟨hi, hj, -⟩ := place_iff.1 q
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (c' m)
      have n : ρ.noise i j = some ρ.family[m] := by rw [← noise_symm, ← noise m, e]
      have hy : noiseOf ρ.family[m] (X (cellOf (min i j, max i j))) = some x := by rw [← e, hx]
      rw [hint_on hi hj n, strings_cell (.inr fun r => hj (sub r)), hy, Option.map_some, Option.getD_some,
        getD_ofFn _ m, hx, Option.getD_some]
    · rw [hint_off q]
  · refine (c' fun m => ?_).elim
    obtain ⟨hi, hj, l, -⟩ := mem_places.1 (List.getElem_mem _ : p m ∈ places C')
    have e := c _ hi (p m).2
    rwa [hint_on hi hj (noise m), strings_cell (.inr fun r => hj (sub r)), min_eq_left l, max_eq_right l, Option.isSome_map] at e
  all_goals exact zero_le
end Rime.Estimates.Shown
