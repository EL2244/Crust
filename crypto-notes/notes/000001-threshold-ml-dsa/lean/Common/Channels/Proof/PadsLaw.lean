import Common.Tools.Mean
/-! # Uniform vectors on a finite set, and vectors that sum to zero -/
noncomputable section
namespace Common.Channels.Pads
open Classical Finset Function
open scoped ENNReal
variable {κ M : Type} [DecidableEq κ] [AddCommGroup M] [Fintype M]

theorem mean_unif_onto {α β : Type} [Fintype α] [Fintype β] [AddCommGroup α] [AddCommGroup β] (f : α →+ β)
    (hf : Surjective f) (g : β → ℝ≥0∞) : mean (unif α) (fun a => g (f a)) = mean (unif β) g := by
  have shift (b : β) : mean (unif α) (fun a => g (f a)) = mean (unif α) fun a => g (f a + b) := by
    obtain ⟨a₀, rfl⟩ := hf b
    rw [← mean_unif_equiv (Equiv.addRight a₀)]
    simp only [Equiv.coe_addRight, map_add]
  rw [← mean_const (unif β) (mean _ _), mean_congr _ fun b _ => shift b, mean_comm]
  exact (mean_congr _ fun a _ => mean_unif_equiv (Equiv.addLeft (f a)) g).trans (mean_const _ _)
def ext (H : Finset κ) (u : H → M) (k : κ) : M := if h : k ∈ H then u ⟨k, h⟩ else 0
/-- Uniform on `H` and 0 elsewhere. -/
def unifOn (H : Finset κ) : PMF (κ → M) := (unif (H → M)).map (ext H)
theorem ext_update {H : Finset κ} {k : κ} (hk : k ∈ H) (u : H → M) (v : M) :
    ext H (update u ⟨k, hk⟩ v) = update (ext H u) k v := by
  funext j
  by_cases e : j = k
  · subst e; simp [ext, hk]
  · simp only [ext, update_of_ne e]
    split_ifs with h
    exacts [update_of_ne (fun c => e (congrArg Subtype.val c)) .., rfl]
theorem mean_update {H : Finset κ} {k : κ} (hk : k ∈ H) (F : (κ → M) → ℝ≥0∞) :
    mean (unifOn H) F = mean (unif M) fun v => mean (unifOn H) fun u => F (update u k v) := by
  let e : M × (H → M) ≃ M × (H → M) := ⟨fun p => (p.2 ⟨k, hk⟩, update p.2 ⟨k, hk⟩ p.1),
    fun p => (p.2 ⟨k, hk⟩, update p.2 ⟨k, hk⟩ p.1), fun p => by simp, fun p => by simp⟩
  simp only [unifOn, mean_map, ← ext_update hk]
  refine .symm ((mean_unif_prod fun p : M × (H → M) => F (ext H (e p).2)).symm.trans ?_)
  rw [mean_unif_equiv e fun p => F (ext H p.2), mean_unif_prod]
  dsimp only
  exact mean_const _ _
/-- Sets coordinate `j` so that the sum over `H` is 0. -/
def close (H : Finset κ) (j : κ) (w : κ → M) : κ → M := update w j (-∑ k ∈ H.erase j, w k)
theorem close_update_self (H : Finset κ) (j : κ) (w : κ → M) (v : M) : close H j (update w j v) = close H j w := by
  rw [close, close, update_idem, sum_update_of_notMem (notMem_erase j H)]
theorem close_of_sum {H : Finset κ} {j : κ} (hj : j ∈ H) {w : κ → M} (h : ∑ k ∈ H, w k = 0) : close H j w = w := by
  rw [close, update_eq_self_iff, neg_eq_iff_add_eq_zero, sum_erase_add _ _ hj, h]
theorem close_update {H : Finset κ} {i j : κ} (hi : i ∈ H) (hj : j ∈ H) (ne : i ≠ j) (w : κ → M) (v : M) :
    close H j (update w i v) = close H i (update w j (-∑ k ∈ (H.erase j).erase i, w k - v)) := by
  rw [close, close, update_comm ne, sum_update_of_mem (mem_erase.2 ⟨ne, hi⟩), sum_update_of_mem (mem_erase.2 ⟨ne.symm, hj⟩),
    sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, erase_right_comm (a := i)]
  congr 1
  · congr 1; abel
  · abel
/-- It does not matter which free coordinate closes the sum. `pin` fixes some coordinates, other than `i` and `j`. -/
theorem close_indep {H : Finset κ} {i j : κ} (hi : i ∈ H) (hj : j ∈ H) (pin : (κ → M) → κ → M)
    (pi : ∀ u v, pin (update u i v) = update (pin u) i v) (pj : ∀ u v, pin (update u j v) = update (pin u) j v)
    (F : (κ → M) → ℝ≥0∞) :
    mean (unifOn H) (fun u => F (close H j (pin u))) = mean (unifOn H) fun u => F (close H i (pin u)) := by
  by_cases ne : i = j
  · rw [ne]
  rw [mean_update hi, mean_update hj fun u => F (close H i (pin u)), mean_comm, mean_comm (unif M)]
  refine mean_congr _ fun u _ => ?_
  simp only [pi, pj, close_update hi hj ne]
  exact mean_unif_equiv (Equiv.subLeft _) fun v => F (close H i (update (pin u) j v))

variable {Id : Type} [LinearOrder Id]
/-- The zero-share of `i` from the values `y` of the pairs. -/
def zs (H : Finset Id) (y : Id × Id → M) (i : Id) : M :=
  ∑ j ∈ H.erase i, if i < j then y (min i j, max i j) else -y (min i j, max i j)
theorem sum_zs (H : Finset Id) (y : Id × Id → M) : ∑ i ∈ H, zs H y i = 0 := by
  have e (i : Id) : zs H y i = ∑ j ∈ H, (if i < j then y (i, j) else 0) - ∑ j ∈ H, if j < i then y (j, i) else 0 := by
    rw [zs, ← sum_sub_distrib, ← sum_erase (a := i) H (by simp)]
    refine sum_congr rfl fun j hj => ?_
    rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with h | h
    · simp [h, h.le, not_lt_of_gt h]
    · simp [h, h.le, not_lt_of_gt h]
  simp only [e, sum_sub_distrib]
  rw [sum_comm, sub_self]
/-- Zero-shares from uniform pairs are uniform among the vectors that sum to 0. -/
theorem mean_zs {H : Finset Id} {j : Id} (hj : j ∈ H) (F : (Id → M) → ℝ≥0∞) :
    mean (unifOn (H ×ˢ H)) (fun y => F (zs H y)) = mean (unifOn H) fun u => F (close H j u) := by
  have add (y y' : ↥(H ×ˢ H) → M) : ext (H ×ˢ H) (y + y') = ext _ y + ext _ y' := by
    funext e; simp only [ext, Pi.add_apply]; split_ifs <;> simp
  let φ : (↥(H ×ˢ H) → M) →+ (H → M) := .mk' (fun y k => if k.1 = j then ext _ y (j, j) else zs H (ext _ y) k) fun y y' => by
    funext k
    simp only [add, Pi.add_apply, zs]
    split_ifs
    · rfl
    · rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by split_ifs <;> abel
  have onto : Surjective φ := fun u => by
    refine ⟨fun e => if e.1.1 = j then (if e.1.2 = j then ext H u j else -ext H u e.1.2) else
      if e.1.2 = j then ext H u e.1.1 else 0, funext fun k => ?_⟩
    show ite _ _ _ = _
    split_ifs with c
    · simp [ext, hj, ← c]
    · rw [zs, sum_eq_single j]
      · rcases lt_or_gt_of_ne c with h | h
        · simp [ext, h, h.le, hj, c]
        · simp [ext, h.le, not_lt_of_gt h, hj, c]
      · intro l hl ne
        have hl' := mem_of_mem_erase hl
        rcases le_total k.1 l with h | h <;> simp [ext, h, hl', c, ne]
      · exact fun h => absurd (mem_erase.2 ⟨Ne.symm c, hj⟩) h
  simp only [unifOn, mean_map]
  rw [← mean_unif_onto φ onto fun u => F (close H j (ext H u))]
  refine mean_congr _ fun y _ => congrArg F ?_
  rw [← close_of_sum hj (sum_zs H (ext _ y)), ← close_update_self H j (zs _ _) (ext _ y (j, j))]
  refine congrArg _ (funext fun k => ?_)
  by_cases c : k = j
  · subst c; simp [ext, φ, hj]
  rw [update_of_ne c]
  by_cases hk : k ∈ H
  · simp [ext, φ, hk, c]
  · rw [ext, dif_neg hk, zs]
    refine sum_eq_zero fun l _ => ?_
    rcases le_total k l with h | h <;> simp [ext, h, hk]
end Common.Channels.Pads
