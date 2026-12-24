import Sylvanite.Proof.Math.Sample.Coset
import Sylvanite.Proof.Math.Sample.Gauss
/-! The variable-centre sampler on vectors. -/
namespace Sylvanite.Sample

open scoped ENNReal
open Real Sylvanite.Privacy Sylvanite.Spec.Sample

theorem iid_map_toFn {α : Type} [Zero α] (p : PMF α) (n r : ℕ) :
    (iid p (n + r)).map (toFn n) = piPMF fun _ => p := by
  rw [← seqL_map_toFn, List.ofFn_const, iid_add, PMF.map_bind]
  refine bind_congr_support _ fun a ha => ?_
  rw [PMF.map_comp]
  refine Eq.trans (congrArg (PMF.map · _) ?_) (PMF.map_const _ (toFn n a))
  ext b j
  simp [toFn, List.getElem?_append_left, length_of_mem_iid ha]

/-- The ideal coordinates share nothing: given the offsets, the vector is a product Gaussian. -/
theorem piPMF_cosetIdeal {n : ℕ} (κ : ℕ) {s : ℝ} (hs : 0 < s) (c : Fin n → ℝ) :
    (piPMF fun j => cosetIdeal κ s (c j)) =
      (PMF.uniformOfFintype (Fin n → Fin (2 ^ κ))).bind fun i =>
        dGaussVec (fun _ => s) fun j => 1 / 2 - (i j : ℕ) / 2 ^ κ - c j := by
  simp only [dGaussVec_eq_piPMF fun _ => hs, cosetIdeal]
  rw [← piPMF_uniform, piPMF_bind (β := fun _ => ℤ) _
    fun j (i : Fin (2 ^ κ)) => dGauss s (1 / 2 - (i : ℕ) / 2 ^ κ - c j)]

/-- The coset sampler is the Gaussian sampler followed by one rounding per coordinate. -/
theorem coset_law (l : Ladder) (κ : ℕ) {n W : ℕ} (ct : Fin n → ℕ) (hW : cosetWords l n ≤ W) :
    ((words W).map fun w => toFn n (coset l κ (List.ofFn ct) w)) =
      ((words (gaussWords l n)).map fun w => toFn n (gauss l n w)).bind fun x =>
        piPMF fun j => (PMF.uniformOfFintype (BitVec 64)).map (cosetRound κ (ct j) (x j)) := by
  obtain ⟨r, rfl⟩ : ∃ r, W = gaussWords l n + (n + r) :=
    ⟨W - cosetWords l n, by unfold cosetWords at *; omega⟩
  rw [words_eq, words_eq, iid_add, PMF.map_bind, PMF.bind_map]
  refine bind_congr_support _ fun a ha => ?_
  have hl := length_of_mem_iid ha
  rw [Function.comp_apply, ← piPMF_map (α := fun _ => BitVec 64) (β := fun _ => ℤ),
    ← iid_map_toFn _ n r, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun b => funext fun j => ?_)
  have hg : gauss l n (a ++ b) = gauss l n a := by
    simp only [gauss, List.take_left' hl, List.take_of_length_le hl.le]
  have hb : (a ++ b).getD (gaussWords l n + j) 0 = b.getD j 0 := by
    rw [List.getD_append_right _ _ _ _ (by omega)]; congr 1; omega
  simp only [Function.comp_apply, toFn, coset, List.length_ofFn, hg]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, hb,
    List.getD_eq_getElem (List.ofFn ct) _ (by simp), List.getElem_ofFn]

/-- If the Gaussian sampler is within `e` of its ideal, the coset sampler is within
`e + n * cosetErr` of its own. -/
theorem coset_close_of_gauss (l : Ladder) {κ : ℕ} (hκ1 : 1 ≤ κ) (hκ : κ ≤ 64) {n W : ℕ}
    (ct : Fin n → ℕ) {c : Fin n → ℝ} {err S : ℝ} {e : ℝ≥0∞}
    (hc : ∀ j, |c j - centred (ct j)| ≤ err) (hS : 6 * 2 ^ κ ≤ S) (hW : cosetWords l n ≤ W)
    (hg : Close e ((words (gaussWords l n)).map fun w => toFn n (gauss l n w))
      (dGaussVec (fun _ : Fin n => S) 0)) :
    Close (e + n * ENNReal.ofReal (cosetErr κ S err))
      ((words W).map fun w => toFn n (coset l κ (List.ofFn ct) w))
      (piPMF fun j => cosetIdeal κ (S / 2 ^ κ) (c j)) := by
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  rw [coset_law l κ ct hW]
  refine (hg.bind_same _).trans ?_
  rw [dGaussVec_eq_piPMF fun _ => hS0, piPMF_bind (α := fun _ => ℤ) (β := fun _ => ℤ) _
    fun j x => (PMF.uniformOfFintype (BitVec 64)).map (cosetRound κ (ct j) x)]
  simpa using Close.piPMF fun j => cosetRound_close hκ1 hκ (ct j) (hc j) hS

/-- The coset sampler on uniform coins against its ideal law. -/
theorem coset_close {l : Ladder} {κ n W : ℕ} (hl : l.ok = true) (hκ1 : 1 ≤ κ) (hκ : κ ≤ 64)
    (hn : n * (l.length + 1) ≤ 2 ^ 17) (hW : cosetWords l n ≤ W) (hS : 6 * 2 ^ κ ≤ width l)
    (ct : Fin n → ℕ) {c : Fin n → ℝ} {err : ℝ} (hc : ∀ j, |c j - centred (ct j)| ≤ err) :
    Close ((n * (l.length + 1) : ℕ) / 2 ^ 116 + overflow (n * (l.length + 1) + 1) +
        n * ENNReal.ofReal (cosetErr κ (width l) err))
      ((words W).map fun w => toFn n (coset l κ (List.ofFn ct) w))
      (piPMF fun j => cosetIdeal κ (width l / 2 ^ κ) (c j)) :=
  coset_close_of_gauss l hκ1 hκ ct hc hS hW (gauss_close hl hn le_rfl)

end Sylvanite.Sample
