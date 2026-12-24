import Sylvanite.Proof.Math.Sample.Small
/-! The Fisher-Yates shuffle applies a nearly uniform permutation. -/
namespace Sylvanite.Sample

open scoped ENNReal
open Sylvanite.Privacy Sylvanite.Spec.Sample PMF Equiv

/-- The product of the first `k` transpositions `(i, j i)`. -/
def permUpTo {n : ℕ} (j : Fin n → Fin n) : ℕ → Perm (Fin n)
  | 0 => 1
  | k + 1 => permUpTo j k * if h : k < n then swap ⟨k, h⟩ (j ⟨k, h⟩) else 1

/-- An index at most `i`, as an index below `n`. -/
def lift {n : ℕ} (j : ∀ i : Fin n, Fin (i + 1)) (i : Fin n) : Fin n := (j i).castLE i.2

/-- The index that step `i` of the shuffle draws from a word. -/
def pick (i : ℕ) (w : BitVec 64) : Fin (i + 1) := ⟨indexBelow w (i + 1), indexBelow_lt w i.succ_pos⟩

/-- The permutation that `shuffle coins` applies to a list of length `n`. -/
def shufflePerm (n : ℕ) (coins : List (BitVec 64)) : Perm (Fin n) :=
  permUpTo (lift fun i => pick i (coins.getD i 0)) n

theorem swapAt_ofFn {α} [Inhabited α] {n : ℕ} (f : Fin n → α) (i j : Fin n) :
    swapAt (List.ofFn f) i j = List.ofFn (f ∘ swap i j) := by
  apply List.ext_getElem (by simp [swapAt])
  intro t h1 h2
  have ht : t < n := by simpa using h2
  simp only [swapAt, List.getElem_set, List.getElem_ofFn, Function.comp, swap_apply_def,
    Fin.ext_iff]
  split_ifs <;> first | omega | simp

theorem shuffle_ofFn {α} [Inhabited α] {n : ℕ} (coins : List (BitVec 64)) (f : Fin n → α) :
    shuffle coins (List.ofFn f) = List.ofFn (f ∘ shufflePerm n coins) := by
  rw [shuffle, List.length_ofFn, shufflePerm]
  suffices h : ∀ k ≤ n, (List.range k).foldl
      (fun v i => swapAt v i (indexBelow (coins.getD i 0) (i + 1))) (List.ofFn f) =
      List.ofFn (f ∘ permUpTo (lift fun i => pick i (coins.getD i 0)) k) from h n le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega), permUpTo, dif_pos (by omega : k < n)]
    exact swapAt_ofFn _ ⟨k, hk⟩ (lift (fun i => pick i (coins.getD i 0)) ⟨k, hk⟩)

theorem permUpTo_fix {n : ℕ} (j : ∀ i : Fin n, Fin (i + 1)) (k : ℕ) (t : Fin n) (ht : k ≤ t) :
    permUpTo (lift j) k t = t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : k < n := by omega
    have := (j ⟨k, hk⟩).2
    rw [permUpTo, dif_pos hk, Perm.mul_apply, swap_apply_of_ne_of_ne, ih (by omega)]
    · exact Fin.ne_of_val_ne (by simp; omega)
    · exact Fin.ne_of_val_ne (by simp [lift] at this ⊢; omega)

theorem permUpTo_inj {n : ℕ} {j j' : ∀ i : Fin n, Fin (i + 1)} (k : ℕ) (hk : k ≤ n)
    (h : permUpTo (lift j) k = permUpTo (lift j') k) (i : Fin n) (hi : i < k) : j i = j' i := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hk' : k < n := hk
    have top : ∀ j : ∀ i : Fin n, Fin (i + 1),
        permUpTo (lift j) (k + 1) (lift j ⟨k, hk'⟩) = ⟨k, hk'⟩ := fun j => by
      rw [permUpTo, dif_pos hk', Perm.mul_apply, swap_apply_right, permUpTo_fix j k _ le_rfl]
    have e : lift j ⟨k, hk'⟩ = lift j' ⟨k, hk'⟩ :=
      (permUpTo (lift j') (k + 1)).injective (by rw [top j', ← h, top j])
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [permUpTo, permUpTo, dif_pos hk', dif_pos hk', e] at h
      exact ih hk'.le (mul_right_cancel h) hi
    · exact Fin.castLE_injective _ e

/-- Exactly uniform indices give an exactly uniform permutation. -/
theorem permUpTo_uniform (n : ℕ) :
    (uniformOfFintype (∀ i : Fin n, Fin (i + 1))).map (fun j => permUpTo (lift j) n) =
      uniformOfFintype (Perm (Fin n)) := by
  refine uniform_map_inj (fun j j' h => funext fun i => permUpTo_inj n le_rfl h i i.2) ?_
  simp only [Fintype.card_pi, Fintype.card_fin, Fintype.card_perm]
  rw [Fin.prod_univ_eq_prod_range (fun i => i + 1), Finset.prod_range_add_one_eq_factorial]

/-- No permutation is more than `(1 + n / 2^64)^n` times as likely as under the uniform law. -/
theorem shufflePerm_dom {n W : ℕ} (h : n ≤ W) :
    Dom ((1 + (n : ℝ≥0∞) / 2 ^ 64) ^ n) 0 ((words W).map (shufflePerm n))
      (uniformOfFintype (Perm (Fin n))) := by
  have h1 : Dom ((1 + (n : ℝ≥0∞) / 2 ^ 64) ^ n) 0
      (piPMF fun i : Fin n => (uniformOfFintype (BitVec 64)).map (pick i))
      (uniformOfFintype (∀ i : Fin n, Fin (i + 1))) := by
    rw [← piPMF_uniform]
    refine Dom.of_apply fun j => ?_
    rw [piPMF_apply, piPMF_apply, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod' fun i _ => ?_
    have := (indexBelow_dom (i + 1)).apply (j i)
    rw [add_zero] at this
    refine this.trans ?_
    gcongr
    exact i.2
  have h2 := h1.map fun j => permUpTo (lift j) n
  rw [permUpTo_uniform, ← piPMF_map, piPMF_uniform,
    ← uniform_comp_inj (Fin.castLE_injective h), PMF.map_comp, PMF.map_comp] at h2
  rw [words, PMF.map_comp]
  convert h2 using 2
  funext c
  simp only [Function.comp, shufflePerm]
  congr 3
  funext i
  have : i.val < W := i.2.trans_le h
  simp [List.getD_eq_getElem?_getD, this, Fin.castLE]

end Sylvanite.Sample
