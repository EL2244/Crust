import Refine.Rime87.Proof.Keycheck.Loops
/-! # A step of the model's recursion in the terms of the code -/
namespace Rime.Mldsa87.MaskedForm.Tie.Mgf
open Finset

theorem mirror_get (v : Vector ℤ 128) (m : Fin 256) : (mirror v)[m] =
    if h : m.val < 128 then v[m.val] else if h' : 128 < m.val then -v[256 - m.val] else 0 := by
  simp [mirror]
theorem conj_mirror (v : Vector ℤ 128) : conj ((mirror v)[·]) = ((mirror v)[·]) := by
  funext m
  by_cases hm : m = 0
  · rw [hm]; unfold conj; exact if_pos rfl
  have := m.2
  have h1 : m.val ≠ 0 := fun h => hm (Fin.ext h)
  have e : (-m).val = 256 - m.val := by rw [Fin.neg_def]; simp only; omega
  simp only [conj, hm, if_false, mirror_get, e]
  rcases Nat.lt_trichotomy m.val 128 with h | h | h
  · rw [dif_neg (by omega), dif_pos (by omega), dif_pos h, neg_neg]; congr 1; omega
  · simp [h]
  · rw [dif_pos (by omega), dif_neg (by omega), dif_pos h]
def heldV (v : Vector ℤ 128) : Vector ℤ 128 := .ofFn fun m => if m = 0 then 0 else held v[m]
/-- The polynomial f of a turn. -/
def turnF (v : Vector ℤ 128) (m : Fin 256) : ℤ := (mirror (heldV v))[m]
theorem heldV_get (v : Vector ℤ 128) (m : ℕ) (h : m < 128) : (heldV v)[m] = if m = 0 then 0 else held v[m] := by
  rw [heldV, Vector.getElem_ofFn]; exact if_congr Fin.ext_iff rfl rfl
theorem turnF_eq (v : Vector ℤ 128) (g : ℕ → ℤ) (hg : ∀ m : Fin 128, m ≠ 0 → g m = v[m]) (m : Fin 256) : turnF v m =
    if m.val = 0 ∨ m.val = 128 then 0 else if m.val < 128 then held (g m) else -held (g (256 - m)) := by
  have := m.2
  rw [turnF, mirror_get]
  split_ifs with a b c d e
  · rw [heldV_get, if_pos (by omega)]
  · rw [heldV_get, if_neg (by omega), hg ⟨m.val, a⟩ (Fin.ne_of_val_ne (by show m.val ≠ 0; omega))]; rfl
  · omega
  · rw [heldV_get, if_neg (by omega), hg ⟨256 - m.val, by omega⟩ (Fin.ne_of_val_ne (by show 256 - m.val ≠ 0; omega))]; rfl
  · rfl
  · omega
theorem sum_rest (F : Fin 128 → ℤ) (G : ℕ → ℤ) (h : ∀ m : Fin 128, m ≠ 0 → F m = G m) :
    ∑ m ∈ (univ : Finset (Fin 128)).erase 0, F m = ∑ m ∈ Ico 1 128, G m := by
  refine sum_bij (fun m _ => m.val) (fun m hm => ?_) (fun _ _ _ _ e => Fin.ext e) (fun m hm => ?_) fun m hm => h m (ne_of_mem_erase hm)
  · have : m.val ≠ 0 := fun e => ne_of_mem_erase hm (Fin.ext e)
    rw [mem_Ico]; omega
  · rw [mem_Ico] at hm
    exact ⟨⟨m, hm.2⟩, mem_erase.2 ⟨Fin.ne_of_val_ne (by show m ≠ 0; omega), mem_univ _⟩, rfl⟩
theorem mgfStep_parts (v : Vector ℤ 128) (b : ℤ) (o : Bool) (k : ℕ) (g : ℕ → ℤ) (hg : ∀ m : Fin 128, m ≠ 0 → g m = held v[m])
    {E c u sc : ℤ} (hE : E = times (turnF v) (conj (turnF v)) 0) (hc : c = 2 * (E.toNat / 255).sqrt * cut k / 2 ^ 8)
    (hu : u = (k - 1 : ℤ) * c + 2 * ∑ m ∈ Ico 1 128, max (2 * |g m| - c) 0)
    (hs : sc = 2 * psi (min u (8 * 2 ^ 30)) * (2 ^ 40 / (257 - k) + 1) / 2 ^ 40 + 1) :
    (∀ m : Fin 128, m ≠ 0 → (mgfStep (v, b, o) k).1[m] =
      g m + sc * times (turnF v) (conj (turnF v)) (m.castLE (by decide)) / 2 ^ 60) ∧
    (mgfStep (v, b, o) k).2.1 = b + (k - 1 : ℤ) * (sc * E / 2 ^ 60 + 1) ∧
    ((mgfStep (v, b, o) k).2.2 = true ↔ o = true ∧ (∀ m : Fin 128, m ≠ 0 → |v[m]| ≤ 2 ^ 27) ∧ u ≤ 8 * 2 ^ 30) := by
  unfold mgfStep
  extract_lets v' sq c' u' sc'
  have e0 : v' = heldV v := rfl
  have ev (m : Fin 128) (hm : m ≠ 0) : v'[m] = g m := by rw [hg m hm, e0]; simp [heldV, hm]
  have e1 (m : Fin 128) : sq[m] = times (turnF v) (conj (turnF v)) (m.castLE (by decide)) := by
    have : conj (turnF v) = turnF v := conj_mirror _
    rw [this]; simp only [sq, squared, e0, Fin.getElem_fin, Vector.getElem_ofFn]; rfl
  have e2 : sq[0] = E := (e1 0).trans hE.symm
  have e3 : c' = c := by rw [hc, ← e2]; rfl
  have e4 : u' = u := by
    rw [hu, ← e3, ← sum_rest (fun m => max (2 * |v'[m]| - c') 0) _ fun m hm => by rw [ev m hm]]
  have e5 : sc' = sc := by rw [hs, ← e4]
  clear_value sc' u' c' sq v'
  subst e3 e4 e5
  refine ⟨fun m hm => ?_, by rw [e2], ?_⟩
  · rw [← ev m hm, ← e1]; simp [hm]
  · simp [and_assoc, or_iff_not_imp_left]
end Rime.Mldsa87.MaskedForm.Tie.Mgf
