import Rime.Model.Functions
import Rime.Proof.Lemmas.Hybrids.CCap
import Rime.Proof.Lemmas.Hybrids.CT
open Rime.Lemmas.Hybrids
set_option maxRecDepth 8000
namespace Rime.Constants
open Finset Rime.Lemmas.Hybrids.C
open Common.Smoothing (rmul nega)

theorem times_eq (a b : Fin 256 → ℤ) : times a b = rmul a b := by
  funext k
  simp only [times, rmul, nega, Matrix.mulVec, dotProduct]
theorem conj_eq (a : Fin 256 → ℤ) : Rime.conj a = conjZ a := rfl
theorem psi_eq (u : ℤ) : Rime.psi u = psiZ u := rfl
theorem cut_eq (k : ℕ) : Rime.cut k = CUTf (k - 2) := rfl
theorem times_square (e : Array ℤ) (f : Fin 256 → ℤ) (hf : ∀ m, (f m : ℝ) = toR 1 e m) (m : Fin 256) :
    times f f m = square e m := by
  have h := square_eq 1 one_ne_zero e m
  have e1 : rV f = toR 1 e := funext hf
  rw [← e1, ← cast_rmul, one_pow, div_one] at h
  rw [times_eq]; exact_mod_cast h
def Agree (v : Vector ℤ 128) (a : Array ℤ) : Prop := ∀ m : Fin 128, m ≠ 0 → v[m] = a.getD m 0
theorem getD_fin (f : Fin 128 → ℤ) (m : Fin 128) : (Array.ofFn f).getD m 0 = f m := capGetD_ofFn f m.2
theorem step_eq (s : Vector ℤ 128 × ℤ × Bool) (a : Array ℤ) (k : ℕ) (h : Agree s.1 a) :
    Agree (mgfStep s k).1 (stepZ CUTf k a).1 ∧ (mgfStep s k).2.1 = s.2.1 + (stepZ CUTf k a).2.1 ∧
      (mgfStep s k).2.2 = (s.2.2 && (stepZ CUTf k a).2.2) := by
  set e : Array ℤ := Array.ofFn (n := 128) fun j => if j.1 = 0 then 0 else clampL (a.getD j 0) with he
  set v : Vector ℤ 128 := .ofFn fun m => if m = 0 then 0 else max (-2 ^ 27) (min s.1[m] (2 ^ 27)) with hv
  have hve : ∀ m : Fin 128, v[m] = e.getD m 0 := by
    intro m
    rw [he, getD_fin, hv]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
    by_cases hm : m = 0
    · simp [hm]
    · have hm' : m.1 ≠ 0 := fun e => hm (Fin.ext e)
      rw [if_neg hm, if_neg hm', clampL, LIMIT, ← h m hm]; rfl
  have hfe : ∀ m : Fin 256, (((mirror v)[m] : ℤ) : ℝ) = toR 1 e m := by
    intro m
    simp only [mirror, Fin.getElem_fin, Vector.getElem_ofFn, toR, div_one]
    by_cases h1 : m.val < 128
    · rw [dif_pos h1]
      have := hve ⟨m.val, h1⟩
      simp only [Fin.getElem_fin] at this
      rw [this]
      by_cases h0 : m.val = 0
      · rw [if_neg (by omega), if_neg (by omega), he, h0]; simp
      · rw [if_pos (by omega)]
    · rw [dif_neg h1, if_neg (by omega)]
      by_cases h2 : 128 < m.val
      · rw [dif_pos h2, if_pos (by omega)]
        have := hve ⟨256 - m.val, by omega⟩
        simp only [Fin.getElem_fin] at this
        rw [this]; push_cast; rfl
      · rw [dif_neg h2, if_neg (by omega)]; simp
  have hsq : ∀ m : Fin 128, (squared (mirror v))[m] = square e m := fun m => by
    simp only [squared, Fin.getElem_fin, Vector.getElem_ofFn]
    exact times_square e _ hfe _
  have hsq0 : (squared (mirror v))[0] = square e 0 := hsq 0
  have hin : ((List.finRange 128).all fun m => decide (m = 0 ∨ |s.1[m]| ≤ 2 ^ 27)) =
      (List.range 127).all fun i => decide (|a.getD (i + 1) 0| ≤ LIMIT) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_finRange, List.mem_range, decide_eq_true_iff, true_implies, LIMIT]
    constructor
    · intro H i hi
      have hne : (⟨i + 1, by omega⟩ : Fin 128) ≠ 0 := fun e => by simpa using congrArg Fin.val e
      have := (H ⟨i + 1, by omega⟩).resolve_left hne
      rw [h _ hne] at this; exact decide_eq_true this
    · intro H m
      by_cases hm : m = 0
      · exact .inl hm
      · have hm' : m.1 ≠ 0 := fun e => hm (Fin.ext e)
        have := H (m.1 - 1) (by omega)
        rw [show m.1 - 1 + 1 = m.1 by omega, ← h m hm] at this
        exact .inr (of_decide_eq_true this)
  have hk : (257 - k : ℤ) = 256 - k + 1 := by ring
  unfold mgfStep stepZ Agree
  dsimp only
  rw [← hv, ← he, hin]
  simp only [hve, hsq, hsq0, psi_eq, cut_eq, hk, shr, ONE, posZ, Nat.cast_ofNat, Bool.and_assoc]
  refine ⟨fun m hm => ?_, trivial, by congr⟩
  have hm' : m.1 ≠ 0 := fun e => hm (Fin.ext e)
  rw [getD_fin, if_neg hm']
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, if_neg hm]
theorem foldl_rel {σ τ ι : Type} (R : σ → τ → Prop) (f : σ → ι → σ) (g : τ → ι → τ)
    (h : ∀ s t i, R s t → R (f s i) (g t i)) (l : List ι) : ∀ s t, R s t → R (l.foldl f s) (l.foldl g t) := by
  induction l with
  | nil => exact fun _ _ h => h
  | cons i l ih => exact fun s t r => ih _ _ (h s t i r)
theorem logMgf_eq (v : Vector ℤ 128) (a : Array ℤ) (h : Agree v a) : Rime.logMgf v = C.logMgf CUTf a := by
  have := foldl_rel (fun (s : Vector ℤ 128 × ℤ × Bool) (t : Array ℤ × ℤ × Bool) => Agree s.1 t.1 ∧ s.2 = t.2)
    (fun s i => mgfStep s (49 - i)) (fun (s : Array ℤ × ℤ × Bool) i =>
      let o := stepZ CUTf (49 - i) s.1; (o.1, s.2.1 + o.2.1, s.2.2 && o.2.2)) (fun s t i r => by
      obtain ⟨a1, a2, a3⟩ := step_eq s t.1 (49 - i) r.1
      refine ⟨a1, Prod.ext ?_ ?_⟩
      · rw [a2, r.2]
      · rw [a3, r.2]) (List.range 48) (v, 0, true) (a, 0, true) ⟨h, rfl⟩
  unfold Rime.logMgf C.logMgf
  rw [List.foldl_map, this.2]
end Rime.Constants
