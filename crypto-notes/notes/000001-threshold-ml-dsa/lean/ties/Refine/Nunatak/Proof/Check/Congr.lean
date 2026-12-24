import Refine.Nunatak.Proof.Check.Base
/-! # The states read the coins and messages of the levels done alone -/
noncomputable section
namespace Refine.Nunatak.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Refine.Mldsa Finset
open _root_.Nunatak.Engine.Check (rel width blocks count offset vecAt IsNode lag ext takeAt block least before)

variable {F B : Type} {fi : nunatak.field.Field F B} {R : Reading F B}
open _root_.Nunatak.Engine.Check (pt vecAt_congr claimAt_congr claimAt)

variable {pr : List ℕ} {C C' : Coins R} {k : ℕ}
/-- C' agrees with C on what k levels have read. -/
structure Early (C C' : Coins R) (k : ℕ) : Prop where
  w : 1 ≤ k → C'.w = C.w
  pts : ∀ j : Fin 5, j.val + 1 < k → C'.pts j = C.pts j
  pads : k = 5 → C'.u0 = C.u0 ∧ C'.v0 = C.v0
theorem Early.pt (h : Early C C' k) {j : ℕ} (a : j < k) (i : ℕ) (b : i < j) : pt C'.pts i = pt C.pts i := by
  unfold Nunatak.Engine.Check.pt
  split
  exacts [h.pts _ (by simp; omega), rfl]
theorem Early.vec (h : Early C C' k) (first : Bool) (t : List B) {j : ℕ} (a : j < k) : vec first pr t C' j = vec first pr t C j := by
  unfold Check.vec
  rw [h.w (by omega)]
  exact vecAt_congr _ _ _ _ _ j (h.pt a)
theorem ProverAt.congr {P : nunatak.proof.Prover F B} {u v} (h : ProverAt P pr u v C k) (e : Early C C' k) :
    ProverAt P pr u v C' k := by
  obtain ⟨a, b, c, d, f, hu, hv, hω, h2, h3, h4, h5⟩ := h
  refine ⟨a, b, c, d, f, hu, hv, fun x y => e.w x ▸ hω x y, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · rw [e.pts 0 (by simp), e.vec _ _ (by omega)]; exact h2 rfl
  · rw [e.vec _ _ (by omega), e.vec _ _ (by omega)]; exact h3 rfl
  · rw [e.vec _ _ (by omega), e.vec _ _ (by omega)]; exact h4 rfl
  · rw [e.vec _ _ (by omega), e.vec _ _ (by omega), (e.pads rfl).1, (e.pads rfl).2]; exact h5 rfl
theorem SideAt.congr {S : nunatak.proof.Side F B} {first t l g g'} (h : SideAt S first pr t l C g k) (e : Early C C' k)
    (eg : ∀ j < k, g' j = g j) : SideAt S first pr t l C' g' k := by
  have cl (j : ℕ) (a : j < k) : claimAt R.φ R.nd pr (tab R l) C'.w g' C'.pts j = claimAt R.φ R.nd pr (tab R l) C.w g C.pts j := by
    rw [e.w (by omega)]
    exact claimAt_congr _ _ _ _ _ j fun i b => ⟨e.pt a i b, eg i (by omega)⟩
  obtain ⟨a, b, c, d, f, cap, top, h0, ht, hω, h1, h2, hs, h3, h4, h5⟩ := h
  refine ⟨a, b, c, d, f, cap, top, h0, ht, fun x y => e.w x ▸ hω x y, ?_, ?_, fun x y => ?_, ?_, ?_, ?_⟩
  · rintro rfl; rw [e.w le_rfl, eg 0 (by omega)]; exact h1 rfl
  · rintro rfl; rw [e.pts 0 (by simp), e.vec _ _ (by omega)]; exact h2 rfl
  · simp only [cl (k - 1) (by omega), eg (k - 1) (by omega)]; exact hs x y
  · rintro rfl; rw [e.vec _ _ (by omega)]; exact h3 rfl
  · rintro rfl; rw [e.vec _ _ (by omega)]; exact h4 rfl
  · rintro rfl
    simp only [e.vec first t (show 4 < 5 by omega), (e.pads rfl).1, (e.pads rfl).2, cl 4 (by omega), eg 4 (by omega)]
    exact h5 rfl
theorem Early.refl (C : Coins R) (k : ℕ) : Early C C k := ⟨fun _ => rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

end Refine.Nunatak.Check
