import Rime.Mldsa87.Model.FewerAttempts
import Rime.Mldsa87.Witness.Live.Fine
import Rime.Mldsa87.Witness.Live.Samp
open Common
namespace Rime.Mldsa87.MaskedForm.Live
open Finset Shared.Games
open Rime.Live (times_zero)
open Rime.Mldsa87.Live (Width Zeroed zeroed fine)
set_option maxRecDepth 100000
abbrev _root_.Rime.Mldsa87.MaskedForm.Row.vp1 (ρ : Row) := ρ.dist.v₁
abbrev _root_.Rime.Mldsa87.MaskedForm.Row.vp2 (ρ : Row) := ρ.dist.v₂
theorem step_zero (b : ℤ) (k : ℕ) :
    mgfStep (.replicate 128 0, b, true) k = (.replicate 128 0, b + (k - 1), true) := by
  have v : (Vector.ofFn fun m : Fin 128 => if m = 0 then (0 : ℤ) else
      max (-2 ^ 27) (min (Vector.replicate 128 (0 : ℤ))[m] (2 ^ 27))) = .replicate 128 0 := by
    ext i hi; simp
  have f : (Vector.ofFn fun m : Fin 256 => if h : m.val < 128 then (Vector.replicate 128 (0 : ℤ))[m.val] else
      if h' : 128 < m.val then -(Vector.replicate 128 (0 : ℤ))[256 - m.val] else 0) = .replicate 256 0 := by
    ext i hi; simp
  have z : (fun x : Fin 256 => (Vector.replicate 256 (0 : ℤ))[x]) = 0 := by funext x; simp
  have sq : (Vector.ofFn fun m : Fin 128 => times 0 0 (m.castLE (by decide : 128 ≤ 256))) = .replicate 128 0 := by
    ext i hi; simp [times_zero]
  have w : squared (mirror (.replicate 128 0)) = .replicate 128 0 := by
    rw [show mirror (.replicate 128 0) = .replicate 256 0 from f, squared, z]; exact sq
  simp only [mgfStep, v, w]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i hi; simp
  · simp
  · simp
theorem fold_zero (l : List ℕ) (b : ℤ) :
    l.foldl mgfStep (.replicate 128 0, b, true) = (.replicate 128 0, b + (l.map fun k : ℕ => (k - 1 : ℤ)).sum, true) := by
  induction l generalizing b with
  | nil => simp
  | cons k l ih => rw [List.foldl_cons, step_zero, ih, List.map_cons, List.sum_cons, add_assoc]
theorem logMgf_zero : logMgf (.replicate 128 0) = (1770, true) := by
  rw [logMgf, fold_zero]; exact Prod.ext (by decide +kernel) rfl
theorem keyCheck_zero (nb nom lam : ℕ) (off : ℤ) (h : off + lam + 1770 ≤ 0) : keyCheck nb nom lam off 0 = true := by
  have p (n : ℕ) (l : Fin n) : part (0 : Vec n ℤ) l = 0 := rfl
  have g : (Vector.ofFn fun m : Fin 128 => gram 0 (m.castLE (by decide : 128 ≤ 256)) * (2 ^ 88 / nom) / 2 ^ 48) = .replicate 128 0 := by
    ext i hi; simp [gram, p, times_zero]
  have a : (Vector.ofFn fun m : Fin 128 => (lam : ℤ) * (Vector.replicate 128 (0 : ℤ))[m] / 2 ^ 10) = .replicate 128 0 := by
    ext i hi; simp
  simp only [keyCheck, g, spread, a, logMgf_zero]
  simp; omega
theorem zero₁ : Zeroed ((261, 256), 112, 256) :=
  zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem zero₂ : Zeroed ((272, 256), 112, 256) :=
  zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem zero₃ : Zeroed ((284, 256), 112, 256) :=
  zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem zero₄ : Zeroed ((295, 256), 112, 256) :=
  zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem zero₅ : Zeroed ((32 * 174100000, 1), 174100000, 1) :=
  zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem zero₆ : Zeroed ((32 * 177000000, 1), 177000000, 1) :=
  zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def widths : List Width := [((261, 256), 112, 256),
  ((272, 256), 112, 256),
  ((284, 256), 112, 256),
  ((295, 256), 112, 256),
  ((32 * 174100000, 1), 174100000, 1),
  ((32 * 177000000, 1), 177000000, 1)]
theorem samp_zero : ∀ v ∈ widths, ∃ X, gaussianSample v.1 v.2 X = some 0 := by
  simp only [widths, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨zero₁, zero₂, zero₃, zero₄, zero₅, zero₆⟩
theorem admissible_eq (c : Challenge) : admissible c = Mldsa87.admissible 3042 c := rfl
theorem fine_admissible : admissible (sampleInBall fine) = true := Mldsa87.Live.fine_admissible (by decide)
theorem choose_some (hidden t C) {c : Challenge} (h : admissible c = true) : ∃ j, choose hidden t C (fun _ => c) = some j := by
  simp only [choose, h, List.filter_true]; exact ⟨_, rfl⟩
theorem accept_zero : ∀ ρ ∈ rows.take 2, ∀ c, accept ρ.Z ρ.L ρ.lnMZ c 0 0 0 = true := by
  have : ∀ ρ ∈ rows.take 2, ∀ j : Fin 64, ρ.lnMZ.testBit j → (0 : ℤ) < (powers ρ.Z 64 192).getD j 0 := by decide +kernel
  exact fun ρ h c => Mldsa87.Live.accept_zero (this ρ h) _ c
theorem piece_rows : ∀ ρ ∈ allowed, (ρ.t < ρ.n ∨ ρ.n = ρ.t) ∧ ρ.off + ρ.tilt + 1770 ≤ 0 ∧
    (ρ.dist = .uniform ∨ 0 < ρ.vp1 ∧ (ρ.t = 2 ∧ ρ.n ≤ 3 ∨ ρ.n = ρ.t → ((ρ.vp1, 256), ρ.vp2, 256) ∈ widths)) := by decide +kernel
theorem first_gauss : ∀ ρ ∈ rows.take 2, ρ.dist ≠ .uniform := by decide +kernel
theorem first_rows : ∀ ρ ∈ rows.take 2, ρ.t = 2 ∧ 2 ≤ ρ.n ∧ ρ.n ≤ 3 ∧ 0 < ρ.K ∧ ((32 * ρ.V, 1), ρ.V, 1) ∈ widths := by decide +kernel
end Rime.Mldsa87.MaskedForm.Live
