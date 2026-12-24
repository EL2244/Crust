import Graupel.Adaptive.Keygen.Statement.NetBack
import Moulin.Proof.Engine.EndRows
/-! # Part (b) on the lattice engine: trapdoors at one more place, row by row -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack.Hop
open Classical Finset Function Common
open Moulin.Engine (Crs Trapdoor O Q0 pos distM draws learning elt below)
open Moulin.Engine.End
open Net (Seat Base)
open scoped ENNReal
variable {N : ℕ} {α : Type}

/-- The chance that a program with no calls returns true. -/
def sure (p : Closed Bool) : ℝ≥0∞ := fixed (fun _ => ()) p true
theorem sure_draws (p : Moulin.Engine.M α) (f : α → Closed Bool) : sure (draws p >>= f) = mean (distM 0 p) fun a => sure (f a) := by
  induction p with
  | ret a => exact (mean_pure a fun a => sure (f a)).symm
  | coin m k ih => exact (PMF.bind_apply ..).trans ((congrArg (mean _) (funext ih)).trans (mean_bind ..).symm)
  | ask x k ih =>
    cases x with
    | hash y => exact ih _
    | gauss a b => exact (PMF.bind_apply ..).trans ((congrArg (mean _) (funext ih)).trans (mean_bind ..).symm)
    | pick μ => exact (PMF.bind_apply ..).trans ((congrArg (mean _) (funext ih)).trans (mean_bind ..).symm)
attribute [local irreducible] Moulin.Engine.elt Moulin.Engine.family eltP familyP in
theorem trapdoors_law : distM 0 (trapdoors N) = plantP (Base N) (gauss 3.2 0) :=
  have g := Has.family fun _ : Fin 6 => (Has.gauss (H := 0) 3.2 0).elt 16
  Has.lawM (.family fun _ => .family fun _ => g.bind fun _ => g.bind fun _ => .pure _)
theorem learning_means (d q k m : ℕ) (D : (Fin m → Fin k → O) × (Fin m → O) → Closed Bool) : learning d q k m D =
    let u := eltP d (belowP q); let g := eltP d (gauss 3.2 0); let μ := each m fun _ => each k fun _ => u
    |(mean μ fun A => mean (each k fun _ => g) fun s => mean (each m fun _ => g) fun e =>
        sure (D (A, fun i => pos q (∑ j, A i j * s j + e i)))).toReal -
      (mean μ fun A => mean (each m fun _ => u) fun b => sure (D (A, b))).toReal| := by
  have row : distM 0 (each m fun _ => elt d (below q)) = each m fun _ => eltP d (belowP q) := (Has.each fun _ => (Has.below _).elt _).lawM
  have mat : distM 0 (each m fun _ => each k fun _ => elt d (below q)) = each m fun _ => each k fun _ => eltP d (belowP q) :=
    (Has.each fun _ => .each fun _ => (Has.below _).elt _).lawM
  have err (a : ℕ) : distM 0 (each a fun _ => elt d (Coin.call (Moulin.Engine.Ask.gauss 3.2 0))) = each a fun _ => eltP d (gauss 3.2 0) :=
    (Has.each fun _ => (Has.gauss _ _).elt _).lawM
  have ret {β : Type} (a : β) : distM 0 (pure a : Moulin.Engine.M β) = .pure a := rfl
  have top (p : Closed Bool) : odds p = (sure p).toReal := rfl
  simp only [learning, top, sure_draws, lawM_bind, mean_bind, row, mat, err, ret, mean_pure]
variable (h : Seat N) (φ : Crs (Base N) → Trapdoor (Base N) → ℝ≥0∞)
/-- The mean of φ with trapdoors at all other places and in the rows of h below g. -/
def upTo (g : ℕ) : ℝ≥0∞ := mean (stringP (Base N)) fun s => mean (plantP (Base N) (gauss 3.2 0)) fun π =>
  φ (planted s π fun i l => i ≠ h ∨ l.val < g) π
/-- The same with the matrix A and the row b in row g. -/
def given' (g : Fin 32) (x : (Fin 6 → Fin 6 → O) × (Fin 6 → O)) : ℝ≥0∞ :=
  mean (stringP (Base N)) fun s => mean (plantP (Base N) (gauss 3.2 0)) fun π =>
    φ (planted { s with Ae := fun e i => x.1 i e, W := update s.W h (update (s.W h) g x.2) } π fun i l => i ≠ h ∨ l < g) π
theorem again_row (g : Fin 32) (ψ : Crs (Base N) → ℝ≥0∞) : (mean (stringP (Base N)) fun s => mean (rowP entryP) fun b =>
    ψ { s with W := update s.W h (update (s.W h) g b) }) = mean (stringP (Base N)) ψ := by
  rw [mean_string, mean_string ψ]
  congr 1; funext s; congr 1; funext A
  rw [mean_comm, mean_entry _ h g]
theorem planted_succ (g : Fin 32) (x e : Fin 6 → O) (s : Crs (Base N)) (π : Trapdoor (Base N)) :
    planted { s with W := update s.W h (update (s.W h) g fun i => pos Q0 (∑ j, s.Ae j i * x j + e i)) } π (fun i l => i ≠ h ∨ l < g) =
      planted s (update π h (update (π h) g (x, e))) fun i l => i ≠ h ∨ l.val < g + 1 := by
  unfold planted; congr 1; funext c l i
  by_cases a : c = h
  · subst a
    by_cases b : l = g
    · subst b; simp [mul_comm]
    · have : l.val < g + 1 ↔ l < g := by rw [Fin.lt_def]; have := Fin.val_ne_of_ne b; omega
      simp [b, this]
  · simp [a]
variable {φ} (blind : ∀ s π y, φ s (update π h y) = φ s π)
include blind
theorem learning_eq (g : Fin 32) {D : (Fin 6 → Fin 6 → O) × (Fin 6 → O) → Closed Bool}
    (e : ∀ x, sure (D x) = given' h φ g x) :
    learning 16 Q0 6 6 D = |(upTo h φ (g + 1)).toReal - (upTo h φ g).toReal| := by
  rw [learning_means]
  simp only [e, given', upTo]
  rw [← entryP, ← rowP, ← rowP]
  congr 3
  · rw [← again_Ae]
    congr 1; funext A
    conv_rhs => enter [2, s]; rw [mean_plant _ h g]
    rw [mean_comm (stringP _)]
    congr 1; funext x
    rw [mean_comm (stringP _)]
    simp only [← planted_succ, blind]
  · rw [← again_row h g, ← again_Ae]
    congr 1; funext A
    rw [mean_comm]
    simp only [Fin.lt_def]
/-- The hops over the 32 rows. -/
theorem rows_le {D : Fin 32 → (Fin 6 → Fin 6 → O) × (Fin 6 → O) → Closed Bool}
    (e : ∀ g x, sure (D g x) = given' h φ g x) :
    (upTo h φ 0).toReal ≤ ∑ g, learning 16 Q0 6 6 (D g) + (upTo h φ 32).toReal := by
  have step (g : ℕ) (l : g ≤ 32) : (upTo h φ 0).toReal ≤ ∑ k ∈ range g, |(upTo h φ (k + 1)).toReal - (upTo h φ k).toReal| + (upTo h φ g).toReal := by
    induction g with
    | zero => simp
    | succ g ih =>
      have := ih (by omega)
      have := neg_abs_le ((upTo h φ (g + 1)).toReal - (upTo h φ g).toReal)
      rw [sum_range_succ]; linarith
  simp only [learning_eq h blind _ (e _)]
  rw [Fin.sum_univ_eq_sum_range (fun k => |(upTo h φ (k + 1)).toReal - (upTo h φ k).toReal|) 32]
  exact step 32 le_rfl
end Graupel.Adaptive.Keygen.NetBack.Hop
