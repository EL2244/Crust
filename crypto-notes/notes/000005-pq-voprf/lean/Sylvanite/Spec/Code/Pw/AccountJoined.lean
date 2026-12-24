import Sylvanite.Spec.Code.Pw.AccountPlays
import Sylvanite.Spec.Passwords.AccountClaims
/-!
`OnCode`: on the game on code/pw/src/porter.rs and the core's API, the gaps are bounded by `loss`, with calls beyond
the sizes of `small` refused on both sides in `obs` and not made in `swap`.
-/
open ENNReal
namespace Sylvanite.Impl.Pw.AccountPlay
open Sylvanite.Pw Account Final Final.Model Code Ind
variable (X : Setting) {M : Model Bytes H} (N : M.Slices) (o : Oprf M (Option Bool)) (work : Budget → ℕ) (δ : ℕ → ℕ → ℝ≥0∞)

open Classical in
/-- Calls beyond the sizes of `small` are refused in `obs`, on both sides, and not made in `swap`. -/
structure OnCode : Prop where
  obs : ∀ A b T O, o.Covers weights b T A → let A' := (onPorter X O).clip A
    gap (wins N (onPorter X) A) (X.played (actor X.shapes).game A' true) ≤ loss X.shapes o work δ b T A'
  swap : ∀ (A : M.Adv (Swap (leakage.shown (Option Bool))) Swap.Ans Bool) b T O, let A x := reads (swapped x A)
    (∀ x, o.Covers weights b T (A x) ∧
      Calls (A x) (Sum.elim (fun q => if (onPorter X O).small q then 0 else 1) fun _ => 0) 0) →
    gap (wins N (onPorter X) (A false)) (wins N (onPorter X) (A true)) ≤
      loss X.shapes o work δ b T (A false) + loss X.shapes o work δ b T (A true)

end Sylvanite.Impl.Pw.AccountPlay
