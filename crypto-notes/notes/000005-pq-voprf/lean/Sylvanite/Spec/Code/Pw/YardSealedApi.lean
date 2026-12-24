import Sylvanite.Spec.Code.Pw.YardSealedCode
/-! Secrecy of data keys as a bound on the code. -/
open Aeneas Aeneas.Std sylvanite_pw ENNReal

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard Final Final.Model Code
variable [Pw.Raid.Channel] (X : Setting) {M : Model Bytes H} (N : M.Slices)
  (o : Oprf M (Option Bool)) (work : Budget → ℕ) (μ δ : ℕ → ℕ → ℝ≥0∞) (β : Budget → ℝ≥0∞)
  (thief : Bytes → (Bytes → Bool) → Adv M (Option Bool) Op Op.Ans Bool → Adv M (Option Bool) Raid.Op Raid.Op.Ans Bool)

/-- `Yard.Guarded` on the code, for tenants below 2^20 bytes. -/
def GuardedOnCode : Prop :=
  ∀ rates (tenant : Bytes) tested g p A b m T O, tenant.length < 2 ^ 20 → Calls A (Sum.elim Op.fee fun _ => 0) m →
    Op.weights.Bounds A b →
    let b := b.playing m
    let c := onSealed X rates tenant tested g p
    let A' := thief tenant tested ((c false O).clip A)
    o.fits (Op.weights.count b) (Op.weights.extra b) T → o.Covers Raid.Op.weights b T A' ∧
    gap (wins N (c false) A) (wins N (c true) A) ≤
      p + μ g (work b) + o.at' Raid.Op.weights b T (Raid.sealed X.shapes (ratesV rates) false g p false) A' +
        o.at' Raid.Op.weights b T (Raid.sealed X.shapes (ratesV rates) false g p true) A' + δ b.calls (work b) + 2 * β b

end Sylvanite.Impl.Pw.YardPlay
