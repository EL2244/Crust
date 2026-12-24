import Sylvanite.Spec.Final.QClaimsRed
/-! The two bounds on forging with reductions on lists, for a forger that another program builds. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Quantum Seeding Bridge Sylvanite.Cost
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (U : Thin C N) (k : Numbers) (g : ℕ) {Leak : Type}

/-- For each register, the forger of `Thin.Unforgeable` and the search of `Thin.UnforgeableAll`. -/
structure Thin.Pair (Leak : Type) where
  one : ∀ M, ℕ → (Qrom M).Adv Srv (Srv.Ans Leak) Forgery → U.Forger M
  all : ∀ M, ℕ → (Qrom M).Adv Srv (Srv.Ans Leak) Forgery → U.Body M

variable {U} {M : Reg Bytes}

/-- `B` runs the instruments, queries and hashes of `A`, and hashes nothing else but strings in `ok`. -/
def Forwards (ok : Bytes → Prop) {G RG α G' RG' β} (B : (Qrom M).Adv G' RG' β) (A : (Qrom M).Adv G RG α) : Prop :=
  ∀ (u : (Qrom M).E ⊕ Bytes → ℕ) m, (∀ b, ok b → u (.inr b) = 0) →
    A.Cost (Sum.elim u fun _ => 0) m → B.Cost (Sum.elim u fun _ => 0) m

/-- `le T b` holds for the bounds `b` of `Thin.Unforgeable` and `Thin.UnforgeableAll` on the forger `B` with
the calls `n`, for all orders of the lists. Instruments, queries and reads of long or spare strings are bounded by
those of `A`. -/
def Thin.Pair.Beats (r : U.Pair Leak) {G RG α} (B : (Qrom M).Adv Srv (Srv.Ans Leak) Forgery)
    (A : (Qrom M).Adv G RG α) (n : Count) (le : ℕ → ℝ≥0∞ → Prop) : Prop :=
  ∀ (K₁ K₂ : Type) [LinearOrder K₁] [LinearOrder K₂] (κ₁ : (carve U.β U.E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂) T,
    (0 < n.key → n.value = 0 → n.session = 0 → n.close = 0 → n.work ≤ T →
      let F := r.one M n.key B
      le T (k.qserver g (hardSum P (U.play κ₁ κ₂ T F)) n.key n.eval n.sharp T) ∧
      U.Uses F (2 ^ 42) T (2 ^ 32 * T) n.eval ((2 * P.nMain + P.nChk) * n.eval + n.check + 1) ∧ U.Plain F A) ∧
    ∀ u, n.key = u + 1 → n.work + 2 ^ 11 * n.session ≤ T →
      let F := r.all M u B
      le T (k.qfind (U.assumed κ₁ κ₂ n.hash F) ((n.check + 1) / 2 ^ num(digestBits)) n.key n.few n.heard T +
        n.key * (k.qseen n T + derived n.key T) + derived n.key T) ∧
      U.Frugal F A T n.ops n.eval (n.symbols (C.suite N) + (n.eval * P.nMain + 1))

end Sylvanite.Final
