import SpongeEnd.Join
import SpongeEnd.Bin
import SpongeEnd.Work
import SpongeKem.Top
import SpongeKem.Spread
import SpongeKem.ReadsTop
import SpongeProg.Top
/-! The end theorems over the permutation: x86-64 and AArch64 in one game. -/
namespace Threshold.Moulin.Perm
open Skel Processor

theorem joins (k : Ora.Kit) : ∃ Rep, Ora.Refines (text JCode.entry) fits Rep ∧ Blind Rep :=
  (Ora.refines k).elim fun _ h => Ora.refines_blind (Ora.refines_opened h)
theorem cost (e : Entry) : ∃ n, n < 2 ^ 31 ∧ (text JCode.entry e).cost = some n :=
  have k := Ora.kit fun _ _ => 0
  (joins k).elim fun _ h => h.1.cost e
theorem dual_term (q B) : OneOracle.dual.term q B = E2E.succSTM B := by simp only [OneOracle.dual]
theorem dual_calls {q} {B : OneOracle.Solve} (h : ∀ sb M t, (B sb M t).Budget (fun _ => 1) q) : OneOracle.dual.calls q B := h
noncomputable def reduction := reduce showsOn JCode.entry fits
noncomputable def reductionA := reduceA showsOn JCode.entry fits
attribute [local irreducible] Ora.reduce Ora.reduceA OneOracle.dual
/-- **Unforgeability over a random permutation**, with corrupt sets fixed ahead, and under adaptive corruption. -/
theorem secure : Secure (moulin JCode.entry) JCode.entry moulinK OneOracle.dual reduction := fun m W A z l hW hm h => by
  obtain ⟨a, b0, b, b1, b2, b3, b4⟩ := fixed_le carried hW h
  have s := Ora.secure_of joins hm spread (q := 4 * z.q) (by have := h.1; omega) (by omega) h.2.1 hW _ b0 b b1 b2 b3 b4
  intro few all R
  rw [dual_term, show (1 / 2 ^ 289 : Rat) = 2 * (1 / 2 ^ 290) by decide +kernel]
  exact ⟨Rat.le_trans a (Rat.add_le_add_right.2 s.1), dual_calls s.2.1, s.2.2, Ora.reduce_counted cost m b0 b1⟩
theorem secureA : SecureA (moulin JCode.entry) JCode.entry moulinK OneOracle.dual reductionA := fun m W A z l ν hW hm h => by
  obtain ⟨a, b0, b, b1, b2, b3, b4, b5⟩ := falling_le carried (fun d => (hW d).1) h
  have s := Ora.secureA_of joins hm spread (q := 4 * z.q) (by have := h.1; omega) (by omega) h.2.1 hW _ b0 b b1 b2 b3 b4 b5
  unfold Under
  intro few all
  rw [dual_term]
  exact ⟨Rat.le_trans a (Rat.le_trans (Rat.add_le_add_right.2 s.1) (Rat.add_le_add_left.2 (term_le
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _) _)))), dual_calls s.2.1, s.2.2,
    Ora.reduceA_counted cost m b0 b1⟩
/-- **The priced bounds.** -/
theorem priced : Priced (moulin JCode.entry) JCode.entry moulinK OneOracle.dual reduction := priced_of secure
theorem pricedA : PricedA (moulin JCode.entry) JCode.entry moulinK OneOracle.dual reductionA := pricedA_of secureA
end Threshold.Moulin.Perm
