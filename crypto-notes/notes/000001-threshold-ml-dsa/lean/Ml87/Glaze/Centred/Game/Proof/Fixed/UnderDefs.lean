import Glaze.Game.Proof.Fixed.BaseDefs
-- A copy of `Glaze.Centred.Game.Proof.Fixed.UnderDefs` at the constants of ML-DSA-87.
/-! # Bounds on the divergence of one value, for variances that share a ladder -/
namespace Glaze.Game.Fixed.Third
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S Rime.Lemmas.Sampler.S.Cert Glaze.Game.Fixed

def boundOn (m S : List ℕ) (a b : ℕ) : ℕ :=
  16384 * 1007 * (1001 * chiU S (a / b) + 1000 * 2 ^ 146) + 2000000 * 16384 * 2 ^ 150 + 2002000 * linOf m.length (a / b + 1) * 2 ^ 160
/-- All variances of the list have the ladder m, and lie under their bounds. -/
def under (g : List ℕ × List ((ℕ × ℕ) × ℕ)) : Bool :=
  let S := (S.K.heavy g.1).2.1
  g.2.all fun p => decide (ladder p.1.1 p.1.2 = g.1) && Nat.ble (boundOn g.1 S p.1.1 p.1.2) (p.2 * (2000000 * 2 ^ 133))
theorem under_of {g} (h : under g = true) : ∀ p ∈ g.2, Under p := fun p hp => by
  have := List.all_eq_true.1 h p hp
  rw [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, ← this.1] at this
  exact this.2

end Glaze.Game.Fixed.Third
