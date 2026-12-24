import MoulinMajority.Sealed.Keys.RealKem.Witness
import MoulinMajority.Sealed.Keys.RealKem.More
import MoulinMajority.Sealed.Keys.RealKem.Algorithm.Statement
import Moulin.TwoPhase.Statement
/-! # Key runs with a KEM that all can run: the term of the KEM at the usual game for one key

The term of the KEM is joined down to the usual game of IND-CCA2 with one key and one challenge, and each solver in this game is a named circuit. The limits and
prices of `RealKem/Witness` and `RealKem/Algorithm/Statement` hold: this road costs the factor 2 m n, the counted calls go to private oracles alone, so no count bounds the
advantage, and work is not counted. Calls in the usual game are counted on programs, which the circuits act as. The factor is 2^48, 2^71
and 2^76 at S = 2^31, 2^54 and 2^59 among 256 machines. All three pass the reserve that security/margins.md gives ML-KEM-1024 at depth 2^64, and the last two also
those in gates and at depth 2^40 (`StandardKem/Joined`). On this road the search on one ciphertext ends the bound once steps times depth reach 2^206, 2^183 and 2^178, or at
classical work of 2^208, 2^185 and 2^180 (2^196, 2^173 and 2^168 at the lattice estimate of 262.3 bits in gates, with a step as 2^18 gates). At the circuits' counts the quantum prices are up to four times larger. These prices assume more than the published proof of the transform
gives: its term for failures, at the rate 2^-175 and the factor 2^48, is void from 2^50 steps in the quantum form and at 2^128 hash calls in the classical one (all by hand).
No bound uses `PerKey`, so 2^8 of the factor is slack. -/
noncomputable section
namespace MoulinMajority.Sealed.Keys.RealKem
open Common Common.Threshold

/-- The solver for ciphertext number c at machine j, in the usual game. -/
def single {G : Setup} {α : Type} (K : MoulinMajority.Kem) (named : Bool) (W : Wire G) (win : Goal (layered W) α) (m c : ℕ) (j : Party G) (A : Threshold.Adversary (real K W) α) :=
  StandardKem.toStandard.run ((toKem (kit K G m) c j).run ((solver K named W win).run A))
/-- If each such solver has advantage at most ε, the term of the KEM has this bound. -/
def Joined : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (W : Wire G) (α : Type) (win : Goal (layered W) α) (M S : ℕ) A (ε : ℝ), G.Ok → Paced A M S → let m := 2 ^ 8 * S
  (∀ named, ∀ c < m, ∀ j, StandardKem.standard K (single K named W win m c j A) ≤ ε) →
  kemTerm K W win M S A ≤ 2 * (m * G.n * (ε + (2 ^ 8 * S + 2 ^ 3 * M * (G.n + 2 ^ 8) + 2 : ℕ) * spread K)) + slips G M S K.fail (spread K)
/-- It acts as a named circuit with two calls in two layers for each call of a quantum adversary, so both have one advantage. -/
def SingleInBound : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (W : Wire G) (α : Type) named (win : Goal (layered W) α) m c j (A : Attacker K W α) q d h N b, G.Ok →
  (∀ a g, Law.Calls (fun _ => true) (win a g) 5) → Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h →
  ∃ D, Moulin.TwoPhase.Circuit (((solver K named W win).comp (toKem (kit K G m) c j)).comp StandardKem.toStandard) (fun _ => false) A 1 q d (solverCalls G N + 1 * h) b D ∧
    (∀ i, Quantum.Same (single K named W win m c j A.shadow i) (D i)) ∧ StandardKem.standard K (single K named W win m c j A.shadow) = StandardKem.standard K D
/-- The calls of such a solver in the usual game. -/
def SingleCounted : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (W : Wire G) (α : Type) named (win : Goal (layered W) α) (M S : ℕ) A m c j, G.Ok → Paced A M S →
  ∀ y, Law.Calls (fun _ => true) (single K named W win m c j A y) (2 ^ 8 * S + 2 ^ 3 * M * (G.n + 2 ^ 8) + 2)
/-- A challenge under the key of machine j. -/
def toKey {G : Setup} (j : Party G) : KemCall G → Bool | .enc i => decide (i = j) | _ => false
/-- Each solver for many keys asks for at most S challenges under one key. -/
def PerKey : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (W : Wire G) (α : Type) named (win : Goal (layered W) α) (M S : ℕ) A j pk, Paced A M S →
  Law.Calls (toKey j) ((solver K named W win).run A pk) S
end MoulinMajority.Sealed.Keys.RealKem
