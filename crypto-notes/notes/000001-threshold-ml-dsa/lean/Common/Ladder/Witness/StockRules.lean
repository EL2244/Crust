import Common.Ladder.Proof.RulesTop
import Common.Hops.Main
/-! # The rules on oracles are met by classical and by quantum forgers -/
noncomputable section
namespace Common.Ladder.Witness
open Classical

/-- The two bounds of `StockFromLatticesRules` for the forger `B` with the gains `v`. -/
def Bounded {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (L qs : ℕ) (B : Chosen (V := V)) (v : Gains) : Prop :=
  let W := World.romWith ν; let F := toKeyOnly ν L B
  let p := W.mlwe65 (toMlwe W true 55 F) + W.stmsis65 (toStmsis W true F)
  W.euf65 true L B ≤ stockBound v L qs p + 1 / 2 ^ 395 ∧
  W.suf65 true L B ≤ stockBound v L qs (p + W.msis65 (toMsisStrong ν Stock.key L B)) + 1 / 2 ^ 395
/-- They hold for each program with `q` calls of the oracles, and for each quantum adversary with `q` calls in superposition
in `d` layers and `h` classical calls. -/
def RulesAreMet : Prop := ∀ (Z : Type) (V : Z → Type) [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (L qs : ℕ),
  (∀ (B : Chosen (V := V)) q, (∀ k, Law.Calls Sum.isLeft (B k) q) → Sends Sum.isLeft B qs → Bounded ν L qs B (.counted q)) ∧
  ∀ (A : Quantum.Attacker ((Rho × Mat) × Vec 6 Fq) ((Bytes ⊕ Z) ⊕ Bytes) (Two (Two (fun _ => Out) V) fun _ => Option Sig)
    (Bytes × Sig)) q d h, A.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft A.shadow qs → Bounded ν L qs A.shadow (.quantum q d h)
theorem rulesAreMet : RulesAreMet := fun Z V _ ν L qs =>
  ⟨fun B q h hs => stockFromLatticesRules Z V ν L qs B _ ((Hop.meets _ _ _ _ _).1 B q h) hs,
    fun A q d h hA hs => stockFromLatticesRules Z V ν L qs _ _ ((Hop.meets _ _ _ _ _).2 A q d h hA) hs⟩
end Common.Ladder.Witness
