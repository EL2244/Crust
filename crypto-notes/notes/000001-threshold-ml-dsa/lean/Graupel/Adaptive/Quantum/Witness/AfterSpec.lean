import Graupel.Adaptive.Keys.Witness.Spec
import Graupel.Adaptive.Quantum.Statement.AfterSolvers
import Graupel.Adaptive.Quantum.Witness.Spec
/-! # After influenced keys, with calls in superposition: witnesses and controls

The claims are those of Spec for the games in three stages, with the limits that are named there. The choice and the change
of the probe are fixed ones. No claim here shows that its corruption is served or that the picked key is in use, which
After.Control.Served shows for a classical program. The size of the bound at 2 ε has no proved figure. -/
noncomputable section
namespace Graupel.Adaptive.After.Steady
open Classical Finset Common Common.Threshold Graupel.Falls Graupel.Adaptive.After.Control
variable {S : Source} {E : Evaluator} (F : Primitives E) (T N : ℕ)
/-- A classical adversary as a quantum program with no slot. -/
def classical (A : Adversary S F T N) : QuantumAdversary S F T N :=
  ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun y => Quantum.after (A y) .ret⟩
/-- It plays as A does, so the witnesses and controls of the classical games hold here. -/
def Covers : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N (A : Adversary S F T N) qH M, Bounded F T N A qH M →
  (classical F T N A).shadow = A ∧ (classical F T N A).Caps (isOracle F T N) 1 0 0 qH
/-- For the thief of the classical controls all advantages in the bounds are 0. -/
def Small : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C C' : Finset Party) d msg rel ε q l h M, Disjoint C C' → 1 ≤ T → #C + #C' = T →
  limit F T N (thief dealer F T N C C' () d msg) dealt Dealt.table rel ε q l h M = Adaptive.Steady.size q l h M ε
/-- Corrupts i and makes the choice and the change. Then one slot, whose input holds all views with the same amplitude, reads
the gate value of the pair of i and j under the picked key. The program returns f. -/
def probe (c : S.Choice) (d : Change) (i j : Party) (f : Forgery types) : QuantumAdversary S F T N :=
  ⟨{ X := Digest, V := Key, W := Unit, K := 1 }, fun z => if z.2.1 = 0 then 1 / 2 ^ 256 else 0, fun _ =>
    .ask (.inl (.inl (.corrupt i))) fun _ => .ask (.inr c) fun _ => .ask (.inl (.inr d)) fun _ => .layer univ (fun view =>
      call (Sum.inl (Sum.inl (Move.oracle (S := scheme F T N) (.inr (d.keys (min i j, max i j), .gate (min i j) (max i j) view j))))))
      (.ret f)⟩
/-- The probe meets the counts with one call in superposition and three other moves, and not with no slot. At each stage the
game answers an oracle call by one call of its oracles, and keeps its state, and so does the game in the clear. -/
def Met : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N (c : S.Choice) d i j f, let B := probe F T N c d i j f
  B.Caps (isOracle F T N) 1 1 1 0 ∧ ¬ B.Caps (isOracle F T N) 1 0 1 0 ∧ (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) 3) ∧
  (∀ test, Law.Pointwise (isOracle F T N) (fun _ => true) 1 (answer S F T N test)) ∧
  ∀ κ, Law.Pointwise Move.isOracle (fun _ => true) 1 fun x (g : Config (scheme F T N) × List Release.Entry) =>
    (fun r => (r.1, r.2, entries F T N Tamper.Release.Clear κ g.1 x r.1 ++ g.2)) <$> (model F T N).answer x g.1
/-- After the altered dealer, if the probe's signature has a long response, all advantages in the bounds are 0. -/
def Probed : Prop := ∀ (E : Evaluator) (F : Primitives E) T N d i j (f : Forgery types), ¬ Common.size (centred f.sig.z) < 524288 - 196 →
  ∀ rel ε q l h M, limit F T N (probe (S := dealer) F T N () d i j f).shadow dealt Dealt.table rel ε q l h M = Adaptive.Steady.size q l h M ε
set_option exponentiation.threshold 500 in
/-- The answers of each solver's oracles have a one-to-one code in a finite group. -/
def Coded : Prop := ∀ (E : Evaluator) (F : Primitives E) T N rel,
  let Row {S : Source} {I Q α : Type} {R : Q → Type} (L : Layer (Given E) (Reply S F T N) (Forgery types) I R α) (o : Bool) : Prop :=
    KeySeed.Coded (Two R L.V) (Proof.Solver.oracles fun _ => o)
  (∀ S (D : Drift S), Row (toCollision S F T N) false ∧ Row (Solver.generator D F T N rel) false ∧
    (∀ m, Row (Solver.lock D F T N rel m) false) ∧ Row (Solver.forger D F T N rel) true ∧
    Row ((Solver.forger D F T N rel).comp Standard.toMlwe) true ∧ Row ((Solver.forger D F T N rel).comp Standard.toStmsis) true ∧
    ∀ r, Row ((Solver.generator D F T N rel).comp (Standard.toLwe r)) false) ∧
  Row ((Solver.central dealer F T N).comp (Dealt.toOpening rel)) false ∧ Row ((Solver.central dealer F T N).comp (Dealt.toCircular rel)) false
end Graupel.Adaptive.After.Steady
