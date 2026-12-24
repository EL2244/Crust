import Graupel.Statement.Strong.Release.Costs
/-! # Graupel: figures for the term on collisions, and a code for the answers of the solvers

The figures concern the term on two inputs of the hash with equal first 48 bytes, in the strong bounds at a true
release. The one-more bounds and the bounds for lists, by hashes and by points, do not have it. -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Solver (oracles)
open Graupel.Release

/-- At 2 ^ 128 oracle calls the classical term is 2 ^ (-129) or more, and the strong bound with all advantages at zero lies
above 2 ^ (-125.8). In the quantum bound the term is 2 ^ (-123) at D = 2 ^ 128 if all calls are classical, under
2 ^ (-165) at 2 ^ 64 calls in sequence and up to 2 ^ 64 messages, and 1 or more at 2 ^ 189 classical calls. -/
def CollisionTerm : Prop :=
  (∀ M ≤ 2 ^ 64, ∀ ε ≥ 0, let n := calls (2 ^ 128 + 7) M
    1 / 2 ^ 129 ≤ n ^ 2 / 2 ^ 387 ∧ (2 : ℝ) ^ (-125.8 : ℝ) < n ^ 2 / 2 ^ 387 + bound n ε 0 0 (2 ^ (1.21 : ℝ) * 0)) ∧
  (let n := calls (2 ^ 127 - 2 ^ 65) 0; n = 2 ^ 128 ∧ n * n / 2 ^ 379 = 1 / 2 ^ 123) ∧
  (∀ M ≤ 2 ^ 64, let n := calls (2 ^ 64 + 7) M; (2 ^ 64 * 2 ^ 64 + n) * n / 2 ^ 379 < 1 / 2 ^ 165) ∧
  let n := calls (2 ^ 189) 0; 1 ≤ n * n / 2 ^ 379
/-- All answers embed in one finite type. -/
def Finitely {Z : Type} (V : Z → Type) : Prop := ∃ M, ∀ z, Nonempty (V z ↪ Fin M)
/-- The private oracles of the seven reductions below the first layer P have such answers. -/
def FinitelyBelow {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type}
    (P : Layer (Given E) (Moves F T N) α (Given E) (Moves F T N) (Forgery types)) : Prop :=
  Finitely (Marks.Solver.keyed F T N C P).V ∧ Finitely (Marks.Solver.collision F T N C P).V ∧
  Finitely (Marks.Solver.opening F T N C P).V ∧ Finitely (Marks.Solver.circular F T N C P).V ∧
  Finitely (Marks.Solver.generator F T N C P).V ∧ (∀ m, Finitely (Marks.Solver.lock F T N C P m).V) ∧
  Finitely (Marks.Solver.forger F T N C P).V
/-- The counts in the usual model hold for each one-to-one code of the answers in a finite group. Such a code exists if the
answers of the private oracles and of the problem's own oracle embed in a finite type. They do for the seven reductions in
the three forms, for the reduction to MSIS by points and for the hash, which is the forger's own oracle. The further
solvers of MLWE, SelfTargetMSIS and LWE are not covered. -/
def Coded : Prop := (∀ (E : Evaluator) (F : Primitives E) T N C,
    (∀ n, FinitelyBelow F T N C (OneMore.packing F T N n)) ∧ FinitelyBelow F T N C (Marks.Solver.alone F T N) ∧
    ∀ n, FinitelyBelow F T N C (Marks.Solver.sorted F T N n) ∧ Finitely (Marks.Solver.msis F T N C n).V) ∧
  Finitely (fun _ : Bytes => Out) ∧
  ∀ (Q Z : Type) (R : Q → Type) (V : Z → Type) (o : Q → Bool), (∃ M, ∀ x, o x → Nonempty (R x ↪ Fin M)) → Finitely V →
    ∃ (G : Type) (_ : Fintype G) (_ : AddCommGroup G) (enc : (x : Q ⊕ Z) → Two R V x → G), ∀ x, oracles o x → Injective (enc x)
end Graupel.Control
