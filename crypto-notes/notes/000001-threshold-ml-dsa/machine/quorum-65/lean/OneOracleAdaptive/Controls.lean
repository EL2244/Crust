import OneOracleAdaptive.Stmt
import OneOracle.Law
/-! Tests of the bounds: they read the term at the number of all queries, with the weight of the term with two oracles, and they hold the claims. -/
namespace Threshold.Moulin.OneOracle
variable {x y γ : Rat} {s q n k r g ν : Nat} {z : Size}
noncomputable def mark (a : Nat) : Form := ⟨fun m B => dual.term m B + if m = a then 1 else 0, dual.calls⟩
theorem moved {x w a b c d e : Rat} : x + 21 / 20 * (w * (153 / 100)) ≤ 21 / 20 * (w * (153 / 100 * (a + (b + 1)) + c + d) + e) ↔
    x ≤ 21 / 20 * (w * (153 / 100 * (a + b) + c + d) + e) := by grind
example {B} : Bounded (mark (q + 2 ^ 33 * (n + 1))) (x + 21 / 20 * (g * (153 / 100))) B γ q n k r g ↔ Bounded dual x B γ q n k r g := by
  simp only [Bounded, mark, if_true, Rat.add_assoc (g * _ : Rat), moved]
example {B} : BoundedH (mark (q + 2 ^ 33 * (n + 1))) (x + 21 / 20 * (g * (153 / 100))) B γ q n k r g ↔ BoundedH dual x B γ q n k r g := by
  simp only [BoundedH, mark, if_true, Rat.add_assoc (g * _ : Rat), moved]
example {B} : Bounds (mark (z.all 0)) (x + 21 / 20 * (z.g * (153 / 100))) y B z ν γ ↔ Bounds dual x y B z ν γ := by
  simp only [Bounds, Below, mark, if_true, Rat.add_assoc (z.g * _ : Rat), moved]
example {B} : BoundsS (mark (z.all 0)) (x + 21 / 20 * (z.g * (153 / 100))) B z ν γ ↔ BoundsS dual x B z ν γ := by
  simp only [BoundsS, mark, if_true, Rat.add_assoc (z.g * _ : Rat), moved]
example {ψ B} (h : BoundedQ ψ x B γ s q n k r g) : Large fun l => Large fun l' => x ≤ 21 / 20 * (21 / 20 * g * (159 / 100 *
    ((Skel.Q.tabs B.l B.v l).E fun t => (Skel.Q.tabs B.l B.v' l').E fun t' => E2E.QM.advMLWEq (B.dist t t') + ψ.term (q + 2 ^ 32 * (n + 1)) B t t') +
      1 / 2 ^ 194) + advKem k r B.kem + deltaQ γ q (q + 2 ^ 32 * (n + 1)) n (k * r) g) := h.1
example {t B B' B'' x'} : ¬ Bounded ⟨t, fun _ _ => False⟩ x B γ q n k r g ∧ ¬ BoundedH ⟨t, fun _ _ => False⟩ x B γ q n k r g ∧
    ¬ BoundsS ⟨t, fun _ _ => False⟩ x B' z ν γ ∧ (Three ⟨t, fun _ S => S ≠ B''.1.solve⟩ x' B'' z ν γ → False) ∧
    (Three ⟨t, fun _ S => S ≠ B''.2.1.solve⟩ x' B'' z ν γ → False) :=
  ⟨fun h => h.2.1, fun h => h.2.1, fun h => h.2.2.2, fun h => h.1.2 rfl, fun h => h.2.1.2 rfl⟩
example {t B} : ¬ BoundedQ ⟨t, fun _ _ _ => False⟩ x B γ s q n k r g := fun h => h.2.1
/-- The three terms and their claims, written out. -/
example {B} : (way false).term q B = 51 / 40 * Target.succ 724481 (byTables B) + (q + 2) / 2 ^ 400 ∧ (way true).term q B =
    (1 + 1 / 2 ^ 72) * Target.succ 724481 (byInjection B) + ((q + 2) / 2 ^ 400 + ((3 * q : Nat) + 1) * (3 * q : Nat) / 2 ^ 385) := by
  simp only [way, std, Target.zeta, Target.loss, Target.lossU, Target.factor, and_self]
example {B t t'} : wayQ.term q B t t' = 51 / 40 * Target.succ 724481 (byTablesQ (one B t t')).den + 5 * (2 * (q : Rat) + 1) ^ 2 / 2 ^ 400 := by
  simp only [wayQ, stdQ, Target.zeta, Target.lossQ]
example {c B} (h : (way c).calls q B) : (∀ sb M t, (B sb M t).Budget (fun _ => 1) q) ∧ reads (3 * q) B ∧
    ∀ A, (cond c byInjection byTables B A).Budget (fun _ => 1) (q + 1) := by cases c <;> exact h
example {B t t' A} (h : wayQ.calls s q B) : dualQ.calls s q B ∧ Target.ReadsQ (6 * q) (one B t t') ∧
    ((byTablesQ (one B t t')).run A).Budget (fun _ => 1) 1 (2 * q + 1) ∧ ((byTablesQ (one B t t')).run A).Budget (fun _ => 0) 1 (2 * s) :=
  ⟨h.1, (h.2 t t').1, (h.2 t t').2 A⟩
end Threshold.Moulin.OneOracle
