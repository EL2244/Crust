import IncrementalProofs.SumcheckChain
/-! NAND steps: F on all of K^s, q~. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs
variable {K : Type} [Field K]

/-- a NAND circuit with s gates: an input of gate g is an output of the last step (inl)
or an earlier gate (inr) -/
structure Circ (n s : ℕ) where
  out : Fin n → Fin s
  inp : (g : Fin s) → Bool → Fin n ⊕ {g' : Fin s // g' < g}
namespace Circ
variable {n s : ℕ} (C : Circ n s)
def wire {R : Type} (z : Fin n → R) (v : Fin s → R) (g : Fin s) (b : Bool) : R :=
  Sum.elim z (fun g' => v g') (C.inp g b)
/-- gate values under a gate function -/
def gates {R : Type} (nand : R → R → R) (z : Fin n → R) (g : Fin s) : R :=
  nand (match C.inp g false with | .inl i => z i | .inr g' => gates nand z g'.1)
    (match C.inp g true with | .inl i => z i | .inr g' => gates nand z g'.1)
termination_by g.1
decreasing_by all_goals exact g'.2
theorem gates_eq {R : Type} (nand : R → R → R) (z : Fin n → R) (g : Fin s) :
    C.gates nand z g = nand (C.wire z (C.gates nand z) g false) (C.wire z (C.gates nand z) g true) := by
  rw [gates]; unfold wire
  cases C.inp g false <;> cases C.inp g true <;> rfl
theorem gates_uniq {R : Type} (nand : R → R → R) (z : Fin n → R) (v : Fin s → R)
    (h : ∀ g, v g = nand (C.wire z v g false) (C.wire z v g true)) : v = C.gates nand z := by
  funext g
  induction g using WellFoundedLT.induction with
  | ind g ih =>
    have : ∀ b, C.wire z v g b = C.wire z (C.gates nand z) g b := fun b => by
      unfold wire; rcases C.inp g b with i | g'
      · rfl
      · exact ih _ g'.2
    rw [h, gates_eq, this, this]
/-- the Boolean function F: B^n → B^n -/
def fB (z : Fin n → Bool) : Fin n → Bool := fun i => C.gates (fun a b => !(a && b)) z (C.out i)
/-- F on ALL of K^s -/
def FK (u : Fin s → K) : Fin s → K := C.gates (fun a b => 1 + a * b) (fun i => u (C.out i))
def qt (x : K × (Fin s → K) × (Fin s → K)) : Fin s → K := fun g =>
  x.1 * x.2.2 g + x.1 * x.1 +
    C.wire (fun i => x.2.1 (C.out i)) x.2.2 g false * C.wire (fun i => x.2.1 (C.out i)) x.2.2 g true

theorem qt_zero : C.qt (0 : K × _) = 0 := by
  funext g; unfold qt wire; cases C.inp g false <;> simp
theorem qt_one [CharP K 2] (u v : Fin s → K) : C.qt (1, u, v) = 0 ↔ v = C.FK u := by
  have two := CharTwo.two_eq_zero (R := K)
  constructor
  · intro h
    refine C.gates_uniq _ _ _ fun g => ?_
    have := congrFun h g
    simp only [qt, Pi.zero_apply] at this
    linear_combination this - (1 + C.wire (fun i => u (C.out i)) v g false *
      C.wire (fun i => u (C.out i)) v g true) * two
  · rintro rfl
    funext g
    have := C.gates_eq (fun a b : K => 1 + a * b) (fun i => u (C.out i)) g
    simp only [qt, Pi.zero_apply, FK]
    linear_combination (C.gates (fun a b : K => 1 + a * b) (fun i => u (C.out i)) g) * two - this
/-- Boolean outputs give a Boolean next configuration, with out(F u) = F(out u) -/
theorem FK_bool [CharP K 2] (u : Fin s → K) (z : Fin n → Bool) (h : (fun i => u (C.out i)) = bv z) :
    C.FK u = bv (C.gates (fun a b => !(a && b)) z) ∧ (fun i => C.FK u (C.out i)) = bv (C.fB z) := by
  have : C.FK u = bv (C.gates (fun a b => !(a && b)) z) := by
    unfold FK; rw [h]
    refine (C.gates_uniq _ _ _ fun g => ?_).symm
    have w : ∀ b, C.wire (bv z : _ → K) (bv (C.gates (fun a b => !(a && b)) z)) g b
        = if C.wire z (C.gates (fun a b => !(a && b)) z) g b then 1 else 0 := fun b => by
      unfold wire; cases C.inp g b <;> rfl
    rw [w, w, bv, gates_eq]
    cases C.wire z _ g false <;> cases C.wire z _ g true <;> simp [CharTwo.add_self_eq_zero]
  exact ⟨this, by rw [this]; rfl⟩
theorem qt_quad : Quad K (C.qt (K := K)) := by
  intro x y
  have w : ∀ g b, PD 1 (fun X : K => C.wire (fun i => ((1 - X) • x + X • y).2.1 (C.out i))
      ((1 - X) • x + X • y).2.2 g b) := fun g b => by
    unfold wire; cases C.inp g b <;> exact PD.line _ _
  have := PD.sum (K := K) Finset.univ (d := 2)
    (f := fun g X => C.qt ((1 - X) • x + X • y) g • (Pi.single g 1 : Fin s → K)) fun g _ =>
      PD.smul (d := 2) (e := 0) ((((PD.line x.1 y.1).smul (PD.line (x.2.2 g) (y.2.2 g))).add
        ((PD.line x.1 y.1).smul (PD.line x.1 y.1))).add ((w g false).smul (w g true))) (PD.const _)
  convert this using 2
  funext g; simp [Finset.sum_apply, Pi.single_apply]
end Circ

/-- non-vacuity: one gate, F(z) = NAND(z,z) -/
example : Circ 1 1 := ⟨id, fun _ _ => .inl 0⟩

#print axioms Circ.qt_one
#print axioms Circ.FK_bool
#print axioms Circ.qt_quad
end IncrementalProofs
