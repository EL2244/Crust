import Graupel.Keygen.Program.Statement.Dealerless
/-! # The two halves together -/
noncomputable section
namespace Graupel.Keygen.Program.Dealerless
open Classical Common Whole
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}

theorem counted_of {A : Whole.Adversary T N C loads F} {qH M : ℕ}
    (h : ∀ i, Law.Calls (Sum.elim (fun x => isOracle T N F (.inl x)) fun _ => false) (A i) qH)
    (h' : ∀ i, Law.Calls (Sum.elim (fun x => !isOracle T N F (.inl x)) fun _ => true) (A i) M) : Whole.Counted T N C loads F A qH M := by
  have e : isOracle T N F = Sum.elim (fun x => isOracle T N F (.inl x)) fun _ => false := funext fun | .inl _ | .inr _ => rfl
  have e' : (!isOracle T N F ·) = Sum.elim (fun x => !isOracle T N F (.inl x)) fun _ => true := funext fun | .inl _ | .inr _ => rfl
  exact ⟨e ▸ h (), e' ▸ h' ()⟩
theorem step {a b c n x y : ℝ} (h : x ≤ y) : a + b + Real.exp n * (c + x) ≤ a + b + Real.exp n * (c + y) := by gcongr
/-- The bound holds over the ideal engine. -/
def Holds (b : Bound) : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) (ε : ℝ) (A : Whole.Adversary T N C loads F) (qH M : ℕ),
  T ≤ N → N ≤ 128 → Finset.card C < T → 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε → Whole.Counted T N C loads F A qH M →
  Whole.forge T N C loads F A ≤ b T N C loads F ε A qH M
variable {b : Bound}
attribute [local irreducible] Law.Calls reduce Fixed.reduce
theorem onNetwork (hJ : Program.OnNetwork) (hC : Program.Counted) (h1 : First) (hU : Holds b) : OnNetwork b :=
  fun T N C loads E F ε R n A qH M s h0 hB hE h h' => (hJ _ _ T N C R n A s).trans (step ((h1 ..).trans_le (hU T N C loads E F ε _ qH M
    s.2.1 s.2.2.1 s.2.2.2 h0 hB hE (counted_of (hC _ _ T N C R n A _ false _ h) (hC _ _ T N C R n A _ true _ h')))))
theorem onWire (hJ : Fixed.OnWire) (hC : Fixed.Counted) (h1 : First) (hU : Holds b) : OnWire b :=
  fun T N C loads E F ε R n Γ Φ L A qH M m q s h0 hB hE a h h' => (hJ _ _ T N C R n Γ Φ L A m q s a).trans (add_le_add_left
    (step ((h1 ..).trans_le (hU T N C loads E F ε _ qH M s.2.1 s.2.2.1 s.2.2.2 h0 hB hE
      (counted_of (hC _ _ T N C R n Γ Φ L A _ false _ h) (hC _ _ T N C R n Γ Φ L A _ true _ h'))))) _)
theorem counts (hN : Program.Counted) (hW : Fixed.Counted) : Counts := fun T N C loads E F R n qH M =>
  ⟨fun A h h' => counted_of (hN _ _ T N C R n A _ false _ h) (hN _ _ T N C R n A _ true _ h'),
    fun Γ Φ L A h h' => counted_of (hW _ _ T N C R n Γ Φ L A _ false _ h) (hW _ _ T N C R n Γ Φ L A _ true _ h')⟩
end Graupel.Keygen.Program.Dealerless
