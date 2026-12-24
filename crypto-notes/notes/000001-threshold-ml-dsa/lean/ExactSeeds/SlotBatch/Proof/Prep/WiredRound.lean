import ExactSeeds.SlotBatch.Statement.Wired
import ExactSeeds.SlotBatch.Proof.Prep.GatesRound
import ExactSeeds.Prep.Proof.WiredRound
/-! # The written rounding, with the digits of the high bits as gates -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Wired
open Classical Finset Lines
open ExactSeeds.Prep.Wiring
open scoped BigOperators

variable {V A : Type} {W : World V A} {τ m : ℕ}
/-- The wire names one gate. -/
def Single (w : Wire V A) : Prop := ∃ n, ∀ v, w.terms v = {.inr n}
/-- One gate for a product and a summand. -/
theorem keep {τ₁ τ₂ τ₃ m₁ m₂ m₃ : ℕ} {a b c : Wire V A} {f g k : W.Ω → Bit} (ha : Holds W τ₁ m₁ a f) (hb : Holds W τ₂ m₂ b g) (hc : Holds W τ₃ m₃ c k)
    (e : ℕ) (le : τ₁ < e ∧ τ₂ < e ∧ τ₃ < e ∧ m₁ ≤ W.cap ∧ m₂ ≤ W.cap ∧ m₃ ≤ W.cap := by omega) :
    Builds W (gate [(a, b)] c) fun w => (Holds W e 1 w fun ω => f ω * g ω + k ω) ∧ Single w := fun n h =>
  let x := Builds.gate (W := W) (τ := e - 1) [()] (x := fun _ => a) (y := fun _ => b) (f := fun ω _ => f ω) (g := fun ω _ => g ω)
    (fun _ _ => ha.le) (fun _ _ => hb.le) hc.le n h
  ⟨x.1, x.2.le.congr fun _ => by simp, n, fun _ => rfl⟩
theorem lastSteps_ok {y : ExactSeeds.Prep.Wiring.Mid V A} {x : W.Ω → Lines.Mid} (h : Halfway W τ m y x) (le : 2 * m + 3 ≤ W.cap := by omega) :
    Builds W (lastSteps y) fun r => Holds W (τ + 2) 1 r.flag (fun ω => (x ω).flag) ∧
      (∀ i < 4, Holds W (τ + 7) 1 (r.w1 i) (fun ω => (x ω).w1 (x ω).z i) ∧ Single (r.w1 i)) ∧
      Flat W (τ + 7) (2 * m + 3) r.pay fun ω => (x ω).pay (x ω).z := by
  refine (h.σ.mul (h.H0.add h.β) (τ + 1)).bind fun j hj => ?_
  refine (h.H0.two h.β h.t0 (h.H0.one_add.add h.β) (τ + 1)).bind fun g hg => ?_
  have g' : Holds W (τ + 1) (2 * m + 3) (1 + y.H0 + g + j) fun ω => (x ω).g :=
    ((h.H0.one_add.add hg).add hj).le.congr fun ω => by simp only [Mid.g]; ring
  have next {w} (i) (hi : i < 3) (hw : Holds W (τ + 3 + i) 1 w fun ω => (x ω).w1 (x ω).z i) :
      Builds W (gate [(w, 1 + y.l i)] (y.l (i + 1))) fun w =>
        (Holds W (τ + 3 + (i + 1)) 1 w fun ω => (x ω).w1 (x ω).z (i + 1)) ∧ Single w :=
    (keep hw (h.l i (by omega)).one_add (h.l (i + 1) (by omega)) _).imp fun _ k => ⟨k.1.congr fun ω => by
      rw [← Gates.borrow_succ]; exact add_comm .., k.2⟩
  refine (h.eq.mul g' (τ + 2)).bind fun flag hf => (keep hf hj (h.l 0 (by omega)) (τ + 3)).bind fun w₀ h₀ => ?_
  replace h₀ : (Holds W (τ + 3 + 0) 1 w₀ fun ω => (x ω).w1 (x ω).z 0) ∧ Single w₀ := ⟨h₀.1.congr fun ω => add_comm .., h₀.2⟩
  refine (next 0 (by omega) h₀.1).bind fun w₁ h₁ => (next 1 (by omega) h₁.1).bind fun w₂ h₂ => (next 2 (by omega) h₂.1).bind fun w₃ h₃ => ?_
  refine (h₃.1.mul (h.l 3 (by omega)).one_add (τ + 7)).bind fun b hb => .pure ⟨hf, fun i hi => ?_, fun i => ?_⟩
  · interval_cases i
    exacts [⟨h₀.1.le, h₀.2⟩, ⟨h₁.1.le, h₁.2⟩, ⟨h₂.1.le, h₂.2⟩, ⟨h₃.1.le, h₃.2⟩]
  · exact .cond (fun hi => (h.l (4 + i) (by omega)).le) fun _ => .cond (fun _ => hb.le.congr fun ω => Gates.borrow_succ ..) fun _ =>
      .cond (fun _ => (h.σ.add hj).le) fun _ => .zero
theorem lastSteps_cost (y : ExactSeeds.Prep.Wiring.Mid V A) : Costs (lastSteps y) (8, 9) := by
  refine Costs.mono (c := (1, 1) + ((1, 2) + ((1, 1) + ((1, 1) + ((1, 1) + ((1, 1) + ((1, 1) + (1, 1)))))))) ?_ (by decide)
  unfold lastSteps
  refine .bind .mul fun _ => .bind .gate fun _ => .bind .mul fun _ => .bind .gate fun _ => ?_
  exact .bind .gate fun _ => .bind .gate fun _ => .bind .gate fun _ => .last .mul
end ExactSeeds.SlotBatch.Prep.Wired
