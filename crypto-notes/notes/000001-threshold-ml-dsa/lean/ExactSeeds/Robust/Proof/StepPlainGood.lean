import ExactSeeds.Robust.Proof.FactsTied
import ExactSeeds.Robust.Proof.Plan
/-! The claim on one ask, with both middle games unfolded. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Outer
open Classical Finset Function Common Engine Setup
variable {X : Setup} {μ : X.G.Streams} {m m' : X.Mem} {y y' : X.Party} {st st' : X.St} {L : X.BoxLog} {T T' : X.Tb} {x x' : X.G.Log}
  {W : VaultLog X.G}

theorem coupled_same {α β γ : Type} {Rel : β → γ → Prop} (p : PMF α) {f : α → PMF β} {g : α → PMF γ}
    (h : ∀ a ∈ p.support, Coupled Rel 1 0 (f a) (g a)) : Coupled Rel 1 0 (p.bind f) (p.bind g) := fun F F' h1 hF => by
  rw [mean_bind, mean_bind, one_mul, add_zero]
  exact mean_mono p fun a ha => by simpa using h a ha F F' h1 hF
/-- The ask breaks, or both games give one answer and keep the invariant. -/
def Good (μ : X.G.Streams) (z : X.In) (s : X.LeftSt) (r : (In.Ans X z × X.Mem × X.Party) × X.BoxLog × X.Tb)
    (r' : (In.Ans X z × X.Mem × X.G.Log) × (X.St × VaultLog X.G) × X.Tb) : Prop :=
  X.Breaks μ z s (r.1.1, r.1.2, r.2) ∨ (r.1.1 = r'.1.1 ∧ Inv μ none (r.1.2, r.2) (r'.1.2, r'.2))
theorem stepAt_of {z : X.In} (h : ∀ m y L T x st W, Inv μ none ((m, y), L, T) ((m, x), (st, W), T) →
    Coupled (Good μ z ((m, y), L, T)) 1 0 (lawWith X.leftHost (X.leftFront μ z (m, y)) (L, T))
      (lawWith (X.rightHost μ) (X.rightFront z (m, x)) ((st, W), T))) : StepAt X μ z := by
  rintro ⟨⟨m, y⟩, L, T⟩ ⟨⟨m', x⟩, ⟨st, W⟩, T'⟩ i
  obtain rfl : m' = m := i.mem
  obtain rfl : T' = T := i.table
  exact Coupled.map (h _ _ _ _ _ _ _ i)
/-- Both games end the ask with one answer. -/
theorem good_pure {z : X.In} {s : X.LeftSt} {r : In.Ans X z}
    (h : ¬ X.Break s.1.1 s.2.2 (X.drew z r) m' T' (X.vals μ m' y'.1.1) → Inv μ none ((m', y'), L, T') ((m', x'), (st', W), T')) :
    Coupled (Good μ z s) 1 0 (PMF.pure ((r, m', y'), L, T')) (PMF.pure ((r, m', x'), (st', W), T')) :=
  Coupled.pure ((Classical.em _).imp id fun n => ⟨rfl, h n⟩)
theorem safe_of {d V} (h : ¬ X.Break m T d m' T' V) : X.Safe m' T' V := not_not.1 fun n => h (.inr (.inr n))
theorem at_refused {z : X.G.Ask X.ρ} (h : Inv μ none ((m, y), L, T) ((m, x), (st, W), T)) :
    Coupled (Good μ (.inr z) ((m, y), L, T)) 1 0 (PMF.pure ((.refused, m, y), L, T)) (PMF.pure ((.refused, m, x), (st, W), T)) :=
  good_pure (z := .inr z) fun _ => h
theorem law_hashL (z : X.G.Hash) : lawWith X.leftHost (X.leftCall z) (L, T) = (ro X.G.uniform z T).map fun r => (r.1, L, r.2) :=
  lawWith_call ..
theorem law_hashR (z : X.G.Hash) {s} : lawWith (X.rightHost μ) (X.rightCall z) (s, T) = (ro X.G.uniform z T).map fun r => (r.1, s, r.2) :=
  lawWith_call ..
end ExactSeeds.Robust.Proof.Outer
