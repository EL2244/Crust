import Sylvanite.Spec.Lemmas.Math.Quantum.Wp
/-! First rules for `Dev`, and the cost of what follows a sample or a query. -/
open ENNReal
namespace Sylvanite.Quantum
variable {B : Type} [Fintype B] {α β X σ : Type} {RX : X → Type}

namespace Dev
variable {m m' : KProg B α} {ψ : Vec B} {d d' : ℝ≥0∞}
theorem mono (h : Dev m m' ψ d) (hd : d ≤ d') : Dev m m' ψ d' :=
  fun f hf => (h f hf).trans (by gcongr)
/-- A program that does not increase the weight (`Sub`) deviates from any other by at most the length of `ψ`. -/
theorem triv (hm : Sub m) (m' ψ) : Dev m m' ψ (rt (nsq ψ)) := fun _ hf =>
  (rt_mono ((Eff.wp hm hf).le ψ)).trans le_add_self
end Dev

variable {h : ∀ x, σ → KProg B (RX x × σ)}
theorem cost_of_sample {w : X → ℕ} {p : PMF β} {k : β → Comp X RX α} {n : ℕ}
    (h : (Comp.sample p k).Cost w n) (b) : (k b).Cost w n := by cases h; solve_by_elim

theorem cost_of_query {w : X → ℕ} {x} {k : RX x → Comp X RX α} {n : ℕ}
    (h : (Comp.query x k).Cost w n) : ∃ n', n = w x + n' ∧ ∀ r, (k r).Cost w n' :=
  ⟨n - w x, by have := h.of_query.1; omega, h.of_query.2⟩

end Sylvanite.Quantum
