import Sylvanite.Spec.Math.Quantum.Peek
import Sylvanite.Proof.Math.Quantum.Alg
/-! A read of the compressed oracle that reports a failure. -/
open ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure

namespace Quantum
variable {Q Q₂ Y β : Type} {R : Q → Type} {R₂ : Q₂ → Type} {RY : Y → Type} [DecidableEq Q]
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}

/-- A read that reports a failure. -/
noncomputable def cpeek (q : Q) (L : Log Q R) : KProg (Bas R M) (Option (R q) × Log Q R) :=
  match L.get q with
  | some r => .pure (some r, L)
  | none => (fun o => (o, o.elim L fun r => ⟨q, r⟩ :: L)) <$>
    if h : q ∈ M.D then measure (readKraus ⟨q, h⟩) else some <$> Comp.coin (unif R q)

/-- When a failure counts for nothing, this is the read that aborts. -/
theorem wp_cpeek (q : Q) (L : Log Q R) {F : Option (R q) × Log Q R → Vec (Bas R M) → ℝ≥0∞}
    (h : ∀ L φ, F (none, L) φ = 0) (ψ) :
    wp (cpeek q L) F ψ = wp (cread q L) (fun o => F (some o.1, o.2)) ψ := by
  unfold cpeek cread
  cases L.get q with
  | some r => rfl
  | none =>
    dsimp only
    split
    · simp only [wp_map, wp_measure, Fintype.sum_option, h, zero_add]; rfl
    · simp only [wp_map]; rfl

theorem wp_peekC [DecidableEq Q₂] [∀ q, Nonempty (R₂ q)] {D₂ : Finset Q₂} {τ : Type}
    (hash : ∀ q, Comp Y RY (R₂ q)) (g : ∀ y, τ → PMF (RY y × τ)) (q : Q) (L t F ψ) :
    wp ((peekC (β := β) (M := M) (R := R) (D₂ := D₂) q L).sim (kop hash g) t) F ψ =
      wp (cpeek q L) (fun o => F (o, t)) ψ := by
  simp only [peekC, cpeek, AP.compile]
  cases L.get q with
  | some r => rfl
  | none =>
    dsimp only
    by_cases h : q ∈ M.D <;> simp only [h, dite_true, dite_false]
    · simp only [wp_sim_map, wp_map]
      erw [wp_cop]
      simp only [kop, wp_map]
      refine congrArg (wp _ · ψ) ?_
      funext o φ; cases o <;> rfl
    · simp only [wp_sim_map, wp_map, sim_coin]; rfl
end Quantum
end Sylvanite
