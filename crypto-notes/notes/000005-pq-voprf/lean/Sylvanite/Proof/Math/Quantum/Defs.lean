import Sylvanite.Spec.Lemmas.Math.Quantum.Defs
import Sylvanite.Spec.Quantum
/-!
Definitions for the proof model of quantum adversaries: the expected sum `tot` of a weight over the calls of a
program, the expected number `pot` of known inputs, a challenger `chal` for classical calls, and `reprog`, which
programs a fresh answer at every call.
-/
open ENNReal
namespace Sylvanite.Quantum

section Core
variable {B : Type} [Fintype B] {α β : Type}

/-- The expected sum of `e` over the calls of `c` when `h` answers them. -/
noncomputable def tot {X σ : Type} {RX : X → Type} (h : ∀ x, σ → KProg B (RX x × σ))
    (e : X → σ → Vec B → ℝ≥0∞) : Comp X RX α → σ → Vec B → ℝ≥0∞
  | .pure _, _, _ => 0
  | .query x k, s, ψ => e x s ψ + wp (h x s) (fun o φ => tot h e (k o.1) o.2 φ) ψ
  | .sample p k, s, ψ => ∑' b, p b * tot h e (k b) s ψ

end Core

variable {Q : Type} {R : Q → Type}

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

variable {M : Reg Q}

/-- The expected number of known inputs in `rel`. -/
noncomputable def pot (rel : Q → Prop) (L : Log Q R) (ψ : Vec (Bas R M)) : ℝ≥0∞ :=
  ∑ b, size rel L b.2 * ‖ψ b‖ₑ ^ 2

/-- A challenger `k` for the classical calls of a quantum program. -/
def chal {Y σ : Type} {RY : Y → Type} (k : ∀ y, σ → Comp (AP R) APR (RY y × σ)) :
    ∀ x : Op R M ⊕ Y, σ → Game R M (SumR OpR RY x × σ)
  | .inl o, s => (·, s) <$> Comp.ask (Q := Op R M ⊕ AP R) (R := SumR OpR APR) (.inl o)
  | .inr y, s => inGame (k y s)

/-- The same program when every call gets a fresh answer, which is programmed. -/
noncomputable def reprog {α : Type} (p : Comp Q R α) : Comp (AP R) APR α :=
  p.subst fun q => Comp.coin (unif R q) >>= fun r => (fun _ => r) <$> progP q r

end Sylvanite.Quantum
