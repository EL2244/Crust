import Selection.Spec.Scheme
/-! Programs without coins compose. -/
namespace Selection.Eval
open Faest

theorem det_bind {S : Sig} {α β : Type} {p : Prog S α} {f : α → Prog S β} (hp : Deterministic p)
    (hf : ∀ a, Deterministic (f a)) : Deterministic (p >>= f) := by
  induction p with
  | pure a => exact hf a
  | unif => exact hp
  | query q k ih => exact fun r => ih r (hp r)

theorem det_ask {S : Sig} (q : S.Q) : Deterministic (Prog.ask q) := fun _ => trivial

end Selection.Eval
