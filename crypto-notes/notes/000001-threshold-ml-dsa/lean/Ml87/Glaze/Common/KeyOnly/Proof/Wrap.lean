import Ml87.Glaze.Common.KeyOnly.Proof.Top
import Ml87.Glaze.Common.Tools.Prog
-- A copy of `Common.KeyOnly.Proof.Wrap`, cut to what is used here, with no constant changed.
/-! # A bound on the calls of a composed program -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Hop
variable {Q Q' α α' β σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' c : Q' → Bool}

variable (p : Prog Q' R' σ) (host : (x : Q) → σ → Prog Q' R' (R x × σ)) (last : α → σ → Prog Q' R' α') (A : Prog Q R α)
variable {p host last A} {j e N : ℕ} (idle : p.Calls (fun _ => true) 0)
theorem law_calls_bind {x : Prog Q' R' β} {f : β → Prog Q' R' α'} {a b : ℕ} (h : Law.Spends c x a fun _ _ => True)
    (hf : ∀ r, Law.Calls c (f r) b) : Law.Calls c (x >>= f) (a + b) := by
  induction x generalizing a with
  | ret r => exact Law.calls_mono (hf r) (Nat.le_add_left ..)
  | draw p k ih => exact fun r hr => ih r (h r hr)
  | ask y k ih => have := h.1; exact ⟨by omega, fun r => Law.calls_mono (ih r (h.2 r)) (by omega)⟩
end Common.KeyOnly
