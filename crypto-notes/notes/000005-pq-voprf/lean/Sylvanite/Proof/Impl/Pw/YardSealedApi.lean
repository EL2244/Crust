import Sylvanite.Spec.Code.Pw.YardSealedApi
import Sylvanite.Proof.Impl.Pw.YardSealedCode
import Sylvanite.Proof.Math.Passwords.Sealed.Lin
/-! Secrecy of data keys as a bound on the code. -/
open Aeneas Aeneas.Std sylvanite_pw ENNReal

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard Final Final.Model Code
variable [Pw.Raid.Channel] (X : Setting) {M : Model Bytes H} (N : M.Slices)
  (o : Oprf M (Option Bool)) (work : Budget → ℕ) (μ δ : ℕ → ℕ → ℝ≥0∞) (β : Budget → ℝ≥0∞)
  (thief : Bytes → (Bytes → Bool) → Adv M (Option Bool) Op Op.Ans Bool → Adv M (Option Bool) Raid.Op Raid.Op.Ans Bool)

variable {o work μ δ β thief}
theorem guardedOnCode (c : Guarded X.shapes X.played o work μ δ β thief) : GuardedOnCode X N o work μ δ β thief := by
  intro r t tested g p A b m T O ht h' h _ G _ f
  have k x := (kept_code X N r ht tested x (fun (x : Bool) b f => x ∧ b.Fair false g g p ∧ f = none)
    (sealed_linear _ _ _ _ g p x) A).1 O true
  have e : (G true O).clip (M := M) (Leak := Option Bool) A = (G false O).clip A :=
    clip_congr (by simp only [G, onSealed, onKept, kept]) (by simp only [G, onSealed, onKept, kept]) A
  have := c (ratesV r) t tested g p ((G false O).clip A) b m T (clip_cost _ h')
    ⟨clip_cost _ h.hash, clip_cost _ h.keys, clip_cost _ h.thefts, clip_cost _ h.own, clip_cost _ h.calls, h.pos⟩ f
  exact ⟨this.1, (gap_of (k false) (k true) (by beta_reduce; erw [e]; rfl)).trans_le this.2⟩

end Sylvanite.Impl.Pw.YardPlay
