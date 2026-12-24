import Rime.BoundSessions.Model.ExpandA
import Rime.BoundSessions.Proof.HashBytes.Plan
import Rime.BoundSessions.Witness.Live.KeyEval
import Rime.Proof.ExpandA.MathNtt
import Rime.Proof.ExpandA.Spec
import Rime.Proof.Join.Carry
namespace Rime.BoundSessions.Join
export Rime.Join (rej_zero)
end Rime.BoundSessions.Join
namespace Rime.BoundSessions.Live
export Rime.Live (Sound fixed_bind)
end Rime.BoundSessions.Live
namespace Rime.BoundSessions.Whole
export Rime.Whole (Hash Hash.Ans stream)
end Rime.BoundSessions.Whole
namespace Rime.BoundSessions.Wide
export Rime.Wide (Spot Stream With expandA fill intt of rej shake z zero)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Join
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Live Rime.BoundSessions.Whole
variable {G : Setting} {T : Signer G} (C : Coding T) (τ : (z : Ora T) → z.Ans)
def table : (z : Wide.Spot ⊕ Hash) → Wide.With (Hash.Ans C.L) z
  | .inl _ => (0 : Wide.Stream) | .inr (.o y) => C.fill (C.sort y) (τ (C.sort y)) 0 | .inr (.a _) => (0 : Mat)
def route (z : Ora T) := (C.text z).via (Wide.bytes C)
variable {C τ}
theorem good_read (s : C.Sound) (hA : ∀ rho, τ (.a rho) = 0) (z : Ora T) (h : Good C z) :
    fixed (table C τ) (route C z) = .pure (τ z) := by
  have k (z : Ora T) (n : ∀ rho, z ≠ .a rho) (h : Good C z) : C.reading (stream (table C τ (.inr (.o (C.code z))))) z = τ z := by
    obtain ⟨rho, e⟩ | e := h
    · exact (n rho e).elim
    · show C.reading (stream (C.fill (C.sort (C.code z)) (τ (C.sort (C.code z))) 0)) z = τ z
      rw [e]; exact s.fill z _ _ n
  cases z with
  | a rho =>
    have one {n : ℕ} {β : Type} (f : Fin n → Prog (Wide.Spot ⊕ Hash) (Wide.With (Hash.Ans C.L)) β) (v : Fin n → β)
        (e : ∀ i, fixed (table C τ) (f i) = .pure (v i)) : fixed (table C τ) (each n f) = .pure v := by
      induction n with
      | zero => exact congrArg PMF.pure (funext fun i => i.elim0)
      | succ n ih =>
        simp only [each, Live.fixed_bind, e, ih _ _ fun i => e i.succ, PMF.pure_bind]
        exact congrArg PMF.pure (funext fun i => i.cases rfl fun _ => rfl)
    refine (Live.fixed_bind _ (Wide.expandA Wide.shake rho) _).trans ?_
    have z (p : Wide.Spot) : fixed (table C τ) ((fun x => Wide.intt (Wide.rej x)) <$> Wide.shake p) = .pure 0 := congrArg PMF.pure rej_zero
    rw [hA, Wide.expandA, one _ 0 fun r => one _ 0 fun s => z _, PMF.pure_bind]; rfl
  | h x => exact congrArg PMF.pure (k (.h x) nofun h)
  | s x => exact congrArg PMF.pure (k (.s x) nofun h)
  | f y => exact congrArg PMF.pure (k (.f y) nofun h)
end Rime.BoundSessions.Join
