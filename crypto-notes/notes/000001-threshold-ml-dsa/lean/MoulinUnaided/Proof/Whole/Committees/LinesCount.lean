import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
import MoulinUnaided.Whole.Digest.Lines
open Common
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open Common (ofCoins Two Tab lazyT avg)
open Common (Game Layer Nothing onBelow)
variable {G : Moulin.Engine.Setup} {It Pad Share Long P σ₀ Q α β κ : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R}

variable {Q' σ : Type} {R' : Q' → Type} {d : Q' → Bool} {k m : ℕ}

theorem serve_calls {o : Q → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, ¬ o x → Law.Calls d (h x s) k)
    {p : Prog Q R β} {s} (u : Law.Calls o p 0) (v : Law.Calls (!o ·) p m) : Law.Calls d (p.serve h s) (m * k) := by
  induction p generalizing m s with
  | ret a => trivial
  | draw q g ih => exact fun b hb => ih b (u b hb) (v b hb)
  | ask x g ih =>
    have u1 := u.1; have u2 := u.2; have v1 := v.1; have v2 := v.2
    cases hx : o x
    · simp only [hx, Bool.not_false, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero] at u2 v1 v2
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' v1
      exact Hop.calls_le (p := h x s) (hh x s (by simp [hx])) (fun r => ih r.1 (u2 r.1) (v2 r.1))
        (by rw [Nat.add_sub_cancel, Nat.add_mul]; omega)
    · simp [hx] at u1
variable (ha : ∀ y, (B.act y).Calls B.free 0 ∧ (B.act y).Calls (!B.free ·) m) (h1 : B.look.Calls B.free 0)
  (h2 : B.look.Calls (!B.free ·) m)
def asked (f : (y : Q) → Prog Q' R' (R y)) : (x : Call n B) → Prog Q' R' x.Reply
  | .free y => some <$> f y | .book _ => pure (.empty, ⟨[], fun _ _ => [], []⟩) | .pass .. => pure ((none, .empty), .nothing)

end MoulinUnaided.Whole.DigestLayer.Lines
