import Refine.MoulinMajorityFull.Proof.ClaimFedComp
import Refine.MoulinMajorityFull.Proof.LevelSplitCoordinator
open Common.Hop MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.Approvals
open Refine.MoulinMajorityFull.Coordinator
open scoped ENNReal
variable {G : Setup} {α β γ σ : Type}

theorem distOn_distWith' {Q σ δ : Type} {R : Q → Type} (ans : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R δ) (s : σ) :
    distOn ans p s = lawWith ans p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => simp only [distOn, lawWith, ih]
  | ask x k ih => simp only [distOn, lawWith, ih]

theorem fixed_play {I Q δ : Type} {R : Q → Type} (W : Game I R δ) (tab : (z : W.Z) → W.V z) (A : I → Prog Q R δ) :
    fixed tab (Game.play W A) = (fixed (ans1 tab) (W.first ())).bind fun y =>
      (distOn (fun x t => fixed (ans1 tab) (W.host x t)) (A y.1) y.2).bind fun r => fixed (ans1 tab) (W.last r.1 r.2) := by
  show fixed _ (raise (W.first ()) >>= fun y =>
    (A y.1).serve (fun x s => raise (W.host x s)) y.2 >>= fun r => raise (W.last r.1 r.2)) = _
  simp only [← raise_serve, fixed_bind, fixed_raise, Common.fixed_serve, distOn_distWith']

theorem split (k : Kit G) (X : Tables) (W : Game (Party G → Bytes) (Approvals.Reply (G := G)) (α × Option β × Bool))
    (tab : (z : W.Z) → W.V z)
    (hora : ∀ z t, fixed (ans1 tab) (W.host (.inr (.ora z)) t) = PMF.pure (X.ora z, t))
    (hfn : ∀ f t, fixed (ans1 tab) (W.host (.inr (.fn f)) t) = PMF.pure (X.call f, t))
    (hodd : ∀ a y b t, fixed (ans1 tab) (W.last (a, y, b) t) = fixed (ans1 tab) (W.last (a, y, false) t))
    (B : (Party G → Bytes) → Prog (OnBytes.Play G) Play.Reply α) (ρ : γ → β × List ℕ) (q0 : Question G)
    (f0 : ByteBlame.Asks G (some q0) → CoordinatorP G γ) :
    fixed tab (Game.play W fun pk => meet k (B pk) (ρ <$> (.ask (.inr (some q0)) f0 : CoordinatorP G γ)) {}) =
      (fixed (ans1 tab) (W.first ())).bind fun y =>
        envOf k X (fun x t => fixed (ans1 tab) (W.host x t)) (fun r t => fixed (ans1 tab) (W.last r t)) (B y.1) ρ
          (.ask (.inr (some q0)) f0) (.fresh, {}, y.2) := by
  rw [fixed_play]
  exact congrArg _ (funext fun y => meet_env (h := fun x t => fixed (ans1 tab) (W.host x t))
    (last := fun r t => fixed (ans1 tab) (W.last r t)) hodd hora hfn q0 f0 y.2)
end Refine.MoulinMajorityFull.Level
