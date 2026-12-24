import Rime.BoundSessions.Proof.Game.Sessions.SimBase
import Rime.BoundSessions.Statement.Claims
open Common.Hop
namespace Rime.BoundSessions.Model
export Rime.Model (Counts Drawless Tests setting Keys Output)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Sim

end Rime.BoundSessions.Model.Sim
noncomputable section
namespace Rime.BoundSessions.Model.Sim
open Classical Function Shared.Games Shared.GamesRime Common
open Common.Hop (fixed_bind fixed_map fixed_pure avg_map avg_le_avg val_ret val_draw val_ask)
open Shared.Games.Roster.Core.Sim (avg_bind' avg_mono avg_zero lawWith_bind lawWith_map lawWith_call live)
open scoped ENNReal
variable {Q Q' α β σ τ : Type} {R : Q → Type}

variable (h : (x : Q) → τ → PMF (R x × τ))

variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type}
abbrev Table (ρ : Row) (W : World ρ.n) := (z : Ora (signer ρ W)) → z.Ans
abbrev Held (ρ : Row) (W : World ρ.n) := BoundSessions.State (signer ρ W)
variable (g : Table ρ W) (a : (o : O) → Rep o)
def upper (x : Tests) : (y : O ⊕ Move ρ W) → State ρ W → PMF (Upper ρ W Rep y × State ρ W)
  | .inl o, s => .pure (a o, s)
  | .inr y, s => fixed g (answer x y s)
def lower : (y : O ⊕ Send ρ W) → Held ρ W → PMF (Lower ρ W Rep y × Held ρ W)
  | .inl o, t => .pure (a o, t)
  | .inr y, t => fixed g (BoundSessions.answer y.call t)
theorem val_down (fin : Forgery (setting ρ W) → Held ρ W → ℝ≥0∞) (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W Rep) (Output ρ W))
    (vk) (t : Held ρ W) : val (lower g a) fin ((down ρ W Rep).run A vk) t =
      val (nested (bare (lower g a)) (down ρ W Rep).host) (fun f u => fin (forgery f) u.2) (A vk) (start, t) := by
  refine (val_aside _ _ fin _ t).trans ((val_serve _ (down ρ W Rep).host (down ρ W Rep).last fin (A vk) start t).trans ?_)
  exact congrArg (val _ · _ _) (funext₂ fun f u => val_ret ..)

theorem same_of_tables {Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)} (st : Φ.Steady) (x : Tests) (k : Counts) (least : Prop) (weak : Bool) (c : Win)
    (A : Player Φ (Output ρ W))
    (h : ∀ (g : Table ρ W) (a : (o : Φ.O) → Φ.Rep o),
      (avg (fixed g setup) fun y => val (upper g a x) (fun f s => fixed g (final k least weak (f, 0) s) true) (A y.1) y.2) ≤
      avg (fixed g (raise ((BoundSessions.game (signer ρ W) c).first ()))) fun y =>
        val (nested (bare (lower g a)) (down ρ W Φ.Rep).host)
          (fun f u => fixed g (raise ((BoundSessions.game (signer ρ W) c).last (forgery f) u.2)) true) (A y.1) (start, y.2)) :
    chance x Φ k least weak A ≤ (below Φ c).chance ((down ρ W Φ.Rep).run A) := by
  have := st.1
  rw [chance, game, below, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono _ fun G => ?_)
  choose g hg using fun z => Drawless.pure G (st.2.2 z)
  choose a ha using fun o => Drawless.pure G (st.2.1 o)
  have e {σ : Type} (o) (s : σ) : fixed G ((·, s) <$> Φ.shown o) = .pure (a o, s) :=
    (fixed_map ..).trans (by rw [ha]; exact PMF.pure_map ..)
  refine (fixed_play (H := upper g a x) (L := fun f s => fixed g (final k least weak f s) true) (fixed_via hg _)
    (fun | .inl o, s => e o s | .inr _, _ => fixed_via hg _) fun _ _ => congrArg (· true) (fixed_via hg _)).trans_le ?_
  refine le_of_le_of_eq ?_ (fixed_play (H := lower g a)
    (L := fun f t => fixed g (raise ((BoundSessions.game (signer ρ W) c).last f t)) true) (fixed_via hg _)
    (fun | .inl o, s => e o s | .inr _, _ => fixed_via hg _) fun _ _ => congrArg (· true) (fixed_via hg _)).symm
  simp only [val_map, val_down]
  exact h g a
end Rime.BoundSessions.Model.Sim
