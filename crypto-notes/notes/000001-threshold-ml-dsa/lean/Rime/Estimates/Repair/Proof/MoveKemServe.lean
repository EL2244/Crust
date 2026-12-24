import Rime.Estimates.Repair.Proof.MoveKemFlat
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
open Rime.Estimates.Keygen (Asks)
variable {G : Setting} {T : Signer G} {α : Type}
section
variable {Q Z Z' σ τ β : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}
theorem serve_beside {H : (x : Q) → σ × τ → Prog Z' V' (R x × σ × τ)} {D : (x : Q) → σ → Prog Z V (R x × σ)}
    {e : (z : Z) → Prog Z' V' (V z)} (h : ∀ x s b, H x (s, b) = (fun r => (r.1, r.2, b)) <$> (D x s).via e) (p : Prog Q R β)
    (s : σ) (b : τ) : p.serve H (s, b) = (fun r => (r.1, r.2, b)) <$> (p.serve D s).via e := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun c => ih c s)
  | ask x k ih =>
    show H x (s, b) >>= (fun r => (k r.1).serve H r.2) = _ <$> ((D x s >>= fun r => (k r.1).serve D r.2).via e)
    rw [h, bind_map_left, Hop.via_bind, _root_.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem leaves_serve {H : (x : Q) → σ → Prog Z V (R x × σ)} {P : β → Prop} {p : Prog Q R β} (h : Leaves P p) (s : σ) :
    Leaves (fun r => P r.1) (p.serve H s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => exact fun c => ih c (h c) s
  | ask x k ih => exact leaves_bind (leaves_true _) fun r _ => ih r.1 (h r.1) r.2
end
variable [M : Caps] (real : Bool) (c : Win)
theorem serve_up (p : Mid T α) (t : Still.State T) (b : Bk G × Unit) :
    (up p).serve (downL real c) (t, b) = (fun r => (r.1, r.2, b)) <$> (p.serve down t).via emb := by
  erw [up, Keygen.serve_via]
  refine serve_beside (fun y t b => ?_) p t b
  rcases y with y | z
  · show downL real c (.inl (.inr y)) (t, b) >>= pure = _
    rw [bind_pure, downL_still]
    show _ = _ <$> (second (openHost y t)).via emb
    rw [second, Keygen.via_via]; rfl
  · show downL real c (.inr z) (t, b) >>= pure = _
    rw [bind_pure, downL_side]; rfl
theorem hostL_live {s : Over G} (h : s.lost = false) (x : Call T) (t : Still.State T) (b : Bk G × Unit) :
    Law.nest (toLasting T c).host (U5 real T c) x ((s, t), b) =
      (fun r => (r.1.1, (r.1.2, r.2.1), r.2.2)) <$> (lastAct x s).serve (downL real c) (t, b) := by
  rw [hostL_eq, if_neg (by simp [h])]
theorem hostL_lost {s : Over G} (h : s.lost = true) (x : Call T) (t : Still.State T) (b : Bk G × Unit) :
    Law.nest (toLasting T c).host (U5 real T c) x ((s, t), b) = (fun r => (r.1.1, (r.1.2, r.2), b)) <$>
      (((·, s) <$> refused x : Mid T _).serve down t).via emb := by
  rw [hostL_eq, if_pos h, show ((·, s) <$> up (refused x) : Top T _) = up ((·, s) <$> refused x) from (Hop.via_map ..).symm, serve_up, Functor.map_map]
end Rime.Estimates.Repair.Moves.Kem
