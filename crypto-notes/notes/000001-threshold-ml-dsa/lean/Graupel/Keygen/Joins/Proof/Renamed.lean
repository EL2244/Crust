import Graupel.Keygen.Joins.Statement.Ideal
import Common.Hops.Proof.Basic
import Common.Tools.Same
/-! # One later game played through the calls of another -/
noncomputable section
namespace Graupel.Keygen.Joins.Ideal
open Classical Common
variable {D α β : Type} {T N : ℕ} {C : Finset Party} {F G : After D α} {f : (x : Call F) → Prog (Call G) (Call.Ans G) x.Ans} {φ : F.S → G.S}
theorem serve_renamed {K} (one : ∀ x s, (f x).serve (answer T N C G call K) (s.1, φ s.2) =
      (fun r => (r.1, r.2.1, φ r.2.2)) <$> answer T N C F call K x s) (p : Prog (Call F) (Call.Ans F) β) (s : Stage D × F.S) :
    (p.via f).serve (answer T N C G call K) (s.1, φ s.2) = (fun r => (r.1, r.2.1, φ r.2.2)) <$> p.serve (answer T N C F call K) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    show (f x >>= fun r => (k r).via f).serve _ _ = _ <$> (answer T N C F call K x s >>= fun r => (k r.1).serve _ r.2)
    rw [serve_seq, one, bind_map_left, _root_.map_bind]
    exact bind_congr fun r => ih r.1 r.2
theorem chance_renamed (one : ∀ K x s, (f x).serve (answer T N C G call K) (s.1, φ s.2) =
      (fun r => (r.1, r.2.1, φ r.2.2)) <$> answer T N C F call K x s) (init : φ F.init = G.init)
    (last : ∀ a s, F.last a s = G.last a (φ s)) (B : Adversary F) : chance T N C F B = chance T N C G fun t => (B t).via f := by
  refine congrArg (Env.random Graupel.Oracle.dist).Pr ?_
  simp only [game, play, LawfulMonad.bind_assoc]
  refine bind_congr fun κ => bind_congr fun K => ?_
  rw [← init, serve_renamed (one K) _ (.choosing κ, F.init), bind_map_left]
  simp only [last]
theorem calls_renamed {o o'} (h : ∀ x, Law.Calls o' (f x) (o x).toNat) {p : Prog (Call F) (Call.Ans F) β} {n}
    (u : Law.Calls o p n) : Law.Calls o' (p.via f) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b m => ih b (u b m)
  | ask x k ih => exact Hop.calls_le (h x) (fun r => ih r (u.2 r)) (by have := u.1; omega)
end Graupel.Keygen.Joins.Ideal
