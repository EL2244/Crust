import Gyre.Unfiltered.Proof.Base3
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Views
open Classical Finset

variable {α : Type}
attribute [local irreducible] Coin.unif box

theorem respond_congr {fin fin' : Finisher} (h : ∀ s r mu, Eqv (fin s r mu) (fin' s r mu)) (tr : Bytes) (x : Call)
    (s : St) : Eqv (respond tr fin x s) (respond tr fin' x s) := by
  cases x with
  | hash x => exact Eqv.refl _
  | step i => exact Eqv.refl _
  | message i m =>
    simp only [respond]
    split
    · exact Eqv.bind_right fun o _ => (h _ _ _).bind_left _
    · exact Eqv.refl _

theorem serve_congr {fin fin' : Finisher} (h : ∀ s r mu, Eqv (fin s r mu) (fin' s r mu)) (tr : Bytes)
    (p : Coin.Prog Call Call.Reply α) (s : St) : Eqv (p.serve (respond tr fin) s) (p.serve (respond tr fin') s) := by
  induction p generalizing s with
  | ret a => exact Eqv.refl _
  | coin n k ih => exact Eqv.bind_right (p := .coin n .ret) fun i _ => ih i s
  | ask x k ih => exact ((respond_congr h tr x s).bind_left _).trans (Eqv.bind_right fun r _ => ih r.1 r.2)

theorem play_congr {fin fin' : Finisher} (h : ∀ s r mu, Eqv (fin s r mu) (fin' s r mu))
    (p : Coin.Prog Call Call.Reply Forgery) (A : Mat) (rho : Fin 32 → Fin 256) (t : Vec 6 Fq) (last : Forgery → St → Coin.P α) :
    Eqv (play p A rho t fin last) (play p A rho t fin' last) :=
  Eqv.bind_right fun _ _ => (serve_congr h _ p _).bind_left _

end Gyre.Unfiltered.Views
