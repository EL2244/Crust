import Gyre.Unfiltered.Witness.Strong1
import Gyre.Unfiltered.Witness.StrongBase
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.StrongWitness
open Classical Gyre.Unfiltered.Witness

variable {α β : Type} {A : Mat} {t : Vec 6 Fq} {tr : Bytes}

theorem listing_drop (fin : Finisher) (x : Call) (s : St) (made : List Forgery) (k : x.Reply → St → Coin.P β) :
    Eqv (respondListing A t tr fin x (s, made) >>= fun r => k r.1 r.2.1) (respond tr fin x s >>= fun r => k r.1 r.2) := by
  have other : Eqv (((fun w => (w.1, w.2, made)) <$> respond tr fin x s) >>= fun r => k r.1 r.2.1)
      (respond tr fin x s >>= fun r => k r.1 r.2) := .of_eq (by rw [bind_map_left])
  cases x with
  | hash x => exact other
  | step i => exact other
  | message i m =>
    by_cases hr : ∃ r, s.attempts i = .ret (some r)
    · obtain ⟨rd, hr⟩ := hr
      rw [listing_ready fin hr, respond, hr]
      simp only [bind_assoc, pure_bind]
      exact .bind_right fun o _ => .bind_right fun c _ => .drop _ _
    · rw [listing_unready fin hr, respond_unready fin m hr]
      exact .refl _

theorem serve_drop (fin : Finisher) (p : Coin.Prog Call Call.Reply α) (k : α → St → Coin.P β) : ∀ (s : St) (made : List Forgery),
    Eqv (p.serve (respondListing A t tr fin) (s, made) >>= fun r => k r.1 r.2.1)
      (p.serve (respond tr fin) s >>= fun r => k r.1 r.2) := by
  induction p with
  | ret a => exact fun _ _ => .refl _
  | coin n c ih =>
    intro s made k' T
    simp only [serve_coin, coin_bind, Base.law_coin]
    exact congrArg _ (funext fun i => ih i s made k' T)
  | ask x c ih =>
    intro s made
    rw [serve_ask, serve_ask, bind_assoc, bind_assoc]
    exact (Eqv.bind_right fun r _ => ih r.1 r.2.1 r.2.2).trans
      (listing_drop fin x s made fun v s' => (c v).serve (respond tr fin) s' >>= fun r => k r.1 r.2)

theorem strongWith_eqv (𝒜 : Attacker) (last : Mat → (Fin 32 → Fin 256) → Vec 6 Fq → Forgery → St → Coin.P Bool) :
    Eqv (strongWith 𝒜 fun A rho t f s => last A rho t f s.1) (realWith 𝒜 last) := by
  refine .bind_right fun A _ => ?_
  rw [listing_eq, game_eq]
  refine .bind_right fun rho _ => .bind_right fun r _ => ?_
  obtain ⟨v, _ | key⟩ := r
  · exact .refl _
  · exact .bind_right fun o _ => serve_drop _ _ (last A rho key.2) _ _

end Gyre.Unfiltered.StrongWitness
