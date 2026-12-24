import Common.OracleGames.Proof.AlikeLaw
import Graupel.Proof.Gauss.Key.NameTool
open Common.Hop Graupel.Proof.Hops.Keygen
noncomputable section
namespace Graupel.Proof.Sign.Boxed
open Classical Function Common Graupel.Proof.Hops Graupel.Proof.Hops.Keygen
open Graupel.Proof.Games
variable {I Q α I' Q' α' Z β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}

theorem via_self (p : Prog Z V β) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
theorem lazy_raise (e : (z : Empty) → PMF (Nothing z)) (p : Prog (Empty ⊕ Z) (Two Nothing V) β) :
    ∀ T T', (∀ z, T' (.inr z) = T z) → lazy (laws e ν) p T' = lazy ν (raise p) T := by
  induction p with
  | ret a => exact fun _ _ _ => rfl
  | draw q k ih => exact fun T T' h => congrArg q.bind (funext fun b => ih b T T' h)
  | ask y k ih =>
    intro T T' h
    rcases y with y | z
    · exact y.elim
    show _ = lazy ν (.ask z fun v => raise (k v)) T
    cases o : T z with
    | some v => rw [lazy_ask_some _ o, lazy_ask_some _ ((h z).trans o)]; exact ih v T T' h
    | none =>
      rw [lazy_ask_none _ o, lazy_ask_none _ ((h z).trans o)]
      refine congrArg (ν z).bind (funext fun v => ih v _ _ fun z' => ?_)
      by_cases k : z' = z
      · subst k; exact (@update_self _ _ (_) ..).trans (update_self (β := fun z => Option (V z)) ..).symm
      · exact (@update_of_ne _ _ (_) _ _ (by simpa using k) ..).trans ((h z').trans (update_of_ne k ..).symm)
def down (h : (x : Q') → τ → Prog Z V (R' x × τ)) : (y : Q' ⊕ Empty) → τ → Prog Z V (Two R' Nothing y × τ)
  | .inl x, t => h x t
  | .inr e, _ => e.elim
theorem bare_on (e : (z : Empty) → PMF (Nothing z)) (first : I' → Prog (Q' ⊕ Empty) (Two R' Nothing) (I × σ))
    (host : (x : Q) → σ → Prog (Q' ⊕ Empty) (Two R' Nothing) (R x × σ))
    (last : α → σ → Prog (Q' ⊕ Empty) (Two R' Nothing) α') (f : Prog Z V (I' × τ))
    (h : (x : Q') → τ → Prog Z V (R' x × τ)) (l : α' → τ → Prog Z V Bool) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance (Layer.run ⟨σ, Empty, Nothing, e, first, host, last⟩ A) = (Game.on ν
      (f >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (first y.1).serve (down h) y.2)
      (fun x s => (fun r => (r.1.1, r.1.2, r.2)) <$> (host x s.1).serve (down h) s.2)
      fun a s => (last a s.1).serve (down h) s.2 >>= fun r => l r.1 r.2).chance A := by
  have back {δ : Type} (p : Prog Z V δ) : raise (second p) = p := (Keygen.via_via ..).trans (via_self p)
  have served {δ : Type} (p : Prog (Q' ⊕ Empty) (Two R' Nothing) δ) (t : τ) :
      raise (p.serve (under Nothing h) t) = p.serve (down h) t := by
    refine (raise_serve ..).trans (congrArg (p.serve · t) (funext₂ fun y t => ?_))
    rcases y with x | y
    exacts [back _, y.elim]
  rw [comp_on, chance_on, chance_on, lazy_raise e _ (fun _ => none) _ fun _ => rfl, raise, via_play]
  congr 4
  · exact (raise_bind ..).trans (congrArg₂ _ (back f) (funext fun y => (raise_map ..).trans (congrArg _ (served ..))))
  · funext x s; exact (raise_map ..).trans (congrArg _ (served ..))
  · funext a s; exact (raise_bind ..).trans (congrArg₂ _ (served ..) (funext fun r => back _))
theorem serve_proj {H : (x : Q) → τ → Prog Z V (R x × τ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} (π : τ → σ) {J : τ → Prop}
    (step : ∀ x t, J t → (fun r => (r.1, π r.2)) <$> H x t = h x (π t) ∧ Leaves (fun r => J r.2) (H x t))
    {f : α × τ → Prog Z V β} {f' : α × σ → Prog Z V β} (last : ∀ a t, J t → f (a, t) = f' (a, π t))
    (p : Prog Q R α) (t : τ) (j : J t) : p.serve H t >>= f = p.serve h (π t) >>= f' := by
  induction p generalizing t with
  | ret a => exact last a t j
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b t j)
  | ask x k ih =>
    show (H x t >>= fun r => (k r.1).serve H r.2) >>= f = (h x (π t) >>= fun r => (k r.1).serve h r.2) >>= f'
    rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, ← (step x t j).1, bind_map_left]
    exact bind_congr_leaves (step x t j).2 fun r hr => ih r.1 r.2 hr
theorem on_drop {H : (x : Q) → τ → Prog Z V (R x × τ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {L : α → τ → Prog Z V Bool}
    {l : α → σ → Prog Z V Bool} {F : Prog Z V (I × τ)} {f : Prog Z V (I × σ)} (π : τ → σ) (J : τ → Prop)
    (first : Alike ((fun y => (y.1, π y.2)) <$> F) f) (start : Leaves (fun y => J y.2) F)
    (step : ∀ x t, J t → (fun r => (r.1, π r.2)) <$> H x t = h x (π t) ∧ Leaves (fun r => J r.2) (H x t))
    (last : ∀ a t, J t → L a t = l a (π t)) (A : I → Prog Q R α) :
    (Game.on ν F H L).chance A = (Game.on ν f h l).chance A := by
  rw [chance_on, chance_on, play, play, bind_congr_leaves start fun y j =>
    serve_proj π step (f := fun r => L r.1 r.2) (f' := fun r => l r.1 r.2) last (A y.1) y.2 j]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (Eq.trans ?_ (Alike.lazy_eq (Alike.bind_left first _) ν _))
  exact congrArg (lazy ν · fun _ => none) (bind_map_left (fun y : I × τ => (y.1, π y.2)) F
    fun y => (A y.1).serve h y.2 >>= fun r => l r.1 r.2).symm
theorem serve_kept {Z' : Type} {V' : Z' → Type} {r : (z : Z') → Prog Q R (V' z)} {r' : (z : Z') → Prog Z V (V' z)}
    {H : (x : Q) → τ → Prog Z V (R x × τ)} {t : τ} (h : ∀ z, (r z).serve H t = (·, t) <$> r' z) (p : Prog Z' V' β) :
    (p.via r).serve H t = (·, t) <$> p.via r' := by rw [Keygen.serve_via, Keygen.serve_still h]
end Graupel.Proof.Sign.Boxed
