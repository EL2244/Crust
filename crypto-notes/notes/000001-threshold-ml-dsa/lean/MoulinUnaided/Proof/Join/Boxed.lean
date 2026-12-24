import Moulin.Proof.Engine.Bridge
import MoulinUnaided.Proof.Box.NatTakes
import MoulinUnaided.Proof.Join.Blind
open Moulin.Engine MoulinUnaided.Box
noncomputable section
namespace MoulinUnaided.Join
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Layout
open Moulin.Engine (Tossed)
open Moulin.Proof.Box (Ora X)
variable {G : Box.Setup} {α : Type}

theorem spotAt_no (p : Box.Spot) : spotAt (spotNo p) = p := by
  rcases p with ⟨b, a⟩ | l | ⟨b, a⟩
  · rw [spotAt, dif_pos (by simp only [spotNo]; omega)]
    exact congrArg Sum.inl (Prod.ext (Fin.ext (by simp only [spotNo]; omega)) (Fin.ext (by simp only [spotNo, Fin.val_ofNat]; omega)))
  · rw [spotAt, dif_neg (by simp only [spotNo]; omega), if_pos (by simp only [spotNo]; omega)]
    exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by simp only [spotNo, Fin.val_ofNat]; omega))
  · rw [spotAt, dif_neg (by simp only [spotNo]; omega), if_neg (by simp only [spotNo]; omega)]
    exact congrArg (Sum.inr ∘ Sum.inr)
      (Prod.ext (Fin.ext (by simp only [spotNo]; omega)) (Fin.ext (by simp only [spotNo, Fin.val_ofNat]; omega)))
theorem spotNo_at (i : Fin 5895) : spotNo (spotAt i) = i := by
  unfold spotAt
  split_ifs <;> exact Fin.ext (by simp only [spotNo, Fin.val_ofNat]; omega)
theorem up_down (g : Toss) : upCoin (downCoin g) = g := funext₂ fun l p => congrArg (g l) (spotAt_no p)
theorem serve_call {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → X (R x × σ)) (x : Q) (s : σ) : (call x).serve h s = h x s :=
  bind_pure (h x s)
theorem step_eq (x : Ask G) (w : State G × Tossed (eng G)) :
    (translate x).serve Box.answer (synced w) = (fun r => (r.1, synced r.2)) <$> answer x w := by
  cases x with
  | up x => rw [translate, serve_call, answer, Functor.map_map]; exact blind_outer _ w.1 x.1 x.2
  | coin ρ v =>
    show Box.answer (.toss ρ (upPoints v)) (synced w) >>= (fun r => pure (r.1.map downCoin, r.2)) = _
    rw [answer, Box.answer, State.toss, show (synced w).tosses.length = w.2.length from List.length_map _]
    split_ifs
    · simp only [bind_map_left, Functor.map_map, bind_pure_comp]
      refine congrArg (· <$> _) (funext fun g => ?_)
      simp only [synced, List.map_cons, up_down, Option.map_some]
    · rfl
  | gate rid a u out =>
    rw [answer, Functor.map_map]
    rw [translate]
    split
    · rw [serve_call]; exact (kept_make _ _).symm
    · split_ifs
      · rw [serve_call]; exact (kept_batch _ _ _ _ _).symm
      · rfl
    · split_ifs
      · rw [serve_call]; exact (kept_hand _ _ _ _).symm
      · rfl
theorem serve_eq (A : Prog (Ask G) Ask.Reply α) (w : State G × Tossed (eng G)) :
    (A.via translate).serve Box.answer (synced w) = (fun r => (r.1, synced r.2)) <$> A.serve answer w := by
  induction A generalizing w with
  | ret b => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b w)
  | ask x k ih =>
    show (translate x >>= fun r => (k r).via translate).serve Box.answer (synced w) =
      _ <$> (answer x w >>= fun r => (k r.1).serve answer r.2)
    rw [Bridge.fserve_bind, step_eq, bind_map_left, _root_.map_bind]
    exact bind_congr fun r => ih r.1 r.2
theorem boxed : Boxed := fun G α last A hl => by
  refine congrArg (fun p : PMF Bool => (p true).toReal) ((Bridge.law_on ..).trans
    (Eq.trans (congrArg (lazy _ · _) ?_) (Bridge.law_on ..).symm))
  have := serve_eq (A ()) (State.init, [])
  show ((A ()).serve answer (State.init, []) >>= fun r => last r.1 r.2.1) =
    (((A ()).via translate).serve Box.answer (synced (State.init, [])) >>= fun r => last r.1 r.2)
  rw [this, bind_map_left]
  exact bind_congr fun r => (hl _ _ _).symm
theorem serves : Serves := fun G => by
  refine ⟨fun b s c => ?_, fun b s c => ?_, fun b s c => rfl, fun h => ⟨h.1, fun ρ => ?_⟩⟩
  · cases b <;> rfl
  · cases b <;> rfl
  · obtain ⟨a, b, c, d, e⟩ := h.2 ρ
    exact ⟨a, b, h.small ρ, d, e⟩
end MoulinUnaided.Join
