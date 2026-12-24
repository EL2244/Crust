import MoulinUnaided.Proof.Whole.Committees.KeyPadBase
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Pads
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} {T : Kinds} {α β γ σ σ' Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B]
variable (K : Kem) (nb : ℕ) (sk pk : Host N → Bytes) (tab : Slot N → Bytes)

theorem serve_passed {Q₂ : Type} {R₂ : Q₂ → Type} (c : (x : Q) → Coin.Prog Q₂ R₂ (R x)) (h : (x : Q₂) → σ → Coin.Prog Q' R' (R₂ x × σ))
    (p : Coin.Prog Q R α) (s : σ) : (Prod.fst <$> p.serve (fun x _ => (·, ()) <$> c x) ()).serve h s =
      p.serve (fun x s => (c x).serve h s) s := by
  induction p generalizing s with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext fun i => ih i s)
  | ask x k ih => simp only [Shared.Circuit.serve_ask, bind_map_left, _root_.map_bind, serve_bind, ih]
theorem serve_same (p : Coin.Prog Q R α) (s : σ) : p.serve (fun x s => (·, s) <$> Coin.call x) s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext ih)
  | ask x k ih => exact congrArg (Coin.Prog.ask x) (funext ih)

def Public : Low B N → Prop | .logged .. | .sealed .. | .refit .. => False | _ => True
theorem public_adds (x : B.Q) (a e) (u : Notes N T) (r done) : Makes Public (adds K false tab x a e u r done) := by
  unfold adds
  simp only [Bool.false_eq_true, if_false, not_false_eq_true, if_true]
  repeat' first
    | with_reducible refine Makes.family fun _ => ?_ | with_reducible refine Makes.pairs _ _ fun _ _ => ?_
    | with_reducible refine Makes.map _ ?_ | with_reducible refine Makes.bind ?_ fun _ => ?_
    | with_reducible refine Makes.ite ?_ ?_ | exact True.intro | exact id | refine Makes.call ?_ | split
theorem public_layer (x : Up B N) (u : Notes N T) : Makes Public (layer K nb false pk tab x u) := by
  cases x <;> simp only [layer, moves, Bool.false_eq_true, if_false]
  all_goals repeat' first
    | with_reducible exact public_adds .. | with_reducible refine Makes.allM (fun _ => ?_) _ | with_reducible refine Makes.family fun _ => ?_ | with_reducible refine Makes.pairs _ _ fun _ _ => ?_
    | with_reducible refine Makes.map _ ?_ | with_reducible refine Makes.bind ?_ fun _ => ?_
    | with_reducible refine Makes.ite ?_ ?_ | exact True.intro | exact id | refine Makes.call ?_ | split
end MoulinUnaided.Whole.Pairwise.OnHosts.Pads
