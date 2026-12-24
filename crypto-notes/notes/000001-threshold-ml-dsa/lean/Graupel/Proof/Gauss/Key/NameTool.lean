import Common.Hops.Proof.On
import Common.Tools.Prog
import Graupel.Proof.Games.Base.Mean
open Common.Hop
noncomputable section
namespace Graupel.Proof.Hops.Keygen
open Classical Function Graupel.Proof.Games Common
variable {Q Q' Z Z' α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

theorem bind_congr_leaves {P : β → Prop} {p : Prog Z V β} {f f' : β → Prog Z V γ} (l : Leaves P p) (e : ∀ a, P a → f a = f' a) :
    p >>= f = p >>= f' := by
  induction p with
  | ret a => exact e a l
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (l b))
  | ask z k ih => exact congrArg (Prog.ask z) (funext fun b => ih b (l b))
theorem leaves_mono {P P' : β → Prop} {p : Prog Z V β} (l : Leaves P p) (e : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact e a l
  | draw q k ih => exact fun b => ih b (l b)
  | ask z k ih => exact fun b => ih b (l b)
theorem leaves_fmap {P : γ → Prop} {p : Prog Z V β} {f : β → γ} (l : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) :=
  leaves_bind l fun _ h => h
theorem leaves_via {P : β → Prop} {p : Prog Z V β} (r : (z : Z) → Prog Z' V' (V z)) (l : Leaves P p) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact l
  | draw q k ih => exact fun b => ih b (l b)
  | ask z k ih => exact leaves_bind (leaves_true _) fun b _ => ih b (l b)
theorem via_via {Z'' : Type} {V'' : Z'' → Type} (r : (z : Z) → Prog Z' V' (V z)) (r' : (z : Z') → Prog Z'' V'' (V' z))
    (p : Prog Z V β) : (p.via r).via r' = p.via fun z => (r z).via r' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact (Hop.via_bind ..).trans (congrArg _ (funext ih))
theorem via_call (r : (z : Z) → Prog Z' V' (V z)) (z : Z) : (call z : Prog Z V _).via r = r z := bind_pure (r z)
theorem via_sample (r : (z : Z) → Prog Z' V' (V z)) (q : PMF β) : (sample q : Prog Z V β).via r = sample q := rfl
theorem via_each (r : (z : Z) → Prog Z' V' (V z)) {n : ℕ} (f : Fin n → Prog Z V β) :
    (each n f).via r = each n fun i => (f i).via r := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, Hop.via_bind, ih, Hop.via_pure]
theorem via_ite (r : (z : Z) → Prog Z' V' (V z)) (c : Prop) [Decidable c] (p p' : Prog Z V β) :
    (if c then p else p').via r = if c then p.via r else p'.via r := by split <;> rfl
theorem serve_bind' (H : (z : Z) → τ → Prog Z' V' (V z × τ)) (p : Prog Z V β) (f : β → Prog Z V γ) (t : τ) :
    (p >>= f).serve H t = p.serve H t >>= fun r => (f r.1).serve H r.2 := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b t)
  | ask z k ih => exact (congrArg (H z t >>= ·) (funext fun r => ih r.1 r.2)).trans (LawfulMonad.bind_assoc ..).symm
theorem serve_via {Z'' : Type} {V'' : Z'' → Type} (r : (z : Z) → Prog Z' V' (V z)) (H : (z : Z') → τ → Prog Z'' V'' (V' z × τ))
    (p : Prog Z V β) (t : τ) : (p.via r).serve H t = p.serve (fun z t => (r z).serve H t) t := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b t)
  | ask z k ih => exact (serve_bind' ..).trans (congrArg _ (funext fun y => ih y.1 y.2))
theorem serve_still {H : (z : Z) → τ → Prog Z' V' (V z × τ)} {e : (z : Z) → Prog Z' V' (V z)} {t : τ}
    (h : ∀ z, H z t = (·, t) <$> e z) (p : Prog Z V β) : p.serve H t = (·, t) <$> p.via e := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih =>
    show H z t >>= (fun r => (k r.1).serve H r.2) = (·, t) <$> (e z >>= fun r => (k r).via e)
    rw [h, bind_map_left, _root_.map_bind]; exact congrArg _ (funext ih)
theorem serve_fst {H : (z : Z) → τ → Prog Z' V' (V z × τ)} {e : (z : Z) → Prog Z' V' (V z)}
    (h : ∀ z t, Prod.fst <$> H z t = e z) (p : Prog Z V β) (t : τ) : Prod.fst <$> p.serve H t = p.via e := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b t)
  | ask z k ih =>
    show Prod.fst <$> (H z t >>= fun r => (k r.1).serve H r.2) = e z >>= fun r => (k r).via e
    rw [← h z t, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)

def begin (μ : PMF γ) (init : γ → σ) : Prog Z V (Unit × σ) := .draw μ fun x => .ret ((), init x)
def atop (ν : (z : Z) → PMF (V z)) (μ : PMF γ) (init : γ → σ) (h : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ))
    (l : α → σ → Prog (Q' ⊕ Z) (Two R' V) Bool) : Layer Unit R α Unit R' Bool := ⟨σ, Z, V, ν, fun _ => begin μ init, h, l⟩
theorem serve_drop {H : (x : Q) → σ × τ → Prog Z V (R x × σ × τ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {J : σ → τ → Prop}
    (step : ∀ x s t, J s t → (fun r => (r.1, r.2.1)) <$> H x (s, t) = h x s ∧ Leaves (fun r => J r.2.1 r.2.2) (H x (s, t)))
    {f : α × σ × τ → Prog Z V β} {f' : α × σ → Prog Z V β} (last : ∀ a s t, J s t → f (a, s, t) = f' (a, s))
    (p : Prog Q R α) (s : σ) (t : τ) (j : J s t) : p.serve H (s, t) >>= f = p.serve h s >>= f' := by
  induction p generalizing s t with
  | ret a => exact last a s t j
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s t j)
  | ask x k ih =>
    show (H x (s, t) >>= fun r => (k r.1).serve H r.2) >>= f = (h x s >>= fun r => (k r.1).serve h r.2) >>= f'
    rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, ← (step x s t j).1, bind_map_left]
    exact bind_congr_leaves (step x s t j).2 fun r hr => ih r.1 r.2.1 r.2.2 hr
theorem box_atop {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {μ : PMF γ} {init : γ → σ}
    {h : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)} {l : α → σ → Prog (Q' ⊕ Z) (Two R' V) Bool} {t₀ : τ}
    {H : (y : Q') → τ → Prog Z' V' (R' y × τ)} {ok : τ → Prop} (J : σ → τ → Prop)
    (h' : (x : Q) → σ → Prog (Z ⊕ Z') (Two V V') (R x × σ)) (l' : α → σ → Prog (Z ⊕ Z') (Two V V') Bool)
    (first : ∀ x, J (init x) t₀)
    (step : ∀ x s t, J s t → Prod.fst <$> (h x s).serve (under V H) t = h' x s ∧
      Leaves (fun r => J r.1.2 r.2) ((h x s).serve (under V H) t))
    (last : ∀ a s t, J s t → Prod.fst <$> (l a s).serve (under V H) t = l' a s ∧ Leaves (fun r => ok r.2) ((l a s).serve (under V H) t))
    (B : Unit → Prog Q R α) :
    (Hop.box ν' t₀ H ok).chance ((atop ν μ init h l).run B) = (Game.on (laws ν ν') (begin μ init) h' l').chance B := by
  unfold Hop.box; rw [comp_on, chance_on, chance_on]
  refine congrArg (fun p => (lazy (laws ν ν') p (fun _ => none) true).toReal) (congrArg (Prog.draw μ) (funext fun x => ?_))
  refine serve_drop (J := J) (fun y s t j => ⟨?_, leaves_fmap (step y s t j).2⟩) (fun a s t j => ?_) (B ()) (init x) t₀ (first x)
  · rw [← (step y s t j).1]; exact Functor.map_map ..
  · rw [← (last a s t j).1, ← bind_pure_comp]
    refine bind_congr_leaves (last a s t j).2 fun r hr => ?_
    show (pure _ : Prog _ _ _) = pure _
    simp [hr]
end Graupel.Proof.Hops.Keygen
