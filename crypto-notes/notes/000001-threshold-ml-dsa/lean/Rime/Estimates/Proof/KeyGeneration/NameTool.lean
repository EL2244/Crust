import Common.Hops.Proof.Basic
import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Estimates.Keygen
open Classical Function Shared.GamesRime Common
variable {Q Q' Z Z' α β γ σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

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
def Asks (c : Z → Prop) : Prog Z V β → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Asks c (k b)
  | .ask z k => c z ∧ ∀ b, Asks c (k b)
theorem asks_bind {c : Z → Prop} {p : Prog Z V β} {f : β → Prog Z V γ} (h : Asks c p) (h' : ∀ a, Asks c (f a)) : Asks c (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
theorem asks_via {c : Z' → Prop} {r : (z : Z) → Prog Z' V' (V z)} (h : ∀ z, Asks c (r z)) (p : Prog Z V β) : Asks c (p.via r) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask z k ih => exact asks_bind (h z) ih
theorem via_congr {c : Z → Prop} {r r' : (z : Z) → Prog Z' V' (V z)} (e : ∀ z, c z → r z = r' z) {p : Prog Z V β} (h : Asks c p) :
    p.via r = p.via r' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask z k ih => exact congrArg₂ Prog.bind (e z h.1) (funext fun b => ih b (h.2 b))
theorem leaves_serve {c : Z → Prop} {H : (z : Z) → τ → Prog Z' V' (V z × τ)} {K : τ → Prop} {P : β → Prop}
    (h : ∀ z t, c z → K t → Leaves (fun r => K r.2) (H z t)) {p : Prog Z V β} (a : Asks c p) (l : Leaves P p) (t : τ) (k : K t) :
    Leaves (fun r => P r.1 ∧ K r.2) (p.serve H t) := by
  induction p generalizing t with
  | ret b => exact ⟨l, k⟩
  | draw q f ih => exact fun b => ih b (a b) (l b) t k
  | ask z f ih => exact leaves_bind (h z t a.1 k) fun r hr => ih r.1 (a.2 _) (l _) r.2 hr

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
end Rime.Estimates.Keygen
