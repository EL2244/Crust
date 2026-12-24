import Ml87.Glaze.Common.Threshold.Proof.Simulate
import Ml87.Glaze.Common.Hops.Proof.Basic
import Ml87.Glaze.Common.KeyOnly.Proof.GameSpec
import Ml87.Glaze.Centred.Common.Leaves
-- A copy of `Glaze.Centred.Proof.Names.StepsTools` at the constants of ML-DSA-87.
/-! # Rules for the calls and the results of programs -/
noncomputable section
namespace Glaze.Game.Named
open Common Common.KeyOnly
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {G : Q → Prop} {G' : Q' → Prop}

theorem only_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Only G p) (hf : ∀ a, Only G (f a)) : Only G (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem only_map {p : Prog Q R α} {f : α → β} (h : Only G p) : Only G (f <$> p) := only_bind (f := fun a => pure (f a)) h fun _ => trivial
theorem only_call {x : Q} (h : G x) : Only G (call x : Prog Q R _) := ⟨h, fun _ => trivial⟩
theorem only_sample (l : PMF α) : Only G (sample l : Prog Q R α) := fun _ _ => trivial
theorem only_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Only G (f i)) : Only G (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_bind (h 0) fun _ => only_bind (ih fun i => h i.succ) fun _ => trivial
theorem only_elim {o : Option α} {p : Prog Q R β} {f : α → Prog Q R β} (h : Only G p) (hf : ∀ a, Only G (f a)) : Only G (o.elim p f) := by
  cases o; exacts [h, hf _]
theorem only_true (p : Prog Q R α) : Only (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨trivial, ih⟩
theorem only_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, G x → Only G' (h x s)) {p : Prog Q R α} (hp : Only G p) (s : σ) :
    Only G' (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih => exact only_bind (hh x s hp.1) fun r => ih r.1 (hp.2 _) r.2
theorem only_via {h : (x : Q) → Prog Q' R' (R x)} (hh : ∀ x, G x → Only G' (h x)) {p : Prog Q R α} (hp : Only G p) : Only G' (p.via h) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih => exact only_bind (hh x hp.1) fun r => ih r (hp.2 _)
theorem leaves_served {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact Hop.leaves_bind (Hop.leaves_true (h x s)) fun r _ => ih r.1 (hp _) r.2
theorem leaves_through {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact Hop.leaves_bind (Hop.leaves_true (h x)) fun r _ => ih r (hp _)

end Glaze.Game.Named
