import MoulinUnaided.Proof.Joined.Plan
import Common.Threshold.Proof.Simulate
/-! # Draws that commute with a host -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Classical
variable {O Q σ α β : Type} {RO : O → Type} {R : Q → Type}

theorem same_leaves {P : α → Prop} {p : Prog O RO α} (hp : Leaves P p) {f f' : α → Prog O RO β}
    (h : ∀ a, P a → (f a).Same (f' a)) : (p >>= f).Same (p >>= f') := by
  induction p with
  | ret a => exact h a hp
  | draw d k ih => exact Prog.Same.right (sample d) fun b => ih b (hp b)
  | ask x k ih => exact Prog.Same.right (call x) fun r => ih r (hp r)
theorem Lock.same {r : α → β → Prop} {p : Prog O RO α} {p' : Prog O RO β} (h : Lock r p p') {γ : Type}
    {f : α → Prog O RO γ} {f' : β → Prog O RO γ} (e : ∀ a b, r a b → (f a).Same (f' b)) : (p >>= f).Same (p' >>= f') := by
  induction h with
  | ret h => exact e _ _ h
  | draw d _ ih => exact Prog.Same.right (sample d) ih
  | ask x _ ih => exact Prog.Same.right (call x) ih
/-- Filling in the state after the step is filling it in before. -/
def Comm (κ : σ → PMF σ) (h : σ → Prog O RO (α × σ)) (z : σ) : Prop :=
  (h z >>= fun r => (r.1, ·) <$> sample (κ r.2)).Same (sample (κ z) >>= h)
theorem Comm.then {κ : σ → PMF σ} {h : σ → Prog O RO (α × σ)} {z} (c : Comm κ h z) (k : α × σ → Prog O RO β) :
    (h z >>= fun r => sample (κ r.2) >>= fun z' => k (r.1, z')).Same (sample (κ z) >>= fun z' => h z' >>= k) := by
  have := Prog.Same.left c k
  simpa only [LawfulMonad.bind_assoc, bind_map_left] using this
theorem comm_serve {κ : σ → PMF σ} {h : (x : Q) → σ → Prog O RO (R x × σ)} {mark : Q → Bool}
    (hc : ∀ x z, mark x = false → Comm κ (h x) z) (p : Prog Q R α) (hp : p.Calls mark 0) (z : σ) : Comm κ (p.serve h) z := by
  induction p generalizing z with
  | ret a => exact .refl _
  | draw d k ih =>
    refine (Prog.Same.right (sample d) fun b => ih b (hp b) z).trans ?_
    exact Prog.Same.sample_comm d (sample (κ z)) fun b => (k b).serve h
  | ask x k ih =>
    have m : mark x = false := by have := hp.1; cases e : mark x <;> simp_all
    have hk (r) : (k r).Calls mark 0 := by simpa using hp.2 r
    refine .trans (.of_eq (LawfulMonad.bind_assoc (h x z) _ _)) ((Prog.Same.right (h x z) fun (r : R x × σ) => ih r.1 (hk _) r.2).trans ?_)
    exact (hc x z m).then fun r => (k r.1).serve h r.2
theorem leaves_serve {B : σ → Prop} {h : (x : Q) → σ → Prog O RO (R x × σ)} {mark : Q → Bool}
    (hc : ∀ x z, mark x = false → B z → Leaves (fun r => B r.2) (h x z)) (p : Prog Q R α) (hp : p.Calls mark 0) (z : σ) (hz : B z) :
    Leaves (fun r => B r.2) (p.serve h z) := by
  induction p generalizing z with
  | ret a => exact hz
  | draw d k ih => exact fun b => ih b (hp b) z hz
  | ask x k ih =>
    have m : mark x = false := by have := hp.1; cases e : mark x <;> simp_all
    exact Leaves.bind (hc x z m hz) fun r hr => ih r.1 (by simpa using hp.2 r.1) r.2 hr
/-- A map on states that each unmarked call respects. -/
theorem serve_abs_of {B : σ → Prop} {φ : σ → σ} {h : (x : Q) → σ → Prog O RO (R x × σ)} {mark : Q → Bool}
    (hb : ∀ x z, mark x = false → B z → Leaves (fun r => B r.2) (h x z))
    (hc : ∀ x z, mark x = false → B z → h x (φ z) = (fun r => (r.1, φ r.2)) <$> h x z) (p : Prog Q R α) (hp : p.Calls mark 0)
    (z : σ) (hz : B z) : (p.serve h (φ z)).Same ((fun r => (r.1, φ r.2)) <$> p.serve h z) := by
  induction p generalizing z with
  | ret a => exact .refl _
  | draw d k ih => exact Prog.Same.right (sample d) fun b => ih b (hp b) z hz
  | ask x k ih =>
    have m : mark x = false := by have := hp.1; cases e : mark x <;> simp_all
    have e : (Prog.ask x k).serve h (φ z) = h x z >>= fun r => (k r.1).serve h (φ r.2) := by
      show (h x (φ z) >>= fun r => (k r.1).serve h r.2) = _
      rw [hc x z m hz, bind_map_left]
    rw [e, show (Prog.ask x k).serve h z = h x z >>= fun r => (k r.1).serve h r.2 from rfl, _root_.map_bind]
    exact same_leaves (hb x z m hz) fun r hr => ih r.1 (by simpa using hp.2 r.1) r.2 hr
end MoulinUnaided.Joined
