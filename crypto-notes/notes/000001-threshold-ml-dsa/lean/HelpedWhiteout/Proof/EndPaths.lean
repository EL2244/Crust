import HelpedWhiteout.Proof.Base
import Common.Tools.Encoding
/-! # Results on the paths whose answers meet a test, and the length of set points -/
noncomputable section
namespace HelpedWhiteout.Sessions
open Common Common.Hop Classical Finset Function
open scoped ENNReal
variable {G : Setting} {w : ℕ} {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## Results on the paths whose answers meet a test -/
namespace End
/-- Each result meets `P` on the paths whose answers meet `ok`. -/
def Holds (ok : (x : Q) → R x → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Holds ok P (k b)
  | .ask x k => ∀ v, ok x v → Holds ok P (k v)
variable {ok : (x : Q) → R x → Prop} {ok' : (x : Q') → R' x → Prop} {P : α → Prop} {P' : β → Prop} {p : Prog Q R α}
theorem Holds.bind {f : α → Prog Q R β} (h : Holds ok P p) (h' : ∀ a, P a → Holds ok P' (f a)) : Holds ok P' (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v o => ih v (h v o)
theorem Holds.map {f : α → β} (h : Holds ok P p) (h' : ∀ a, P a → P' (f a)) : Holds ok P' (f <$> p) := h.bind h'
theorem Holds.leaves (h : Leaves P p) : Holds ok P p := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v _ => ih v (h v)
theorem Holds.serve {k : (x : Q) → σ → Prog Q' R' (R x × σ)} (hk : ∀ x s, Holds ok' (fun r => ok x r.1) (k x s)) (h : Holds ok P p)
    (s : σ) : Holds ok' P (Prod.fst <$> p.serve k s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b) s
  | ask x f ih =>
    simp only [Prog.serve, ← Prog.bind_eq, _root_.map_bind]
    exact (hk x s).bind fun r o => ih r.1 (h r.1 o) r.2
theorem Holds.via {k : (x : Q) → Prog Q' R' (R x)} (hk : ∀ x, Holds ok' (ok x) (k x)) (h : Holds ok P p) : Holds ok' P (p.via k) := by
  induction p with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b)
  | ask x f ih => exact (hk x).bind fun r o => ih r (h r o)
theorem Holds.eval (g : (x : Q) → R x) (h : NoDraw p) : Holds (fun x v => v = g x) (· = eval g p) p := by
  induction p with
  | ret a => rfl
  | draw l f ih => exact h.elim
  | ask x f ih => rintro _ rfl; exact ih _ (h _)
theorem Holds.fixed {g : (x : Q) → R x} (h : Holds (fun x v => v = g x) P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b m; rwa [(PMF.mem_support_pure_iff _ _).1 m]
  | draw l f ih => intro b m; obtain ⟨c, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m; exact ih c (h c) b m
  | ask x f ih => exact ih _ (h _ rfl)
theorem leaves_serve {I : σ → Prop} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} (hk : ∀ x s, I s → Leaves (fun r => I r.2) (k x s))
    (p : Prog Q R α) (s : σ) (i : I s) : Leaves (fun r => I r.2) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact i
  | draw l f ih => exact fun b => ih b s i
  | ask x f ih => exact leaves_bind (hk x s i) fun r j => ih r.1 r.2 j
theorem leaves_then (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P' (f a)) : Leaves P' (p >>= f) :=
  leaves_bind (leaves_true p) fun a _ => h a
theorem leaves_mono {P₀ : α → Prop} (h : Leaves P₀ p) (i : ∀ a, P₀ a → P a) : Leaves P p := by
  induction p with
  | ret a => exact i a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v => ih v (h v)
theorem leaves_over {f : α → β} (h : Leaves (fun a => P' (f a)) p) : Leaves P' (f <$> p) := leaves_bind h fun _ q => q

/-! ## Set points are long -/
def Long (K : Kept G) : Prop := ∀ y, K.set y ≠ none → 768 ≤ y.length
theorem step_long (i₀ : Given G) (x : Call G) (s : Log G × Kept G) (h : Long s.2) :
    Leaves (fun r => Long r.2.2) (step (sim i₀) x s) := by
  obtain ⟨L, K⟩ := s
  cases x with
  | h y => exact leaves_map _ fun _ => h
  | com x sd => exact leaves_map _ fun _ => h
  | lend j β k =>
    simp only [step]; split_ifs
    exacts [leaves_over (leaves_then _ fun _ => leaves_then _ fun _ => h), h]
  | commit i β k =>
    simp only [step]; split_ifs
    exacts [leaves_over (leaves_map _ fun _ => h), h]
  | bind i β rq =>
    simp only [step]
    rcases L.token (rq.rid, rq.k, i) with _ | u
    · exact h
    simp only [Option.elim]; split_ifs
    swap; · exact h
    refine leaves_over (leaves_then _ fun sd => ?_)
    dsimp only; split_ifs
    swap; · exact leaves_then _ fun _ => h
    refine leaves_then _ fun _ => leaves_then _ fun _ => leaves_then _ fun _ => leaves_then _ fun _ y n => ?_
    by_contra c
    refine c (h y ?_)
    dsimp only at n
    rwa [update_of_ne fun e => c (by rw [e, List.length_append, length_w1Encode]; omega)] at n
  | answer i β k sd =>
    simp only [step]
    rcases L.token (β.rid, k, i) with _ | u
    · exact h
    simp only [Option.elim]
    rcases u.bound with _ | rq
    · exact h
    dsimp only; split_ifs
    swap; · exact h
    refine leaves_over (leaves_then _ ?_)
    rintro (_ | ⟨ct, c⟩)
    · exact h
    dsimp only; split_ifs
    exacts [h, leaves_then _ fun _ => h, h]
end End
end HelpedWhiteout.Sessions
