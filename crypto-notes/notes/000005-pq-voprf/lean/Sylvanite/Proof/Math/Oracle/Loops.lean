import Sylvanite.Spec.Protocol
import Sylvanite.Proof.Math.Oracle.Split
/-! Bounded retries and finite loops. -/
open PMF ENNReal
namespace Sylvanite.Suite
open Sylvanite.Comp Privacy
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β γ σ τ : Type}

theorem retry_zero (c : Comp Q R (Option α)) : retry c 0 = .pure none := rfl
theorem retry_succ (c : Comp Q R (Option α)) (n : ℕ) :
    retry c (n + 1) = c >>= fun o => o.elim (retry c n) fun a => .pure (some a) := by
  rw [retry]; congr 1; funext o; cases o <;> rfl

theorem forFin_zero (c : Fin 0 → Comp Q R α) : forFin c = .pure Fin.elim0 := rfl
theorem forFin_succ {n : ℕ} (c : Fin (n + 1) → Comp Q R α) :
    forFin c = c 0 >>= fun a => forFin (fun i => c i.succ) >>= fun r => .pure (Fin.cons a r) := rfl

theorem cost_retry {w : Q → ℕ} {c : Comp Q R (Option α)} {m : ℕ} (h : c.Cost w m) (n : ℕ) :
    (retry c n).Cost w (n * m) := by
  induction n with
  | zero => exact Cost.pure _ _
  | succ n ih =>
    rw [retry_succ]
    exact h.bind' (m := n * m) (by rintro (_ | a); exacts [ih, Cost.pure _ _]) (by ring_nf; rfl)

theorem cost_forFin {w : Q → ℕ} {n m : ℕ} {c : Fin n → Comp Q R α} (h : ∀ i, (c i).Cost w m) :
    (forFin c).Cost w (n * m) := by
  induction n with
  | zero => exact Cost.pure _ _
  | succ n ih =>
    rw [forFin_succ]
    exact (h 0).bind' (fun a => (ih fun i => h i.succ).bind (m := 0) fun _ => Cost.pure _ _)
      (by ring_nf; rfl)

theorem det_forFin {n : ℕ} {c : Fin n → Comp Q R α} (h : ∀ i, (c i).Det) : (forFin c).Det := by
  induction n with
  | zero => exact Det.pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => Det.pure _

theorem subst_forFin (g : ∀ q, Comp Q' R' (R q)) {n : ℕ} (c : Fin n → Comp Q R α) :
    (forFin c).subst g = forFin fun i => (c i).subst g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [forFin_succ, subst_bind, ih, subst_pure]

theorem eval_forFin_det (H : ∀ q, R q) {n : ℕ} {c : Fin n → Comp Q R α} {a : Fin n → α}
    (h : ∀ i, (c i).eval H = PMF.pure (a i)) : (forFin c).eval H = PMF.pure a := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    simp [forFin_succ, h 0, ih (a := fun i => a i.succ) fun i => h i.succ, Fin.cons_self_tail,
      show (fun i : Fin n => a i.succ) = Fin.tail a from rfl]

theorem evalLog_forFin [DecidableEq Q] (L : Log Q R) {n : ℕ} {c : Fin n → Comp Q R α}
    {a : Fin n → α} : L.evalLog (forFin c) = some a ↔ ∀ i, L.evalLog (c i) = some (a i) := by
  induction n with
  | zero => simp [forFin_zero, Subsingleton.elim Fin.elim0 a]
  | succ n ih =>
    simp only [forFin_succ, Log.evalLog_bind, Option.bind_eq_some_iff, Log.evalLog_pure, ih,
      Fin.forall_fin_succ, Option.some.injEq]
    constructor
    · rintro ⟨x, hx, r, hr, rfl⟩; exact ⟨hx, hr⟩
    · rintro ⟨h0, h⟩; exact ⟨_, h0, Fin.tail a, h, Fin.cons_self_tail a⟩

variable {h : ∀ q, σ → PMF (R q × σ)}

theorem run_retry_succ (c : Comp Q R (Option α)) (n : ℕ) (s : σ) :
    (retry c (n + 1)).run h s = (c.run h s).bind fun o =>
      o.1.elim ((retry c n).run h o.2) fun a => PMF.pure (some a, o.2) := by
  rw [retry_succ, run_bind]; congr 1; funext ⟨o, s⟩; cases o <;> rfl

/-- A value returned by the loop was returned by one attempt from a reachable state. -/
theorem mem_run_retry {c : Comp Q R (Option α)} (I : σ → Prop)
    (hI : ∀ s, I s → ∀ o ∈ (c.run h s).support, I o.2) {n : ℕ} {s s' : σ} {a : α} (hs : I s)
    (ha : (some a, s') ∈ ((retry c n).run h s).support) :
    ∃ s₀, I s₀ ∧ (some a, s') ∈ (c.run h s₀).support := by
  induction n generalizing s with
  | zero => simp [retry_zero] at ha
  | succ n ih =>
    rw [run_retry_succ, mem_support_bind_iff] at ha
    obtain ⟨⟨_ | b, t⟩, hb, ha⟩ := ha
    · exact ih (hI s hs _ hb) ha
    · simp at ha; obtain ⟨rfl, rfl⟩ := ha; exact ⟨s, hs, hb⟩

end Sylvanite.Suite
