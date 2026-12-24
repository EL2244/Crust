import Common.Laws
import Ml87.Common.MLDSA
-- A copy of `Common.Tools.Prog`, cut to what is used here, with no constant changed. It reads ML-DSA-87 through its imports.
/-! # Rewriting rules for programs -/
noncomputable section
namespace Common
open Classical Finset Function
variable {Q Q' Q'' α β γ σ τ ε : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {n : ℕ}

/-! ## Binds -/
namespace Prog
theorem bind_eq (p : Prog Q R α) (k : α → Prog Q R β) : (p >>= k) = p.bind k := rfl
theorem map_eq (j : α → β) (p : Prog Q R α) : (j <$> p) = p.bind fun a => .ret (j a) := rfl
theorem pure_eq (a : α) : (pure a : Prog Q R α) = .ret a := rfl
theorem bind_assoc (p : Prog Q R α) (k : α → Prog Q R β) (k' : β → Prog Q R γ) :
    (p.bind k).bind k' = p.bind fun a => (k a).bind k' := Law.bind_assoc p k k'
theorem ret_seq (a : α) (f : α → Prog Q R β) : Prog.ret a >>= f = f a := rfl
theorem draw_seq (p : PMF γ) (k : γ → Prog Q R α) (f : α → Prog Q R β) :
    Prog.draw p k >>= f = .draw p fun b => k b >>= f := rfl
theorem ask_seq (x : Q) (k : R x → Prog Q R α) (f : α → Prog Q R β) :
    Prog.ask x k >>= f = .ask x fun r => k r >>= f := rfl
theorem ask_eq (x : Q) (k : R x → Prog Q R α) : Prog.ask x k = call x >>= k := rfl
/-- Induction on programs in the notation of `do` blocks. -/
@[elab_as_elim] theorem induction_do {P : Prog Q R α → Prop} (p : Prog Q R α) (hp : ∀ a, P (pure a))
    (hs : ∀ (β : Type) (l : PMF β) (k : β → Prog Q R α), (∀ b, P (k b)) → P (sample l >>= k))
    (hc : ∀ x (k : R x → Prog Q R α), (∀ r, P (k r)) → P (call x >>= k)) : P p := by
  induction p with
  | ret a => exact hp a
  | draw l k ih => exact hs _ l k ih
  | ask x k ih => exact hc x k ih
end Prog
theorem each_zero {M : Type → Type _} [Monad M] (f : Fin 0 → M α) : each 0 f = pure Fin.elim0 := rfl
theorem each_succ {M : Type → Type _} [Monad M] (f : Fin (n + 1) → M α) :
    each (n + 1) f = f 0 >>= fun a => each n (fun i => f i.succ) >>= fun v => pure (Fin.cons a v) := rfl
theorem each_map {Q : Type} {R : Q → Type} (f : Fin n → Prog Q R α) (g : Fin n → α → β) :
    each n (fun i => g i <$> f i) = (fun v i => g i (v i)) <$> each n f := by
  induction n generalizing α β with
  | zero => simp only [each, map_pure]; congr 1; funext i; exact i.elim0
  | succ n ih =>
    simp only [each, map_bind, bind_map_left, map_pure]
    refine congrArg _ (funext fun a => ?_)
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    simp only [bind_map_left]
    refine congrArg _ (funext fun v => ?_)
    congr 1; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem each_pure (v : Fin n → α) : each n (fun i => (pure (v i) : Prog Q R α)) = pure v := by
  induction n with
  | zero => exact congrArg pure (Subsingleton.elim _ _)
  | succ n ih => simp only [each_succ, pure_bind, ih fun i => v i.succ]; exact congrArg pure (Fin.cons_self_tail v)

/-! ## Hosts with no state -/
@[simp] theorem via_pure (h : (x : Q) → Prog Q' R' (R x)) (a : α) : (pure a : Prog Q R α).via h = pure a := rfl
@[simp] theorem via_bind (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (f : α → Prog Q R β) :
    (p >>= f).via h = p.via h >>= fun a => (f a).via h := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    show (h x >>= fun r => ((k r) >>= f).via h) = (h x >>= fun r => (k r).via h) >>= _
    rw [bind_assoc]; exact congrArg _ (funext ih)
@[simp] theorem via_map (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (f : α → β) :
    (f <$> p).via h = f <$> p.via h := by
  rw [← bind_pure_comp, via_bind, ← bind_pure_comp]; rfl
@[simp] theorem via_call (h : (x : Q) → Prog Q' R' (R x)) (x : Q) : (call x : Prog Q R (R x)).via h = h x :=
  bind_pure (h x)
@[simp] theorem via_sample (h : (x : Q) → Prog Q' R' (R x)) (p : PMF α) : (sample p : Prog Q R α).via h = sample p :=
  rfl
theorem via_via (h : (x : Q) → Prog Q' R' (R x)) (g : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R α) :
    (p.via h).via g = p.via fun x => (h x).via g := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    show (h x >>= fun r => (k r).via h).via g = (h x).via g >>= _
    rw [via_bind]; exact congrArg _ (funext ih)
theorem via_self (p : Prog Q R α) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem via_each (h : (x : Q) → Prog Q' R' (R x)) (f : Fin n → Prog Q R α) :
    (each n f).via h = each n fun i => (f i).via h := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, via_bind, ih, via_pure]
theorem via_ite (h : (x : Q) → Prog Q' R' (R x)) (c : Prop) [Decidable c] (p p' : Prog Q R α) :
    (if c then p else p').via h = if c then p.via h else p'.via h := by split <;> rfl

/-! ## Hosts with a state -/
section
variable (h : (x : Q) → σ → Prog Q' R' (R x × σ))
@[simp] theorem serve_pure (a : α) (s : σ) : (pure a : Prog Q R α).serve h s = pure (a, s) := rfl
@[simp] theorem serve_seq (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := Law.serve_bind p f s
@[simp] theorem serve_map (p : Prog Q R α) (f : α → β) (s : σ) :
    (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := by
  rw [← bind_pure_comp, serve_seq, ← bind_pure_comp]; rfl
@[simp] theorem serve_call (x : Q) (s : σ) : (call x : Prog Q R (R x)).serve h s = h x s := bind_pure (h x s)
@[simp] theorem serve_sample (p : PMF α) (s : σ) : (sample p : Prog Q R α).serve h s = (·, s) <$> sample p := rfl
theorem serve_ite (c : Prop) [Decidable c] (p p' : Prog Q R α) (s : σ) :
    (if c then p else p').serve h s = if c then p.serve h s else p'.serve h s := by split <;> rfl
end
theorem via_serve (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (g : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R α)
    (s : σ) : (p.serve h s).via g = p.serve (fun x s => (h x s).via g) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    show (h x s >>= fun r => (k r.1).serve h r.2).via g = (h x s).via g >>= _
    rw [via_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem serve_via (g : (x : Q) → Prog Q' R' (R x)) (h : (x : Q') → σ → Prog Q'' R'' (R' x × σ)) (p : Prog Q R α) (s : σ) :
    (p.via g).serve h s = p.serve (fun x s => (g x).serve h s) s := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [via_bind, via_sample, serve_seq, serve_sample, ih]
  | hc x k ih => simp only [via_bind, via_call, serve_seq, serve_call, ih]
/-- A host below a host is one host on both states. -/
theorem serve_serve_pair (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (h : (x : Q') → τ → Prog Q'' R'' (R' x × τ))
    (p : Prog Q R α) (s : σ) (t : τ) : (p.serve g s).serve h t = (fun r => ((r.1, r.2.1), r.2.2)) <$>
      p.serve (fun x (u : σ × τ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (g x u.1).serve h u.2) (s, t) := by
  induction p using Prog.induction_do generalizing s t with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, bind_map_left, map_bind, ih]
/-- A host that keeps its state is a host with no state. -/
theorem serve_still (g : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (s : σ) :
    p.serve (fun x s => (·, s) <$> g x) s = (·, s) <$> p.via g := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, via_bind, via_sample, bind_map_left, map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, via_bind, via_call, bind_map_left, map_bind, ih]
/-- A host may be read through a map of states that commutes with its answers. -/
theorem serve_abs (abs : σ → τ) {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (e : ∀ x s, (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s)) (p : Prog Q R α) (s : σ) :
    (fun r => (r.1, abs r.2)) <$> p.serve h s = p.serve h' (abs s) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, ← e, bind_map_left, map_bind, ih]

/-! ## Bounded loops -/
theorem firstSome_succ (p : Prog Q R (Option α)) (L : ℕ) :
    firstSome p (L + 1) = p >>= fun o => o.elim (firstSome p L) fun a => pure (some a) := rfl
/-! ## The verifier under a host -/
section
variable (g : (x : Q) → Prog Q' R' (R x)) (hash : Bytes → Prog Q R Out)
theorem via_digest' (k : PK) (m : Bytes) : (digest hash k m).via g = digest (fun x => (hash x).via g) k m := by
  simp only [digest, via_bind, via_pure]
theorem via_recompute' (k : PK) (m : Bytes) (sg : Sig) :
    (recompute hash k m sg).via g = recompute (fun x => (hash x).via g) k m sg := by
  simp only [recompute, via_bind, via_digest', via_pure]
theorem via_verify' (k : PK) (m : Bytes) (sg : Sig) :
    (verify hash k m sg).via g = verify (fun x => (hash x).via g) k m sg := by
  simp only [verify, via_bind, via_recompute', via_pure]
theorem via_accepts' (ω : ℕ) (k : PK) (m : Bytes) (sg : Sig) :
    (accepts hash ω k m sg).via g = accepts (fun x => (hash x).via g) ω k m sg := by
  simp only [accepts, via_bind, via_verify', via_pure]
end

end Common
