import LowerBounds.Exact.Proof.Law
import Common.Tools.Law
/-! # Tools for hosts with a state

Invariants that hold on all leaves of a program, maps of states under such an invariant, and counts of calls by a
potential on the host's state. -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Common
open LowerBounds.Exact (law Plain)
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}

/-! ## Leaves -/
theorem leaves_pure {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem factor_leaves_bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun b => ih b (hp b)
theorem leaves_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_seq {P' : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Leaves P' (f a)) :
    Leaves P' (p >>= f) := factor_leaves_bind (leaves_true p) fun a _ => hf a
theorem factor_leaves_map {P' : β → Prop} {p : Prog Q R α} {f : α → β} (h : Leaves (fun a => P' (f a)) p) :
    Leaves P' (f <$> p) := factor_leaves_bind h fun _ ha => ha
theorem leaves_map_all {P' : β → Prop} (p : Prog Q R α) {f : α → β} (h : ∀ a, P' (f a)) : Leaves P' (f <$> p) :=
  leaves_seq p h
theorem factor_leaves_mono {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_ite {P : α → Prop} {c : Prop} {i : Decidable c} {p p' : Prog Q R α} (h : Leaves P p) (h' : Leaves P p') :
    Leaves P (@ite _ c i p p') := by split <;> assumption
/-- Two continuations that agree on all leaves give one program. -/
theorem bind_congr_leaves {P : α → Prop} {p : Prog Q R α} {f g : α → Prog Q R β} (hp : Leaves P p)
    (h : ∀ a, P a → f a = g a) : p >>= f = p >>= g := by
  induction p with
  | ret a => exact h a hp
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (hp b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (hp b))
/-- What holds on all leaves of a program with no calls holds on the support of its distribution. -/
theorem leaves_support {P : α → Prop} {p : Plain α} (hp : Leaves P p) : ∀ a ∈ (law p).support, P a := by
  intro a ha
  rw [LowerBounds.Exact.law_eq, PMF.mem_support_map_iff] at ha
  obtain ⟨r, hr, rfl⟩ := ha
  exact lawWith_leaves hp () r hr

section Serve
variable {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {Inv : σ → Prop}
/-- An invariant that each answer keeps holds at the end of a served run. -/
theorem serve_leaves (hh : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    Leaves (fun r => Inv r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw q k ih => exact fun b => ih b hs
  | ask x k ih => exact factor_leaves_bind (hh x s hs) fun r hr => ih r.1 hr
/-- An invariant with a budget of marked calls. -/
theorem serve_leaves_calls {Inv : ℕ → σ → Prop}
    (hh : ∀ x s m, (o x).toNat ≤ m → Inv m s → Leaves (fun r => Inv (m - (o x).toNat) r.2) (h x s))
    {p : Prog Q R α} {m : ℕ} (hp : p.Calls o m) {s : σ} (hs : Inv m s) :
    Leaves (fun r => ∃ m', Inv m' r.2) (p.serve h s) := by
  induction p generalizing s m with
  | ret a => exact ⟨m, hs⟩
  | draw q k ih => exact fun b => ih b (hp b) hs
  | ask x k ih => exact factor_leaves_bind (hh x s m hp.1 hs) fun r hr => ih r.1 (hp.2 r.1) hr
/-- A host may be read through a map of states that commutes with its answers on the states of an invariant. -/
theorem serve_abs_inv (abs : σ → τ) {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (e : ∀ x s, Inv s → (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s))
    (hh : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    (fun r => (r.1, abs r.2)) <$> p.serve h s = p.serve h' (abs s) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, ih _ hs]
  | hc x k ih =>
    simp only [serve_seq, serve_call, ← e x s hs, bind_map_left, map_bind]
    exact bind_congr_leaves (hh x s hs) fun r hr => ih r.1 hr
/-- Two hosts that agree on the states of an invariant with a budget of marked calls give one run. -/
theorem serve_congr_calls {Inv : ℕ → σ → Prop} {h' : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (e : ∀ x s m, (o x).toNat ≤ m → Inv m s → h x s = h' x s)
    (hh : ∀ x s m, (o x).toNat ≤ m → Inv m s → Leaves (fun r => Inv (m - (o x).toNat) r.2) (h x s))
    {p : Prog Q R α} {m : ℕ} (hp : p.Calls o m) {s : σ} (hs : Inv m s) : p.serve h s = p.serve h' s := by
  induction p generalizing s m with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (hp b) hs)
  | ask x k ih =>
    show h x s >>= _ = h' x s >>= _
    rw [← e x s m hp.1 hs]
    exact bind_congr_leaves (hh x s m hp.1 hs) fun r hr => ih r.1 (hp.2 r.1) hr
end Serve

/-! ## Counts by a potential -/
/-- On each path, the marked calls and the potential of the result sum to at most `n`. -/
def Pays (o : Q → Bool) (φ : α → ℕ) : Prog Q R α → ℕ → Prop
  | .ret a, n => φ a ≤ n
  | .draw _ k, n => ∀ b, Pays o φ (k b) n
  | .ask x k, n => (o x).toNat ≤ n ∧ ∀ r, Pays o φ (k r) (n - (o x).toNat)
namespace Pays
variable {φ : α → ℕ} {ψ : β → ℕ}
theorem pure {a : α} {n : ℕ} (h : φ a ≤ n) : Pays o φ (Pure.pure a : Prog Q R α) n := h
theorem mono {p : Prog Q R α} {a b : ℕ} (h : Pays o φ p a) (hab : a ≤ b) : Pays o φ p b := by
  induction p generalizing a b with
  | ret x => exact le_trans h hab
  | draw q k ih => exact fun x => ih x (h x) hab
  | ask x k ih => exact ⟨h.1.trans hab, fun r => ih r (h.2 r) (Nat.sub_le_sub_right hab _)⟩
theorem ite {c : Prop} {i : Decidable c} {p p' : Prog Q R α} {n : ℕ} (h : Pays o φ p n) (h' : Pays o φ p' n) :
    Pays o φ (@_root_.ite _ c i p p') n := by split <;> assumption
/-- A program with at most `a` marked calls, and then one that pays `b`. -/
theorem after {p : Prog Q R α} {f : α → Prog Q R β} {a b n : ℕ} (hp : p.Calls o a) (hf : ∀ x, Pays o ψ (f x) b)
    (l : a + b ≤ n) : Pays o ψ (p >>= f) n := by
  induction p generalizing a n with
  | ret x => exact (hf x).mono (by omega)
  | draw q k ih => exact fun x => ih x (hp x) l
  | ask x k ih => exact ⟨by have := hp.1; omega, fun r => ih r (hp.2 r) (by have := hp.1; omega)⟩
theorem map {p : Prog Q R α} {f : α → β} {a b n : ℕ} (hp : p.Calls o a) (hf : ∀ x, ψ (f x) ≤ b) (l : a + b ≤ n) :
    Pays o ψ (f <$> p) n := after (f := fun x => Pure.pure (f x)) hp hf l
/-- A program that pays for the calls of what follows it. -/
theorem calls_bind {p : Prog Q R α} {f : α → Prog Q R β} {n c : ℕ} (hp : Pays o φ p n)
    (hf : ∀ x, (f x).Calls o (φ x + c)) : (p >>= f).Calls o (n + c) := by
  induction p generalizing n with
  | ret x => exact (hf x).mono (Nat.add_le_add_right hp _)
  | draw q k ih => exact fun x => ih x (hp x)
  | ask x k ih => exact ⟨by have := hp.1; omega, fun r => (ih r (hp.2 r)).mono (by have := hp.1; omega)⟩
end Pays
/-- The host pays its marked calls from a potential on its state, which each call of the program raises by `k` if `o`
marks it, and by `k'` if `o₂` marks it. -/
theorem serve_pays_two {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {φ : σ → ℕ} {o₂ : Q → Bool} {k k' : ℕ}
    (hh : ∀ x s, Pays o' (fun r => φ r.2) (h x s) (φ s + k * (o x).toNat + k' * (o₂ x).toNat))
    {p : Prog Q R α} {m m' : ℕ} (hp : p.Calls o m) (hp' : p.Calls o₂ m') (s : σ) :
    (p.serve h s).Calls o' (φ s + k * m + k' * m') := by
  induction p generalizing m m' s with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (hp b) (hp' b) s
  | ask x f ih =>
    have := (hh x s).calls_bind (c := k * (m - (o x).toNat) + k' * (m' - (o₂ x).toNat))
      (f := fun r => (f r.1).serve h r.2) fun r => (ih r.1 (hp.2 r.1) (hp'.2 r.1) r.2).mono (by omega)
    refine this.mono (le_of_eq ?_)
    have e1 : k * (o x).toNat + k * (m - (o x).toNat) = k * m := by rw [← Nat.mul_add, Nat.add_sub_cancel' hp.1]
    have e2 : k' * (o₂ x).toNat + k' * (m' - (o₂ x).toNat) = k' * m' := by rw [← Nat.mul_add, Nat.add_sub_cancel' hp'.1]
    omega
/-- The same with one class of calls. -/
theorem serve_pays {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {φ : σ → ℕ} {k : ℕ}
    (hh : ∀ x s, Pays o' (fun r => φ r.2) (h x s) (φ s + k * (o x).toNat))
    {p : Prog Q R α} {m : ℕ} (hp : p.Calls o m) (s : σ) : (p.serve h s).Calls o' (φ s + k * m) := by
  simpa using serve_pays_two (o₂ := fun _ => false) (k' := 0) (by simpa using hh) hp (Prog.Calls.none p 0) s
end ExactSeeds.Proof
