import Gyre.Engine.Proof.Hook
import Common.Tools.Law
/-! # A host for the hook's calls moves inside the game -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset
variable {p : Setup} {Q Q' Z σ σ' τ α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- The host `k` for the first family of calls, with the second family passed on. -/
def liftHost (k : (x : Q) → τ → Prog Q' R' (R x × τ)) : (x : Q ⊕ Z) → τ → Prog (Q' ⊕ Z) (Two R' V) (Two R V x × τ)
  | .inl x, t => (k x t).via fun a => call (R := Two R' V) (.inl a)
  | .inr a, t => (·, t) <$> call (R := Two R' V) (.inr a)
theorem up_keeps (ν : (z : Z) → PMF (V z)) (c : Prog Q R α) (T) :
    (c.via fun a => call (R := Two R V) (.inl a)).serve (keeps ν) T = (·, T) <$> c := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem up_lift (k : (x : Q) → τ → Prog Q' R' (R x × τ)) (c : Prog Q R α) (t : τ) :
    (c.via fun a => call (R := Two R V) (.inl a)).serve (liftHost k) t =
      (c.serve k t).via fun a => call (R := Two R' V) (.inl a) := by
  rw [serve_via, via_serve]
  congr 1; funext x t; rw [serve_call]; rfl
theorem keeps_serve (ν : (z : Z) → PMF (V z)) (k : (x : Q) → τ → Prog Q' R' (R x × τ)) (c : Prog (Q ⊕ Z) (Two R V) α) (T t) :
    (c.serve (keeps ν) T).serve k t = (fun y => ((y.1.1, y.2), y.1.2)) <$> (c.serve (liftHost k) t).serve (keeps ν) T := by
  induction c using Prog.induction_do generalizing T t with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, ih]
  | hc x f ih =>
    rcases x with x | a
    · simp only [serve_seq, serve_call, keeps, liftHost, up_keeps, bind_map_left, map_bind, ih]
    · simp only [serve_seq, serve_call, keeps, liftHost, bind_map_left, map_bind]
      cases T a <;> simp only [serve_pure, serve_map, serve_sample, pure_bind, bind_map_left, ih]
theorem aside_serve (ν : (z : Z) → PMF (V z)) (k : (x : Q) → τ → Prog Q' R' (R x × τ)) (c : Prog (Q ⊕ Z) (Two R V) α) (t) :
    (aside ν c).serve k t = aside ν (c.serve (liftHost k) t) := by
  simp only [aside, serve_map, keeps_serve, Functor.map_map]
theorem aside_map (ν : (z : Z) → PMF (V z)) (f : α → β) (c : Prog (Q ⊕ Z) (Two R V) α) :
    aside ν (f <$> c) = f <$> aside ν c := by simp only [aside, serve_map, Functor.map_map]

variable {hook : Hook p Q R σ} {hook' : Hook p Q' R' σ'} (k : (x : Q) → τ → Prog Q' R' (R x × τ)) (mk : σ → τ → σ')
theorem Same.serve {z : σ} {t : τ} (hh : ∀ s sid j V note v,
      (fun y => (y.1.1, mk y.1.2 y.2)) <$> (hook s sid j V note v z).serve k t = hook' s sid j V note v (mk z t))
    {a a'} (h : Same hook hook' z (mk z t) a a') :
    (fun y => (y.1.1, y.1.2.1, mk y.1.2.2 y.2)) <$> a.serve (liftHost k) t = a' := by
  induction h with
  | ret v s => rfl
  | ask x _ ih => exact congrArg (Prog.ask (R := Two R' Ask.Reply) (Sum.inr x)) (funext ih)
  | give s sid j V note v post => rw [serve_map, up_lift, ← hh]; simp only [via_map, Functor.map_map]
variable (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p)
/-- The game under a hook whose calls `k` serves is the game under the joined hook. -/
theorem game_serve (hh : ∀ s sid j V note v z t,
      (fun y => (y.1.1, mk y.1.2 y.2)) <$> (hook s sid j V note v z).serve k t = hook' s sid j V note v (mk z t))
    (𝒜 : Prog (Move p) (fun _ => List Fq) α) (s z t) :
    (fun y => (y.1.1, y.1.2.1, mk y.1.2.2 y.2)) <$> (aside Ask.law (𝒜.serve (answer Γ H E hook ω) (s, z))).serve k t =
      aside Ask.law (𝒜.serve (answer Γ H E hook' ω) (s, mk z t)) := by
  rw [aside_serve, ← aside_map, serve_serve_pair, Functor.map_map]
  refine congrArg _ (serve_abs (fun u : (State p × σ) × τ => (u.1.1, mk u.1.2 u.2)) (fun x u => ?_) 𝒜 ((s, z), t))
  rw [Functor.map_map]
  exact (answer_same Γ H E ω x u.1.1).serve k mk fun _ _ _ _ _ _ => hh ..

/-! ## Counting the hook's calls -/
/-- On every path the program makes at most `m` marked calls, and its result meets `P` with the count that is left. -/
def Within (o : Q → Bool) : Prog Q R α → ℕ → (α → ℕ → Prop) → Prop
  | .ret a, m, P => P a m
  | .draw _ k, m, P => ∀ b, Within o (k b) m P
  | .ask x k, m, P => (o x).toNat ≤ m ∧ ∀ r, Within o (k r) (m - (o x).toNat) P
theorem Within.bind {o : Q → Bool} {c : Prog Q R α} {m P P'} {f : α → Prog Q R β} (h : Within o c m P)
    (hf : ∀ a n, P a n → Within o (f a) n P') : Within o (c >>= f) m P' := by
  induction c generalizing m with
  | ret a => exact hf a m h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Within.calls {o : Q → Bool} {c : Prog Q R α} {m P} (h : Within o c m P) : c.Calls o m := by
  induction c generalizing m with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Within.up {c : Prog Q R α} {m P} (h : Within (fun _ => true) c m P) :
    Within Sum.isLeft (c.via fun a => call (R := Two R V) (.inl a)) m P := by
  induction c generalizing m with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Within.serve {X Y : Type} {o : Q → Bool} {h : X → σ → Prog Q R (Y × σ)} {I : σ → ℕ → Prop}
    (hh : ∀ x s m, I s m → Within o (h x s) m fun y n => I y.2 n) (c : Prog X (fun _ => Y) α) {s m} (hs : I s m) :
    Within o (c.serve h s) m fun y n => I y.2 n := by
  induction c generalizing s m with
  | ret a => exact hs
  | draw l k ih => exact fun b => ih b hs
  | ask x k ih => exact (hh x s m hs).bind fun y n hy => ih y.1 hy
theorem Same.within {I : σ → ℕ → Prop} {z m} (hz : I z m)
    (hh : ∀ s sid j V note v, Within (fun _ => true) (hook s sid j V note v z) m fun y n => I y.2 n) {a a'}
    (h : Same hook hook z z a a') : Within Sum.isLeft a m fun y n => I y.2.2 n := by
  induction h with
  | ret v s => exact hz
  | ask x _ ih => exact ⟨Nat.zero_le _, ih⟩
  | give s sid j V note v post => exact (hh s sid j V note v).up.bind fun _ _ h => h
theorem game_calls {I : σ → ℕ → Prop}
    (hh : ∀ s sid j V note v z m, I z m → Within (fun _ => true) (hook s sid j V note v z) m fun y n => I y.2 n)
    (𝒜 : Prog (Move p) (fun _ => List Fq) α) (s) {z m} (hz : I z m) :
    (aside Ask.law (𝒜.serve (answer Γ H E hook ω) (s, z))).Calls (fun _ => true) m := by
  have h := (Within.serve (o := Sum.isLeft) (h := answer Γ H E hook ω) (I := fun u n => I u.2 n)
    (fun x u m hu => (answer_same Γ H E ω x u.1).within hu fun _ _ _ _ _ _ => hh _ _ _ _ _ _ _ _ hu) 𝒜 (s := (s, z)) hz).calls
  refine Prog.Calls.map ?_
  rw [← one_mul m]
  refine Prog.Calls.serve (o' := fun _ => true) (k := 1) (fun x T => ?_) h _
  rcases x with x | a
  · exact (Prog.Calls.call _).map
  · simp only [keeps]
    cases T a
    · exact (Prog.Calls.sample _ _).map
    · trivial
end Gyre.Engine
