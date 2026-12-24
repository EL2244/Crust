import SeedEngine.Specified.Proof.JoinUse
import SeedEngine.Specified.Proof.CipherBase
/-! # Programs that ask for one label and end -/
noncomputable section
namespace SeedEngine.Specified.Witness.Cipher
open Finset Function Classical Common
open scoped ENNReal

section General
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- On each path the program makes one marked call and then ends. The result, as a test of the answer, is one that `good` allows. -/
def Tests (lab : Q → Bool) (good : (c : Q) → (R c → Prop) → Prop) (out : α → Prop) : Prog Q R α → Prop
  | .ret _ => False
  | .draw _ k => ∀ b, Tests lab good out (k b)
  | .ask c k => if lab c then ∃ f : R c → α, k = (fun v => .ret (f v)) ∧ good c fun v => out (f v) else ∀ r, Tests lab good out (k r)

variable {lab : Q → Bool} {good : (c : Q) → (R c → Prop) → Prop} {lab' : Q' → Bool} {good' : (c : Q') → (R' c → Prop) → Prop}

theorem leaves_true (p : Prog Q R α) : Common.Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask c k ih => exact ih

theorem Tests.last {out : α → Prop} {c : Q} (h : lab c) (f : R c → α) (g : good c fun v => out (f v)) :
    Tests lab good out (.ask c fun v => .ret (f v)) := (if_pos h).mpr ⟨f, rfl, g⟩

theorem Tests.bind {out : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {Z : α → Prop} (hp : p.Calls lab 0) (hZ : Common.Leaves Z p)
    (hf : ∀ a, Z a → Tests lab good out (f a)) : Tests lab good out (p >>= f) := by
  induction p with
  | ret a => exact hf a hZ
  | draw l k ih => exact fun b => ih b (hp b) (hZ b)
  | ask c k ih =>
    have e : lab c = false := by simpa using hp.1
    exact (if_neg (by simp [e])).mpr fun r => ih r (by simpa using hp.2 r) (hZ r)

theorem Tests.map {out : β → Prop} (g : α → β) {p : Prog Q R α} (h : Tests lab good (fun a => out (g a)) p) :
    Tests lab good out (g <$> p) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih =>
    by_cases e : lab c
    · obtain ⟨f, rfl, a⟩ := (if_pos e).mp h
      exact .last e _ a
    · exact (if_neg e).mpr fun r => ih r ((if_neg e).mp h r)

theorem Tests.serve {out : α → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (h₁ : ∀ c s, ¬ lab c → (h c s).Calls lab' 0)
    (h₂ : ∀ c s φ, lab c → good c φ → ∃ c', lab' c' ∧ ∃ g : R' c' → R c × σ, h c s = .ask c' (fun v => .ret (g v)) ∧ good' c' fun v => φ (g v).1)
    {p : Prog Q R α} (hp : Tests lab good out p) (s : σ) : Tests lab' good' (fun r => out r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask c k ih =>
    by_cases e : lab c
    · obtain ⟨f, rfl, a⟩ := (if_pos e).mp hp
      obtain ⟨c', e', g, x, y⟩ := h₂ c s _ e a
      show Tests _ _ _ (h c s >>= _)
      rw [x]
      exact .last e' (fun v => (f (g v).1, (g v).2)) y
    · exact Tests.bind (h₁ c s e) (leaves_true _) fun r _ => ih r.1 ((if_neg e).mp hp r.1) r.2
end General

section Value
variable {O L B σ τ : Type} {RO : O → Type} {Y : L → Type} {Z : B → Type} {good : (c : O ⊕ L) → (Two RO Y c → Prop) → Prop}

/-- The chance of a true result is the chance of the last test, if this is one number. -/
theorem Tests.value {D : Prog (O ⊕ L) (Two RO Y) Prop} (hD : Tests Sum.isRight good id D)
    (a : (c : O ⊕ L) → Prog (O ⊕ B) (Two RO Z) (Two RO Y c)) (ha : ∀ y, a (.inl y) = call (R := Two RO Z) (.inl y))
    (H : (c : O ⊕ B) → σ → Prog O RO (Two RO Z c × σ)) (s : σ) (hH : ∀ y, H (.inl y) s = (·, s) <$> call y)
    (g : (x : O) → τ → PMF (RO x × τ)) {c : ℝ≥0∞}
    (last : ∀ l φ, good (.inr l) φ → ∀ t, mean (lawWith g ((φ <$> a (.inr l)).serve H s) t) (fun r => ind r.1.1) = c) (t : τ) :
    mean (lawWith g ((D.via a).serve H s) t) (fun r => ind r.1.1) = c := by
  induction D generalizing t with
  | ret x => exact hD.elim
  | draw l k ih => exact (mean_bind ..).trans ((mean_congr _ fun b _ => ih b (hD b) t).trans (mean_const ..))
  | ask x k ih =>
    rcases x with y | l
    · rw [Prog.ask_eq]
      simp only [via_bind, via_call, ha, serve_seq, serve_call, hH, bind_map_left, mean_lawWith_call_seq]
      exact (mean_congr _ fun r _ => ih r.1 (hD r.1) r.2).trans (mean_const ..)
    · obtain ⟨f, rfl, k'⟩ := hD
      exact last l _ k' t

theorem Tests.pr {D : Prog (O ⊕ L) (Two RO Y) Prop} (hD : Tests Sum.isRight good id D)
    (a : (c : O ⊕ L) → Prog (O ⊕ B) (Two RO Z) (Two RO Y c)) (ha : ∀ y, a (.inl y) = call (R := Two RO Z) (.inl y))
    (H : (c : O ⊕ B) → σ → Prog O RO (Two RO Z c × σ)) (s : σ) (hH : ∀ y, H (.inl y) s = (·, s) <$> call y) (E : Env O RO) {c : ℝ≥0∞}
    (last : ∀ l φ, good (.inr l) φ → ∀ t, mean (lawWith E.answer ((φ <$> a (.inr l)).serve H s) t) (fun r => ind r.1.1) = c) :
    E.law (Prod.fst <$> (D.via a).serve H s) True = c := by
  simp only [Env.law_true, mean_lawWith_map]
  exact (mean_congr _ fun t _ => hD.value a ha H s hH _ last t).trans (mean_const ..)
end Value

end SeedEngine.Specified.Witness.Cipher
