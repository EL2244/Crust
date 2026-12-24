import Refine.MoulinMajorityFull.Proof.CoordinatorInquiry
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
variable {α β γ : Type}

def Spends : ℕ → ℕ → Prog Query Query.Ans α → (α → ℕ → ℕ → Prop) → Prop
  | t, n, .ret a, P => P a t n
  | t, n, .draw p k, P => ∀ b ∈ p.support, Spends t n (k b) P
  | t, n, .ask q k, P => match q, k with
    | .fn _, k | .ora _, k => 1 ≤ n ∧ ∀ r, Spends t (n - 1) (k r) P
    | .trade _, k => ∀ t', t = t' + 1 → ∀ r, Spends t' n (k r) P
    | .leave _, k => ∀ r, Spends t n (k r) P
    | _, _ => True

theorem Spends.mono {p : Prog Query Query.Ans α} {t n t' n' : ℕ} {P P' : α → ℕ → ℕ → Prop} (h : Spends t n p P)
    (ht : t' ≤ t) (hn : n ≤ n') (u : ∀ a t n t' n', P a t n → t' ≤ t → n ≤ n' → P' a t' n') : Spends t' n' p P' := by
  induction p generalizing t n t' n' with
  | ret a => exact u _ _ _ _ _ h ht hn
  | draw p k ih => exact fun b hb => ih b (h b hb) ht hn
  | ask q k ih =>
    cases q with
    | fn f => exact ⟨h.1.trans hn, fun r => ih r (h.2 r) ht (Nat.sub_le_sub_right hn 1)⟩
    | ora z => exact ⟨h.1.trans hn, fun r => ih r (h.2 r) ht (Nat.sub_le_sub_right hn 1)⟩
    | trade m =>
      intro s e r
      obtain ⟨s₀, rfl⟩ : ∃ s₀, t = s₀ + 1 := ⟨t - 1, by omega⟩
      exact ih r (h s₀ rfl r) (by omega) hn
    | leave m => exact fun r => ih r (h r) ht hn
    | fresh pu => trivial
    | lacks a => trivial
    | create a x => trivial
    | filled e => trivial
    | dec ct => trivial
    | spent => trivial

theorem spends_bind {p : Prog Query Query.Ans α} {f : α → Prog Query Query.Ans β} {t n : ℕ} {P : β → ℕ → ℕ → Prop}
    (h : Spends t n p fun a t n => Spends t n (f a) P) : Spends t n (p >>= f) P := by
  induction p generalizing t n with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask q k ih =>
    cases q with
    | fn g => exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | ora z => exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | trade m => exact fun t' e r => ih r (h t' e r)
    | leave m => exact fun r => ih r (h r)
    | fresh pu => trivial
    | lacks a => trivial
    | create a x => trivial
    | filled e => trivial
    | dec ct => trivial
    | spent => trivial

theorem Spends.imp {p : Prog Query Query.Ans α} {t n : ℕ} {P P' : α → ℕ → ℕ → Prop} (h : Spends t n p P)
    (u : ∀ a t n, P a t n → P' a t n) : Spends t n p P' := by
  induction p generalizing t n with
  | ret a => exact u _ _ _ h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask q k ih =>
    cases q with
    | fn f => exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | ora z => exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | trade m => exact fun s e r => ih r (h s e r)
    | leave m => exact fun r => ih r (h r)
    | fresh pu => trivial
    | lacks a => trivial
    | create a x => trivial
    | filled e => trivial
    | dec ct => trivial
    | spent => trivial

theorem onLine_calls {p : Prog Query Query.Ans α} {t n : ℕ} {P : α → ℕ → ℕ → Prop} (h : Spends t n p P) (l : Line)
    (hl : l.past.length ≤ t) : Law.Calls (fun _ => true) (onLine p l) n := by
  induction p generalizing t n l with
  | ret a => trivial
  | draw p k ih => exact ih _ (h _ p.support_nonempty.some_mem) l hl
  | ask q k ih =>
    cases q with
    | fn f => simp only [onLine]; exact ⟨h.1, fun y => ih y (h.2 y) l hl⟩
    | ora z => simp only [onLine]; exact ⟨h.1, fun y => ih y (h.2 y) l hl⟩
    | trade m =>
      simp only [onLine]
      rcases ht : l.trade m with ⟨_ | r, l'⟩
      · trivial
      · dsimp only
        have key : l.past.length = l'.past.length + 1 := by
          unfold Line.trade at ht
          split_ifs at ht with hs
          · simp at ht
          · rcases hp : l.past with _ | ⟨a, rest⟩ <;> rw [hp] at ht
            · simp at ht
            · cases a <;> simp at ht
              obtain ⟨rfl, rfl⟩ := ht
              simp
        exact ih r (h (t - 1) (by omega) r) _ (by omega)
    | leave m => simp only [onLine]; exact ih () (h ()) _ (by unfold Line.leave; split_ifs <;> exact hl)
    | fresh pu => trivial
    | lacks a => trivial
    | create a x => trivial
    | filled e => trivial
    | dec ct => trivial
    | spent => trivial
theorem onLine_spends {p : Prog Query Query.Ans α} {t n : ℕ} {P : α → ℕ → ℕ → Prop} (h : Spends t n p P) (l : Line)
    (hl : l.past.length ≤ t) :
    Law.Spends (fun _ => true) (onLine p l) n fun r _ => ∀ a, r.1 = .ok a → ∃ t' n', P a t' n' := by
  induction p generalizing t n l with
  | ret a => intro b e; simp only [Exit.ok.injEq] at e; exact ⟨t, n, e ▸ h⟩
  | draw p k ih => exact ih _ (h _ p.support_nonempty.some_mem) l hl
  | ask q k ih =>
    cases q with
    | fn f => simp only [onLine]; exact ⟨h.1, fun y => ih y (h.2 y) l hl⟩
    | ora z => simp only [onLine]; exact ⟨h.1, fun y => ih y (h.2 y) l hl⟩
    | trade m =>
      simp only [onLine]
      rcases ht : l.trade m with ⟨_ | r, l'⟩
      · intro a e; exact nomatch e
      · dsimp only
        have key : l.past.length = l'.past.length + 1 := by
          unfold Line.trade at ht
          split_ifs at ht with hs
          · simp at ht
          · rcases hp : l.past with _ | ⟨a, rest⟩ <;> rw [hp] at ht
            · simp at ht
            · cases a <;> simp at ht
              obtain ⟨rfl, rfl⟩ := ht
              simp
        exact ih r (h (t - 1) (by omega) r) _ (by omega)
    | leave m => simp only [onLine]; exact ih () (h ()) _ (by unfold Line.leave; split_ifs <;> exact hl)
    | fresh pu => intro a e; exact nomatch e
    | lacks a => intro b e; exact nomatch e
    | create a x => intro b e; exact nomatch e
    | filled e => intro b e'; exact nomatch e'
    | dec ct => intro b e; exact nomatch e
    | spent => intro b e; exact nomatch e
end Refine.MoulinMajorityFull.Level
