import Quantum.Extract.Statement.Rounds
import Quantum.Extract.Proof.InductionBase
/-! # Early extraction from Gentle and Binding -/
noncomputable section
namespace Quantum.Extract.Induct
open Classical Common Textbook
variable {C T Y α β : Type} {S : Regs} {named : α → List C}

theorem blind_opens (xs : List C) {k : List (C × Y) → Player S C T Y Alone β} (h : ∀ l, Blind (k l)) : Blind (opens xs k) := by
  induction xs generalizing k with
  | nil => exact h _
  | cons x xs ih => exact fun y => ih fun l => h _
theorem blind_early (A : Rounds S C T Y α) (ts) : Blind (early named A ts) := by
  induction A generalizing ts with
  | ret a => exact blind_opens _ fun _ => trivial
  | draw p k ih => exact fun b => ih b _
  | ask x k ih =>
    cases x with
    | inl c => exact fun y => ih y _
    | inr t => exact ⟨fun _ => rfl, ih _ _⟩
  | act m op k ih => exact fun i => ih i _
  | layer l f k ih => exact ih _
theorem caps_opens {c : Call C T Empty → Bool} {ok q d} (xs : List C) {n} (hn : (∀ x, c (.hash x) = false) ∨ xs.length ≤ n)
    {k : List (C × Y) → Player S C T Y Alone β} (h : ∀ l n, (k l).Caps c ok q d n) : (opens xs k).Caps c ok q d n := by
  induction xs generalizing k n with
  | nil => exact h _ _
  | cons x xs ih =>
    have one := (c (.hash x)).toNat_le
    refine ⟨hn.elim (fun e => by simp [e]) fun e => ?_, fun y => ih (hn.imp_right fun e => ?_) fun l n => h _ _⟩ <;>
      simp only [List.length_cons] at e <;> omega
theorem slot_via {f : Prog (C ⊕ T) (Two (fun _ => Y) fun _ => Unit) β} (h : Law.Plain Sum.isLeft f 1) :
    Slot (fun _ => true) 0 (routine f) := by
  cases f with
  | ret b => exact .inr ⟨.ret b, trivial, rfl⟩
  | draw p k => exact h.elim
  | ask x k =>
    cases x with
    | inr t => exact absurd h.1 (by simp)
    | inl c =>
      have e (y : Y) : ∃ b, k y = .ret b := by
        have := h.2.2 y
        cases hk : k y with
        | ret b => exact ⟨b, rfl⟩
        | draw p k => rw [hk] at this; exact this.elim
        | ask x k => rw [hk] at this; exact absurd this.2.1 (by simp)
      choose e he using e
      obtain rfl : k = fun y => .ret (e y) := funext he
      exact .inl ⟨c, e, rfl⟩
theorem caps_early {c : C ⊕ T → Bool} {c' : Call C T Empty → Bool} (e1 : ∀ x, c' (.hash x) = c (.inl x))
    (e2 : ∀ t, c' (.extract t) = c (.inr t)) {m} (hm : (∀ x, c' (.hash x) = false) ∨ ∀ a, (named a).length ≤ m)
    {A : Rounds S C T Y α} {q d n} (h : A.Caps c (Law.Plain Sum.isLeft · 1) q d n) (ts) :
    (early named A ts).Caps c' (Slot (fun _ => true) 0) q d (n + m) := by
  induction A generalizing q d n ts with
  | ret a => exact caps_opens _ (hm.imp_right fun u => (u a).trans (Nat.le_add_left _ _)) fun _ _ => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) _
  | ask x k ih =>
    have one := h.1
    cases x with
    | inl x => exact ⟨by rw [e1]; omega, fun y => by rw [e1, Nat.sub_add_comm one]; exact ih y (h.2 y) _⟩
    | inr t => exact ⟨by rw [e2]; omega, fun _ => by rw [e2, Nat.sub_add_comm one]; exact ih _ (h.2 _) _⟩
  | act m op k ih => exact ⟨h.1, fun i => ih i (h.2 i) _⟩
  | layer l f k ih => exact ⟨fun x => slot_via (h.1 x), h.2.1, h.2.2.1, ih h.2.2.2 _⟩
theorem prob_eq (E : α → Prop) (p : Prog Empty Alone α) :
    prob E p = chance (fun _ (_ : Unit) => .pure ((), ())) () (fun r => E r.1) p := by
  rw [prob, chance, fixed_eq_lawWith, pr_eq, pr_eq, avg_map]; rfl
theorem early_of (gentle : Gentle) (binding : Binding) : Early := by
  intro C T Y α S _ _ _ _ mark A ψ named q d h l γ γ' one c1 c2 len rare apart n G
  have fits : Fits (fun _ => true) 0 q d (h + l) l G :=
    ⟨caps_early (fun _ => rfl) (fun _ => rfl) (.inr len) c1 [], caps_early (m := 0) (fun _ => rfl) (fun _ => rfl) (.inl fun _ => rfl) c2 []⟩
  have e : n = q + (h + l : ℕ) := by simp only [n]; push_cast; ring
  simp only [prob_eq, e]
  exact ⟨fun E => by simpa using (gentle C T Empty Y _ Unit Alone S mark G ψ _ 0 q d (h + l) l γ _ () (fun r => E r.1) one fits rare
      (fun x => x.elim) (blind_early A [])).1,
    binding C T Empty Y _ Unit Alone S mark G ψ _ 0 q d (h + l) l γ γ' _ () one fits rare apart fun x => x.elim⟩
end Quantum.Extract.Induct
