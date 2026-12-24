import Model.Sign.Block
import Model.Sign.Exp
set_option linter.unusedSectionVars false
namespace Sig.Nonce
open Lean.Grind Real Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

noncomputable def sgnR (F : Int → ℝ) : ℝ := (F 1 + F (-1)) / 2
noncomputable def bitR (F : Int → ℝ) : ℝ := (F 0 + F 1) / 2

noncomputable def enR (F : Int → ℝ) : ℝ :=
  expPow bitR 7 (fun bs => expPow sgnR 14 (fun sg => F (en (sg.getD · 0) (nbOf (bs.getD · 0)))))

noncomputable def blockR (F : (Nat → Int) → ℝ) : ℝ :=
  expPow enR 11264 (fun e => expPow sgnR 11264 (fun o => F (xBlock (o.getD · 0) (e.getD · 0))))

structure Mean {α : Type} (E : (α → ℝ) → ℝ) : Prop extends LinExp E where
  mono : ∀ F G, (∀ x, F x ≤ G x) → E F ≤ E G
  const : ∀ c, E (fun _ => c) = c
  lim : ∀ (F : Nat → α → ℝ) (G : α → ℝ), (∀ x, IsLim (fun n => F n x) (G x)) → IsLim (fun n => E (F n)) (E G)

theorem mean_two (a b : Int) : Mean (fun F : Int → ℝ => (F a + F b) / 2) where
  add _ _ := by grind
  smul _ _ := by grind
  mono F G h := by have := h a; have := h b; grind
  const _ := by grind
  lim F G h := fun ε hε => by
    obtain ⟨N1, h1⟩ := h a ε hε
    obtain ⟨N2, h2⟩ := h b ε hε
    refine ⟨N1 + N2, fun n hn => ?_⟩
    have := h1 n (by omega); have := h2 n (by omega)
    grind

theorem mean_sgn : Mean sgnR := mean_two 1 (-1)
theorem mean_bit : Mean bitR := mean_two 0 1

theorem Mean.pow {α : Type} {E : (α → ℝ) → ℝ} (h : Mean E) (n : Nat) : Mean (expPow E n) where
  toLinExp := h.toLinExp.pow n
  mono := by
    induction n with
    | zero => exact fun F G hh => hh []
    | succ n ih => exact fun F G hh => h.mono _ _ (fun x => ih _ _ (fun l => hh _))
  const c := by
    induction n with
    | zero => rfl
    | succ n ih => show E (fun _ => expPow E n (fun _ => c)) = c; rw [ih, h.const]
  lim := by
    induction n with
    | zero => exact fun F G hh => hh []
    | succ n ih =>
      exact fun F G hh => h.lim (fun m x => expPow E n (fun l => F m (x :: l))) _
        (fun x => ih (fun m l => F m (x :: l)) _ (fun l => hh _))

theorem Mean.bind {α β γ : Type} {E : (α → ℝ) → ℝ} {E' : (β → ℝ) → ℝ} (h : Mean E) (h' : Mean E') (g : α → β → γ) :
    Mean (fun F : γ → ℝ => E (fun a => E' (fun b => F (g a b)))) where
  add F G := by
    show E _ = E _ + E _
    rw [← h.add]; congr 1; funext a; exact h'.add _ _
  smul c F := by
    show E _ = c * E _
    rw [← h.smul]; congr 1; funext a; exact h'.smul _ _
  mono F G hh := h.mono _ _ (fun a => h'.mono _ _ (fun b => hh _))
  const c := by simp only [h'.const, h.const]
  lim F G hh := h.lim (fun n a => E' (fun b => F n (g a b))) _ (fun a => h'.lim (fun n b => F n (g a b)) _ (fun b => hh _))

theorem mean_en : Mean enR := (mean_bit.pow 7).bind (mean_sgn.pow 14) _
theorem mean_block : Mean blockR := (mean_en.pow 11264).bind (mean_sgn.pow 11264) _

theorem Mean.sumTo {α : Type} {E : (α → ℝ) → ℝ} (h : Mean E) (n : Nat) (F : Nat → α → ℝ) :
    E (fun x => sumTo n (fun i => F i x)) = sumTo n (fun i => E (F i)) := by
  induction n with
  | zero => simp only [sumTo_zero]; exact h.const 0
  | succ n ih => simp only [sumTo_succ]; rw [h.add, ih]

theorem Mean.sub {α : Type} {E : (α → ℝ) → ℝ} (h : Mean E) (F G : α → ℝ) : E (fun x => F x - G x) = E F - E G := by
  have := h.add F (fun x => -1 * G x)
  rw [h.smul] at this
  rw [show (fun x => F x - G x) = (fun x => F x + -1 * G x) by funext x; grind, this]; grind

theorem expPow_mono_supp {α : Type} {E : (α → ℝ) → ℝ} (ok : α → Prop)
    (hE : ∀ F G, (∀ x, ok x → F x ≤ G x) → E F ≤ E G) {n : Nat} {F G : List α → ℝ}
    (h : ∀ l, l.length = n → (∀ x ∈ l, ok x) → F l ≤ G l) : expPow E n F ≤ expPow E n G := by
  induction n generalizing F G with
  | zero => exact h [] rfl (by simp)
  | succ n ih =>
    exact hE _ _ (fun x hx => ih (fun l hl hs => h _ (by simp [hl]) (List.forall_mem_cons.2 ⟨hx, hs⟩)))

theorem sgnR_mono (F G : Int → ℝ) (h : ∀ x, IsSign x → F x ≤ G x) : sgnR F ≤ sgnR G := by
  have := h 1 (Or.inl rfl); have := h (-1) (Or.inr rfl); unfold sgnR; grind
theorem bitR_mono (F G : Int → ℝ) (h : ∀ x, IsBit x → F x ≤ G x) : bitR F ≤ bitR G := by
  have := h 0 (Or.inl rfl); have := h 1 (Or.inr rfl); unfold bitR; grind

theorem signs_comm {α : Type} {E : (α → ℝ) → ℝ} (h : LinExp E) (n : Nat) (F : α → List Int → ℝ) :
    E (fun a => expPow sgnR n (F a)) = expPow sgnR n (fun o => E (fun a => F a o)) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    show E (fun a => (expPow sgnR n (fun l => F a (1 :: l)) + expPow sgnR n (fun l => F a (-1 :: l))) / 2)
      = (expPow sgnR n (fun l => E (fun a => F a (1 :: l))) + expPow sgnR n (fun l => E (fun a => F a (-1 :: l)))) / 2
    rw [← ih (fun a l => F a (1 :: l)), ← ih (fun a l => F a (-1 :: l)), ← h.add]
    have := h.smul (1 / 2) (fun a => expPow sgnR n (fun l => F a (1 :: l)) + expPow sgnR n (fun l => F a (-1 :: l)))
    refine Eq.trans ?_ (this.trans ?_)
    · congr 1; funext a; grind
    · grind

noncomputable def mgf (τ : ℝ) : ℝ := enR (fun x => exp (τ * (x : ℝ)))

noncomputable def uOf (τ : ℝ) : ℝ := 167767695 * (τ * τ) / 8

end Sig.Nonce
