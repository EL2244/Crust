import Rime.Counted.Proof.Answers.Prog
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Answers
open Classical Cost.Val Function

def X.erase : X → X
  | var l => var l | st i => st i | lit _ k => lit 0 k
  | low e _ hi => low e.erase 0 hi | shr e _ lo => shr e.erase 0 lo | shl e _ hi => shl e.erase 0 hi
  | add a b => add a.erase b.erase | sub a b => sub a.erase b.erase | mod a b => mod a.erase b.erase | shv a b => shv a.erase b.erase
  | eq a b => eq a.erase b.erase | is e _ k z => is e.erase 0 k z | ite c a b => ite c.erase a.erase b.erase | look t k e => look t k e.erase
def Line.erase : Line → Line | set e => set e.erase | dig _ f e => dig true f.erase e.erase
variable {K : Wd} {Γ : ℕ → ℕ × ℕ} {D : ℕ}
theorem X.erased (e : X) : e.erase.w K Γ = e.w K Γ ∧ e.erase.s K Γ = e.s K Γ ∧ e.erase.slim K Γ = e.slim K Γ ∧ e.erase.u K Γ D = e.u K Γ D ∧
    e.erase.r K Γ = e.r K Γ ∧ e.erase.steps K Γ D = e.steps K Γ D := by
  induction e <;> simp_all only [erase, w, s, slim, u, r, steps, and_self]
theorem Line.erased (e : Line) : e.erase.w K Γ = e.w K Γ ∧ e.erase.slim K Γ = e.slim K Γ ∧ e.erase.u K Γ D = e.u K Γ D ∧
    e.erase.r K Γ = e.r K Γ ∧ e.erase.steps K Γ D = e.steps K Γ D ∧ e.erase.dead K Γ = e.dead K Γ := by
  cases e with
  | set e => have := e.erased (K := K) (Γ := Γ) (D := D); simp_all only [erase, w, slim, u, r, steps, dead, and_self]
  | dig _ f e =>
    have := e.erased (K := K) (Γ := Γ) (D := D); have := e.erased (K := K) (Γ := Γ) (D := 16); have := f.erased (K := K) (Γ := Γ) (D := D)
    simp_all only [erase, w, slim, u, r, steps, dead, and_self]
theorem prog_erased : ∀ (l : List Line) D, fits K Γ D (l.map Line.erase) = fits K Γ D l ∧ progU K Γ D (l.map Line.erase) = progU K Γ D l ∧
    progR K Γ (l.map Line.erase) = progR K Γ l ∧ progSteps K Γ D (l.map Line.erase) = progSteps K Γ D l ∧
    (l.map Line.erase).all (·.dead K Γ) = l.all (·.dead K Γ)
  | [], _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | s :: l, D => by
    have := prog_erased l (D + 1); have := s.erased (K := K) (Γ := Γ) (D := D)
    simp_all only [List.map_cons, fits, progU, progR, progSteps, List.sum_cons, List.all_cons, and_self]
def now {α : Type} : ℕ → (ℕ → α) → α | 0, k => k 0 | n + 1, k => k (n + 1)
def widths (K : Wd) : List (ℕ × ℕ) → List Line → List (ℕ × ℕ)
  | T, [] => T | T, s :: l => let v := s.w K (T.getD · 0); now v.1 fun a => now v.2 fun b => widths K (T ++ [(a, b)]) l
def gam (K : Wd) (l : List Line) : ℕ → ℕ × ℕ := ((widths K [] (l.map Line.erase)).getD · 0)

variable (hv av : ℕ → ℕ) (tv : ℕ → ℕ → ℕ)
def Line.val (σ : ℕ → ℕ) : Line → ℕ
  | set e => e.val σ av tv | dig use f e => if use ∧ f.val σ av tv ≠ 0 then hv (e.val σ av tv % 2 ^ 1488) else 0
def sig : ℕ → List Line → (ℕ → ℕ) → ℕ → ℕ | _, [], σ => σ | D, s :: l, σ => sig (D + 1) l (update σ D (s.val hv av tv σ))
variable {hv av tv} {kw σ σ' : ℕ → ℕ}
theorem X.val_congr (h : ∀ l < D, σ l = σ' l) : ∀ e : X, e.Ok kw D → e.val σ av tv = e.val σ' av tv := fun e => by
  induction e <;> intro o <;> simp only [val, Ok] at * <;> simp_all
theorem Line.val_congr (h : ∀ l < D, σ l = σ' l) : ∀ s : Line, s.Ok kw D → s.val hv av tv σ = s.val hv av tv σ'
  | set e, o => e.val_congr h o | dig _ f e, o => by simp only [val, e.val_congr h o.2.1, f.val_congr h o.1]
theorem sig_below : ∀ (l : List Line) D σ, ∀ i < D, sig hv av tv D l σ i = σ i
  | [], _, _, _, _ => rfl | s :: l, D, σ, i, h => (sig_below l _ _ i (by omega)).trans (update_of_ne (by omega) ..)
theorem sig_at : ∀ (l : List Line) D σ, ProgOk kw D l → ∀ i (h : i < l.length), sig hv av tv D l σ (D + i) = l[i].val hv av tv (sig hv av tv D l σ)
  | s :: l, D, σ, o, 0, _ => (sig_below l _ _ D (by omega)).trans ((update_self ..).trans
      (s.val_congr (fun j hj => ((sig_below l _ _ j (by omega)).trans (update_of_ne (by omega) ..)).symm) o.1))
  | s :: l, D, σ, o, i + 1, h => by
    have := sig_at l (D + 1) (update σ D (s.val hv av tv σ)) o.2 i (by simpa using h)
    rwa [show D + 1 + i = D + (i + 1) by omega] at this

def and' (a b : X) : X := .ite a b (.lit 0 0)
def or' (a b : X) : X := .ite a (.lit 1 1) b
def not' (a : X) : X := .ite a (.lit 0 0) (.lit 1 1)
def ands : List X → X | [] => .lit 1 1 | [a] => a | a :: l => and' a (ands l)
def ors : List X → X | [] => .lit 0 0 | a :: l => or' a (ors l)
def flag (b : Bool) : X := .lit b.toNat 1
variable (σ av tv) in
def Yes (e : X) : Prop := e.val σ av tv ≠ 0
variable {a b e : X}
theorem yes_and : Yes av tv σ (and' a b) ↔ Yes av tv σ a ∧ Yes av tv σ b := by unfold Yes and'; simp only [X.val]; split_ifs <;> simp_all
theorem yes_or : Yes av tv σ (or' a b) ↔ Yes av tv σ a ∨ Yes av tv σ b := by unfold Yes or'; simp only [X.val]; split_ifs <;> simp_all
theorem yes_not : Yes av tv σ (not' a) ↔ ¬ Yes av tv σ a := by unfold Yes not'; simp only [X.val]; split_ifs <;> simp_all
theorem yes_is {v k z} : Yes av tv σ (.is e v k z) ↔ e.val σ av tv = v := by unfold Yes; simp only [X.val]; split_ifs <;> simp_all
theorem yes_eq : Yes av tv σ (.eq a b) ↔ a.val σ av tv = b.val σ av tv := by unfold Yes; simp only [X.val]; split_ifs <;> simp_all
theorem yes_var {l} : Yes av tv σ (.var l) ↔ σ l ≠ 0 := Iff.rfl
theorem yes_st {l} : Yes av tv σ (.st l) ↔ av l ≠ 0 := Iff.rfl
theorem yes_flag {c : Bool} : Yes av tv σ (flag c) ↔ c := by cases c <;> simp [Yes, flag, X.val]
theorem yes_zero {k} : Yes av tv σ (.lit 0 k) ↔ False := by simp [Yes, X.val]
theorem yes_one {k} : Yes av tv σ (.lit 1 k) ↔ True := by simp [Yes, X.val]
theorem yes_ite : Yes av tv σ (.ite e a b) ↔ if Yes av tv σ e then Yes av tv σ a else Yes av tv σ b := by
  unfold Yes; simp only [X.val]; split_ifs <;> simp_all
theorem yes_ands : ∀ {l : List X}, Yes av tv σ (ands l) ↔ ∀ e ∈ l, Yes av tv σ e
  | [] => by simp [ands, yes_one] | [a] => by simp [ands] | a :: b :: l => by rw [ands, yes_and, yes_ands, List.forall_mem_cons (a := a)]; nofun
theorem yes_ors : ∀ {l : List X}, Yes av tv σ (ors l) ↔ ∃ e ∈ l, Yes av tv σ e
  | [] => by simp [ors, yes_zero] | a :: l => by rw [ors, yes_or, yes_ors, List.exists_mem_cons_iff]
theorem val_ite : (X.ite e a b).val σ av tv = if Yes av tv σ e then a.val σ av tv else b.val σ av tv := by
  unfold Yes; simp only [X.val]; split_ifs <;> simp_all
end Rime.Counted.Answers
