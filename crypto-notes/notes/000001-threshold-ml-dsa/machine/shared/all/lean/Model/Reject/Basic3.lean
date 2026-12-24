import Model.Reject.Basic2
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

variable {α β : Type} {E : (α → ℝ) → ℝ}

noncomputable def vecE (E : (α → ℝ) → ℝ) (a₀ : α) (n : Nat) (F : (Nat → α) → ℝ) : ℝ :=
  expPow E n (fun l => F (fun i => l.getD i a₀))

namespace BasicAux
def vc (a : α) (x : Nat → α) : Nat → α
  | 0 => a
  | i + 1 => x i
theorem getD_cons (a a₀ : α) (l : List α) : (fun i => (a :: l).getD i a₀) = vc a (fun i => l.getD i a₀) := by
  funext i; cases i <;> rfl
theorem vecE_zero (a₀ : α) (F : (Nat → α) → ℝ) : vecE E a₀ 0 F = F (fun _ => a₀) := rfl
theorem vecE_succ (a₀ : α) (n : Nat) (F : (Nat → α) → ℝ) :
    vecE E a₀ (n + 1) F = E (fun a => vecE E a₀ n (fun x => F (vc a x))) := by
  show E _ = E _
  congr 1; funext a
  unfold vecE
  congr 1; funext l; exact congrArg F (getD_cons a a₀ l)
theorem mean_comp (h : Mean E) (e : α → β) : Mean (fun F : β → ℝ => E (fun x => F (e x))) where
  add _ _ := h.add _ _
  smul _ _ := h.smul _ _
  mono _ _ k := h.mono _ _ (fun x => k (e x))
  const c := h.const c
  lim F _ k := h.lim (fun n x => F n (e x)) _ (fun x => k (e x))
theorem pos_pow (h : Pos E) (n : Nat) : Pos (expPow E n) where
  toLinExp := h.toLinExp.pow n
  mono _ _ k := expPow_mono_supp (fun _ => True) (fun F G hh => h.mono F G (fun x => hh x trivial)) (fun l _ _ => k l)
theorem lin_vecE (h : LinExp E) (a₀ : α) (n : Nat) : LinExp (vecE E a₀ n) :=
  ⟨fun _ _ => (h.pow n).add _ _, fun _ _ => (h.pow n).smul _ _⟩
theorem upd_vc (a : α) (x : Nat → α) (n : Nat) (c : α) : upd (vc a x) (n + 1) c = vc a (upd x n c) := by
  funext i
  cases i with
  | zero => rw [upd_ne _ _ (by omega)]; rfl
  | succ i =>
    show _ = upd x n c i
    by_cases e : i = n
    · rw [e, upd_self, upd_self]
    · rw [upd_ne _ _ (by omega), upd_ne _ _ e]; rfl
end BasicAux
open BasicAux (vc vecE_zero vecE_succ lin_vecE)

theorem mean_vecE (h : Mean E) (a₀ : α) (n : Nat) : Mean (vecE E a₀ n) :=
  BasicAux.mean_comp (h.pow n) (fun (l : List α) i => l.getD i a₀)
theorem pos_vecE (h : Pos E) (a₀ : α) (n : Nat) : Pos (vecE E a₀ n) :=
  (BasicAux.pos_pow h n).comp (fun (l : List α) i => l.getD i a₀)
theorem vecE_prod (h : LinExp E) (a₀ : α) (n : Nat) (f : Nat → α → ℝ) :
    vecE E a₀ n (fun x => prodTo n (fun i => f i (x i))) = prodTo n (fun i => E (f i)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [vecE_succ, prodTo_succ', ← lin_mul_right h]
    congr 1; funext a
    rw [← ih (fun i => f (i + 1)), ← (lin_vecE h a₀ n).smul]
    congr 1; funext x
    rw [prodTo_succ']; rfl
theorem vecE_mono_supp (ok : α → Prop) (hE : ∀ F G, (∀ x, ok x → F x ≤ G x) → E F ≤ E G) (a₀ : α) (n : Nat)
    {F G : (Nat → α) → ℝ} (h : ∀ x, (∀ i, i < n → ok (x i)) → (∀ i, n ≤ i → x i = a₀) → F x ≤ G x) :
    vecE E a₀ n F ≤ vecE E a₀ n G :=
  expPow_mono_supp ok hE (fun l hl hs => h _
    (fun i hi => by
      show ok (l.getD i a₀)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact hs _ (List.getElem_mem _))
    (fun i hi => by
      show l.getD i a₀ = a₀
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl))
theorem vecE_snoc (a₀ : α) (n : Nat) (F : (Nat → α) → ℝ) :
    vecE E a₀ (n + 1) F = vecE E a₀ n (fun x => E (fun a => F (upd x n a))) := by
  induction n generalizing F with
  | zero =>
    rw [vecE_succ, vecE_zero]
    congr 1; funext a
    rw [vecE_zero]
    congr 1; funext i
    cases i with
    | zero => rw [upd_self]; rfl
    | succ i => rw [upd_ne _ _ (by omega)]; rfl
  | succ n ih =>
    rw [vecE_succ, vecE_succ a₀ n]
    congr 1; funext a
    rw [ih]
    simp only [BasicAux.upd_vc]
def Comm (E : (α → ℝ) → ℝ) : Prop :=
  ∀ (β : Type) (E' : (β → ℝ) → ℝ), LinExp E' → ∀ F : α → β → ℝ,
    E (fun a => E' (fun b => F a b)) = E' (fun b => E (fun a => F a b))
theorem BasicAux.comm_two (a b : Int) : Comm (fun F : Int → ℝ => (F a + F b) / 2) := fun _ E' h F => by
  show (E' (fun y => F a y) + E' (fun y => F b y)) / 2 = E' (fun y => (F a y + F b y) / 2)
  rw [show (fun y => (F a y + F b y) / 2) = (fun y => 1 / 2 * (F a y + F b y)) by funext y; grind, h.smul, h.add]
  grind
theorem comm_sgn : Comm sgnR := BasicAux.comm_two 1 (-1)
theorem comm_bit : Comm bitR := BasicAux.comm_two 0 1
theorem Comm.pow (h : Comm E) (n : Nat) : Comm (expPow E n) := by
  induction n with
  | zero => exact fun _ _ _ _ => rfl
  | succ n ih =>
    intro β E' h' F
    show E (fun x => expPow E n (fun l => E' (fun b => F (x :: l) b)))
      = E' (fun b => E (fun x => expPow E n (fun l => F (x :: l) b)))
    rw [← h β E' h' (fun x b => expPow E n (fun l => F (x :: l) b))]
    congr 1; funext x
    exact ih β E' h' (fun l b => F (x :: l) b)
theorem Comm.vec (h : Comm E) (a₀ : α) (n : Nat) : Comm (vecE E a₀ n) :=
  fun β E' h' F => h.pow n β E' h' (fun l b => F (fun i => l.getD i a₀) b)
theorem BasicAux.comm_bind {γ : Type} {E' : (β → ℝ) → ℝ} (h : Comm E) (h' : Comm E') (g : α → β → γ) :
    Comm (fun F : γ → ℝ => E (fun a => E' (fun b => F (g a b)))) := fun δ E'' h'' F => by
  show E (fun a => E' (fun b => E'' (fun d => F (g a b) d))) = E'' (fun d => E (fun a => E' (fun b => F (g a b) d)))
  rw [← h δ E'' h'' (fun a d => E' (fun b => F (g a b) d))]
  congr 1; funext a
  exact h' δ E'' h'' (fun b d => F (g a b) d)
theorem comm_en : Comm enR := BasicAux.comm_bind (comm_bit.pow 7) (comm_sgn.pow 14) _
theorem comm_block : Comm blockR := BasicAux.comm_bind (comm_en.pow 11264) (comm_sgn.pow 11264) _
def merge {γ : Type} (vis : Nat → Bool) (x x' : Nat → γ) : Nat → γ := fun i => if vis i then x i else x' i
theorem BasicAux.merge_vc (vis : Nat → Bool) (a a' : α) (x x' : Nat → α) :
    merge vis (vc a x) (vc a' x') = vc (if vis 0 then a else a') (merge (fun i => vis (i + 1)) x x') := by
  funext i; cases i <;> rfl
theorem vecE_merge (h : Mean E) (hc : Comm E) (a₀ : α) (n : Nat) (vis : Nat → Bool) (F : (Nat → α) → ℝ) :
    vecE E a₀ n (fun x => vecE E a₀ n (fun x' => F (merge vis x x'))) = vecE E a₀ n F := by
  induction n generalizing vis F with
  | zero =>
    rw [vecE_zero, vecE_zero, vecE_zero]
    congr 1; funext i; unfold merge; split <;> rfl
  | succ n ih =>
    rw [vecE_succ, vecE_succ a₀ n F]
    have step : ∀ a, vecE E a₀ n (fun x => vecE E a₀ (n + 1) (fun x' => F (merge vis (vc a x) x')))
        = E (fun a' => vecE E a₀ n (fun z => F (vc (if vis 0 then a else a') z))) := fun a => by
      simp only [vecE_succ, BasicAux.merge_vc]
      rw [← hc _ _ (lin_vecE h.toLinExp a₀ n) (fun a' x => vecE E a₀ n (fun x' =>
        F (vc (if vis 0 then a else a') (merge (fun i => vis (i + 1)) x x'))))]
      congr 1; funext a'
      exact ih (fun i => vis (i + 1)) (fun z => F (vc (if vis 0 then a else a') z))
    simp only [step]
    cases vis 0 with
    | true => simp only [if_true, h.const]
    | false => simp only [Bool.false_eq_true, if_false, h.const]

noncomputable def sgnE (n : Nat) (F : (Nat → Int) → ℝ) : ℝ := vecE sgnR 0 n F
theorem mean_sgnE (n : Nat) : Mean (sgnE n) := mean_vecE mean_sgn 0 n
theorem sgnE_mono {n : Nat} {F G : (Nat → Int) → ℝ} (h : ∀ o, (∀ i, i < n → IsSign (o i)) → F o ≤ G o) :
    sgnE n F ≤ sgnE n G := vecE_mono_supp IsSign sgnR_mono 0 n (fun o ho _ => h o ho)
theorem sgnE_congr {n : Nat} {F G : (Nat → Int) → ℝ} (h : ∀ o, (∀ i, i < n → IsSign (o i)) → F o = G o) :
    sgnE n F = sgnE n G :=
  Std.le_antisymm (sgnE_mono (fun o ho => by rw [h o ho]; exact Std.le_refl _))
    (sgnE_mono (fun o ho => by rw [h o ho]; exact Std.le_refl _))
theorem sgnE_flip (n : Nat) (s : Nat → Int) (hs : ∀ i, IsSign (s i)) (F : (Nat → Int) → ℝ) :
    sgnE n (fun o => F (fun i => s i * o i)) = sgnE n F := by
  unfold sgnE
  induction n generalizing s F with
  | zero => rw [vecE_zero, vecE_zero]; congr 1; funext i; exact Int.mul_zero _
  | succ n ih =>
    rw [vecE_succ, vecE_succ]
    have step : ∀ a, vecE sgnR 0 n (fun x => F (fun i => s i * vc a x i)) = vecE sgnR 0 n (fun z => F (vc (s 0 * a) z)) := fun a => by
      rw [← ih (fun i => s (i + 1)) (fun i => hs _) (fun z => F (vc (s 0 * a) z))]
      congr 1; funext x; congr 1; funext i; cases i <;> rfl
    simp only [step]
    unfold sgnR
    rcases hs 0 with e | e
    · rw [e]; rfl
    · rw [e]
      show (vecE sgnR 0 n (fun z => F (vc (-1) z)) + vecE sgnR 0 n (fun z => F (vc 1 z))) / 2
        = (vecE sgnR 0 n (fun z => F (vc 1 z)) + vecE sgnR 0 n (fun z => F (vc (-1) z))) / 2
      grind

end Rej
